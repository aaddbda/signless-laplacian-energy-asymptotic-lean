#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

static constexpr int MAX_N = 64;

struct Graph {
    int n = 0;
    uint64_t adj[MAX_N] = {};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < MAX_N; ++i) adj[i] = 0ULL;
    }

    inline bool has_edge(int u, int v) const {
        return ((adj[u] >> v) & 1ULL) != 0ULL;
    }

    inline void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }

    inline void flip_edge(int u, int v) {
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }

    int num_edges() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += __builtin_popcountll(adj[i]);
        return s / 2;
    }

    std::vector<int> degrees_sorted() const {
        std::vector<int> d(n);
        for (int i = 0; i < n; ++i) d[i] = __builtin_popcountll(adj[i]);
        std::sort(d.begin(), d.end());
        return d;
    }

    std::vector<std::pair<int, int>> edge_list() const {
        std::vector<std::pair<int, int>> e;
        for (int i = 0; i < n; ++i) {
            uint64_t mask = adj[i] >> (i + 1);
            int j = i + 1;
            while (mask) {
                int tz = __builtin_ctzll(mask);
                e.emplace_back(i, j + tz);
                mask &= mask - 1;
            }
        }
        return e;
    }

    bool is_complete_split(int* out_alpha = nullptr) const {
        int d[MAX_N];
        for (int i = 0; i < n; ++i) d[i] = __builtin_popcountll(adj[i]);
        std::sort(d, d + n);
        // Complete graph K_n (degenerate CS(n,1)): all degrees n-1
        if (d[0] == n - 1) {
            if (out_alpha) *out_alpha = 1;
            return true;
        }
        // Empty graph: all degrees 0
        if (d[n - 1] == 0) {
            if (out_alpha) *out_alpha = n;
            return true;
        }
        // K_c vee I_alpha: alpha vertices of degree c, c vertices of degree n-1
        int c = d[0];
        if (c <= 0 || c >= n) return false;
        int alpha = n - c;
        for (int i = 0; i < alpha; ++i) {
            if (d[i] != c) return false;
        }
        for (int i = alpha; i < n; ++i) {
            if (d[i] != n - 1) return false;
        }
        if (out_alpha) *out_alpha = alpha;
        return true;
    }
};

static Graph make_complete_split(int n, int alpha) {
    Graph g;
    g.clear(n);
    int c = n - alpha;
    for (int i = 0; i < c; ++i) {
        for (int j = i + 1; j < n; ++j) {
            g.add_edge(i, j);
        }
    }
    return g;
}

static Graph make_from_threshold_bits(int n, uint64_t bits) {
    // bit i (0 <= i <= n-2) controls vertex i+1: 0=isolated, 1=dominating
    Graph g;
    g.clear(n);
    for (int i = 0; i < n - 1; ++i) {
        if ((bits >> i) & 1ULL) {
            int v = i + 1;
            for (int u = 0; u < v; ++u) g.add_edge(u, v);
        }
    }
    return g;
}

struct EvalResult {
    double qe = 0.0;
    double q1 = 0.0;
    double qn = 0.0;
    double dbar = 0.0;
    int m = 0;
    int k_strict = 0; // count of q_i > dbar + 1e-9
    int k_weak = 0;   // count of q_i >= dbar - 1e-9
    double evals_desc[MAX_N] = {};
};

// Fast cyclic Jacobi eigensolver for real symmetric n x n matrix A (stored row-major stride MAX_N)
// Returns eigenvalues in descending order.
static void jacobi_eigenvalues_desc(int n, double A[MAX_N][MAX_N], double out_desc[MAX_N]) {
    constexpr int MAX_SWEEPS = 40;
    constexpr double EPS = 1e-13;

    for (int sweep = 0; sweep < MAX_SWEEPS; ++sweep) {
        double max_off = 0.0;
        for (int p = 0; p < n - 1; ++p) {
            for (int q = p + 1; q < n; ++q) {
                double val = std::abs(A[p][q]);
                if (val > max_off) max_off = val;
            }
        }
        if (max_off <= EPS) break;

        double thresh = (sweep < 3) ? (0.2 * max_off / (n + 1.0)) : 0.0;
        for (int p = 0; p < n - 1; ++p) {
            for (int q = p + 1; q < n; ++q) {
                double apq = A[p][q];
                double abs_apq = std::abs(apq);
                if (abs_apq <= EPS) continue;
                if (sweep < 3 && abs_apq < thresh) continue;

                double app = A[p][p];
                double aqq = A[q][q];
                double tau = (aqq - app) / (2.0 * apq);
                double t;
                if (tau >= 0.0) {
                    t = 1.0 / (tau + std::sqrt(1.0 + tau * tau));
                } else {
                    t = -1.0 / (-tau + std::sqrt(1.0 + tau * tau));
                }
                double c = 1.0 / std::sqrt(1.0 + t * t);
                double s = t * c;

                A[p][p] = app - t * apq;
                A[q][q] = aqq + t * apq;
                A[p][q] = 0.0;
                A[q][p] = 0.0;

                for (int r = 0; r < n; ++r) {
                    if (r == p || r == q) continue;
                    double arp = A[r][p];
                    double arq = A[r][q];
                    double nrp = c * arp - s * arq;
                    double nrq = s * arp + c * arq;
                    A[r][p] = nrp;
                    A[p][r] = nrp;
                    A[r][q] = nrq;
                    A[q][r] = nrq;
                }
            }
        }
    }

    for (int i = 0; i < n; ++i) out_desc[i] = A[i][i];
    std::sort(out_desc, out_desc + n, std::greater<double>());
}

static EvalResult eval_signless_laplacian(const Graph& g, bool keep_all_evals = false) {
    EvalResult res;
    int n = g.n;
    double A[MAX_N][MAX_N];
    int deg[MAX_N];
    int sum_deg = 0;
    for (int i = 0; i < n; ++i) {
        deg[i] = __builtin_popcountll(g.adj[i]);
        sum_deg += deg[i];
    }
    res.m = sum_deg / 2;
    res.dbar = static_cast<double>(sum_deg) / static_cast<double>(n);

    for (int i = 0; i < n; ++i) {
        uint64_t row = g.adj[i];
        A[i][i] = static_cast<double>(deg[i]);
        for (int j = i + 1; j < n; ++j) {
            double v = ((row >> j) & 1ULL) ? 1.0 : 0.0;
            A[i][j] = v;
            A[j][i] = v;
        }
    }

    double ev[MAX_N];
    jacobi_eigenvalues_desc(n, A, ev);

    double qe = 0.0;
    int k_strict = 0;
    int k_weak = 0;
    for (int i = 0; i < n; ++i) {
        double diff = ev[i] - res.dbar;
        qe += std::abs(diff);
        if (diff > 1e-9) ++k_strict;
        if (diff >= -1e-9) ++k_weak;
        if (keep_all_evals) res.evals_desc[i] = ev[i];
    }
    res.qe = qe;
    res.q1 = ev[0];
    res.qn = ev[n - 1];
    res.k_strict = k_strict;
    res.k_weak = k_weak;
    return res;
}

static double eval_qe_only(const Graph& g, int* out_k_strict = nullptr) {
    int n = g.n;
    double A[MAX_N][MAX_N];
    int sum_deg = 0;
    for (int i = 0; i < n; ++i) {
        int d = __builtin_popcountll(g.adj[i]);
        sum_deg += d;
        A[i][i] = static_cast<double>(d);
        uint64_t row = g.adj[i];
        for (int j = i + 1; j < n; ++j) {
            double v = ((row >> j) & 1ULL) ? 1.0 : 0.0;
            A[i][j] = v;
            A[j][i] = v;
        }
    }
    double dbar = static_cast<double>(sum_deg) / static_cast<double>(n);
    double ev[MAX_N];
    jacobi_eigenvalues_desc(n, A, ev);
    double qe = 0.0;
    int k = 0;
    for (int i = 0; i < n; ++i) {
        double diff = ev[i] - dbar;
        qe += std::abs(diff);
        if (diff > 1e-9) ++k;
    }
    if (out_k_strict) *out_k_strict = k;
    return qe;
}

static double eval_sk_plus(const Graph& g, int k, double* out_q1 = nullptr, double* out_qe = nullptr) {
    int n = g.n;
    double A[MAX_N][MAX_N];
    int sum_deg = 0;
    for (int i = 0; i < n; ++i) {
        int d = __builtin_popcountll(g.adj[i]);
        sum_deg += d;
        A[i][i] = static_cast<double>(d);
        uint64_t row = g.adj[i];
        for (int j = i + 1; j < n; ++j) {
            double v = ((row >> j) & 1ULL) ? 1.0 : 0.0;
            A[i][j] = v;
            A[j][i] = v;
        }
    }
    double ev[MAX_N];
    jacobi_eigenvalues_desc(n, A, ev);
    double s = 0.0;
    for (int i = 0; i < k; ++i) s += ev[i];
    if (out_q1) *out_q1 = ev[0];
    if (out_qe) {
        double dbar = static_cast<double>(sum_deg) / static_cast<double>(n);
        double qe = 0.0;
        for (int i = 0; i < n; ++i) qe += std::abs(ev[i] - dbar);
        *out_qe = qe;
    }
    return s;
}

static std::string json_vec_int(const std::vector<int>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

static std::string json_edges(const Graph& g) {
    auto e = g.edge_list();
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < e.size(); ++i) {
        if (i) oss << ",";
        oss << "[" << e[i].first << "," << e[i].second << "]";
    }
    oss << "]";
    return oss.str();
}

static std::string json_graph_summary(const Graph& g, const std::string& label = "") {
    EvalResult r = eval_signless_laplacian(g, false);
    int cs_alpha = -1;
    bool is_cs = g.is_complete_split(&cs_alpha);
    std::ostringstream oss;
    oss << std::setprecision(15);
    oss << "{";
    if (!label.empty()) oss << "\"label\":\"" << label << "\",";
    oss << "\"n\":" << g.n
        << ",\"m\":" << r.m
        << ",\"qe\":" << r.qe
        << ",\"q1\":" << r.q1
        << ",\"qn\":" << r.qn
        << ",\"k_strict\":" << r.k_strict
        << ",\"k_weak\":" << r.k_weak
        << ",\"is_cs\":" << (is_cs ? "true" : "false")
        << ",\"cs_alpha\":" << cs_alpha
        << ",\"degrees\":" << json_vec_int(g.degrees_sorted())
        << ",\"edges\":" << json_edges(g)
        << "}";
    return oss.str();
}

static std::pair<double, int> best_cs_for_n(int n) {
    double best = -1.0;
    int best_a = 1;
    for (int a = 1; a <= n - 1; ++a) {
        Graph g = make_complete_split(n, a);
        double v = eval_qe_only(g);
        if (v > best) {
            best = v;
            best_a = a;
        }
    }
    return {best, best_a};
}

// Fast random graph with exactly m edges
static Graph random_graph_exact_m(int n, int m, std::mt19937_64& rng) {
    Graph g;
    g.clear(n);
    int total = n * (n - 1) / 2;
    m = std::max(0, std::min(total, m));
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(total);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            pairs.emplace_back(i, j);
    if (m <= total / 2) {
        for (int i = 0; i < m; ++i) {
            std::uniform_int_distribution<int> dist(i, total - 1);
            std::swap(pairs[i], pairs[dist(rng)]);
            g.add_edge(pairs[i].first, pairs[i].second);
        }
    } else {
        for (int i = 0; i < total; ++i) g.add_edge(pairs[i].first, pairs[i].second);
        int rem = total - m;
        for (int i = 0; i < rem; ++i) {
            std::uniform_int_distribution<int> dist(i, total - 1);
            std::swap(pairs[i], pairs[dist(rng)]);
            g.flip_edge(pairs[i].first, pairs[i].second);
        }
    }
    return g;
}

static Graph make_start_graph(int n, int trial, int best_a, std::mt19937_64& rng) {
    Graph g;
    g.clear(n);
    int mode = trial % 6;
    if (mode == 0) {
        // Erdős-Rényi random
        std::uniform_real_distribution<double> dp(0.15, 0.85);
        double p = dp(rng);
        std::uniform_real_distribution<double> u(0.0, 1.0);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (u(rng) < p) g.add_edge(i, j);
    } else if (mode == 1) {
        // Perturbed CS(n, best_a)
        g = make_complete_split(n, best_a);
        int flips = 1 + static_cast<int>(rng() % std::max(2, n / 2));
        for (int t = 0; t < flips; ++t) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.flip_edge(u, v);
        }
    } else if (mode == 2) {
        // Complete tripartite
        int p1 = std::max(1, n / 3 + static_cast<int>(rng() % 3) - 1);
        int p2 = std::max(1, n / 3 + static_cast<int>(rng() % 3) - 1);
        if (p1 + p2 >= n) p2 = std::max(1, n - p1 - 1);
        for (int i = 0; i < n; ++i) {
            int ci = (i < p1) ? 0 : ((i < p1 + p2) ? 1 : 2);
            for (int j = i + 1; j < n; ++j) {
                int cj = (j < p1) ? 0 : ((j < p1 + p2) ? 1 : 2);
                if (ci != cj) g.add_edge(i, j);
            }
        }
    } else if (mode == 3) {
        // Bipartite random
        int a = std::max(1, n / 4 + static_cast<int>(rng() % std::max(1, n / 2)));
        std::uniform_real_distribution<double> dp(0.4, 1.0);
        double p = dp(rng);
        std::uniform_real_distribution<double> u(0.0, 1.0);
        for (int i = 0; i < a; ++i)
            for (int j = a; j < n; ++j)
                if (u(rng) < p) g.add_edge(i, j);
    } else if (mode == 4) {
        // Disconnected K_a U I_{n-a} (perturbed)
        int a = std::max(2, (2 * n) / 3 + static_cast<int>(rng() % 3) - 1);
        a = std::min(n - 1, a);
        for (int i = 0; i < a; ++i)
            for (int j = i + 1; j < a; ++j)
                g.add_edge(i, j);
        int flips = static_cast<int>(rng() % 4);
        for (int t = 0; t < flips; ++t) {
            int u = rng() % n, v = rng() % n;
            if (u != v) g.flip_edge(u, v);
        }
    } else {
        // Random split graph K_c vee random_on_(n-c)
        int c = std::max(1, n / 3 + static_cast<int>(rng() % 5) - 2);
        c = std::min(n - 1, c);
        for (int i = 0; i < c; ++i)
            for (int j = i + 1; j < n; ++j)
                g.add_edge(i, j);
        std::uniform_real_distribution<double> dp(0.0, 0.5);
        double p = dp(rng);
        std::uniform_real_distribution<double> u(0.0, 1.0);
        for (int i = c; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (u(rng) < p) g.add_edge(i, j);
    }
    return g;
}

static void random_edge_swap(Graph& g, std::mt19937_64& rng) {
    int n = g.n;
    int m = g.num_edges();
    int total = n * (n - 1) / 2;
    if (m == 0 || m == total) return;
    int u1 = 0, v1 = 0, u2 = 0, v2 = 0;
    for (int tries = 0; tries < 50; ++tries) {
        u1 = rng() % n; v1 = rng() % n;
        if (u1 != v1 && g.has_edge(u1, v1)) break;
    }
    if (u1 == v1 || !g.has_edge(u1, v1)) return;
    for (int tries = 0; tries < 50; ++tries) {
        u2 = rng() % n; v2 = rng() % n;
        if (u2 != v2 && !g.has_edge(u2, v2)) break;
    }
    if (u2 == v2 || g.has_edge(u2, v2)) return;
    g.flip_edge(u1, v1);
    g.flip_edge(u2, v2);
}

static void run_sa_swap(Graph& g, std::mt19937_64& rng, int steps, int k_obj, double& out_best_sk, Graph& out_best_g) {
    double cur = eval_sk_plus(g, k_obj);
    double best = cur;
    Graph best_g = g;
    double T = 1.5;
    double cool = std::pow(0.005 / 1.5, 1.0 / std::max(1, steps));
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    for (int s = 0; s < steps; ++s) {
        Graph prev = g;
        random_edge_swap(g, rng);
        double nxt = eval_sk_plus(g, k_obj);
        if (nxt >= cur || u01(rng) < std::exp((nxt - cur) / T)) {
            cur = nxt;
            if (cur > best) {
                best = cur;
                best_g = g;
            }
        } else {
            g = prev;
        }
        T *= cool;
    }
    out_best_sk = best;
    out_best_g = best_g;
}

int main(int argc, char** argv) {
    const std::string out_path = (argc > 1) ? argv[1] : "results/phase1_search.json";
    auto t_start = std::chrono::steady_clock::now();
    int num_threads = omp_get_max_threads();
    std::cerr << "Track 5 Phase 1 QE Search starting with " << num_threads << " OpenMP threads\n";

    std::ostringstream json;
    json << std::setprecision(15);
    json << "{\n";
    json << "  \"threads\": " << num_threads << ",\n";

    // =========================================================================
    // Experiment 1: Exhaustive all labeled graphs for n = 4, 5, 6, 7
    // =========================================================================
    std::cerr << "[Exp 1] Exhaustive labeled graphs n=4..7...\n";
    auto t1 = std::chrono::steady_clock::now();
    json << "  \"exp1_exhaustive_all\": [\n";
    for (int n = 4; n <= 7; ++n) {
        int m_all = n * (n - 1) / 2;
        uint64_t total = 1ULL << m_all;
        std::vector<std::pair<int, int>> pairs;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pairs.emplace_back(i, j);

        auto cs_info = best_cs_for_n(n);
        double global_best = -1.0;
        uint64_t global_best_mask = 0;
        double non_cs_best = -1.0;
        uint64_t non_cs_mask = 0;
        uint64_t max_count = 0;

        // First find global best & non-CS best in parallel
        #pragma omp parallel
        {
            double l_best = -1.0;
            uint64_t l_mask = 0;
            double l_non_cs = -1.0;
            uint64_t l_non_cs_mask = 0;
            Graph g;
            g.n = n;

            #pragma omp for schedule(static)
            for (uint64_t mask = 0; mask < total; ++mask) {
                for (int i = 0; i < n; ++i) g.adj[i] = 0ULL;
                uint64_t tmp = mask;
                while (tmp) {
                    int b = __builtin_ctzll(tmp);
                    g.add_edge(pairs[b].first, pairs[b].second);
                    tmp &= tmp - 1;
                }
                double qe = eval_qe_only(g);
                if (qe > l_best) {
                    l_best = qe;
                    l_mask = mask;
                }
                if (qe > l_non_cs) {
                    if (!g.is_complete_split()) {
                        l_non_cs = qe;
                        l_non_cs_mask = mask;
                    }
                }
            }

            #pragma omp critical
            {
                if (l_best > global_best) {
                    global_best = l_best;
                    global_best_mask = l_mask;
                }
                if (l_non_cs > non_cs_best) {
                    non_cs_best = l_non_cs;
                    non_cs_mask = l_non_cs_mask;
                }
            }
        }

        // Second pass for exact maximizer count (fast for n<=6, also fast for n=7)
        #pragma omp parallel reduction(+:max_count)
        {
            Graph g;
            g.n = n;
            #pragma omp for schedule(static)
            for (uint64_t mask = 0; mask < total; ++mask) {
                for (int i = 0; i < n; ++i) g.adj[i] = 0ULL;
                uint64_t tmp = mask;
                while (tmp) {
                    int b = __builtin_ctzll(tmp);
                    g.add_edge(pairs[b].first, pairs[b].second);
                    tmp &= tmp - 1;
                }
                double qe = eval_qe_only(g);
                if (std::abs(qe - global_best) <= 1e-9) max_count += 1;
            }
        }

        auto mask_to_graph = [&](uint64_t mask) {
            Graph g; g.clear(n);
            for (int b = 0; b < m_all; ++b)
                if ((mask >> b) & 1ULL) g.add_edge(pairs[b].first, pairs[b].second);
            return g;
        };

        Graph g_best = mask_to_graph(global_best_mask);
        Graph g_non_cs = mask_to_graph(non_cs_mask);

        // Compute theoretical labeled count of optimal CS(n, a)
        int a = cs_info.second;
        uint64_t expected_labeled = 1;
        if (a == 1) {
            expected_labeled = 1; // K_n
        } else {
            // C(n, a)
            uint64_t num = 1, den = 1;
            int r = std::min(a, n - a);
            for (int i = 1; i <= r; ++i) { num *= (n - r + i); den *= i; }
            expected_labeled = num / den;
        }

        std::cerr << "  n=" << n << " total=" << total << " CS=" << cs_info.first
                  << " (a=" << a << ") max=" << global_best
                  << " diff=" << (global_best - cs_info.first)
                  << " max_cnt=" << max_count << " (expected=" << expected_labeled << ")"
                  << " non_cs_best=" << non_cs_best
                  << " margin=" << (cs_info.first - non_cs_best) << "\n";

        json << "    {\"n\":" << n
             << ",\"total_graphs\":" << total
             << ",\"cs_alpha\":" << a
             << ",\"cs_qe\":" << cs_info.first
             << ",\"global_max_qe\":" << global_best
             << ",\"diff_max_minus_cs\":" << (global_best - cs_info.first)
             << ",\"max_labeled_count\":" << max_count
             << ",\"expected_cs_labeled_count\":" << expected_labeled
             << ",\"margin_cs_minus_non_cs\":" << (cs_info.first - non_cs_best)
             << ",\"best_graph\":" << json_graph_summary(g_best)
             << ",\"best_non_cs\":" << json_graph_summary(g_non_cs)
             << "}" << (n < 7 ? "," : "") << "\n";
    }
    json << "  ],\n";
    auto t1e = std::chrono::steady_clock::now();
    std::cerr << "  Exp 1 done in " << std::chrono::duration<double>(t1e - t1).count() << "s\n";

    // =========================================================================
    // Experiment 2: Exhaustive all threshold graphs for n = 4..20
    // =========================================================================
    std::cerr << "[Exp 2] Exhaustive threshold graphs n=4..20...\n";
    auto t2 = std::chrono::steady_clock::now();
    json << "  \"exp2_exhaustive_threshold\": [\n";
    for (int n = 4; n <= 20; ++n) {
        uint64_t total = 1ULL << (n - 1);
        auto cs_info = best_cs_for_n(n);
        double global_best = -1.0;
        uint64_t global_mask = 0;
        double non_cs_best = -1.0;
        uint64_t non_cs_mask = 0;

        #pragma omp parallel
        {
            double l_best = -1.0;
            uint64_t l_mask = 0;
            double l_non_cs = -1.0;
            uint64_t l_non_cs_mask = 0;

            #pragma omp for schedule(static)
            for (uint64_t bits = 0; bits < total; ++bits) {
                Graph g = make_from_threshold_bits(n, bits);
                double qe = eval_qe_only(g);
                if (qe > l_best) {
                    l_best = qe;
                    l_mask = bits;
                }
                if (qe > l_non_cs) {
                    if (!g.is_complete_split()) {
                        l_non_cs = qe;
                        l_non_cs_mask = bits;
                    }
                }
            }
            #pragma omp critical
            {
                if (l_best > global_best) {
                    global_best = l_best;
                    global_mask = l_mask;
                }
                if (l_non_cs > non_cs_best) {
                    non_cs_best = l_non_cs;
                    non_cs_mask = l_non_cs_mask;
                }
            }
        }

        Graph g_non_cs = make_from_threshold_bits(n, non_cs_mask);

        std::cerr << "  n=" << n << " total=" << total << " CS=" << cs_info.first
                  << " (a=" << cs_info.second << ") max=" << global_best
                  << " diff=" << (global_best - cs_info.first)
                  << " non_cs=" << non_cs_best
                  << " margin=" << (cs_info.first - non_cs_best) << "\n";

        json << "    {\"n\":" << n
             << ",\"total_threshold\":" << total
             << ",\"cs_alpha\":" << cs_info.second
             << ",\"cs_qe\":" << cs_info.first
             << ",\"max_qe\":" << global_best
             << ",\"diff_max_minus_cs\":" << (global_best - cs_info.first)
             << ",\"best_non_cs_qe\":" << non_cs_best
             << ",\"margin_cs_minus_non_cs\":" << (cs_info.first - non_cs_best)
             << ",\"best_mask\":" << global_mask
             << ",\"best_non_cs_mask\":" << non_cs_mask
             << ",\"best_non_cs\":" << json_graph_summary(g_non_cs)
             << "}" << (n < 20 ? "," : "") << "\n";
    }
    json << "  ],\n";
    auto t2e = std::chrono::steady_clock::now();
    std::cerr << "  Exp 2 done in " << std::chrono::duration<double>(t2e - t2).count() << "s\n";

    // =========================================================================
    // Experiment 3a & 3b: 24-Core Multi-Start SA (Unrestricted + k >= ceil(n/2))
    // =========================================================================
    std::cerr << "[Exp 3a/3b] Multi-start SA n=8..60...\n";
    auto t3 = std::chrono::steady_clock::now();
    std::vector<int> ns = {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                           21, 22, 23, 24, 27, 30, 31, 32, 36, 40, 48, 60};
    json << "  \"exp3a_sa_unrestricted\": [\n";
    std::vector<std::string> sa_kge_entries;

    for (size_t ni = 0; ni < ns.size(); ++ni) {
        int n = ns[ni];
        auto cs_info = best_cs_for_n(n);
        int restarts = (n <= 32) ? 48 : 24;
        int steps = (n <= 20) ? 1400 : ((n <= 32) ? 800 : ((n <= 40) ? 450 : 220));
        int k_half = (n + 1) / 2;

        // 3a: Unrestricted max QE(G)
        double best_qe = -1.0;
        Graph best_g;
        double best_non_cs_qe = -1.0;
        Graph best_non_cs_g;

        #pragma omp parallel
        {
            double l_best = -1.0;
            Graph l_g;
            double l_non_cs = -1.0;
            Graph l_non_cs_g;

            #pragma omp for schedule(dynamic)
            for (int r = 0; r < restarts; ++r) {
                std::mt19937_64 rng(0x517cc1b727220a95ULL ^ (uint64_t(n) << 20) ^ uint64_t(r * 1000003));
                std::uniform_real_distribution<double> u01(0.0, 1.0);
                Graph g = make_start_graph(n, r, cs_info.second, rng);
                double cur = eval_qe_only(g);
                if (cur > l_best) { l_best = cur; l_g = g; }
                if (cur > l_non_cs && !g.is_complete_split()) { l_non_cs = cur; l_non_cs_g = g; }

                double T = 2.5;
                double cool = std::pow(0.005 / 2.5, 1.0 / steps);
                for (int s = 0; s < steps; ++s) {
                    Graph prev = g;
                    if (s % 4 == 3) {
                        random_edge_swap(g, rng);
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        g.flip_edge(u, v);
                    }
                    double nxt = eval_qe_only(g);
                    if (nxt >= cur || u01(rng) < std::exp((nxt - cur) / T)) {
                        cur = nxt;
                        if (cur > l_best) { l_best = cur; l_g = g; }
                        if (cur > l_non_cs && !g.is_complete_split()) { l_non_cs = cur; l_non_cs_g = g; }
                    } else {
                        g = prev;
                    }
                    T *= cool;
                }
            }
            #pragma omp critical
            {
                if (l_best > best_qe) { best_qe = l_best; best_g = l_g; }
                if (l_non_cs > best_non_cs_qe) { best_non_cs_qe = l_non_cs; best_non_cs_g = l_non_cs_g; }
            }
        }

        // 3b: Restricted k >= ceil(n/2)
        double best_kge = -1.0;
        Graph best_kge_g;
        int steps_b = (n <= 24) ? 1000 : ((n <= 36) ? 500 : 180);
        int restarts_b = (n <= 32) ? 48 : 24;

        // Also explicitly evaluate K_c U I_{n-c} for all c
        double best_disc_kge = -1.0;
        int best_disc_c = -1;
        for (int c = 1; c <= n; ++c) {
            Graph gd; gd.clear(n);
            for (int i = 0; i < c; ++i)
                for (int j = i + 1; j < c; ++j)
                    gd.add_edge(i, j);
            int kk = 0;
            double v = eval_qe_only(gd, &kk);
            if (kk >= k_half && v > best_disc_kge) {
                best_disc_kge = v;
                best_disc_c = c;
            }
        }

        #pragma omp parallel
        {
            double l_best = -1.0;
            Graph l_g;
            #pragma omp for schedule(dynamic)
            for (int r = 0; r < restarts_b; ++r) {
                std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (uint64_t(n) << 20) ^ uint64_t(r * 999983));
                std::uniform_real_distribution<double> u01(0.0, 1.0);
                // Bias starts toward disconnected K_c U I, dense+sparse, complete graphs minus edges
                Graph g; g.clear(n);
                int mode = r % 4;
                if (mode == 0) {
                    int c = std::max(2, std::min(n - 1, (2 * n) / 3 + static_cast<int>(rng() % 5) - 2));
                    for (int i = 0; i < c; ++i)
                        for (int j = i + 1; j < c; ++j)
                            g.add_edge(i, j);
                    int flips = static_cast<int>(rng() % std::max(2, n / 2));
                    for (int t = 0; t < flips; ++t) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) g.flip_edge(u, v);
                    }
                } else if (mode == 1) {
                    // Complement of complete split!
                    int a = std::max(1, std::min(n - 1, (2 * n) / 3 + static_cast<int>(rng() % 5) - 2));
                    for (int i = 0; i < a; ++i)
                        for (int j = i + 1; j < a; ++j)
                            g.add_edge(i, j);
                } else if (mode == 2) {
                    // K_c vee I_d minus some clique edges -> test
                    g = make_start_graph(n, r, cs_info.second, rng);
                } else {
                    std::uniform_real_distribution<double> dp(0.2, 0.8);
                    double p = dp(rng);
                    for (int i = 0; i < n; ++i)
                        for (int j = i + 1; j < n; ++j)
                            if (u01(rng) < p) g.add_edge(i, j);
                }

                auto score = [&](const Graph& gg, double& raw_qe, int& kk) {
                    raw_qe = eval_qe_only(gg, &kk);
                    if (kk >= k_half) return raw_qe;
                    return raw_qe - 2.5 * n * (k_half - kk);
                };

                double cur_qe = 0.0; int cur_k = 0;
                double cur_s = score(g, cur_qe, cur_k);
                if (cur_k >= k_half && cur_qe > l_best) { l_best = cur_qe; l_g = g; }

                double T = 3.0;
                double cool = std::pow(0.01 / 3.0, 1.0 / steps_b);
                for (int s = 0; s < steps_b; ++s) {
                    Graph prev = g;
                    if (s % 4 == 3) {
                        random_edge_swap(g, rng);
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        g.flip_edge(u, v);
                    }
                    double nxt_qe = 0.0; int nxt_k = 0;
                    double nxt_s = score(g, nxt_qe, nxt_k);
                    if (nxt_s >= cur_s || u01(rng) < std::exp((nxt_s - cur_s) / T)) {
                        cur_s = nxt_s;
                        if (nxt_k >= k_half && nxt_qe > l_best) {
                            l_best = nxt_qe;
                            l_g = g;
                        }
                    } else {
                        g = prev;
                    }
                    T *= cool;
                }
            }
            #pragma omp critical
            {
                if (l_best > best_kge) { best_kge = l_best; best_kge_g = l_g; }
            }
        }

        double diff_cs = best_qe - cs_info.first;
        double diff_kge_cs = best_kge - cs_info.first;
        double diff_kge_disc = best_kge - best_disc_kge;
        std::cerr << "  n=" << std::setw(2) << n
                  << " CS=" << std::fixed << std::setprecision(4) << cs_info.first
                  << " SA_max=" << best_qe << " (diff=" << std::showpos << diff_cs << std::noshowpos << ")"
                  << " nonCS=" << best_non_cs_qe
                  << " | k>=" << k_half << ": SA=" << best_kge
                  << " (vs CS=" << std::showpos << diff_kge_cs << std::noshowpos
                  << ", K_" << best_disc_c << "+I=" << best_disc_kge
                  << ", diff_disc=" << std::showpos << diff_kge_disc << std::noshowpos << ")\n";

        json << "    {\"n\":" << n
             << ",\"cs_alpha\":" << cs_info.second
             << ",\"cs_qe\":" << cs_info.first
             << ",\"sa_max_qe\":" << best_qe
             << ",\"diff_max_minus_cs\":" << diff_cs
             << ",\"sa_best_non_cs_qe\":" << best_non_cs_qe
             << ",\"margin_cs_minus_non_cs\":" << (cs_info.first - best_non_cs_qe)
             << ",\"best_graph\":" << json_graph_summary(best_g)
             << ",\"best_non_cs\":" << json_graph_summary(best_non_cs_g)
             << "}" << (ni + 1 < ns.size() ? "," : "") << "\n";

        std::ostringstream bss;
        bss << std::setprecision(15);
        bss << "    {\"n\":" << n
            << ",\"k_half\":" << k_half
            << ",\"cs_qe\":" << cs_info.first
            << ",\"best_disc_c\":" << best_disc_c
            << ",\"best_disc_qe\":" << best_disc_kge
            << ",\"sa_max_kge_qe\":" << best_kge
            << ",\"diff_kge_minus_cs\":" << diff_kge_cs
            << ",\"diff_kge_minus_disc\":" << diff_kge_disc
            << ",\"best_kge_graph\":" << json_graph_summary(best_kge_g)
            << "}";
        sa_kge_entries.push_back(bss.str());
    }
    json << "  ],\n";
    json << "  \"exp3b_sa_k_ge_half\": [\n";
    for (size_t i = 0; i < sa_kge_entries.size(); ++i) {
        json << sa_kge_entries[i] << (i + 1 < sa_kge_entries.size() ? "," : "") << "\n";
    }
    json << "  ],\n";
    auto t3e = std::chrono::steady_clock::now();
    std::cerr << "  Exp 3a/3b done in " << std::chrono::duration<double>(t3e - t3).count() << "s\n";

    // =========================================================================
    // Experiment 3c: Fixed-m max S_k^+(G) around m = m(CS(n, alpha*))
    // =========================================================================
    std::cerr << "[Exp 3c] Fixed-m max S_k^+(G) sweep...\n";
    auto t3c = std::chrono::steady_clock::now();
    std::vector<int> ns_3c = {12, 15, 18, 21, 24, 30};
    json << "  \"exp3c_fixed_m_sk\": [\n";
    bool first_3c = true;
    for (int n : ns_3c) {
        auto cs_info = best_cs_for_n(n);
        int c_opt = n - cs_info.second;
        Graph g_cs = make_complete_split(n, cs_info.second);
        int m0 = g_cs.num_edges();
        int step_m = (n <= 21) ? 1 : 2;
        int m_lo = std::max(1, m0 - n);
        int m_hi = std::min(n * (n - 1) / 2 - 1, m0 + n);
        int k_obj = c_opt; // CS clique size (number of eigenvalues > dbar)

        std::vector<int> ms;
        for (int m = m_lo; m <= m_hi; m += step_m) ms.push_back(m);

        double min_brouwer_gap = 1e9;
        double min_q1_bound_gap = 1e9;
        int min_b_m = -1, min_q1_m = -1;
        double max_sk_at_m0 = -1.0;
        double q1_at_m0_best = -1.0;
        double qe_at_m0_best = -1.0;

        std::vector<std::string> rows(ms.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t idx = 0; idx < ms.size(); ++idx) {
            int m = ms[idx];
            int restarts = 12;
            int steps = (n <= 21) ? 350 : 220;
            double best_sk = -1.0;
            Graph best_g;
            for (int r = 0; r < restarts; ++r) {
                std::mt19937_64 rng(0x243f6a8885a308d3ULL ^ (uint64_t(n) << 24) ^ (uint64_t(m) << 8) ^ uint64_t(r));
                Graph g;
                if (r == 0 && m == m0) {
                    g = g_cs;
                } else if (r < 3) {
                    // Start near CS adjusted to m edges
                    g = g_cs;
                    while (g.num_edges() < m) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v && !g.has_edge(u, v)) g.add_edge(u, v);
                    }
                    while (g.num_edges() > m) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v && g.has_edge(u, v)) g.flip_edge(u, v);
                    }
                } else {
                    g = random_graph_exact_m(n, m, rng);
                }
                double sk_r = 0.0;
                Graph bg;
                run_sa_swap(g, rng, steps, k_obj, sk_r, bg);
                if (sk_r > best_sk) {
                    best_sk = sk_r;
                    best_g = bg;
                }
            }
            double q1 = 0.0, qe = 0.0;
            double sk_check = eval_sk_plus(best_g, k_obj, &q1, &qe);
            double brouwer = static_cast<double>(m) + static_cast<double>(k_obj * (k_obj + 1)) / 2.0;
            double q1_bound_sk = 2.0 * m / (n - 1.0) + k_obj * (n - 2.0);
            double b_gap = brouwer - sk_check;
            double q1_gap = q1_bound_sk - sk_check;
            std::ostringstream rss;
            rss << std::setprecision(12);
            rss << "    {\"n\":" << n << ",\"k\":" << k_obj << ",\"m\":" << m
                << ",\"m0\":" << m0 << ",\"max_sk\":" << sk_check
                << ",\"brouwer\":" << brouwer << ",\"brouwer_gap\":" << b_gap
                << ",\"q1_bound_sk\":" << q1_bound_sk << ",\"q1_bound_gap\":" << q1_gap
                << ",\"q1_actual\":" << q1 << ",\"qe_at_best\":" << qe << "}";
            rows[idx] = rss.str();

            #pragma omp critical
            {
                if (b_gap < min_brouwer_gap) { min_brouwer_gap = b_gap; min_b_m = m; }
                if (q1_gap < min_q1_bound_gap) { min_q1_bound_gap = q1_gap; min_q1_m = m; }
                if (m == m0) { max_sk_at_m0 = sk_check; q1_at_m0_best = q1; qe_at_m0_best = qe; }
            }
        }
        std::cerr << "  n=" << n << " k=" << k_obj << " m0=" << m0
                  << " max_sk(m0)=" << max_sk_at_m0 << " (q1=" << q1_at_m0_best << ", qe=" << qe_at_m0_best << ")"
                  << " min_brouwer_gap=" << min_brouwer_gap << " (at m=" << min_b_m << ")"
                  << " min_q1_bound_gap=" << min_q1_bound_gap << " (at m=" << min_q1_m << ")\n";

        for (const auto& row : rows) {
            if (!first_3c) json << ",\n";
            first_3c = false;
            json << row;
        }
    }
    json << "\n  ],\n";
    auto t3ce = std::chrono::steady_clock::now();
    std::cerr << "  Exp 3c done in " << std::chrono::duration<double>(t3ce - t3c).count() << "s\n";

    // =========================================================================
    // Experiment 4: Structured Families Sweep (n = 6..60)
    // =========================================================================
    std::cerr << "[Exp 4] Structured families sweep n=6..60...\n";
    auto t4 = std::chrono::steady_clock::now();
    std::vector<int> ns_4;
    for (int n = 6; n <= 30; ++n) ns_4.push_back(n);
    for (int n : {32, 36, 40, 45, 48, 54, 60}) ns_4.push_back(n);

    json << "  \"exp4_structured\": [\n";
    for (size_t ni = 0; ni < ns_4.size(); ++ni) {
        int n = ns_4[ni];
        auto cs_info = best_cs_for_n(n);
        double best_mp = -1.0; std::string best_mp_name;
        double best_split = -1.0; std::string best_split_name;
        double best_comp = -1.0; std::string best_comp_name;
        Graph best_split_g, best_mp_g, best_comp_g;

        // 4a: Complete bipartite & tripartite
        for (int a = 1; a < n; ++a) {
            Graph g; g.clear(n);
            for (int i = 0; i < a; ++i)
                for (int j = a; j < n; ++j)
                    g.add_edge(i, j);
            double v = eval_qe_only(g);
            if (v > best_mp) { best_mp = v; best_mp_g = g; best_mp_name = "K_" + std::to_string(a) + "," + std::to_string(n - a); }
        }
        int step3 = (n <= 30) ? 1 : 2;
        for (int a = 1; a <= n / 3; a += step3) {
            for (int b = a; b <= (n - a) / 2; b += step3) {
                int c = n - a - b;
                if (c < b) continue;
                Graph g; g.clear(n);
                for (int i = 0; i < n; ++i) {
                    int ci = (i < a) ? 0 : ((i < a + b) ? 1 : 2);
                    for (int j = i + 1; j < n; ++j) {
                        int cj = (j < a) ? 0 : ((j < a + b) ? 1 : 2);
                        if (ci != cj) g.add_edge(i, j);
                    }
                }
                double v = eval_qe_only(g);
                if (v > best_mp) {
                    best_mp = v; best_mp_g = g;
                    best_mp_name = "K_" + std::to_string(a) + "," + std::to_string(b) + "," + std::to_string(c);
                }
            }
        }

        // 4b: Split graphs K_c vee H (with H non-empty so distinct from CS)
        int c_lo = (n <= 24) ? 1 : std::max(1, n / 3 - 4);
        int c_hi = (n <= 24) ? n - 2 : std::min(n - 2, n / 3 + 4);
        for (int c = c_lo; c <= c_hi; ++c) {
            int h = n - c;
            if (h < 2) continue;
            auto make_base = [&]() {
                Graph g; g.clear(n);
                for (int i = 0; i < c; ++i)
                    for (int j = i + 1; j < n; ++j)
                        g.add_edge(i, j);
                return g;
            };
            // H = K_r U I_{h-r} (r >= 2)
            for (int r = 2; r <= std::min(h, 8); ++r) {
                Graph g = make_base();
                for (int i = 0; i < r; ++i)
                    for (int j = i + 1; j < r; ++j)
                        g.add_edge(c + i, c + j);
                double v = eval_qe_only(g);
                if (v > best_split) {
                    best_split = v; best_split_g = g;
                    best_split_name = "K_" + std::to_string(c) + "v(K_" + std::to_string(r) + "+I)";
                }
            }
            // H = K_{r,s} (r >= 1, s >= 1)
            for (int r = 1; r <= std::min(h / 2, 5); ++r) {
                int s = h - r;
                if (s > 1 && r > 1) {
                    Graph g = make_base();
                    for (int i = 0; i < r; ++i)
                        for (int j = r; j < h; ++j)
                            g.add_edge(c + i, c + j);
                    double v = eval_qe_only(g);
                    if (v > best_split) {
                        best_split = v; best_split_g = g;
                        best_split_name = "K_" + std::to_string(c) + "vK_" + std::to_string(r) + "," + std::to_string(s);
                    }
                }
                // star K_{1,s} with s<=h-1
                if (r == 1) {
                    for (int s2 = 1; s2 <= std::min(h - 1, 6); ++s2) {
                        Graph g = make_base();
                        for (int j = 1; j <= s2; ++j) g.add_edge(c, c + j);
                        double v = eval_qe_only(g);
                        if (v > best_split) {
                            best_split = v; best_split_g = g;
                            best_split_name = "K_" + std::to_string(c) + "v(S_" + std::to_string(s2) + "+I)";
                        }
                    }
                }
            }
            // H = P_r (r=2..min(h, 10))
            for (int r = 2; r <= std::min(h, 10); ++r) {
                Graph g = make_base();
                for (int i = 0; i < r - 1; ++i) g.add_edge(c + i, c + i + 1);
                double v = eval_qe_only(g);
                if (v > best_split) {
                    best_split = v; best_split_g = g;
                    best_split_name = "K_" + std::to_string(c) + "v(P_" + std::to_string(r) + "+I)";
                }
            }
            // H = C_r (r=3..min(h, 10))
            for (int r = 3; r <= std::min(h, 10); ++r) {
                Graph g = make_base();
                for (int i = 0; i < r; ++i) g.add_edge(c + i, c + (i + 1) % r);
                double v = eval_qe_only(g);
                if (v > best_split) {
                    best_split = v; best_split_g = g;
                    best_split_name = "K_" + std::to_string(c) + "v(C_" + std::to_string(r) + "+I)";
                }
            }
            // H = matching M_r
            for (int r = 1; r <= std::min(h / 2, 6); ++r) {
                Graph g = make_base();
                for (int i = 0; i < r; ++i) g.add_edge(c + 2 * i, c + 2 * i + 1);
                double v = eval_qe_only(g);
                if (v > best_split) {
                    best_split = v; best_split_g = g;
                    best_split_name = "K_" + std::to_string(c) + "v(M_" + std::to_string(r) + "+I)";
                }
            }
        }

        // 4c: Complements of trees (star, path, double star, broom), unicyclic (cycle+pendants), pineapple
        auto complement_eval = [&](const Graph& h, const std::string& name) {
            Graph g; g.clear(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (!h.has_edge(i, j)) g.add_edge(i, j);
            double v = eval_qe_only(g);
            if (v > best_comp) { best_comp = v; best_comp_g = g; best_comp_name = name; }
        };
        {
            // complement of path
            Graph h; h.clear(n);
            for (int i = 0; i < n - 1; ++i) h.add_edge(i, i + 1);
            complement_eval(h, "comp_P" + std::to_string(n));
            // complement of star (is K_{n-1} U I_1)
            Graph hs; hs.clear(n);
            for (int i = 1; i < n; ++i) hs.add_edge(0, i);
            complement_eval(hs, "comp_S" + std::to_string(n));
            // complement of double stars & brooms
            for (int a = 1; a <= n / 2; ++a) {
                Graph hd; hd.clear(n);
                hd.add_edge(0, 1);
                for (int i = 2; i < 2 + a - 1 && i < n; ++i) hd.add_edge(0, i);
                for (int i = 2 + a - 1; i < n; ++i) hd.add_edge(1, i);
                complement_eval(hd, "comp_DS(" + std::to_string(a) + ")");
            }
            for (int cyc = 3; cyc <= std::min(n, 12); ++cyc) {
                Graph hu; hu.clear(n);
                for (int i = 0; i < cyc; ++i) hu.add_edge(i, (i + 1) % cyc);
                for (int i = cyc; i < n; ++i) hu.add_edge(0, i);
                complement_eval(hu, "comp_uni(" + std::to_string(cyc) + ")");
            }
            for (int om = 3; om < n; ++om) {
                Graph hp; hp.clear(n);
                for (int i = 0; i < om; ++i)
                    for (int j = i + 1; j < om; ++j)
                        hp.add_edge(i, j);
                for (int i = om; i < n; ++i) hp.add_edge(0, i);
                complement_eval(hp, "comp_PA(" + std::to_string(om) + ")");
            }
        }

        double max_struct = std::max({best_mp, best_split, best_comp});
        double diff_struct = max_struct - cs_info.first;
        std::cerr << "  n=" << std::setw(2) << n << " CS=" << std::setprecision(4) << cs_info.first
                  << " mp=" << best_mp << " (" << best_mp_name << ")"
                  << " split=" << best_split << " (" << best_split_name << ")"
                  << " comp=" << best_comp << " (" << best_comp_name << ")"
                  << " max_diff=" << std::showpos << diff_struct << std::noshowpos << "\n";

        json << "    {\"n\":" << n
             << ",\"cs_alpha\":" << cs_info.second
             << ",\"cs_qe\":" << cs_info.first
             << ",\"best_mp_qe\":" << best_mp << ",\"best_mp_name\":\"" << best_mp_name << "\""
             << ",\"best_split_qe\":" << best_split << ",\"best_split_name\":\"" << best_split_name << "\""
             << ",\"best_comp_qe\":" << best_comp << ",\"best_comp_name\":\"" << best_comp_name << "\""
             << ",\"max_diff_minus_cs\":" << diff_struct
             << "}" << (ni + 1 < ns_4.size() ? "," : "") << "\n";
    }
    json << "  ]\n";
    auto t4e = std::chrono::steady_clock::now();
    std::cerr << "  Exp 4 done in " << std::chrono::duration<double>(t4e - t4).count() << "s\n";

    double total_s = std::chrono::duration<double>(t4e - t_start).count();
    json << "}\n";

    std::ofstream out(out_path);
    out << json.str();
    out.close();

    std::cerr << "ALL DONE in " << total_s << "s -> " << out_path << "\n";
    return 0;
}
