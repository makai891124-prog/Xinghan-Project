// Copyright (c) 2026 Ma Kai (Xinghan Project). Released under the MIT License.
//
// Color-symmetric 3-diamond L1 solver + Konig L2 packer + full 175-row verifier
// for the N = 16814, 166-prime (4-bit Venn atom) triangle-log-saving problem.
//
// Usage:
//   g++ -O3 -std=c++20 -Wall -Wextra -pthread diamond_l1_solver.cpp -o diamond_l1_solver
//   ./diamond_l1_solver --l1-self-test          # verifies K4-free + geom_l1==0 + xor_l1==0
//   ./diamond_l1_solver [out.json] [threads] [max_sec]   # full L1+L2 certificate search

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

struct B171 {
    uint64_t w[3] = {0, 0, 0};
    static B171 world() { return {{ ~0ULL, ~0ULL, (1ULL << (175 - 128)) - 1ULL }}; }
    static B171 single(int i) { B171 r; r.w[i >> 6] = 1ULL << (i & 63); return r; }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool empty() const { return (w[0] | w[1] | w[2]) == 0; }
    inline bool eq(const B171& o) const { return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2]; }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    inline B171 operator&(const B171& o) const { return {{ w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2] }}; }
    inline B171 operator|(const B171& o) const { return {{ w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2] }}; }
    inline B171& operator&=(const B171& o) { w[0] &= o.w[0]; w[1] &= o.w[1]; w[2] &= o.w[2]; return *this; }
    inline B171 cut_with(const B171& b, const B171& W) const {
        uint64_t a0 = w[0] & b.w[0], a1 = w[1] & b.w[1], a2 = w[2] & b.w[2];
        if ((a0 | a1 | a2) == 0) return {{ w[0] | b.w[0], w[1] | b.w[1], w[2] | b.w[2] }};
        if (a0 == w[0] && a1 == w[1] && a2 == w[2])
            return {{ w[0] | (W.w[0] ^ b.w[0]), w[1] | (W.w[1] ^ b.w[1]), w[2] | (W.w[2] ^ b.w[2]) }};
        return W;
    }
};

struct Config {
    const char* name;
    int nP;
    int big_cnt[3];
    int ch_cnt[3];
    int n_tri3;
    int nRegCh;
    int nPure;
    int nBig;
};

static const int TARGET_HIST[16] = {12, 10, 11, 15, 10, 14, 10, 9, 10, 12, 10, 11, 10, 9, 12, 6};

static inline double elapsed_sec(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

static bool check_pair_mask(int x, int y, const std::vector<B171>& rb,
                            const std::vector<std::vector<int>>& cols) {
    const B171 W = B171::world();
    B171 A = B171::single(x) | B171::single(y);
    int V[32];
    int vn = 0;
    for (int i : cols[x]) if (!rb[i].get(y) && vn < 32) V[vn++] = i;
    for (int i : cols[y]) if (!rb[i].get(x) && vn < 32) V[vn++] = i;
    if (vn < 3) return false;
    B171 cuts[32][32];
    for (int a = 0; a < vn; ++a)
        for (int b = 0; b < vn; ++b)
            cuts[a][b] = rb[V[a]].cut_with(rb[V[b]], W);
    for (int e = 0; e < vn; ++e) {
        B171 acc = W;
        for (int a = 0; a < vn; ++a) {
            if (a == e) continue;
            for (int b = 0; b < vn; ++b) {
                if (b == e) continue;
                acc &= cuts[a][b];
            }
            if (acc.eq(A)) break;
        }
        if (!acc.eq(A)) return false;
    }
    return true;
}

static bool test_screen_rec(const B171& S, const std::vector<int>& z, int zpos,
                            B171 keep_mask, int keep_cnt,
                            const std::vector<B171>& rb,
                            const std::vector<std::vector<int>>& cols,
                            int node_limit, int& nodes) {
    if (++nodes > node_limit) return false;
    auto ready = [&](B171 more_mask) -> bool {
        B171 tot = more_mask | keep_mask;
        int opt[64];
        int on = 0;
        for (int w = 0; w < 3; ++w) {
            uint64_t bits = keep_mask.w[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1;
                int x = (w << 6) + b;
                B171 sx = B171::single(x);
                for (int i : cols[x]) if ((rb[i] & tot).eq(sx) && on < 64) opt[on++] = i;
            }
        }
        if (on < 2) return false;
        int f1 = -1, f2 = -1;
        bool found_any = false, avoid1 = false, avoid2 = false;
        for (int a = 0; a < on; ++a) {
            int i = opt[a];
            B171 riS = rb[i] & S;
            for (int b = 0; b < on; ++b) {
                int j = opt[b];
                if ((riS & rb[j]).empty()) {
                    if (!found_any) { f1 = i; f2 = j; found_any = true; }
                    else {
                        if (i != f1 && j != f1) avoid1 = true;
                        if (i != f2 && j != f2) avoid2 = true;
                        if (avoid1 && avoid2) return true;
                    }
                }
            }
        }
        return false;
    };
    B171 more_mask;
    for (int i = zpos; i < (int)z.size(); ++i) more_mask.set(z[i]);
    if (zpos == (int)z.size()) return keep_cnt < 2 || ready(more_mask);
    if (keep_cnt >= 2 && ready(more_mask)) return true;
    int x = z[zpos];
    if (!test_screen_rec(S, z, zpos + 1, keep_mask, keep_cnt, rb, cols, node_limit, nodes)) return false;
    keep_mask.set(x);
    return test_screen_rec(S, z, zpos + 1, keep_mask, keep_cnt + 1, rb, cols, node_limit, nodes);
}

static bool check_screen(int p, int q, const std::vector<B171>& rb,
                         const std::vector<std::vector<int>>& cols, int node_limit = 200000) {
    B171 S = rb[p] | rb[q];
    std::vector<int> y, z;
    for (int w = 0; w < 3; ++w) {
        uint64_t bits = S.w[w];
        while (bits) {
            int b = __builtin_ctzll(bits);
            bits &= bits - 1;
            int x = (w << 6) + b;
            B171 sx = B171::single(x);
            bool exp = false;
            for (int i : cols[x]) if ((rb[i] & S).eq(sx)) { exp = true; break; }
            if (exp) y.push_back(x); else z.push_back(x);
        }
    }
    int nodes = 0;
    if (!test_screen_rec(S, z, 0, B171{}, 0, rb, cols, node_limit, nodes)) return false;
    for (int u : y)
        if (!test_screen_rec(S, z, 0, B171::single(u), 1, rb, cols, node_limit, nodes)) return false;
    return true;
}

static int64_t modpow(int64_t a, int64_t e, int64_t mod) {
    int64_t r = 1 % mod;
    a %= mod;
    while (e > 0) { if (e & 1) r = (r * a) % mod; a = (a * a) % mod; e >>= 1; }
    return r;
}

static int matrix_rank_mod(const std::vector<B171>& rb, int64_t mod) {
    const int nR = 175, nC = 171;
    std::vector<std::vector<int64_t>> A(nR, std::vector<int64_t>(nC));
    for (int i = 0; i < nR; ++i)
        for (int j = 0; j < nC; ++j)
            A[i][j] = rb[i].get(j) ? (mod - 1) : 1;
    int rank = 0;
    for (int c = 0; c < nC && rank < nR; ++c) {
        int piv = -1;
        for (int r = rank; r < nR; ++r) if (A[r][c] != 0) { piv = r; break; }
        if (piv == -1) continue;
        std::swap(A[rank], A[piv]);
        int64_t inv = modpow(A[rank][c], mod - 2, mod);
        for (int j = c; j < nC; ++j) A[rank][j] = (A[rank][j] * inv) % mod;
        for (int r = rank + 1; r < nR; ++r) {
            if (A[r][c] == 0) continue;
            int64_t f = A[r][c];
            for (int j = c; j < nC; ++j) {
                A[r][j] = (A[r][j] - f * A[rank][j]) % mod;
                if (A[r][j] < 0) A[r][j] += mod;
            }
        }
        rank++;
    }
    return rank;
}

static bool check_nullspace_dense(const std::vector<B171>& rb, int64_t mod = 1000000007) {
    const int nR = 175, nC = 171;
    std::vector<std::vector<int64_t>> A(nC, std::vector<int64_t>(nR));
    for (int i = 0; i < nR; ++i)
        for (int j = 0; j < nC; ++j)
            A[j][i] = rb[i].get(j) ? (mod - 1) : 1;
    std::vector<int> pivcol(nC, -1);
    std::vector<bool> is_piv(nR, false);
    int r = 0;
    for (int c = 0; c < nR && r < nC; ++c) {
        int piv = -1;
        for (int i = r; i < nC; ++i) if (A[i][c] != 0) { piv = i; break; }
        if (piv == -1) continue;
        std::swap(A[r], A[piv]);
        int64_t inv = modpow(A[r][c], mod - 2, mod);
        for (int j = c; j < nR; ++j) A[r][j] = (A[r][j] * inv) % mod;
        for (int i = 0; i < nC; ++i) {
            if (i == r || A[i][c] == 0) continue;
            int64_t f = A[i][c];
            for (int j = c; j < nR; ++j) {
                A[i][j] = (A[i][j] - f * A[r][j]) % mod;
                if (A[i][j] < 0) A[i][j] += mod;
            }
        }
        pivcol[r] = c;
        is_piv[c] = true;
        r++;
    }
    if (r != 171) return false;
    std::vector<int> free_cols;
    for (int c = 0; c < nR; ++c) if (!is_piv[c]) free_cols.push_back(c);
    if (free_cols.size() != 4) return false;
    for (int i = 0; i < nR; ++i) {
        bool nz = !is_piv[i];
        if (!nz) {
            for (int k = 0; k < 171; ++k) if (pivcol[k] == i) {
                for (int fc : free_cols) if (A[k][fc] != 0) nz = true;
                break;
            }
        }
        if (!nz) return false;
    }
    return true;
}

static bool check_k4_free(const bool adj[32][32], int nP) {
    for (int a = 0; a < nP; ++a)
        for (int b = a + 1; b < nP; ++b) if (adj[a][b])
            for (int c = b + 1; c < nP; ++c) if (adj[a][c] && adj[b][c])
                for (int d = c + 1; d < nP; ++d) if (adj[a][d] && adj[b][d] && adj[c][d])
                    return false;
    return true;
}

struct Diamond {
    int uA, uB;
    int o1A, o2A, o1B, o2B;
};

struct Cherry {
    int u, o1, o2, ct, atom;
};

struct Instance {
    Config cfg;
    int cls_of[32] = {};
    bool is_big[32] = {};
    std::vector<int> BIG_cls[3], CH_cls[3], BIG_all, CH_all;
    int a0 = 0, a1 = 0, b0 = 0, b1 = 0, c0 = 0, c1 = 0;
    bool allow_adj[32][32] = {};
    bool forb[32][32] = {};
    Diamond diams[3] = {};
    std::vector<int> diam_w_dom[3];
    std::vector<Cherry> cherries;
    std::vector<std::vector<std::array<int, 3>>> leaf_dom;
    std::vector<std::array<int, 3>> pure_tris;
    std::vector<int> valid_p_for[3][32][32];
    int big_k[32] = {};
    int pt_atom[171] = {};
    std::array<int, 3> pt_pars[171] = {};

    int sz[32] = {};
    int sp_sz[32] = {};
    int sp_xor[32] = {};
    int sp_co[32][32] = {};

    inline int pure_beg() const { return 12 + 3 * cfg.nRegCh; }

    inline bool in_sp(int x, int slot) const {
        if (x < 12) return ((x & 3) >= 2) && (slot == 0);
        int rx = x - 12;
        int nR = cfg.nRegCh;
        if (rx < nR) return false;
        if (rx < 3 * nR) return (((rx - nR) & 1) == 0) ? (slot != 1) : (slot != 2);
        return true;
    }

    inline void mod_pt(int x, int sgn) {
        int a = pt_atom[x];
        const auto& ps = pt_pars[x];
        for (int i = 0; i < 3; ++i) {
            int p = ps[i];
            sz[p] += sgn;
            if (is_big[p] && in_sp(x, i)) {
                sp_sz[p] += sgn;
                sp_xor[p] ^= a;
                for (int j = 0; j < 3; ++j) if (j != i) sp_co[p][ps[j]] += sgn;
            }
        }
    }

    void rebuild_l1_stats() {
        for (int p = 0; p < cfg.nP; ++p) {
            sz[p] = sp_sz[p] = sp_xor[p] = 0;
            for (int q = 0; q < cfg.nP; ++q) sp_co[p][q] = 0;
        }
        for (int x = 0; x < 171; ++x) mod_pt(x, +1);
    }

    int geom_l1() const {
        int cost = 0;
        int nP = cfg.nP;
        for (int p : BIG_all) {
            int kp = big_k[p];
            int lo = 3 * kp;
            int hi = 6 * kp;
            if (sp_sz[p] < lo) cost += 80 * (lo - sp_sz[p]);
            if (sp_sz[p] > hi) cost += 60 * (sp_sz[p] - hi);
            if (sz[p] > 42) cost += 120 * (sz[p] - 42);
            for (int q = 0; q < nP; ++q)
                if (q != p && sp_co[p][q] > kp)
                    cost += 140 * (sp_co[p][q] - kp);
        }
        return cost;
    }

    int xor_l1() const {
        int cost = 0;
        for (int p : BIG_all) if (sp_xor[p] != 0) cost += 18 * __builtin_popcount(sp_xor[p]);
        return cost;
    }

    int eval_l1() const { return geom_l1() + xor_l1(); }
};

static bool build_instance(Instance& inst, const Config& cfg, std::mt19937_64& rng) {
    inst.cfg = cfg;
    const int nP = cfg.nP;
    inst.BIG_all.clear();
    inst.CH_all.clear();
    int cur = 0;
    for (int cl = 0; cl < 3; ++cl) {
        inst.BIG_cls[cl].clear();
        inst.CH_cls[cl].clear();
        for (int i = 0; i < cfg.big_cnt[cl]; ++i) {
            inst.cls_of[cur] = cl; inst.is_big[cur] = true;
            inst.BIG_cls[cl].push_back(cur); inst.BIG_all.push_back(cur); cur++;
        }
        for (int i = 0; i < cfg.ch_cnt[cl]; ++i) {
            inst.cls_of[cur] = cl; inst.is_big[cur] = false;
            inst.CH_cls[cl].push_back(cur); inst.CH_all.push_back(cur); cur++;
        }
    }
    assert(cur == nP);
    const int nB = (int)inst.BIG_all.size();
    const int kp_lo = cfg.nBig / nB;
    const int kp_hi = (cfg.nBig + nB - 1) / nB;

    inst.a0 = inst.CH_cls[0][0]; inst.a1 = inst.CH_cls[0][1];
    inst.b0 = inst.CH_cls[1][0]; inst.b1 = inst.CH_cls[1][1];
    inst.c0 = inst.CH_cls[2][0]; inst.c1 = inst.CH_cls[2][1];

    for (int i = 0; i < nP; ++i)
        for (int j = 0; j < nP; ++j)
            inst.allow_adj[i][j] = (i != j && inst.cls_of[i] != inst.cls_of[j]);
    inst.allow_adj[inst.a0][inst.a1] = inst.allow_adj[inst.a1][inst.a0] = true;
    inst.allow_adj[inst.b0][inst.b1] = inst.allow_adj[inst.b1][inst.b0] = true;

    std::vector<int> b1s = inst.BIG_cls[1], b2s = inst.BIG_cls[2];
    std::shuffle(b1s.begin(), b1s.end(), rng);
    std::shuffle(b2s.begin(), b2s.end(), rng);
    size_t h1 = b1s.size() / 2;
    size_t ch1_extra = inst.CH_cls[1].size() - 2;
    std::vector<int> C1_h0 = {inst.b0}, C1_h1 = {inst.b1};
    for (size_t i = 0; i < ch1_extra; ++i) {
        if (i < ch1_extra / 2) C1_h0.push_back(inst.CH_cls[1][2 + i]);
        else C1_h1.push_back(inst.CH_cls[1][2 + i]);
    }
    for (size_t i = 0; i < b1s.size(); ++i) {
        if (i < b1s.size() - h1) C1_h0.push_back(b1s[i]);
        else C1_h1.push_back(b1s[i]);
    }

    size_t h2 = b2s.size() / 2;
    size_t ch2_sz = inst.CH_cls[2].size();
    std::vector<int> C2_h0, C2_h1;
    for (size_t i = 0; i < ch2_sz; ++i) {
        if (i < (ch2_sz + 1) / 2) C2_h0.push_back(inst.CH_cls[2][i]);
        else C2_h1.push_back(inst.CH_cls[2][i]);
    }
    for (size_t i = 0; i < b2s.size(); ++i) {
        if (i < b2s.size() - h2) C2_h0.push_back(b2s[i]);
        else C2_h1.push_back(b2s[i]);
    }

    for (int q : C1_h1) inst.allow_adj[inst.a0][q] = inst.allow_adj[q][inst.a0] = false;
    for (int q : C1_h0) inst.allow_adj[inst.a1][q] = inst.allow_adj[q][inst.a1] = false;
    for (int q : C2_h1) inst.allow_adj[inst.b0][q] = inst.allow_adj[q][inst.b0] = false;
    for (int q : C2_h0) inst.allow_adj[inst.b1][q] = inst.allow_adj[q][inst.b1] = false;
    assert(check_k4_free(inst.allow_adj, nP));

    int rem[16];
    for (int a = 0; a < 16; ++a) rem[a] = TARGET_HIST[a];
    rem[0] -= 12;

    std::vector<int> dbl_atoms = {3, 5, 9, 14};
    std::shuffle(dbl_atoms.begin(), dbl_atoms.end(), rng);
    int at_ab = dbl_atoms[0], at_ba = dbl_atoms[1];
    rem[at_ab] -= 12;
    rem[at_ba] -= 12;

    std::vector<int> pairs;
    for (int a = 1; a < 16; ++a)
        for (int k = 0; k < rem[a] / 6; ++k) pairs.push_back(a);
    assert((int)pairs.size() == 15);
    for (int a : pairs) rem[a] -= 6;
    std::shuffle(pairs.begin(), pairs.end(), rng);

    std::vector<std::array<int, 3>> triples;
    auto find_triples = [&](auto& self, int need) -> bool {
        if (need == 0) return true;
        std::vector<std::array<int, 3>> opts;
        for (int a = 1; a < 16; ++a) if (rem[a] >= 3)
            for (int b = a + 1; b < 16; ++b) if (rem[b] >= 3) {
                int c = a ^ b;
                if (c > b && c < 16 && rem[c] >= 3) opts.push_back({a, b, c});
            }
        std::shuffle(opts.begin(), opts.end(), rng);
        for (size_t i = 0; i < std::min(opts.size(), (size_t)12); ++i) {
            auto tr = opts[i];
            rem[tr[0]] -= 3; rem[tr[1]] -= 3; rem[tr[2]] -= 3;
            triples.push_back(tr);
            if (self(self, need - 1)) return true;
            triples.pop_back();
            rem[tr[0]] += 3; rem[tr[1]] += 3; rem[tr[2]] += 3;
        }
        return false;
    };
    if (!find_triples(find_triples, cfg.n_tri3)) return false;

    std::vector<int> pure_atoms;
    for (int a = 0; a < 16; ++a)
        for (int k = 0; k < rem[a]; ++k)
            pure_atoms.push_back(a);
    assert((int)pure_atoms.size() == cfg.nPure);
    std::shuffle(pure_atoms.begin(), pure_atoms.end(), rng);

    inst.diams[0] = {inst.a0, inst.a1, -1, -1, -1, -1};
    inst.diams[1] = {inst.b0, inst.b1, -1, -1, -1, -1};
    inst.diams[2] = {inst.c0, inst.c1, -1, -1, -1, -1};

    // Host matched double-pair intra-cherries in CH[2] \ {c0, c1} and CH[0] \ {a0, a1}
    std::vector<int> c2_pool(inst.CH_cls[2].begin() + 2, inst.CH_cls[2].end());
    std::vector<int> c0_pool(inst.CH_cls[0].begin() + 2, inst.CH_cls[0].end());
    if (c2_pool.size() < 2 || c0_pool.size() < 2) return false;
    std::shuffle(c2_pool.begin(), c2_pool.end(), rng);
    std::shuffle(c0_pool.begin(), c0_pool.end(), rng);
    int u_ab1 = c2_pool[0], u_ab2 = c2_pool[1];
    int u_ba1 = c0_pool[0], u_ba2 = c0_pool[1];

    std::vector<int> unc_atoms[32];
    unc_atoms[inst.a0] = {0}; unc_atoms[inst.a1] = {0};
    unc_atoms[inst.b0] = {0}; unc_atoms[inst.b1] = {0};
    unc_atoms[inst.c0] = {0}; unc_atoms[inst.c1] = {0};
    unc_atoms[u_ab1] = {at_ab, at_ab};
    unc_atoms[u_ab2] = {at_ab, at_ab};
    unc_atoms[u_ba1] = {at_ba, at_ba};
    unc_atoms[u_ba2] = {at_ba, at_ba};

    std::vector<int> rem_p;
    for (int p = 0; p < nP; ++p) if (unc_atoms[p].empty()) rem_p.push_back(p);
    std::shuffle(rem_p.begin(), rem_p.end(), rng);
    std::stable_sort(rem_p.begin(), rem_p.end(), [&](int x, int y) {
        return (!inst.is_big[x]) > (!inst.is_big[y]);
    });
    int pi = 0;
    for (size_t i = 0; i < rem_p.size(); ++i) {
        if ((int)i < cfg.n_tri3) unc_atoms[rem_p[i]] = {triples[i][0], triples[i][1], triples[i][2]};
        else unc_atoms[rem_p[i]] = {pairs[pi], pairs[pi]}, pi++;
    }
    assert(pi == 15);

    struct DQuad { int o1A, o2A, o1B, o2B; };
    std::vector<DQuad> d_dom[3];
    for (int d = 0; d < 3; ++d) {
        int uA = inst.diams[d].uA, uB = inst.diams[d].uB;
        int c1 = (d + 1) % 3, c2 = (d + 2) % 3;
        std::vector<std::pair<int, int>> domA, domB;
        for (int o1 = 0; o1 < nP; ++o1) {
            if (inst.cls_of[o1] != c1 || !inst.allow_adj[uA][o1]) continue;
            for (int o2 = 0; o2 < nP; ++o2)
                if (inst.cls_of[o2] == c2 && inst.allow_adj[uA][o2] && inst.allow_adj[o1][o2])
                    domA.push_back({o1, o2});
        }
        for (int o1 = 0; o1 < nP; ++o1) {
            if (inst.cls_of[o1] != c1 || !inst.allow_adj[uB][o1]) continue;
            for (int o2 = 0; o2 < nP; ++o2)
                if (inst.cls_of[o2] == c2 && inst.allow_adj[uB][o2] && inst.allow_adj[o1][o2])
                    domB.push_back({o1, o2});
        }
        for (auto [o1A, o2A] : domA) {
            for (auto [o1B, o2B] : domB) {
                if (o1A == o1B || o2A == o2B) continue;
                if (inst.allow_adj[o1A][o1B] || inst.allow_adj[o2A][o2B]) continue;
                if (!inst.allow_adj[o1A][o2B] || !inst.allow_adj[o1B][o2A]) continue;
                bool has_w = false;
                for (int w : inst.BIG_cls[d]) {
                    if (inst.allow_adj[w][o1A] && inst.allow_adj[w][o2A] &&
                        inst.allow_adj[w][o1B] && inst.allow_adj[w][o2B]) { has_w = true; break; }
                }
                if (has_w) d_dom[d].push_back({o1A, o2A, o1B, o2B});
            }
        }
        if (d_dom[d].empty()) return false;
    }

    // Asymmetric ow_dom: u in BIG => o1,o2 in CH (zero (BIG,BIG) forbidden edges!).
    // u in CH => o1,o2 in CH U BIG.
    inst.cherries.clear();
    std::vector<std::vector<std::pair<int, int>>> ow_dom;
    inst.cherries.push_back({u_ab1, inst.a0, inst.a1, 1, at_ab}); ow_dom.push_back({{inst.a0, inst.a1}});
    inst.cherries.push_back({u_ab2, inst.a0, inst.a1, 1, at_ab}); ow_dom.push_back({{inst.a0, inst.a1}});
    inst.cherries.push_back({u_ba1, inst.b0, inst.b1, 2, at_ba}); ow_dom.push_back({{inst.b0, inst.b1}});
    inst.cherries.push_back({u_ba2, inst.b0, inst.b1, 2, at_ba}); ow_dom.push_back({{inst.b0, inst.b1}});

    for (int p = 0; p < nP; ++p) {
        if (p == inst.a0 || p == inst.a1 || p == inst.b0 || p == inst.b1 || p == inst.c0 || p == inst.c1)
            continue;
        int uc = inst.cls_of[p];
        int c1 = (uc + 1) % 3, c2 = (uc + 2) % 3;
        const auto& pool1 = inst.is_big[p] ? inst.CH_cls[c1] : std::vector<int>{};
        const auto& pool2 = inst.is_big[p] ? inst.CH_cls[c2] : std::vector<int>{};
        std::vector<std::pair<int, int>> dom;
        if (inst.is_big[p]) {
            for (int o1 : pool1) {
                if (!inst.allow_adj[p][o1]) continue;
                for (int o2 : pool2)
                    if (inst.allow_adj[p][o2] && inst.allow_adj[o1][o2]) dom.push_back({o1, o2});
            }
        } else {
            for (int o1 = 0; o1 < nP; ++o1) {
                if (inst.cls_of[o1] != c1 || !inst.allow_adj[p][o1]) continue;
                for (int o2 = 0; o2 < nP; ++o2)
                    if (inst.cls_of[o2] == c2 && inst.allow_adj[p][o2] && inst.allow_adj[o1][o2])
                        dom.push_back({o1, o2});
            }
        }
        if (dom.empty()) return false;
        size_t start_i = (p == u_ab1 || p == u_ab2 || p == u_ba1 || p == u_ba2) ? 1 : 0;
        for (size_t i = start_i; i < unc_atoms[p].size(); ++i) {
            inst.cherries.push_back({p, dom[0].first, dom[0].second, 0, unc_atoms[p][i]});
            ow_dom.push_back(dom);
        }
    }
    assert((int)inst.cherries.size() == cfg.nRegCh);

    int co[32][32] = {};
    int ch_deg[32] = {};
    int reg_deg[32] = {};
    auto add_diam = [&](int d, int sgn) {
        const auto& dm = inst.diams[d];
        co[dm.uA][dm.o1A] += sgn; co[dm.o1A][dm.uA] += sgn;
        co[dm.uA][dm.o2A] += sgn; co[dm.o2A][dm.uA] += sgn;
        co[dm.uB][dm.o1B] += sgn; co[dm.o1B][dm.uB] += sgn;
        co[dm.uB][dm.o2B] += sgn; co[dm.o2B][dm.uB] += sgn;
        ch_deg[dm.o1A] += sgn; ch_deg[dm.o2A] += sgn;
        ch_deg[dm.o1B] += sgn; ch_deg[dm.o2B] += sgn;
    };
    for (int d = 0; d < 3; ++d) {
        auto q = d_dom[d][rng() % d_dom[d].size()];
        inst.diams[d].o1A = q.o1A; inst.diams[d].o2A = q.o2A;
        inst.diams[d].o1B = q.o1B; inst.diams[d].o2B = q.o2B;
        add_diam(d, +1);
    }
    for (int k = 0; k < cfg.nRegCh; ++k) {
        const auto& ow = ow_dom[k][rng() % ow_dom[k].size()];
        inst.cherries[k].o1 = ow.first; inst.cherries[k].o2 = ow.second;
        int u = inst.cherries[k].u, o1 = ow.first, o2 = ow.second;
        co[u][o1]++; co[o1][u]++; co[u][o2]++; co[o2][u]++;
        ch_deg[o1]++; ch_deg[o2]++;
        reg_deg[o1]++; reg_deg[o2]++;
    }

    auto eval_centers = [&]() -> std::pair<int, int> {
        int hard = 0, soft = 0;
        uint32_t forb_m[32] = {};
        for (int i = 0; i < nP; ++i) {
            for (int j = 0; j < nP; ++j) {
                if (!inst.allow_adj[i][j] || co[i][j] > 0) forb_m[i] |= (1u << j);
                if (j > i && co[i][j] > 1) hard += 40 * (co[i][j] - 1);
            }
        }
        for (int q : inst.CH_all) if (ch_deg[q] < 2) hard += 30 * (2 - ch_deg[q]);
        for (int q = 0; q < nP; ++q) {
            int cq = inst.cls_of[q];
            for (int off = 1; off <= 2; ++off) {
                int cp = (cq + off) % 3;
                int dem = reg_deg[q];
                const auto& dm = inst.diams[cp];
                if (dm.o1A == q || dm.o2A == q || dm.o1B == q || dm.o2B == q) dem++;
                int avail_b = 0;
                for (int p : inst.BIG_cls[cp]) if (!((forb_m[p] >> q) & 1u)) avail_b++;
                int cap_hi = avail_b * kp_hi;
                int cap_lo = avail_b * kp_lo;
                if (dem > cap_hi) hard += 35 * (dem - cap_hi);
                if (dem > cap_lo) soft += 3 * (dem - cap_lo);
            }
        }
        for (int d = 0; d < 3; ++d) {
            const auto& dm = inst.diams[d];
            if ((forb_m[dm.o1A] >> dm.o2B) & 1u) hard += 35;
            if ((forb_m[dm.o1B] >> dm.o2A) & 1u) hard += 35;
            uint32_t bad_w = forb_m[dm.o1A] | forb_m[dm.o2A] | forb_m[dm.o1B] | forb_m[dm.o2B] |
                             (1u << dm.o1A) | (1u << dm.o2A) | (1u << dm.o1B) | (1u << dm.o2B);
            for (int k2 = 0; k2 < cfg.nRegCh; ++k2) {
                int x1 = inst.cherries[k2].o1, x2 = inst.cherries[k2].o2;
                if ((x1 == dm.o1A && x2 == dm.o2B) || (x1 == dm.o2B && x2 == dm.o1A) ||
                    (x1 == dm.o1B && x2 == dm.o2A) || (x1 == dm.o2A && x2 == dm.o1B))
                    bad_w |= (1u << inst.cherries[k2].u);
            }
            int nw = 0;
            for (int w : inst.BIG_cls[d]) if (!((bad_w >> w) & 1u)) nw++;
            if (nw == 0) hard += 30;
            else if (nw == 1) soft += 3;
        }
        for (int k = 0; k < cfg.nRegCh; ++k) {
            const auto& ch = inst.cherries[k];
            int u = ch.u, o1 = ch.o1, o2 = ch.o2, ct = ch.ct;
            int uc = inst.cls_of[u];
            int cw  = (ct == 1) ? 2 : ((ct == 2) ? 0 : uc);
            int cz1 = (ct == 1) ? 1 : ((ct == 2) ? 2 : (uc + 1) % 3);
            int cz2 = (ct == 1) ? 1 : ((ct == 2) ? 2 : (uc + 2) % 3);
            uint32_t bad_w = (1u << u) | (1u << o1) | (1u << o2);
            int ea = std::min(o1, o2), eb = std::max(o1, o2);
            for (int k2 = 0; k2 < cfg.nRegCh; ++k2) {
                if (k2 == k) continue;
                int x1 = inst.cherries[k2].o1, x2 = inst.cherries[k2].o2;
                if ((x1 == ea && x2 == eb) || (x1 == eb && x2 == ea))
                    bad_w |= (1u << inst.cherries[k2].u);
            }
            int cnt = 0;
            uint32_t bad_o12 = forb_m[o1] | forb_m[o2] | bad_w;
            for (int w : inst.BIG_cls[cw]) {
                if ((bad_o12 >> w) & 1u) continue;
                uint32_t f1_bad = forb_m[o2] | forb_m[w] | (1u << o1) | (1u << o2);
                uint32_t f2_bad = forb_m[o1] | forb_m[w] | (1u << o1) | (1u << o2);
                if (ct == 0) {
                    int n1 = 0, n2 = 0;
                    for (int z1 : inst.BIG_cls[cz1]) if (!((f1_bad >> z1) & 1u)) n1++;
                    if (n1 == 0) continue;
                    for (int z2 : inst.BIG_cls[cz2]) if (!((f2_bad >> z2) & 1u)) n2++;
                    cnt += n1 * n2;
                } else {
                    for (int z1 : inst.BIG_cls[cz1]) {
                        if ((f1_bad >> z1) & 1u) continue;
                        for (int z2 : inst.BIG_cls[cz2]) {
                            if (z2 == z1 || ((f2_bad >> z2) & 1u)) continue;
                            cnt++;
                            if (cnt >= 4) break;
                        }
                        if (cnt >= 4) break;
                    }
                }
                if (cnt >= 4) break;
            }
            if (cnt == 0) hard += 25;
            else if (cnt < 3) soft += 2 * (3 - cnt);
        }
        return {hard, soft};
    };

    auto [hc, sc] = eval_centers();
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    for (int st = 0; st < 16000; ++st) {
        if (hc == 0 && sc <= 25) break;
        double T = 12.0 * (1.0 - (double)st / 16000.0) + 0.05;
        if (rng() % 8 == 0) {
            int d = rng() % 3;
            if (d_dom[d].size() < 2) continue;
            Diamond old_d = inst.diams[d];
            auto q = d_dom[d][rng() % d_dom[d].size()];
            add_diam(d, -1);
            inst.diams[d].o1A = q.o1A; inst.diams[d].o2A = q.o2A;
            inst.diams[d].o1B = q.o1B; inst.diams[d].o2B = q.o2B;
            add_diam(d, +1);
            auto [nh, ns] = eval_centers();
            double delta = (double)(nh - hc) + 0.3 * (double)(ns - sc);
            if (delta <= 0.0 || u01(rng) < std::exp(-delta / T)) { hc = nh; sc = ns; }
            else { add_diam(d, -1); inst.diams[d] = old_d; add_diam(d, +1); }
        } else {
            int k = 4 + (int)(rng() % (cfg.nRegCh - 4));
            if (ow_dom[k].size() < 2) continue;
            int oo1 = inst.cherries[k].o1, oo2 = inst.cherries[k].o2;
            const auto& nw = ow_dom[k][rng() % ow_dom[k].size()];
            int no1 = nw.first, no2 = nw.second;
            if (no1 == oo1 && no2 == oo2) continue;
            int u = inst.cherries[k].u;
            co[u][oo1]--; co[oo1][u]--; co[u][oo2]--; co[oo2][u]--;
            ch_deg[oo1]--; ch_deg[oo2]--; reg_deg[oo1]--; reg_deg[oo2]--;
            inst.cherries[k].o1 = no1; inst.cherries[k].o2 = no2;
            co[u][no1]++; co[no1][u]++; co[u][no2]++; co[no2][u]++;
            ch_deg[no1]++; ch_deg[no2]++; reg_deg[no1]++; reg_deg[no2]++;
            auto [nh, ns] = eval_centers();
            double delta = (double)(nh - hc) + 0.3 * (double)(ns - sc);
            if (delta <= 0.0 || u01(rng) < std::exp(-delta / T)) { hc = nh; sc = ns; }
            else {
                co[u][no1]--; co[no1][u]--; co[u][no2]--; co[no2][u]--;
                ch_deg[no1]--; ch_deg[no2]--; reg_deg[no1]--; reg_deg[no2]--;
                inst.cherries[k].o1 = oo1; inst.cherries[k].o2 = oo2;
                co[u][oo1]++; co[oo1][u]++; co[u][oo2]++; co[oo2][u]++;
                ch_deg[oo1]++; ch_deg[oo2]++; reg_deg[oo1]++; reg_deg[oo2]++;
            }
        }
    }
    if (hc != 0) return false;

    for (int i = 0; i < nP; ++i)
        for (int j = 0; j < nP; ++j)
            inst.forb[i][j] = !inst.allow_adj[i][j] || (co[i][j] > 0);
    for (int p : inst.CH_all) if (ch_deg[p] < 2) return false;

    for (int d = 0; d < 3; ++d) {
        inst.diam_w_dom[d].clear();
        const auto& dm = inst.diams[d];
        if (inst.forb[dm.o1A][dm.o2B] || inst.forb[dm.o1B][dm.o2A]) return false;
        uint32_t bad_w = 0;
        for (int k2 = 0; k2 < cfg.nRegCh; ++k2) {
            int x1 = inst.cherries[k2].o1, x2 = inst.cherries[k2].o2;
            if ((x1 == dm.o1A && x2 == dm.o2B) || (x1 == dm.o2B && x2 == dm.o1A) ||
                (x1 == dm.o1B && x2 == dm.o2A) || (x1 == dm.o2A && x2 == dm.o1B))
                bad_w |= (1u << inst.cherries[k2].u);
        }
        for (int w : inst.BIG_cls[d]) {
            if ((bad_w >> w) & 1u) continue;
            if (w == dm.o1A || w == dm.o2A || w == dm.o1B || w == dm.o2B) continue;
            if (!inst.forb[w][dm.o1A] && !inst.forb[w][dm.o2A] &&
                !inst.forb[w][dm.o1B] && !inst.forb[w][dm.o2B])
                inst.diam_w_dom[d].push_back(w);
        }
        if (inst.diam_w_dom[d].empty()) return false;
    }

    inst.leaf_dom.assign(cfg.nRegCh, {});
    for (int k = 0; k < cfg.nRegCh; ++k) {
        const auto& ch = inst.cherries[k];
        int u = ch.u, o1 = ch.o1, o2 = ch.o2, ct = ch.ct;
        int uc = inst.cls_of[u];
        int cw  = (ct == 1) ? 2 : ((ct == 2) ? 0 : uc);
        int cz1 = (ct == 1) ? 1 : ((ct == 2) ? 2 : (uc + 1) % 3);
        int cz2 = (ct == 1) ? 1 : ((ct == 2) ? 2 : (uc + 2) % 3);
        uint32_t bad_w = (1u << u) | (1u << o1) | (1u << o2);
        int ea = std::min(o1, o2), eb = std::max(o1, o2);
        for (int k2 = 0; k2 < cfg.nRegCh; ++k2) {
            if (k2 == k) continue;
            int e2a = std::min(inst.cherries[k2].o1, inst.cherries[k2].o2);
            int e2b = std::max(inst.cherries[k2].o1, inst.cherries[k2].o2);
            if (ea == e2a && eb == e2b) bad_w |= (1u << inst.cherries[k2].u);
        }
        for (int d = 0; d < 3; ++d) {
            const auto& dm = inst.diams[d];
            int d1a = std::min(dm.o1A, dm.o2B), d1b = std::max(dm.o1A, dm.o2B);
            int d2a = std::min(dm.o1B, dm.o2A), d2b = std::max(dm.o1B, dm.o2A);
            if ((ea == d1a && eb == d1b) || (ea == d2a && eb == d2b)) {
                for (int dw : inst.diam_w_dom[d]) bad_w |= (1u << dw);
            }
        }
        for (int w : inst.BIG_cls[cw]) {
            if ((bad_w >> w) & 1u) continue;
            if (inst.forb[o1][w] || inst.forb[o2][w]) continue;
            for (int z1 : inst.BIG_cls[cz1]) {
                if (z1 == o1 || z1 == o2 || inst.forb[o2][z1] || inst.forb[w][z1]) continue;
                for (int z2 : inst.BIG_cls[cz2]) {
                    if (z2 == o1 || z2 == o2 || inst.forb[o1][z2] || inst.forb[w][z2]) continue;
                    if (ct != 0 && z1 == z2) continue;
                    inst.leaf_dom[k].push_back({w, z1, z2});
                }
            }
        }
        if (inst.leaf_dom[k].empty()) return false;
    }

    inst.pure_tris.clear();
    for (int c = 0; c < 3; ++c)
        for (int a = 0; a < nP; ++a)
            for (int b = 0; b < nP; ++b)
                inst.valid_p_for[c][a][b].clear();
    for (int p0 : inst.BIG_cls[0])
        for (int p1 : inst.BIG_cls[1])
            if (!inst.forb[p0][p1])
                for (int p2 : inst.BIG_cls[2])
                    if (!inst.forb[p0][p2] && !inst.forb[p1][p2]) {
                        inst.pure_tris.push_back({p0, p1, p2});
                        inst.valid_p_for[0][p1][p2].push_back(p0);
                        inst.valid_p_for[1][p2][p0].push_back(p1);
                        inst.valid_p_for[2][p0][p1].push_back(p2);
                    }
    if ((int)inst.pure_tris.size() < std::max(24, cfg.nPure)) return false;

    double exp_sp[32] = {};
    for (int d = 0; d < 3; ++d) {
        double wt = 2.0 / (double)inst.diam_w_dom[d].size();
        for (int w : inst.diam_w_dom[d]) exp_sp[w] += wt;
    }
    for (int k = 0; k < cfg.nRegCh; ++k) {
        double wt = 1.0 / (double)inst.leaf_dom[k].size();
        for (const auto& tr : inst.leaf_dom[k]) {
            exp_sp[tr[0]] += 2.0 * wt;
            exp_sp[tr[1]] += wt;
            exp_sp[tr[2]] += wt;
        }
    }
    double wp = (double)cfg.nPure / (double)inst.pure_tris.size();
    for (const auto& tr : inst.pure_tris) {
        exp_sp[tr[0]] += wp; exp_sp[tr[1]] += wp; exp_sp[tr[2]] += wp;
    }
    int rem_k = cfg.nBig % nB;
    for (int p = 0; p < nP; ++p) inst.big_k[p] = 0;
    std::vector<int> order_b = inst.BIG_all;
    std::sort(order_b.begin(), order_b.end(), [&](int a, int b) { return exp_sp[a] > exp_sp[b]; });
    for (int i = 0; i < nB; ++i) inst.big_k[order_b[i]] = kp_lo + (i < rem_k ? 1 : 0);

    // Exact post-big_k Hall filter
    for (int q = 0; q < nP; ++q) {
        int cq = inst.cls_of[q];
        for (int off = 1; off <= 2; ++off) {
            int cp = (cq + off) % 3;
            int dem = reg_deg[q];
            const auto& dm = inst.diams[cp];
            if (dm.o1A == q || dm.o2A == q || dm.o1B == q || dm.o2B == q) dem++;
            int cap = 0;
            for (int p : inst.BIG_cls[cp]) if (!inst.forb[p][q]) cap += inst.big_k[p];
            if (dem > cap) return false;
        }
    }

    for (int x = 0; x < 12; ++x) inst.pt_atom[x] = 0;
    int nR = cfg.nRegCh;
    for (int k = 0; k < nR; ++k) {
        inst.pt_atom[12 + k] = inst.cherries[k].atom;
        inst.pt_atom[12 + nR + 2 * k] = inst.cherries[k].atom;
        inst.pt_atom[12 + nR + 2 * k + 1] = inst.cherries[k].atom;
    }
    for (int m = 0; m < cfg.nPure; ++m) inst.pt_atom[12 + 3 * nR + m] = pure_atoms[m];
    int hist[16] = {};
    for (int x = 0; x < 171; ++x) hist[inst.pt_atom[x]]++;
    for (int a = 0; a < 16; ++a) assert(hist[a] == TARGET_HIST[a]);
    return true;
}

static bool run_parent_bfs(Instance& inst) {
    const int nR = inst.cfg.nRegCh;
    const int pure_beg = inst.pure_beg();
    const int ds[15] = {1, 2, 4, 8, 3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15};

    struct AtomHop { int kind, id, atom; };
    struct PMv { AtomHop h1, h2; int p1, p2; };

    auto apply_hop = [&](const AtomHop& h, int c, int to_p) {
        if (h.kind == 0) {
            inst.mod_pt(h.id, -1); inst.pt_pars[h.id][c] = to_p; inst.mod_pt(h.id, +1);
        } else if (h.kind == 2) {
            int lx = 12 + nR + 2 * h.id + 1;
            inst.mod_pt(lx, -1); inst.pt_pars[lx][1] = to_p; inst.mod_pt(lx, +1);
        } else if (h.kind == 3) {
            int lx = 12 + nR + 2 * h.id;
            inst.mod_pt(lx, -1); inst.pt_pars[lx][2] = to_p; inst.mod_pt(lx, +1);
        }
    };
    auto apply_mv = [&](const PMv& mv, int c, bool rev) {
        if (!rev) {
            apply_hop(mv.h1, c, mv.p2);
            if (mv.h2.kind != -1) apply_hop(mv.h2, c, mv.p1);
        } else {
            if (mv.h2.kind != -1) apply_hop(mv.h2, c, mv.p2);
            apply_hop(mv.h1, c, mv.p1);
        }
    };

    for (int c = 0; c < 3; ++c) {
        int gx = 0;
        for (int p : inst.BIG_cls[c]) gx ^= inst.sp_xor[p];
        assert(gx == 0);
        int guard = 0;
        while (++guard <= 40) {
            std::vector<int> bad;
            for (int p : inst.BIG_cls[c]) if (inst.sp_xor[p] != 0) bad.push_back(p);
            if (bad.empty()) break;
            if (bad.size() == 1) return false;
            int ps = bad[0];
            int xs = inst.sp_xor[ps];
            int ps_pop = __builtin_popcount(xs);
            bool prog = false;

            std::vector<int> dlist;
            dlist.push_back(xs);
            for (int d : ds) if (d != xs) dlist.push_back(d);

            for (int d : dlist) {
                uint32_t targ_mask = 0;
                for (size_t i = 1; i < bad.size(); ++i) {
                    int pt = bad[i];
                    int xt = inst.sp_xor[pt];
                    int nsc = 4 * ((xs ^ d) != 0) + 4 * ((xt ^ d) != 0)
                            + __builtin_popcount(xs ^ d) + __builtin_popcount(xt ^ d);
                    int osc = 8 + ps_pop + __builtin_popcount(xt);
                    if (nsc < osc) targ_mask |= (1u << pt);
                }
                if (!targ_mask) continue;

                struct BNode { int p; int par; PMv mv; uint64_t u0, u1, u2; uint64_t uch; int depth; };
                auto get_u = [](const BNode& nd, int x) {
                    if (x < 64) return ((nd.u0 >> x) & 1ULL) != 0;
                    if (x < 128) return ((nd.u1 >> (x - 64)) & 1ULL) != 0;
                    return ((nd.u2 >> (x - 128)) & 1ULL) != 0;
                };
                auto set_u = [](uint64_t& u0, uint64_t& u1, uint64_t& u2, int x) {
                    if (x < 64) u0 |= (1ULL << x);
                    else if (x < 128) u1 |= (1ULL << (x - 64));
                    else u2 |= (1ULL << (x - 128));
                };

                std::vector<BNode> q;
                q.reserve(64);
                q.push_back({ps, -1, {{-1,0,0},{-1,0,0},0,0}, 0, 0, 0, 0, 0});
                uint32_t seen = (1u << ps);
                size_t head = 0;
                while (head < q.size() && !prog) {
                    BNode cur = q[head];
                    int idx_cur = (int)head++;
                    if (cur.depth >= 5) continue;
                    int p1 = cur.p;
                    bool can_dec_p1 = (inst.sp_sz[p1] > 3 * inst.big_k[p1]);

                    for (int p2 : inst.BIG_cls[c]) {
                        if (p2 == p1) continue;
                        std::vector<AtomHop> hops12, hops21;
                        hops12.reserve(24);
                        hops21.reserve(24);

                        for (int x = pure_beg; x < 171; ++x) {
                            if (get_u(cur, x)) continue;
                            int xp = inst.pt_pars[x][c];
                            if (xp != p1 && xp != p2) continue;
                            int dst = (xp == p1) ? p2 : p1;
                            auto nx = inst.pt_pars[x]; nx[c] = dst;
                            if (!inst.forb[nx[0]][nx[1]] && !inst.forb[nx[0]][nx[2]] && !inst.forb[nx[1]][nx[2]]) {
                                if (xp == p1) hops12.push_back({0, x, inst.pt_atom[x]});
                                else hops21.push_back({0, x, inst.pt_atom[x]});
                            }
                        }
                        for (int k = 0; k < nR; ++k) {
                            if ((cur.uch >> k) & 1ULL) continue;
                            const auto& ch = inst.cherries[k];
                            if (ch.ct != 0) continue;
                            int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
                            int w = inst.pt_pars[l1][0];
                            int z1 = inst.pt_pars[l2][1];
                            int z2 = inst.pt_pars[l1][2];
                            if (inst.cls_of[z1] == c && (z1 == p1 || z1 == p2)) {
                                int dst = (z1 == p1) ? p2 : p1;
                                for (const auto& tr : inst.leaf_dom[k]) {
                                    if (tr[0] == w && tr[2] == z2 && tr[1] == dst) {
                                        if (z1 == p1) hops12.push_back({2, k, ch.atom});
                                        else hops21.push_back({2, k, ch.atom});
                                        break;
                                    }
                                }
                            }
                            if (inst.cls_of[z2] == c && (z2 == p1 || z2 == p2)) {
                                int dst = (z2 == p1) ? p2 : p1;
                                for (const auto& tr : inst.leaf_dom[k]) {
                                    if (tr[0] == w && tr[1] == z1 && tr[2] == dst) {
                                        if (z2 == p1) hops12.push_back({3, k, ch.atom});
                                        else hops21.push_back({3, k, ch.atom});
                                        break;
                                    }
                                }
                            }
                        }

                        std::vector<PMv> mvs;
                        mvs.reserve(8);
                        if (can_dec_p1) {
                            for (const auto& h1 : hops12) {
                                if (h1.atom == d) {
                                    mvs.push_back({h1, {-1,0,0}, p1, p2});
                                    if (mvs.size() >= 3) break;
                                }
                            }
                        }
                        for (const auto& h1 : hops12) {
                            if (mvs.size() >= 8) break;
                            int want = h1.atom ^ d;
                            for (const auto& h2 : hops21) {
                                if (h2.atom != want) continue;
                                if (h1.kind == 0 && h2.kind == 0 && h1.id == h2.id) continue;
                                if (h1.kind != 0 && h2.kind != 0 && h1.id == h2.id) continue;
                                mvs.push_back({h1, h2, p1, p2});
                                break;
                            }
                        }

                        for (const auto& mv : mvs) {
                            std::vector<PMv> chain;
                            chain.push_back(mv);
                            for (int p = idx_cur; p > 0; p = q[p].par) chain.push_back(q[p].mv);
                            std::reverse(chain.begin(), chain.end());

                            for (const auto& cm : chain) apply_mv(cm, c, false);
                            bool g_ok = (inst.geom_l1() == 0);
                            if (g_ok && ((targ_mask >> p2) & 1u)) { prog = true; break; }
                            for (int i = (int)chain.size() - 1; i >= 0; --i) apply_mv(chain[i], c, true);
                            if (g_ok && !((seen >> p2) & 1u)) {
                                seen |= (1u << p2);
                                uint64_t u0 = cur.u0, u1 = cur.u1, u2 = cur.u2, uch = cur.uch;
                                if (mv.h1.kind == 0) set_u(u0, u1, u2, mv.h1.id);
                                else uch |= (1ULL << mv.h1.id);
                                if (mv.h2.kind == 0) set_u(u0, u1, u2, mv.h2.id);
                                else if (mv.h2.kind != -1) uch |= (1ULL << mv.h2.id);
                                q.push_back({p2, idx_cur, mv, u0, u1, u2, uch, cur.depth + 1});
                                break;
                            }
                        }
                        if (prog) break;
                    }
                    if (prog) break;
                }
                if (prog) break;
            }
            if (!prog) break;
        }
    }
    return (inst.eval_l1() == 0);
}

static bool level1_solve_parents(Instance& inst, std::mt19937_64& rng, std::atomic<uint64_t>& geom_hits) {
    const int nR = inst.cfg.nRegCh;
    const int pure_beg = inst.pure_beg();
    const int nPure = inst.cfg.nPure;

    for (int d = 0; d < 3; ++d) {
        const auto& dm = inst.diams[d];
        int w = inst.diam_w_dom[d][rng() % inst.diam_w_dom[d].size()];
        inst.pt_pars[4 * d + 0] = {dm.uA, dm.o1A, dm.o2A};
        inst.pt_pars[4 * d + 1] = {dm.uB, dm.o1B, dm.o2B};
        inst.pt_pars[4 * d + 2] = {w, dm.o1A, dm.o2B};
        inst.pt_pars[4 * d + 3] = {w, dm.o1B, dm.o2A};
    }
    for (int k = 0; k < nR; ++k) {
        const auto& ch = inst.cherries[k];
        inst.pt_pars[12 + k] = {ch.u, ch.o1, ch.o2};
        const auto& tr = inst.leaf_dom[k][rng() % inst.leaf_dom[k].size()];
        inst.pt_pars[12 + nR + 2 * k]     = {tr[0], ch.o1, tr[2]};
        inst.pt_pars[12 + nR + 2 * k + 1] = {tr[0], tr[1], ch.o2};
    }
    for (int x = pure_beg; x < 171; ++x)
        inst.pt_pars[x] = inst.pure_tris[rng() % inst.pure_tris.size()];
    inst.rebuild_l1_stats();

    int cur = inst.eval_l1();
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    for (int st = 0; st < 28000 && cur > 0; ++st) {
        double T = 14.0 * (1.0 - (double)st / 28000.0) + 0.08;
        int r = (int)(rng() % 100);
        if (r < 6) {
            int d = rng() % 3;
            if (inst.diam_w_dom[d].size() < 2) continue;
            int l1 = 4 * d + 2, l2 = 4 * d + 3;
            int ow = inst.pt_pars[l1][0];
            int nw = inst.diam_w_dom[d][rng() % inst.diam_w_dom[d].size()];
            if (nw == ow) continue;
            inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
            inst.pt_pars[l1][0] = nw; inst.pt_pars[l2][0] = nw;
            inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            int nc = inst.eval_l1();
            if (nc <= cur || u01(rng) < std::exp(-(nc - cur) / T)) cur = nc;
            else {
                inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
                inst.pt_pars[l1][0] = ow; inst.pt_pars[l2][0] = ow;
                inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            }
        } else if (r < 36) {
            int k = rng() % nR;
            if (inst.leaf_dom[k].size() < 2) continue;
            int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
            auto op1 = inst.pt_pars[l1], op2 = inst.pt_pars[l2];
            const auto& ch = inst.cherries[k];
            const auto& tr = inst.leaf_dom[k][rng() % inst.leaf_dom[k].size()];
            std::array<int, 3> np1 = {tr[0], ch.o1, tr[2]};
            std::array<int, 3> np2 = {tr[0], tr[1], ch.o2};
            if (np1 == op1 && np2 == op2) continue;
            inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
            inst.pt_pars[l1] = np1; inst.pt_pars[l2] = np2;
            inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            int nc = inst.eval_l1();
            if (nc <= cur || u01(rng) < std::exp(-(nc - cur) / T)) cur = nc;
            else {
                inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
                inst.pt_pars[l1] = op1; inst.pt_pars[l2] = op2;
                inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            }
        } else if (r < 72) {
            int x = pure_beg + (rng() % nPure);
            auto op = inst.pt_pars[x];
            int c = rng() % 3;
            const auto& opts = (c == 0) ? inst.valid_p_for[0][op[1]][op[2]]
                             : (c == 1) ? inst.valid_p_for[1][op[2]][op[0]]
                                        : inst.valid_p_for[2][op[0]][op[1]];
            if (opts.size() < 2) continue;
            int pn = opts[rng() % opts.size()];
            if (pn == op[c]) continue;
            auto np = op; np[c] = pn;
            inst.mod_pt(x, -1); inst.pt_pars[x] = np; inst.mod_pt(x, +1);
            int nc = inst.eval_l1();
            if (nc <= cur || u01(rng) < std::exp(-(nc - cur) / T)) cur = nc;
            else { inst.mod_pt(x, -1); inst.pt_pars[x] = op; inst.mod_pt(x, +1); }
        } else if (r < 90) {
            int x = pure_beg + (rng() % nPure);
            int y = pure_beg + (rng() % nPure);
            if (x == y || inst.pt_atom[x] == inst.pt_atom[y]) continue;
            int c = rng() % 3;
            auto px = inst.pt_pars[x], py = inst.pt_pars[y];
            if (px[c] == py[c]) continue;
            auto nx = px, ny = py;
            nx[c] = py[c]; ny[c] = px[c];
            if (inst.forb[nx[0]][nx[1]] || inst.forb[nx[0]][nx[2]] || inst.forb[nx[1]][nx[2]] ||
                inst.forb[ny[0]][ny[1]] || inst.forb[ny[0]][ny[2]] || inst.forb[ny[1]][ny[2]]) continue;
            inst.mod_pt(x, -1); inst.mod_pt(y, -1);
            inst.pt_pars[x] = nx; inst.pt_pars[y] = ny;
            inst.mod_pt(y, +1); inst.mod_pt(x, +1);
            int nc = inst.eval_l1();
            if (nc <= cur || u01(rng) < std::exp(-(nc - cur) / T)) cur = nc;
            else {
                inst.mod_pt(x, -1); inst.mod_pt(y, -1);
                inst.pt_pars[x] = px; inst.pt_pars[y] = py;
                inst.mod_pt(y, +1); inst.mod_pt(x, +1);
            }
        } else {
            int x = pure_beg + (rng() % nPure);
            auto op = inst.pt_pars[x];
            auto np = inst.pure_tris[rng() % inst.pure_tris.size()];
            if (np == op) continue;
            inst.mod_pt(x, -1); inst.pt_pars[x] = np; inst.mod_pt(x, +1);
            int nc = inst.eval_l1();
            if (nc <= cur || u01(rng) < std::exp(-(nc - cur) / T)) cur = nc;
            else { inst.mod_pt(x, -1); inst.pt_pars[x] = op; inst.mod_pt(x, +1); }
        }
    }
    if (inst.geom_l1() != 0) return false;
    ++geom_hits;
    if (inst.xor_l1() == 0) return true;
    if (run_parent_bfs(inst)) return true;

    int xc = inst.xor_l1();
    for (int st = 0; st < 12000 && xc > 0; ++st) {
        double T = 18.0 * (1.0 - (double)st / 12000.0) + 0.2;
        int r = (int)(rng() % 100);
        if (r < 25) {
            int k = rng() % nR;
            if (inst.leaf_dom[k].size() < 2) continue;
            int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
            auto op1 = inst.pt_pars[l1], op2 = inst.pt_pars[l2];
            const auto& ch = inst.cherries[k];
            const auto& tr = inst.leaf_dom[k][rng() % inst.leaf_dom[k].size()];
            std::array<int, 3> np1 = {tr[0], ch.o1, tr[2]};
            std::array<int, 3> np2 = {tr[0], tr[1], ch.o2};
            if (np1 == op1 && np2 == op2) continue;
            inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
            inst.pt_pars[l1] = np1; inst.pt_pars[l2] = np2;
            inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            if (inst.geom_l1() == 0) {
                int nxc = inst.xor_l1();
                if (nxc <= xc || u01(rng) < std::exp(-(nxc - xc) / T)) xc = nxc;
                else {
                    inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
                    inst.pt_pars[l1] = op1; inst.pt_pars[l2] = op2;
                    inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
                }
            } else {
                inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
                inst.pt_pars[l1] = op1; inst.pt_pars[l2] = op2;
                inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
            }
        } else if (r < 55) {
            int x = pure_beg + (rng() % nPure);
            auto op = inst.pt_pars[x];
            int c = rng() % 3;
            const auto& opts = (c == 0) ? inst.valid_p_for[0][op[1]][op[2]]
                             : (c == 1) ? inst.valid_p_for[1][op[2]][op[0]]
                                        : inst.valid_p_for[2][op[0]][op[1]];
            if (opts.size() < 2) continue;
            int pn = opts[rng() % opts.size()];
            if (pn == op[c]) continue;
            auto np = op; np[c] = pn;
            inst.mod_pt(x, -1); inst.pt_pars[x] = np; inst.mod_pt(x, +1);
            if (inst.geom_l1() == 0) {
                int nxc = inst.xor_l1();
                if (nxc <= xc || u01(rng) < std::exp(-(nxc - xc) / T)) xc = nxc;
                else { inst.mod_pt(x, -1); inst.pt_pars[x] = op; inst.mod_pt(x, +1); }
            } else {
                inst.mod_pt(x, -1); inst.pt_pars[x] = op; inst.mod_pt(x, +1);
            }
        } else {
            int x = pure_beg + (rng() % nPure);
            int y = pure_beg + (rng() % nPure);
            if (x == y || inst.pt_atom[x] == inst.pt_atom[y]) continue;
            int c = rng() % 3;
            auto px = inst.pt_pars[x], py = inst.pt_pars[y];
            if (px[c] == py[c]) continue;
            auto nx = px, ny = py;
            nx[c] = py[c]; ny[c] = px[c];
            if (inst.forb[nx[0]][nx[1]] || inst.forb[nx[0]][nx[2]] || inst.forb[nx[1]][nx[2]] ||
                inst.forb[ny[0]][ny[1]] || inst.forb[ny[0]][ny[2]] || inst.forb[ny[1]][ny[2]]) continue;
            inst.mod_pt(x, -1); inst.mod_pt(y, -1);
            inst.pt_pars[x] = nx; inst.pt_pars[y] = ny;
            inst.mod_pt(y, +1); inst.mod_pt(x, +1);
            int nxc = inst.xor_l1();
            if (inst.geom_l1() == 0 && (nxc <= xc || u01(rng) < std::exp(-(nxc - xc) / T))) {
                xc = nxc;
            } else {
                inst.mod_pt(x, -1); inst.mod_pt(y, -1);
                inst.pt_pars[x] = px; inst.pt_pars[y] = py;
                inst.mod_pt(y, +1); inst.mod_pt(x, +1);
            }
        }
        if ((st + 1) % 2000 == 0 && xc > 0) {
            if (run_parent_bfs(inst)) return true;
            xc = inst.xor_l1();
        }
    }
    if (xc > 0 && inst.geom_l1() == 0) return run_parent_bfs(inst);
    return (inst.eval_l1() == 0);
}

static bool solve_one_parent_range(const Instance& inst, int p, std::mt19937_64& rng,
                                   int min_b, int max_b,
                                   std::vector<std::vector<int>>& out_bins) {
    const int nR = inst.cfg.nRegCh;
    const int kp = inst.big_k[p];
    std::vector<int> pts;
    pts.reserve(40);
    for (int x = 0; x < 171; ++x)
        for (int s = 0; s < 3; ++s)
            if (inst.pt_pars[x][s] == p && inst.in_sp(x, s)) { pts.push_back(x); break; }
    int n = (int)pts.size();
    if (n < min_b * kp || n > max_b * kp || n > 60) return false;
    std::shuffle(pts.begin(), pts.end(), rng);

    int idx_of[171];
    std::fill(idx_of, idx_of + 171, -1);
    for (int i = 0; i < n; ++i) idx_of[pts[i]] = i;

    int oth[64][2];
    int at[64];
    int sib[64];
    for (int i = 0; i < n; ++i) {
        int x = pts[i];
        at[i] = inst.pt_atom[x];
        sib[i] = -1;
        int oi = 0;
        for (int s = 0; s < 3; ++s) if (inst.pt_pars[x][s] != p) oth[i][oi++] = inst.pt_pars[x][s];
        assert(oi == 2);
    }
    for (int d = 0; d < 3; ++d) {
        int l1 = 4 * d + 2, l2 = 4 * d + 3;
        if (idx_of[l1] >= 0 && idx_of[l2] >= 0) {
            sib[idx_of[l1]] = idx_of[l2];
            sib[idx_of[l2]] = idx_of[l1];
        }
    }
    for (int k = 0; k < nR; ++k) {
        int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
        if (idx_of[l1] >= 0 && idx_of[l2] >= 0) {
            sib[idx_of[l1]] = idx_of[l2];
            sib[idx_of[l2]] = idx_of[l1];
        }
    }

    uint64_t conf[64] = {};
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (sib[i] == j || oth[i][0] == oth[j][0] || oth[i][0] == oth[j][1] ||
                oth[i][1] == oth[j][0] || oth[i][1] == oth[j][1]) {
                conf[i] |= (1ULL << j);
                conf[j] |= (1ULL << i);
            }

    std::vector<uint64_t> valid_subs;
    valid_subs.reserve(8192);
    int min_rem = min_b * (kp - 1), max_rem = max_b * (kp - 1);
    int max_sz = std::min(max_b, n - min_rem);
    int min_sz = std::max(min_b, n - max_rem);
    auto gen = [&](auto& self, int idx, uint64_t mask, int xr, int sz_s) -> void {
        if ((int)valid_subs.size() >= 100000) return;
        if (sz_s >= min_sz && xr == 0) valid_subs.push_back(mask);
        if (sz_s == max_sz || idx == n) return;
        for (int j = idx; j < n; ++j) {
            if ((conf[j] & mask) == 0)
                self(self, j + 1, mask | (1ULL << j), xr ^ at[j], sz_s + 1);
        }
    };
    gen(gen, 0, 0, 0, 0);
    if (valid_subs.empty()) return false;

    std::vector<std::vector<uint64_t>> by_elem(n);
    for (uint64_t m : valid_subs) {
        uint64_t mm = m;
        while (mm) {
            int b = __builtin_ctzll(mm);
            mm &= mm - 1;
            by_elem[b].push_back(m);
        }
    }
    for (int i = 0; i < n; ++i) std::shuffle(by_elem[i].begin(), by_elem[i].end(), rng);

    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    std::vector<uint64_t> chosen;
    int nodes = 0;
    auto solve_exact = [&](auto& self, uint64_t rem, int left_k) -> bool {
        if (++nodes > 60000) return false;
        if (rem == 0) return left_k == 0;
        if (left_k == 0) return false;
        int rc = __builtin_popcountll(rem);
        if (rc < min_b * left_k || rc > max_b * left_k) return false;

        int best_f = -1;
        int best_cnt = 10000000;
        uint64_t rr = rem;
        while (rr) {
            int f = __builtin_ctzll(rr);
            rr &= rr - 1;
            int cnt = 0;
            for (uint64_t m : by_elem[f]) {
                if ((m & rem) == m) {
                    cnt++;
                    if (cnt >= best_cnt) break;
                }
            }
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_f = f; if (cnt == 1) break; }
        }
        for (uint64_t m : by_elem[best_f]) {
            if ((m & rem) == m) {
                chosen.push_back(m);
                if (self(self, rem ^ m, left_k - 1)) return true;
                chosen.pop_back();
            }
        }
        return false;
    };

    if (!solve_exact(solve_exact, full, kp)) return false;
    out_bins.clear();
    for (uint64_t m : chosen) {
        std::vector<int> br;
        for (int i = 0; i < n; ++i) if ((m >> i) & 1ULL) br.push_back(pts[i]);
        out_bins.push_back(std::move(br));
    }
    return true;
}

static bool solve_one_parent(const Instance& inst, int p, std::mt19937_64& rng,
                             std::vector<std::vector<int>>& out_bins) {
    if (solve_one_parent_range(inst, p, rng, 3, 6, out_bins)) return true;
    return solve_one_parent_range(inst, p, rng, 2, 7, out_bins);
}

static void build_rows_from_bins(const Instance& inst,
                                 const std::vector<std::vector<int>> sol_bins[32],
                                 std::vector<B171>& rb, std::vector<int>& owners,
                                 std::vector<std::vector<int>>& cols) {
    const int nP = inst.cfg.nP;
    const int nR = inst.cfg.nRegCh;
    rb.assign(175, B171{});
    owners.assign(175, 0);
    for (int p = 0; p < nP; ++p) owners[p] = p;
    for (int x = 0; x < 171; ++x)
        for (int p : inst.pt_pars[x]) rb[p].set(x);
    int cur = nP;
    for (int d = 0; d < 3; ++d) {
        const auto& dm = inst.diams[d];
        int cA = 4 * d + 0, cB = 4 * d + 1, l1 = 4 * d + 2, l2 = 4 * d + 3;
        rb[cur].set(cA); rb[cur].set(l1); owners[cur] = dm.o1A; cur++;
        rb[cur].set(cA); rb[cur].set(l2); owners[cur] = dm.o2A; cur++;
        rb[cur].set(cB); rb[cur].set(l2); owners[cur] = dm.o1B; cur++;
        rb[cur].set(cB); rb[cur].set(l1); owners[cur] = dm.o2B; cur++;
    }
    for (int k = 0; k < nR; ++k) {
        const auto& ch = inst.cherries[k];
        rb[cur].set(12 + k); rb[cur].set(12 + nR + 2 * k);     owners[cur] = ch.o1; cur++;
        rb[cur].set(12 + k); rb[cur].set(12 + nR + 2 * k + 1); owners[cur] = ch.o2; cur++;
    }
    for (int p : inst.BIG_all) {
        for (const auto& br : sol_bins[p]) {
            for (int x : br) rb[cur].set(x);
            owners[cur] = p;
            cur++;
        }
    }
    assert(cur == 175);
    cols.assign(171, {});
    for (int i = 0; i < 175; ++i)
        for (int w = 0; w < 3; ++w) {
            uint64_t bits = rb[i].w[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                bits &= bits - 1;
                cols[(w << 6) + b].push_back(i);
            }
        }
}

static bool verify_full(const Instance& inst, const std::vector<B171>& rb,
                        const std::vector<int>& owners, const std::vector<std::vector<int>>& cols,
                        std::string& out_msg) {
    const int nP = inst.cfg.nP;
    int hist[16] = {};
    for (int x = 0; x < 171; ++x) hist[inst.pt_atom[x]]++;
    for (int a = 0; a < 16; ++a) if (hist[a] != TARGET_HIST[a]) { out_msg = "hist"; return false; }
    for (int i = 0; i < 175; ++i) {
        int xr = 0;
        for (int x = 0; x < 171; ++x) if (rb[i].get(x)) xr ^= inst.pt_atom[x];
        if (xr != 0) { out_msg = "xor@" + std::to_string(i); return false; }
    }
    for (int i = nP; i < 175; ++i) {
        if (!((rb[i] & rb[owners[i]]).eq(rb[i]))) { out_msg = "contain@" + std::to_string(i); return false; }
    }
    for (int x = 0; x < 171; ++x) {
        uint32_t pm = 0;
        for (int i : cols[x]) pm |= (1u << (i < nP ? i : owners[i]));
        if (__builtin_popcount(pm) != 3) { out_msg = "3labels@" + std::to_string(x); return false; }
    }
    for (int a = nP; a < 175; ++a)
        for (int b = a + 1; b < 175; ++b)
            if (owners[a] == owners[b] && !(rb[a] & rb[b]).empty()) {
                out_msg = "brothers(" + std::to_string(a) + "," + std::to_string(b) + ")";
                return false;
            }
    uint64_t padj[64] = {};
    for (int a = 0; a < nP; ++a)
        for (int b = a + 1; b < nP; ++b)
            if (!(rb[a] & rb[b]).empty()) { padj[a] |= (1ULL << b); padj[b] |= (1ULL << a); }
    for (int a = 0; a < nP; ++a)
        for (int b = a + 1; b < nP; ++b) if ((padj[a] >> b) & 1ULL)
            for (int c = b + 1; c < nP; ++c) if (((padj[a] & padj[b]) >> c) & 1ULL)
                for (int d = c + 1; d < nP; ++d) if (((padj[a] & padj[b] & padj[c]) >> d) & 1ULL) {
                    out_msg = "noFour";
                    return false;
                }
    int pf = 0, fx = -1, fy = -1;
    for (int x = 0; x < 171; ++x)
        for (int y = x + 1; y < 171; ++y)
            if (!check_pair_mask(x, y, rb, cols)) {
                if (pf == 0) { fx = x; fy = y; }
                pf++;
            }
    if (pf > 0) {
        out_msg = "pf=" + std::to_string(pf) + " ex=(" + std::to_string(fx) + "," + std::to_string(fy) + ")";
        return false;
    }
    for (int i = 0; i < 175; ++i) {
        int c = rb[i].popcount();
        if (c == 0 || c > 60) { out_msg = "card=" + std::to_string(c); return false; }
        for (int j = i + 1; j < 175; ++j) if (rb[i].eq(rb[j])) { out_msg = "dup_row"; return false; }
    }
    for (int p = 0; p < nP; ++p)
        for (int q = p; q < nP; ++q) {
            B171 U = rb[p] | rb[q];
            int cnt = 0;
            for (int a = 0; a < 175 && cnt < 2; ++a) if ((rb[a] & U).empty()) cnt++;
            if (cnt < 2) { out_msg = "vac"; return false; }
        }
    int rk1 = matrix_rank_mod(rb, 1000000007);
    if (rk1 != 171) { out_msg = "rk1=" + std::to_string(rk1); return false; }
    int rk2 = matrix_rank_mod(rb, 1000000009);
    if (rk2 != 171) { out_msg = "rk2=" + std::to_string(rk2); return false; }
    if (!check_nullspace_dense(rb, 1000000007)) { out_msg = "sparse_null"; return false; }
    for (int p = 0; p < nP; ++p)
        for (int q = p; q < nP; ++q)
            if (!check_screen(p, q, rb, cols, 200000)) {
                out_msg = "screen(" + std::to_string(p) + "," + std::to_string(q) + ")";
                return false;
            }
    out_msg = "OK";
    return true;
}

static void save_json(const std::string& path, const Instance& inst,
                      const std::vector<B171>& rb, const std::vector<int>& owners) {
    std::ofstream f(path);
    f << "{\n  \"config\": \"" << inst.cfg.name << "\",\n  \"nP\": " << inst.cfg.nP << ",\n  \"owners\": [";
    for (int i = 0; i < 175; ++i) f << (i ? "," : "") << owners[i];
    f << "],\n  \"pt_atom\": [";
    for (int x = 0; x < 171; ++x) f << (x ? "," : "") << inst.pt_atom[x];
    f << "],\n  \"rows\": [\n";
    for (int i = 0; i < 175; ++i) {
        f << "    [";
        bool first = true;
        for (int x = 0; x < 171; ++x) if (rb[i].get(x)) { if (!first) f << ","; f << x; first = false; }
        f << "]" << (i + 1 < 175 ? "," : "") << "\n";
    }
    f << "  ]\n}\n";
}

static int run_l1_self_test() {
    const Config cfg = {"nP26_D3_B444_C554_c47", 26, {4, 4, 4}, {5, 5, 4}, 1, 41, 36, 55};
    std::atomic<bool> found{false};
    std::atomic<uint64_t> tries{0}, io_ok{0}, geom_ok{0};
    auto t0 = std::chrono::steady_clock::now();
    const int n_threads = 4;
    const double max_sec = 45.0;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x517cc1b727220a95ULL ^ ((uint64_t)tid * 0x9e3779b97f4a7c15ULL));
        while (!found.load() && elapsed_sec(t0) <= max_sec) {
            ++tries;
            Instance inst;
            if (!build_instance(inst, cfg, rng)) continue;
            ++io_ok;
            for (int r1 = 0; r1 < 3 && !found.load() && elapsed_sec(t0) <= max_sec; ++r1) {
                if (!level1_solve_parents(inst, rng, geom_ok)) continue;
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    assert(check_k4_free(inst.allow_adj, cfg.nP));
                    assert(inst.geom_l1() == 0 && inst.xor_l1() == 0);
                    int kp_hist[16] = {};
                    for (int p : inst.BIG_all) kp_hist[inst.big_k[p]]++;
                    std::cout << "L1 SELF-TEST PASSED! cfg=" << cfg.name
                              << " tries=" << tries.load()
                              << " io=" << io_ok.load()
                              << " geom=" << geom_ok.load()
                              << " kp4=" << kp_hist[4] << " kp5=" << kp_hist[5]
                              << " pure_tris=" << inst.pure_tris.size()
                              << " geom_l1=" << inst.geom_l1()
                              << " xor_l1=" << inst.xor_l1()
                              << " elapsed=" << elapsed_sec(t0) << "s" << std::endl;
                }
                return;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();
    if (!found.load()) {
        std::cout << "L1 SELF-TEST FAILED. tries=" << tries.load()
                  << " io=" << io_ok.load() << " geom=" << geom_ok.load()
                  << " elapsed=" << elapsed_sec(t0) << "s" << std::endl;
        return 1;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc > 1 && std::strcmp(argv[1], "--l1-self-test") == 0) {
        return run_l1_self_test();
    }
    std::string out_path = (argc > 1) ? argv[1] : "oe01_cert.json";
    int n_threads = (argc > 2) ? std::stoi(argv[2]) : 4;
    int max_sec = (argc > 3) ? std::stoi(argv[3]) : 60;

    std::vector<Config> configs = {
        {"nP26_D3_B444_C554_c47", 26, {4, 4, 4}, {5, 5, 4}, 1, 41, 36, 55},
    };

    std::atomic<bool> found{false};
    std::atomic<uint64_t> tries{0}, io_ok{0}, geom_ok{0}, l1_ok{0}, l2_ok{0};
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ ((uint64_t)tid * 0xbf58476d1ce4e5b9ULL) ^
                            (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        uint64_t step = 0;
        while (!found.load() && elapsed_sec(t0) <= max_sec) {
            const Config& cfg = configs[(tid + step) % configs.size()];
            step++;
            ++tries;
            Instance inst;
            if (!build_instance(inst, cfg, rng)) continue;
            ++io_ok;

            for (int r1 = 0; r1 < 3 && !found.load() && elapsed_sec(t0) <= max_sec; ++r1) {
                if (!level1_solve_parents(inst, rng, geom_ok)) continue;
                uint64_t g1 = ++l1_ok;

                bool ok_p[32] = {};
                std::vector<std::vector<int>> sol_bins[32];
                int n_fail = 0;
                for (int p : inst.BIG_all) {
                    if (elapsed_sec(t0) > max_sec) break;
                    ok_p[p] = solve_one_parent(inst, p, rng, sol_bins[p]);
                    if (!ok_p[p]) n_fail++;
                }

                const int nR = cfg.nRegCh;
                const int pure_beg = inst.pure_beg();
                for (int rep = 0; rep < 600 && n_fail > 0 && !found.load() && elapsed_sec(t0) <= max_sec; ++rep) {
                    std::vector<int> fps;
                    for (int p : inst.BIG_all) if (!ok_p[p]) fps.push_back(p);
                    int pf_p = fps[rng() % fps.size()];
                    int c = inst.cls_of[pf_p];

                    std::array<int, 3> saved_pars[171];
                    for (int x = 0; x < 171; ++x) saved_pars[x] = inst.pt_pars[x];

                    bool perturbed = false;
                    if ((rng() % 2 == 0) && cfg.nPure >= 2) {
                        std::vector<int> pxs, oxs;
                        for (int x = pure_beg; x < 171; ++x) {
                            if (inst.pt_pars[x][c] == pf_p) pxs.push_back(x);
                            else oxs.push_back(x);
                        }
                        if (!pxs.empty() && !oxs.empty()) {
                            int x = pxs[rng() % pxs.size()], y = oxs[rng() % oxs.size()];
                            auto nx = inst.pt_pars[x], ny = inst.pt_pars[y];
                            std::swap(nx[c], ny[c]);
                            if (!inst.forb[nx[0]][nx[1]] && !inst.forb[nx[0]][nx[2]] && !inst.forb[nx[1]][nx[2]] &&
                                !inst.forb[ny[0]][ny[1]] && !inst.forb[ny[0]][ny[2]] && !inst.forb[ny[1]][ny[2]]) {
                                inst.mod_pt(x, -1); inst.mod_pt(y, -1);
                                inst.pt_pars[x] = nx; inst.pt_pars[y] = ny;
                                inst.mod_pt(y, +1); inst.mod_pt(x, +1);
                                perturbed = true;
                            }
                        }
                    } else {
                        std::vector<int> cks;
                        for (int k = 0; k < nR; ++k) {
                            if (inst.leaf_dom[k].size() < 2) continue;
                            int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
                            if (inst.pt_pars[l1][0] == pf_p || inst.pt_pars[l1][2] == pf_p || inst.pt_pars[l2][1] == pf_p)
                                cks.push_back(k);
                        }
                        if (!cks.empty()) {
                            int k = cks[rng() % cks.size()];
                            int l1 = 12 + nR + 2 * k, l2 = 12 + nR + 2 * k + 1;
                            const auto& ch = inst.cherries[k];
                            const auto& tr = inst.leaf_dom[k][rng() % inst.leaf_dom[k].size()];
                            inst.mod_pt(l1, -1); inst.mod_pt(l2, -1);
                            inst.pt_pars[l1] = {tr[0], ch.o1, tr[2]};
                            inst.pt_pars[l2] = {tr[0], tr[1], ch.o2};
                            inst.mod_pt(l1, +1); inst.mod_pt(l2, +1);
                            perturbed = true;
                        }
                    }
                    if (!perturbed) continue;

                    if (inst.geom_l1() == 0 && inst.eval_l1() > 0) run_parent_bfs(inst);
                    if (inst.eval_l1() == 0) {
                        uint32_t touch = 0;
                        for (int x = 0; x < 171; ++x) if (inst.pt_pars[x] != saved_pars[x]) {
                            for (int s = 0; s < 3; ++s) { touch |= (1u << inst.pt_pars[x][s]); touch |= (1u << saved_pars[x][s]); }
                        }
                        bool nok[32] = {};
                        std::vector<std::vector<int>> nbins[32];
                        int new_fail = 0;
                        for (int p : inst.BIG_all) {
                            if (!ok_p[p] || ((touch >> p) & 1u)) {
                                nok[p] = solve_one_parent(inst, p, rng, nbins[p]);
                            } else {
                                nok[p] = ok_p[p];
                            }
                            if (!nok[p]) new_fail++;
                        }
                        if (new_fail <= n_fail) {
                            for (int p : inst.BIG_all) {
                                if (!ok_p[p] || ((touch >> p) & 1u)) {
                                    ok_p[p] = nok[p];
                                    sol_bins[p] = std::move(nbins[p]);
                                }
                            }
                            n_fail = new_fail;
                            continue;
                        }
                    }
                    for (int x = 0; x < 171; ++x) inst.pt_pars[x] = saved_pars[x];
                    inst.rebuild_l1_stats();
                }

                if (n_fail > 0) {
                    if (g1 <= 10 || g1 % 20 == 0)
                        std::cout << "[L2-fail " << cfg.name << " l1=" << g1 << " n_fail=" << n_fail
                                  << " " << elapsed_sec(t0) << "s]" << std::endl;
                    continue;
                }
                uint64_t g2 = ++l2_ok;
                std::vector<B171> rb;
                std::vector<int> owners;
                std::vector<std::vector<int>> cols;
                build_rows_from_bins(inst, sol_bins, rb, owners, cols);
                std::string msg;
                if (verify_full(inst, rb, owners, cols, msg)) {
                    bool exp = false;
                    if (found.compare_exchange_strong(exp, true)) {
                        save_json(out_path, inst, rb, owners);
                        std::cout << "FOUND! cfg=" << cfg.name << " tries=" << tries.load()
                                  << " io=" << io_ok.load() << " geom=" << geom_ok.load()
                                  << " l1=" << l1_ok.load() << " l2=" << l2_ok.load()
                                  << " elapsed=" << elapsed_sec(t0) << "s" << std::endl;
                    }
                    return;
                } else {
                    if (g2 <= 15 || g2 % 20 == 0)
                        std::cout << "[V-fail " << cfg.name << " l2=" << g2 << " " << elapsed_sec(t0) << "s] "
                                  << msg << std::endl;
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();
    if (!found.load()) {
        std::cout << "NOT FOUND. tries=" << tries.load() << " io=" << io_ok.load()
                  << " geom=" << geom_ok.load() << " l1=" << l1_ok.load()
                  << " l2=" << l2_ok.load() << " elapsed=" << elapsed_sec(t0) << "s" << std::endl;
        return 1;
    }
    return 0;
}
