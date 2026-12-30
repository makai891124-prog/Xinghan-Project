// Finite experiment. Input from plantri -a, with no header, up to 26 vertices.
// This program does not play a role in the Lean proofs.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Run with the cross-checks enabled"
#endif
using namespace std;
using Mask = uint64_t;
using Row = array<Mask, 4>;
using Data = array<long long, 9>;
Mask bit(int i) { return Mask{1} << i; }

struct Tri {
    int n = 0;
    vector<vector<int>> adj;
    explicit Tri(const string &s) {
        istringstream in(s);
        string words, extra;
        if (!(in >> n >> words) || (in >> extra) || n < 4 || n > 26)
            throw runtime_error("expected 4..26 in plantri -a format");
        adj.emplace_back();
        for (unsigned char c : words) {
            if (c == ',') adj.emplace_back();
            else adj.back().push_back(c - 'a');
        }
        assert(n == int(adj.size()));
        int darts = 0;
        auto next = [&](int i, int j) {
            auto &r = adj.at(i);
            auto k = find(r.begin(), r.end(), j);
            assert(k != r.end());
            return r[(k - r.begin() + 1) % r.size()];
        };
        Mask all = 1;
        for (int i = 0; i < n; ++i) {
            auto &r = adj[i];
            assert(r.size() >= 3);
            for (int j : r) {
                assert(j >= 0 && j < n && i != j && count(r.begin(), r.end(), j) == 1);
                int k = next(i, j);
                assert(next(j, k) == i && next(k, i) == j);
                ++darts;
            }
        }
        for (int pass = 0; pass < n; ++pass)
            for (int i = 0; i < n; ++i) if (all & bit(i))
                for (int j : adj[i]) all |= bit(j);
        assert(all == bit(n) - 1 && darts == 6 * n - 12);
    }
};

struct Color {
    int n;
    array<Mask, 26> near{}, prev{};
    array<int, 26> ord{};
    Row classes{};
    vector<Row> patterns;

    void recurse(int i) {
        if (i == n) {
            patterns.push_back(classes);
            return;
        }
        Mask b = bit(ord[i]);
        for (Mask &c : classes) if (!(c & prev[i])) {
            c ^= b;
            recurse(i + 1);
            c ^= b;
        }
    }

    explicit Color(const Tri &t) : n(t.n) {
        for (int i = 0; i < n; ++i)
            for (int j : t.adj[i]) near[i] |= bit(j);
        // Choose one triangle and fix three distinct colours on it.
        int root = 0;
        for (int i = 1; i < n; ++i)
            if (t.adj[i].size() > t.adj[root].size()) root = i;
        ord[0] = root;
        ord[1] = t.adj[root][0];
        ord[2] = t.adj[root][1];
        Mask used = 0;
        for (int k = 0; k < 3; ++k) {
            classes[k] = bit(ord[k]);
            used |= classes[k];
        }
        for (int i = 3; i < n; ++i) {
            int best = -1;
            for (int j = 0; j < n; ++j) if (!(bit(j) & used)) {
                int score = 64 * popcount(near[j] & used) + popcount(near[j]);
                if (score > best) {
                    best = score;
                    ord[i] = j;
                }
            }
            int v = ord[i];
            prev[i] = near[v] & used;
            used |= bit(v);
        }
        recurse(3);
    }

    Mask flood(int v, Mask mask) const {
        Mask done = 0, todo = bit(v) & mask;
        while (todo) {
            int i = countr_zero(todo);
            todo &= todo - 1;
            done |= bit(i);
            todo |= near[i] & mask & ~done;
        }
        return done;
    }

    Data test(int x, int a, int b) const {
        // x black, b white. For every eligible choice of blue,
        // either a is white or its colour is forced to red.
        map<Mask, pair<long long, long long>> slots;
        Mask ban = bit(x) | bit(a) | bit(b);
        Data probe{};
        probe[0] = 1;
        probe[1] = patterns.size();
        long long mass = 0;
        for (auto &f : patterns) {
            Mask black = 0;
            bool same = false;
            for (Mask q : f) {
                if (q & bit(x)) black = q;
                if ((q & bit(a)) && (q & bit(b))) same = true;
            }
            assert(black);
            int delta = same ? 1 : -1;
            for (Mask blue : f) if (!(blue & ban)) {
                auto &t = slots[near[x] & blue];
                t.first += delta;
                mass += delta;
                Mask open = (bit(n) - 1) & ~(black | blue);
                if (flood(a, open) & bit(b)) {
                    t.second += delta;
                    ++probe[6];
                }
            }
        }
        probe[2] = mass == 0;
        for (auto &[key, r] : slots) {
            assert(r.first == r.second);
            probe[4] += r.first != 0;
            probe[5] = max(probe[5], abs(r.first));
        }
        probe[3] = !probe[4];
        probe[7] = !probe[6];
        probe[8] = slots.size();
        return probe;
    }
};

int main() {
    string s;
    long long num = 0, locked = 0;
    map<int, Data> stats;
    while (getline(cin, s)) if (!s.empty()) {
        Tri t(s);
        Color c(t);
        ++num;
        for (int x = 0; x < t.n; ++x) {
            auto &p = t.adj[x];
            int l = int(p.size());
            if (l > 15) continue;
            for (int i = 0; i < l; ++i) for (int j = i + 2; j < l; ++j) {
                int d = min(j - i, l - j + i);
                if (d < 2) continue;
                auto r = c.test(x, p[i], p[j]);
                auto &f = stats[100 * d + l];
                for (int k = 0; k < 9; ++k) f[k] += r[k];
                if (r[3] && locked++ < 10)
                    cerr << s << " @ " << x << " " << p[i] << " " << p[j] << "\n";
            }
        }
    }
    cout << num << " " << locked << "\n";
    for (auto &[k, f] : stats) {
        cout << k;
        for (auto t : f) cout << " " << t;
        cout << "\n";
    }
}
