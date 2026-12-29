// Exploratory tests only. Input: plantri -a triangulations (no header).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using u64 = uint64_t;
struct Tri {
  int n = 0;
  vector<vector<int>> adj;
  explicit Tri(const string &input) {
    istringstream q(input);
    string z;
    if (!(q >> n >> z) || n < 4 || n > 30)
      throw invalid_argument("expected plantri -a, 4..30 vertices");
    adj.resize(1);
    for (unsigned char c : z) {
      if (c == ',')
        adj.push_back({});
      else
        adj.back().push_back(c - 'a');
    }
    if (n != (int)adj.size())
      throw invalid_argument("wrong row count");
    int third[30][30]{};
    int darts = 0;
    for (int v = 0; v < n; ++v) {
      int count = adj[v].size();
      if (count < 3 || count >= n)
        throw invalid_argument("wrong degree");
      darts += count;
      for (int j = 0; j < count; ++j) {
        int x = adj[v][j], y = adj[v][(j + 1) % count];
        if (x < 0 || x >= n || v == x || third[v][x])
          throw invalid_argument("bad dart");
        third[v][x] = y + 1;
      }
    }
    if (darts != 6 * n - 12)
      throw invalid_argument("not Euler characteristic two");
    vector<int> todo = {0};
    u64 seen = 1;
    for (int i = 0; i < (int)todo.size(); ++i) {
      int v = todo[i];
      for (int x : adj[v]) {
        int y = third[v][x] - 1;
        if (!third[x][v] || third[x][y] != v + 1 || third[y][v] != x + 1)
          throw invalid_argument("not triangular");
        if (!(seen >> x & 1)) {
          seen |= 1ull << x;
          todo.push_back(x);
        }
      }
    }
    if ((int)todo.size() != n)
      throw invalid_argument("not connected");
  }
};

#include <numeric>
#include <random>
using Vec = vector<int>;
using Mat = vector<Vec>;
using Key = tuple<int, int, int, u64>;
int mod3(int x) { return (x % 3 + 3) % 3; }
// Independent cross-check on the original doubled minor.
// With two identical copies of each row, Ryser's signed sum becomes an
// unweighted sum over F3^r. Each pair of masks stores the 1 and 2 entries
// on the chosen columns. No row reduction occurs in this check.
struct Trit {
  u64 one = 0, two = 0;
  Trit operator+(Trit o) const {
    u64 zero = ~(one | two), other = ~(o.one | o.two);
    return {(one & other) | (zero & o.one) | (two & o.two),
            (two & other) | (zero & o.two) | (one & o.one)};
  }
};
int dual_sum(const vector<Trit> &rows, int i, u64 all, Trit t) {
  if (!i)
    return (t.one | t.two) == all ? (popcount(t.two) % 2 ? -1 : 1) : 0;
  Trit r = rows[--i];
  return dual_sum(rows, i, all, t) + dual_sum(rows, i, all, t + r) +
         dual_sum(rows, i, all, t + Trit{r.two, r.one});
}
int ryser(const Mat &a, const Vec &chosen) {
  if (chosen.size() != 2 * a.size() || chosen.size() > 34)
    throw logic_error("wrong minor size");
  vector<Trit> rows(a.size());
  u64 used = 0;
  for (int j = 0; j < (int)chosen.size(); ++j) {
    int q = chosen.at(j);
    if (q < 0 || q >= 63 || used >> q & 1)
      throw logic_error("bad minor column");
    used |= 1ull << q;
    for (int i = 0; i < (int)a.size(); ++i) {
      if (a[i].at(q) == 1)
        rows[i].one |= 1ull << j;
      if (a[i].at(q) == 2)
        rows[i].two |= 1ull << j;
    }
  }
  return mod3(dual_sum(rows, rows.size(), (1ull << chosen.size()) - 1, {}));
}

int perm(const Mat &M, const Vec &V) {
  // M rows, columns from V, all entries 0..2
  int n = M.size();
  if (n != (int)V.size() || n > 17)
    throw invalid_argument("minor dimension");
  static int dp[1 << 17];
  dp[0] = 1;
  for (unsigned s = 1; s < (1u << n); ++s) {
    int a = popcount(s) - 1, u = 0;
    for (unsigned r = s; r; r &= r - 1) {
      int j = countr_zero(r);
      u += M[a][V[j]] * dp[s ^ (1u << j)];
    }
    dp[s] = u % 3;
  }
  return dp[(1u << n) - 1];
}
// In the squarefree algebra row additions leave the product of row
// squares unchanged. If the first block is I, only the mixed term in
// every repeated row can contribute. The other block gives a permanent.
bool witness(Mat a, int tries, mt19937 &rng, Vec &cert) {
  int k = a.size();
  if (!k) {
    cert = {};
    return true;
  }
  int m = a[0].size();
  if (m < 2 * k)
    return false;
  for (int t = 0; t < tries; ++t) {
    Vec cols(m);
    iota(cols.begin(), cols.end(), 0);
    if (t)
      shuffle(cols.begin(), cols.end(), rng);
    int rank = 0;
    for (; rank < k; ++rank) {
      int x = -1, y = -1;
      for (int j = rank; j < m && x < 0; ++j)
        for (int i = rank; i < k; ++i)
          if (a[i][cols[j]]) {
            x = i;
            y = j;
            break;
          }
      if (x < 0)
        return false;
      swap(a[x], a[rank]);
      swap(cols[rank], cols[y]);
      int c = cols[rank];
      if (a[rank][c] == 2)
        for (auto &v : a[rank])
          v = 2 * v % 3;
      for (int i = 0; i < k; ++i)
        if (i != rank && a[i][c]) {
          int u = 3 - a[i][c];
          for (int j = 0; j < m; ++j)
            a[i][j] = (a[i][j] + u * a[rank][j]) % 3;
        }
    }
    Vec V(cols.begin() + k, cols.end());
    for (int round = 0; round < 4; ++round) {
      Vec p(V.begin(), V.begin() + k);
      if (perm(a, p)) {
        cert.assign(cols.begin(), cols.begin() + k);
        cert.insert(cert.end(), p.begin(), p.end());
        return true;
      }
      if (m == 2 * k)
        break;
      shuffle(V.begin(), V.end(), rng);
    }
    if (m == 2 * k)
      break;
  }
  return false;
}
struct Search {
  const Tri &g;
  int n;
  u64 full;
  u64 adj[56]{}, closed[56]{}, two[56]{};
  int deg[56]{}, face[56][56]{};
  vector<array<int, 3>> tri;
  vector<Key> sets;
  void process(u64 B, int d) {
    u64 done = 0, p = B & -B;
    while (p) {
      int i = countr_zero(p);
      p &= p - 1;
      done |= 1ull << i;
      p |= two[i] & B & ~done;
    }
    if (done != B)
      return;
    int k = popcount(B);
    // Active edges form a forest with d-n+2 components. Need at least
    // two switches per retained pin. This is only a necessary size test.
    int excess = d - n + 4 - 2 * k;
    if (excess < 0)
      return;
    // This is a search order, never a proof of optimality.
    sets.push_back({-(d - 3 * k), -excess, -k, B});
  }
  void explore(u64 b, u64 done, u64 avail, int d) {
    if (!avail) {
      if (done == full)
        process(b, d);
      return;
    }
    // A maximal independent set has to hit the closed neighborhood of every
    // undominated vertex.
    u64 r = full ^ done, best = ~0ull;
    while (r) {
      int x = countr_zero(r);
      r &= r - 1;
      u64 p = avail & closed[x];
      if (!p)
        return;
      if (popcount(p) < popcount(best))
        best = p;
    }
    while (best) {
      u64 p = best & -best;
      best ^= p;
      avail ^= p;
      int x = countr_zero(p);
      explore(b | p, done | closed[x], avail & ~adj[x], d + deg[x]);
    }
  }

  explicit Search(const Tri &t) : g(t), n(t.n), full((1ull << n) - 1) {
    for (int i = 0; i < n; ++i) {
      int d = deg[i] = t.adj[i].size();
      for (int j = 0; j < d; ++j) {
        int x = t.adj[i][j], y = t.adj[i][(j + 1) % d];
        adj[i] |= 1ull << x;
        if (i < min(x, y)) {
          int k = tri.size();
          face[i][x] = face[x][y] = face[y][i] = k;
          tri.push_back({i, x, y});
        }
      }
      closed[i] = adj[i] | (1ull << i);
    }
    assert((int)tri.size() == 2 * n - 4);
    for (int i = 0; i < n; ++i)
      for (int j : t.adj[i])
        two[i] |= adj[j];
    explore(0, 0, full, 0);
    sort(sets.begin(), sets.end());
  }
  // Omit the last pin and identically zero columns. Each untouched
  // triangle forces the signs of all its neighbours in the same tree.
  Mat matrix(u64 b) {
    int k = popcount(b), nt = tri.size();
    Vec indices(n, -1), hub(nt, -1), sign(nt, 0);
    vector<Vec> web(nt);
    for (int i = 0, j = 0; i < n; ++i)
      if (b >> i & 1)
        indices[i] = j++;
    for (int i = 0; i < nt; ++i)
      for (int v : tri[i])
        if (indices[v] >= 0)
          hub[i] = indices[v];
    Mat m(k - 1);
    auto add = [&](Vec &x) {
      bool zero = true;
      for (int t = 0; t < k - 1; t++)
        if (mod3(x[t]))
          zero = false;
      if (!zero)
        for (int t = 0; t < k - 1; t++)
          m[t].push_back(mod3(x[t]));
    };
    for (int a = 0; a < n; ++a)
      if (indices[a] < 0)
        for (int c : g.adj[a])
          if (c > a && indices[c] < 0) {
            int i = face[a][c], j = face[c][a];
            if (hub[i] >= 0 && hub[j] >= 0) {
              Vec col(k);
              col[hub[i]]++;
              col[hub[j]]--;
              add(col);
            }
            if (hub[i] < 0)
              web[i].push_back(j);
            if (hub[j] < 0)
              web[j].push_back(i);
          }
    for (int a = 0; a < nt; ++a)
      if (hub[a] < 0 && !sign[a]) {
        Vec col(k), todo = {a};
        sign[a] = 1;
        for (int it = 0; it < (int)todo.size(); ++it) {
          int i = todo[it];
          for (int j : web[i]) {
            if (hub[j] >= 0)
              col[hub[j]] -= sign[i];
            else if (!sign[j]) {
              sign[j] = -sign[i];
              todo.push_back(j);
            } else if (sign[j] != -sign[i])
              throw logic_error("inconsistent input");
          }
        }
        add(col);
      }
    return m;
  }
};

#ifndef XINGHAN_SURVEY_LIBRARY
// Optional arguments are the input limit, maximum diagnostics per category
// and pivot trials. Missing candidates need further study.
int main(int argc, char **argv) {
  int limit = argc > 1 ? atoi(argv[1]) : 9999999,
      show = argc > 2 ? atoi(argv[2]) : 4, tries = argc > 3 ? atoi(argv[3]) : 5;
  int graphs = 0, found = 0, empty = 0, failed = 0, first = 0, longest = 0;
  string s;
  mt19937 rng(725);
  long long total = 0;
  while (graphs < limit && getline(cin, s)) {
    if (s.empty())
      continue;
    Tri g(s);
    Search run(g);
    ++graphs;
    bool ok = false;
    int cur = 0;
    for (auto [score, w, negk, b] : run.sets) {
      Mat a = run.matrix(b);
      ++cur;
      Vec cert;
      if (witness(a, tries, rng, cert)) {
        if (ryser(a, cert) == 0)
          throw logic_error("minor did not verify");
        ok = true;
        break;
      }
    }
    total += cur;
    if (ok) {
      ++found;
      first += cur == 1;
      longest = max(cur, longest);
    } else if (!cur) {
      if (++empty <= show)
        cerr << "too_few " << s << "\n";
    } else if (++failed <= show)
      cerr << "no_minor_seen " << cur << " " << s << "\n";
  }
  cout << "graphs " << graphs << " found " << found << " first " << first
       << " longest " << longest << " total " << total << " small " << empty
       << " missing " << failed << "\n";
}
#endif
