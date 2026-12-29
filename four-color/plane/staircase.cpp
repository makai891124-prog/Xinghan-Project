// Optional finite experiment. Use the same input as survey.cpp.
// Rebuild the last row from the zero column sums. On these spanning
// pin sets, r+1 is the number of pins. Any row may be omitted.
#define XINGHAN_SURVEY_LIBRARY
#include "survey.cpp"

struct Chain {
  int k, m, root = -1, spare = -1;
  Mat cols;
  vector<u64> support;
  Vec reading, rows;
  vector<pair<int,int>> pairs;

  explicit Chain(const Mat &a)
      : k(int(a.size())+1), m(a.empty() ? 0 : int(a[0].size())),
        cols(m, Vec(k)), support(m), reading(k) {
    if (m > 62 || k > 18 || k < 2)
      throw invalid_argument("unsupported dimensions");
    for (int j = 0; j < m; ++j) {
      int sum = 0;
      for (int i = 0; i < k-1; ++i)
        sum += (cols[j][i] = a[i][j]);
      cols[j].back() = mod3(-sum);
      for (int i = 0; i < k; ++i)
        if (cols[j][i])
          support[j] |= 1ull << i;
    }
  }

  int hit(int j) const {
    int val = 0;
    for (u64 s = support[j]; s; s &= s-1) {
      int i = countr_zero(s);
      val += cols[j][i] * reading[i];
    }
    return val % 3;
  }

  // Select two columns having only one new pin with nonzero coefficient.
  bool grow(int seed, bool backwards) {
    u64 seen = support[seed], full = (1ull << k)-1;
    if (popcount(seen) != 2)
      return false;
    root = seed;
    fill(reading.begin(), reading.end(), 0);
    int first = countr_zero(seen);
    reading[first] = 1;
    rows = {countr_zero(seen & (seen-1)), first};
    pairs.clear();
    u64 used = 1ull << seed;
    while (seen != full) {
      Vec pending(k, -1);
      bool ok = false;
      for (int h = 0; h < m; ++h) {
        int j = backwards ? m-1-h : h;
        u64 fresh = support[j] & ~seen;
        if (popcount(fresh) != 1)
          continue;
        int x = countr_zero(fresh), i = pending[x];
        if (i < 0) {
          pending[x] = j;
          continue;
        }
        // A nonzero digit equals its own inverse. Before this update,
        // the coordinate at x is zero. This is the update in BuildProbe.
        reading[x] = (hit(i) * cols[i][x] + hit(j) * cols[j][x]) % 3;
        pairs.emplace_back(i, j);
        rows.push_back(x);
        used |= (1ull << j) | (1ull << i);
        seen |= fresh;
        ok = true;
        break;
      }
      if (!ok)
        return false;
    }
    for (int j = 0; j < m; ++j)
      if (!(used >> j & 1) && hit(j)) {
        spare = j;
        return true;
      }
    return false;
  }

  // Check the certificate against actual columns, ignoring the masks
  // and the propagation strategy which produced the reading.
  Vec verify() const {
    auto check = [](bool ok) {
      if (!ok)
        throw logic_error("invalid staircase");
    };
    check(int(rows.size()) == k && int(pairs.size())+2 == k);
    Vec permutation = rows;
    sort(permutation.begin(), permutation.end());
    for (int i = 0; i < k; ++i)
      check(permutation[i] == i);
    auto value = [&](int j) {
      return inner_product(cols.at(j).begin(), cols.at(j).end(),
                           reading.begin(), 0) % 3;
    };
    check(!reading[rows[0]] && value(spare) && cols.at(root)[rows[1]]);
    Vec chosen = {root, spare};
    for (int h = 2; h < k; ++h) {
      int x = rows[h];
      auto [i, j] = pairs[h-2];
      check(!cols.at(root)[x]);
      int d = cols.at(i)[x] * cols.at(j)[x] % 3;
      check(d && (value(i) + d * value(j)) % 3 == 0);
      for (int p = h+1; p < k; ++p)
        check(!cols[i][rows[p]] && !cols[j][rows[p]]);
      chosen.push_back(i);
      chosen.push_back(j);
    }
    sort(chosen.begin(), chosen.end());
    check(adjacent_find(chosen.begin(), chosen.end()) == chosen.end());
    return chosen;
  }
};

int main(int argc, char **argv) {
  int limit = argc > 1 ? atoi(argv[1]) : 1200000;
  string s;
  int graphs = 0, found = 0, first = 0, longest = 0, small = 0, missed = 0;
  long long total = 0;
  while (graphs < limit && getline(cin, s)) {
    if (s.empty())
      continue;
    Tri g(s);
    Search run(g);
    ++graphs;
    bool good = false;
    int tries = 0;
    for (const auto &entry : run.sets) {
      Mat a = run.matrix(get<3>(entry));
      if (a.empty()) {
        good = true;  // A single pin suffices by leave_one.
        break;
      }
      if (a[0].size() < 2*a.size())
        continue;
      ++tries;
      Chain chain(a);
      for (int pass = 0; pass < 2 && !good; ++pass)
        for (int j = 0; j < chain.m; ++j)
          if (chain.grow(j, pass != 0)) {
            Vec chosen = chain.verify();
            // A separate algebraic check on the chosen column set, using
            // the original matrix with its original omitted row.
            if (!ryser(a, chosen))
              throw logic_error("zero doubled permanent");
            good = true;
            break;
          }
      if (good)
        break;
    }
    total += tries;
    if (good) {
      ++found;
      first += tries == 1;
      longest = max(longest, tries);
    } else {
      ++(tries ? missed : small);
      if (missed + small <= 4)
        cerr << "no_chain_seen " << s << "\n";
    }
  }
  cout << "graphs " << graphs << " found " << found << " first " << first
       << " longest " << longest << " total " << total << " small " << small
       << " missing " << missed << "\n";
}
