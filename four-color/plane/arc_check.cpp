// Test consecutive four-neighbour intervals in a stream of plantri -c5a rotations.
// Use one order (up to 31 vertices) per run. No graph generation is included.
// A positive instance is checked again on every edge. All results are exploratory.
#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Mask = std::uint32_t;
static Mask adj[32], colors[4], available;
static std::vector<int> ring[32];
static long long steps = 0, bad = 0, trials = 0;
static int n = 0;

// Take a vertex with few remaining colors. Undo all writes on failure.
static bool solve(Mask rest) {
    ++steps;
    if (!rest) return true;
    int chosen = -1, best = 5;
    unsigned opts = 0;
    for (Mask q = rest; q; q &= q - 1) {
        const int u = std::countr_zero(q);
        unsigned a = 0;
        for (int j = 0; j < 4; ++j)
            if (!(adj[u] & colors[j])) a |= 1u << j;
        const int w = std::popcount(a);
        if (!w) return false;
        if (w < best) {
            best = w;
            chosen = u;
            opts = a;
            if (best == 1) break;
        }
    }
    const Mask bit = 1u << chosen;
    for (; opts; opts &= opts - 1) {
        const int c = std::countr_zero(opts);
        colors[c] |= bit;
        if (solve(rest ^ bit)) return true;
        colors[c] ^= bit;
    }
    return false;
}

static bool abab(int v, int i) {
    ++trials;
    std::array<int, 4> x{};
    for (int j = 0; j < 4; ++j)
        x[j] = ring[v][(i + j) % ring[v].size()];
    colors[0] = 1u << v;
    colors[1] = (1u << x[0]) | (1u << x[2]);
    colors[2] = (1u << x[1]) | (1u << x[3]);
    colors[3] = 0;
    if ((adj[x[0]] & colors[1]) || (adj[x[1]] & colors[2])) return false;
    if (!solve(available & ~(colors[0] | colors[1] | colors[2]))) return false;
    Mask check = 0;
    for (int j = 0; j < 4; ++j) {
        assert(!(check & colors[j]));
        check |= colors[j];
        for (Mask q = colors[j]; q; q &= q - 1)
            assert(!(adj[std::countr_zero(q)] & colors[j]));
    }
    assert(check == available);
    assert(colors[0] & (1u << v));
    for (int j = 0; j < 4; ++j)
        assert(colors[1 + j % 2] & (1u << x[j]));
    return true;
}

int main(int argc, char** argv) {
    const int threshold = argc == 1 ? 7 : std::stoi(argv[1]);
    assert(argc <= 2 && threshold >= 6 && threshold <= 30);
    std::string line;
    long long count = 0;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        std::string row, extra;
        int k;
        if (!(in >> k >> row) || (in >> extra)) return 2;
        if (k < 6 || k > 31 || (n && n != k)) return 2;
        n = k;
        available = (1u << n) - 1;
        std::istringstream read(row);
        for (int u = 0; u < n; ++u) {
            std::string r;
            if (!std::getline(read, r, ',')) return 2;
            adj[u] = 0;
            ring[u].clear();
            for (unsigned char c : r) {
                int j = c - 'a';
                assert(j >= 0 && j < n && j != u);
                assert(!(adj[u] & (1u << j)));
                adj[u] |= 1u << j;
                ring[u].push_back(j);
            }
            assert(ring[u].size() >= 5);
        }
        if (!read.eof()) return 2;
        ++count;
        for (int v = 0; v < n; ++v) {
            int len = static_cast<int>(ring[v].size());
            for (int j = 0; j < len; ++j) {
                const int u = ring[v][j];
                assert(adj[u] & (1u << v));
                assert(adj[u] & (1u << ring[v][(j + 1) % len]));
            }
            if (len < threshold) continue;
            for (int j = 0; j < len; ++j) {
                if (abab(v, j)) continue;
                if (++bad <= 2)
                    std::cout << "miss " << v << " at " << j << " " << count
                              << " in " << line << std::endl;
            }
        }
    }
    if (!std::cin.eof() || count == 0) return 2;
    std::cout << "misses " << bad << " tested " << n << " " << count
              << " " << trials << " " << steps << std::endl;
}
