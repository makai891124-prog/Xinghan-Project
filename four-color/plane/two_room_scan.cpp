// Read plantri -c5a output.  Auxiliary finite check.  No Lean file imports it.
// C++20, one input size per run. Use two_room_scan.cpp --help for filters.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Bits = uint64_t;
using Count = uint64_t;
constexpr int limit = 52;
Bits bit(int i) { return Bits{1} << i; }
int take(Bits& b) {
    int i = countr_zero(b);
    b &= b-1;
    return i;
}

struct Rotation {
    int n;
    Bits all;
    array<Bits,limit> adj;
    array<vector<int>,limit> around;
    int deg(int i) const { return popcount(adj[i]); }

    void read(int size, const string& s) {
        if (size < 6 || size > limit) throw runtime_error("size");
        n = size;
        all = bit(n)-1;
        adj.fill(0);
        for (auto& row : around) row.clear();
        int i = 0;
        for (unsigned char c : s) {
            if (c == ',') {
                ++i;
                continue;
            }
            // plantri 5.8 ascii is byte 'a'+index, even beyond z.
            // Also accept A-Z for 26..51 in hand-copied examples.
            int j = c >= 'A' && c <= 'Z' ? c-'A'+26 : c-'a';
            if (i >= n || j < 0 || j >= n || i == j || (adj[i] & bit(j)))
                throw runtime_error("invalid row");
            adj[i] |= bit(j);
            around[i].push_back(j);
        }
        if (i != n-1) throw runtime_error("rows");
        int total = 0;
        for (int u=0; u<n; ++u) {
            int d = deg(u);
            if (d < 5) throw runtime_error("expected minimum degree five");
            total += d;
            for (int r=0; r<d; ++r) {
                int v = around[u][r], w = around[u][(r+1)%d];
                if (!(adj[v]&bit(u)) || !(adj[v]&bit(w)))
                    throw runtime_error("invalid rotation");
            }
        }
        if (total != 6*n-12) throw runtime_error("edge count");
    }

    // Look only for explicit witnesses. No test for 5-connectivity here.
    bool separates(Bits cut) const {
        Bits kept = all ^ cut, seen = 0, front = kept & -kept;
        while (front) {
            int i = take(front);
            seen |= bit(i);
            front |= adj[i] & kept & ~seen;
        }
        return popcount(seen) >= 2 && popcount(kept^seen) >= 2;
    }
    bool find_cycle(int root, int last, int k, Bits used) const {
        if (k == 5) return (adj[last]&bit(root)) && separates(used);
        Bits next = adj[last] & ~used & ~(bit(root+1)-1);
        while (next) {
            int j = take(next);
            if (find_cycle(root,j,k+1,used|bit(j))) return true;
        }
        return false;
    }
    bool separator() const {
        for (int i=0; i<n; ++i)
            if (find_cycle(i,i,1,bit(i))) return true;
        return false;
    }
};

struct Search {
    const Rotation& g;
    array<Bits,4> ink{};

    bool paint(Bits todo) {
        if (!todo) return true;
        int score=-1, site=-1, mask=0;
        Bits scan = todo;
        while (scan) {
            int i = take(scan);
            Bits v = g.adj[i];
            unsigned allowed = 0;
            for (int j=0; j<4; ++j)
                if (!(ink[j]&v)) allowed |= 1u << j;
            if (!allowed) return false;
            int s = (4-popcount(allowed))*4096 + popcount(v&~todo)*64 + g.deg(i);
            if (score < s) {
                score=s;
                site=i;
                mask=static_cast<int>(allowed);
            }
        }
        Bits here = bit(site);
        for (int j=0; j<4; ++j) if (mask & (1<<j)) {
            ink[j] |= here;
            if (paint(todo^here)) return true;
            ink[j] ^= here;
            // The two unnamed colours are interchangeable before their first use.
            if (j==2 && !ink[2] && !ink[3]) break;
        }
        return false;
    }

    bool check(int x, int y) const {
        Bits union_set = 0;
        if ((g.adj[y] & ~bit(x)) & (ink[2]|ink[3])) return false;
        for (Bits b : ink) {
            if (b & union_set) return false;
            union_set |= b;
            Bits rest = b;
            while (rest) if (g.adj[take(rest)] & b) return false;
        }
        return union_set == (g.all ^ bit(x) ^ bit(y));
    }

    bool room(int x, int y) {
        const auto& row = g.around[y];
        int k = static_cast<int>(find(row.begin(),row.end(),x)-row.begin());
        ink.fill(0);
        for (int j=1; j<g.deg(y); ++j) {
            int v = row[(k+j)%g.deg(y)];
            if (g.adj[v] & ink[(j-1)%2]) return false;
            ink[(j-1)%2] |= bit(v);
        }
        if (!paint(g.all ^ g.adj[y] ^ bit(y))) return false;
        if (!check(x,y)) throw runtime_error("incorrect witness");
        return true;
    }
};

// full tests all directed edges from vertices of degree five.
// five tests just the directed edges of type 5 -> 5.
// six tests 5 -> 6 only from a centre with no degree-five neighbour.
int main(int argc, char** argv) {
    string mode = argc==2 ? argv[1] : "full";
    if (mode!="five" && mode!="six" && mode!="full") {
        cout << "usage: two_room_scan [full|five|six] < plantri-ascii\n";
        return mode=="--help" ? 0 : 1;
    }
    Rotation g;
    Search search{g};
    Count graphs=0, centres=0, tested=0, failed=0, spared=0, empty=0;
    Count bydegree[limit+1]{}, failure[limit+1]{};
    int n, first=0;
    string row;
    while (cin >> n >> row) {
        if (first && first!=n) throw runtime_error("mixed orders");
        first=n;
        g.read(n,row);
        int cut=-1;
        for (int x=0; x<n; ++x) if (g.deg(x)==5) {
            bool near=false;
            for (int y:g.around[x]) if (g.deg(y)==5) near=true;
            int good=0, tries=0;
            for (int y:g.around[x]) {
                int d=g.deg(y);
                if (mode=="five" && d!=5) continue;
                if (mode=="six" && (d!=6 || near)) continue;
                ++tested; ++bydegree[d]; ++tries;
                if (search.room(x,y)) { ++good; continue; }
                ++failed; ++failure[d];
                if (cut<0) cut=g.separator();
                if (cut) ++spared;
                if ((failed==1 || (!cut && failed-spared<=2))) {
                    string data=row;
                    for (char& c:data) if (static_cast<unsigned char>(c)>122)
                        c=static_cast<char>(static_cast<unsigned char>(c)-123+'A');
                    cout<<"miss "<<n<<" "<<graphs<<" "<<x<<" "<<y
                        <<" sep="<<cut<<" "<<data<<"\n";
                }
            }
            if (tries) {
                ++centres;
                if (!good && ++empty==1)
                    cout<<"none among tested neighbours "<<n<<" "<<graphs<<" "<<x<<"\n";
            }
        }
        ++graphs;
    }
    for (int d=5; d<=limit; ++d) if (bydegree[d])
        cout<<"degree "<<d<<" missed "<<failure[d]<<" of "<<bydegree[d]<<"\n";
    cout<<"stats "<<mode<<" n="<<first<<" graphs="<<graphs<<" centres="<<centres
        <<" edges="<<tested<<" missed="<<failed<<" with_separator="<<spared
        <<" unfixed="<<failed-spared<<" empty="<<empty<<endl;
}
