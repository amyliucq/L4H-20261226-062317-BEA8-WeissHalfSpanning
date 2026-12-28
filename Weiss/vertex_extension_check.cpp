#include <algorithm>
#include <array>
#include <set>
#include <cassert>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
constexpr Edge seed[] = {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},
                         {1,4},{2,5},{6,0},{6,1},{6,3},{6,4}};

// Read the full edge mask directly; this does not use the component-weight formula.
unsigned connectedCount(int n, const std::vector<Edge>& edges) {
    unsigned count = 0;
    for (unsigned mask = 0; mask < (1u << edges.size()); ++mask) {
        std::array<int, 9> parent{};
        for (int i = 0; i < n; ++i) parent[i] = i;
        auto root = [&parent](int x) {
            while (parent[x] != x) x = parent[x];
            return x;
        };
        int components = n;
        for (unsigned i = 0; i < edges.size(); ++i) {
            if (!(mask & (1u << i))) continue;
            auto [a,b] = edges[i];
            a = root(a); b = root(b);
            if (a != b) { parent[a] = b; --components; }
        }
        count += components == 1;
    }
    return count;
}

// Group disconnected spanning subgraphs by the component containing the
// least vertex. Once that component is specified, complement edges are free.
unsigned subsetCount(int n, const std::vector<Edge>& edges) {
    std::array<unsigned, 512> ec{}, connected{}, nbr{};
    for (auto [a,b] : edges) { nbr[a] |= 1u << b; nbr[b] |= 1u << a; }
    for (unsigned s = 1; s < (1u << n); ++s) {
        const unsigned v = s & -s, t = s ^ v;
        ec[s] = ec[t] + __builtin_popcount(nbr[__builtin_ctz(v)] & t);
        unsigned count = 1u << ec[s];
        for (unsigned q = t;; q = (q - 1) & t) {
            if (q != t) count -= connected[q | v] << ec[t ^ q];
            if (!q) break;
        }
        connected[s] = count;
    }
    return connected[(1u << n) - 1];
}

unsigned canonical8(const std::vector<Edge>& edges) {
    std::array<unsigned, 8> nbr{};
    for (auto [a,b] : edges) { nbr[a] |= 1u << b; nbr[b] |= 1u << a; }
    std::array<int, 8> p{0,1,2,3,4,5,6,7};
    unsigned best = 1u << 28;
    do {
        unsigned mask = 0;
        for (int i = 0; i < 8; ++i)
            for (int j = i+1; j < 8; ++j)
                mask = (mask << 1) | ((nbr[p[i]] >> p[j]) & 1u);
        best = std::min(best, mask);
    } while (std::next_permutation(p.begin(),p.end()));
    return best;
}

void scanOldEdits(const std::vector<Edge>& base) {
    std::vector<Edge> pairs;
    std::set<Edge> old;
    for (auto [a,b] : base) old.emplace(std::min(a,b),std::max(a,b));
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j) pairs.emplace_back(i,j);
    std::array<unsigned,3> cases{}, hits{};
    std::array<unsigned,3> hitRemoved{};
    std::set<unsigned> classes;
    for (unsigned i = 0; i < pairs.size(); ++i) {
        for (unsigned j = i; j < pairs.size(); ++j) {
            const unsigned r = i == j ? 1 : 2;
            auto toggled = old;
            auto flip = [&toggled](Edge e) { if (!toggled.erase(e)) toggled.insert(e); };
            flip(pairs[i]); if (i != j) flip(pairs[j]);
            for (unsigned s = 0; s < 128; ++s) {
                std::vector<Edge> e(toggled.begin(),toggled.end());
                for (int v = 0; v < 7; ++v) if (s & (1u << v)) e.emplace_back(v,7);
                ++cases[r];
                const unsigned total = 1u << e.size();
                const unsigned count = subsetCount(8,e);
                if (count * 2 != total) continue;
                assert(connectedCount(8,e) == count);
                ++hits[r];
                const unsigned removed = old.count(pairs[i]) + (i != j && old.count(pairs[j]));
                ++hitRemoved[removed];
                const auto c = canonical8(e);
                if (classes.insert(c).second) {
                    std::cout << "representative " << c << " edits " << pairs[i].first << pairs[i].second;
                    if (i != j) std::cout << ' ' << pairs[j].first << pairs[j].second;
                    std::cout << " neighbor_mask " << s << " count " << count << '/' << total << '\n';
                }
            }
        }
    }
    std::cout << "one_flip " << cases[1] << ' ' << hits[1] << '\n';
    std::cout << "two_flips " << cases[2] << ' ' << hits[2] << '\n';
    std::cout << "two_flip_hits_by_removals " << hitRemoved[0] << ' ' << hitRemoved[1] << ' ' << hitRemoved[2] << '\n';
    std::cout << "isomorphism_classes " << classes.size() << '\n';
    assert(cases[1] == 2688 && hits[1] == 0);
    assert(cases[2] == 26880 && hits[2] == 32);
}

// Independent census on old masks: union-find records the exact partition,
// without using the induced-subset recursion.
std::map<unsigned,unsigned> oldPartitions(int n, const std::vector<Edge>& e) {
    std::map<unsigned,unsigned> counts;
    for (unsigned mask = 0; mask < (1u << e.size()); ++mask) {
        std::array<unsigned,8> p{}, block{};
        for (int v = 0; v < n; ++v) p[v] = v;
        auto root = [&p](unsigned v) { while (p[v] != v) v = p[v]; return v; };
        for (unsigned i = 0; i < e.size(); ++i) if (mask & (1u << i)) {
            auto [u,v] = e[i];
            p[root(u)] = root(v);
        }
        for (int v = 0; v < n; ++v) block[root(v)] |= 1u << v;
        unsigned key = 0;
        for (int v = 0; v < n; ++v) {
            const unsigned representative = __builtin_ctz(block[root(v)]);
            key |= representative << (3*v);
        }
        ++counts[key];
    }
    return counts;
}

std::array<unsigned,256> extensionCounts(int n, const std::vector<Edge>& e) {
    std::array<unsigned,256> counts{};
    unsigned raw = 0;
    for (auto [key,multiplicity] : oldPartitions(n,e)) {
        raw += multiplicity;
        std::array<unsigned,8> block{};
        for (int v = 0; v < n; ++v) block[(key >> (3*v)) & 7] |= 1u << v;
        std::vector<unsigned> parts;
        for (unsigned b : block) if (b) parts.push_back(b);
        for (unsigned s = 0; s < (1u << n); ++s) {
            unsigned product = multiplicity;
            for (unsigned b : parts) {
                unsigned k = __builtin_popcount(b & s);
                if (!k) { product = 0; break; }
                product *= (1u << k) - 1;
            }
            counts[s] += product;
        }
    }
    assert(raw == (1u << e.size()));
    return counts;
}

// Pin the order-eight representative from the previous scan in seed labels.
void scanNine(const std::vector<Edge>& seed7) {
    std::set<Edge> base;
    for (auto [a,b] : seed7) base.emplace(std::min(a,b),std::max(a,b));
    assert(base.erase({0,2}) == 1);
    base.insert({0,5});
    for (int v : {0,1,2}) base.emplace(v,7);
    assert(base.size() == 16);
    assert(connectedCount(8,{base.begin(),base.end()}) == 32768);
    std::vector<Edge> pairs;
    for (int i = 0; i < 8; ++i)
        for (int j = i+1; j < 8; ++j) pairs.emplace_back(i,j);
    std::array<unsigned,3> cases{}, hits{};
    std::array<int,3> closestBelow{}, closestAbove{};
    closestBelow.fill(-(1<<30)); closestAbove.fill(1<<30);
    auto scan = [&](int r, int i, int j) {
        auto edited = base;
        auto flip = [&edited](Edge e) { if (!edited.erase(e)) edited.insert(e); };
        if (r) flip(pairs[i]);
        if (r == 2) flip(pairs[j]);
        const std::vector<Edge> old(edited.begin(),edited.end());
        const auto independent = extensionCounts(8,old);
        for (unsigned s = 0; s < 256; ++s) {
            std::vector<Edge> e(edited.begin(),edited.end());
            for (int v = 0; v < 8; ++v) if (s & (1u << v)) e.emplace_back(v,8);
            ++cases[r];
            const unsigned count = subsetCount(9,e);
            assert(count == independent[s]);
            const unsigned total = 1u << e.size();
            const int delta = int(count) - int(total/2);
            if (delta < 0) closestBelow[r] = std::max(closestBelow[r],delta);
            if (delta > 0) closestAbove[r] = std::min(closestAbove[r],delta);
            if (delta != 0) continue;
            assert(connectedCount(9,e) == count);
            ++hits[r];
            std::cout << "nine_hit " << r << ' ' << i << ' ' << j << ' ' << s
                      << " count " << count << '/' << total << " edges";
            for (auto [a,b] : e) std::cout << ' ' << a << b;
            std::cout << '\n';
        }
    };
    scan(0,-1,-1);
    for (int i = 0; i < 28; ++i) {
        scan(1,i,-1);
        for (int j = i+1; j < 28; ++j) scan(2,i,j);
    }
    assert((cases == std::array<unsigned,3>{256,7168,96768}));
    for (int r = 0; r < 3; ++r)
        std::cout << "nine_scan " << r << ' ' << cases[r] << ' ' << hits[r]
                  << " nearest " << closestBelow[r] << ' ' << closestAbove[r] << '\n';
}

int main(int argc, char**) {
    const std::vector<Edge> base(std::begin(seed), std::end(seed));
    if (argc > 1) { scanNine(base); return 0; }
    const int half = 1 << (base.size() - 1);
    assert(connectedCount(7, base) == unsigned(half));
    std::array<int, 8> cases{}, lower{}, upper{}, hits{};
    lower.fill(1 << 30); upper.fill(-(1 << 30));
    unsigned long long raw = 0;
    for (unsigned s = 0; s < 128; ++s) {
        auto e = base;
        for (int v = 0; v < 7; ++v)
            if (s & (1u << v)) e.emplace_back(v, 7);
        unsigned d = e.size() - base.size();
        int total = 1 << e.size();
        int delta = int(connectedCount(8, e)) - total / 2;
        raw += total;
        ++cases[d];
        hits[d] += delta == 0;
        if (delta < lower[d]) lower[d] = delta;
        if (delta > upper[d]) upper[d] = delta;
    }
    std::cout << "degree cases min_delta max_delta hits\n";
    for (unsigned d = 0; d < 8; ++d)
        std::cout << d << ' ' << cases[d] << ' ' << lower[d] << ' '
                  << upper[d] << ' ' << hits[d] << '\n';
    std::cout << "raw_masks " << raw << '\n';
    assert(raw == 17915904);
    for (auto count : hits) assert(count == 0);
    scanOldEdits(base);
}
