// Optional finite check for Curvy.PrimeOrders.Bounded. Build with C++17.
// The driver compares all six counts with the Section 2 benchmark.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

using Nat = std::uint64_t;
constexpr Nat limit = Nat{1} << 57;

// Generate powers one exponent at a time. Once base^e reaches the cutoff
// all larger bases are out. The test BEFORE multiplying prevents overflow.
std::vector<Nat> powers(unsigned min_exp) {
    std::vector<Nat> values{1};
    for (unsigned e = min_exp; e < 57; ++e) {
        for (Nat base = 2; ; ++base) {
            Nat value = 1;
            unsigned i = 0;
            while (i < e && value <= (limit - 1) / base) {
                value *= base;
                ++i;
            }
            if (i != e) break;
            values.push_back(value);
        }
    }
    std::sort(values.begin(), values.end());
    values.erase(std::unique(values.begin(), values.end()), values.end());
    return values;
}

int main() {
    const auto high = powers(4);
    const auto all = powers(3);
    // Discard impossible residues before testing exact membership.
    constexpr Nat mask = (Nat{1} << 22) - 1;
    std::vector<unsigned char> possible(mask + 1, 0);
    for (Nat w : all) possible[w & mask] = 1;
    const std::unordered_set<Nat> exact(all.begin(), all.end());
    auto contains = [&](Nat w) {
        return w < limit && possible[w & mask] && exact.count(w) != 0;
    };

    Nat pairs = 0, sums = 0, gaps = 0, primitive = 0;
    for (Nat v : high) {
        for (Nat u : high) {
            if (u > v) break;
            ++pairs;
            const bool add = contains(v + u);  // < 2^58
            const bool sub = contains(v - u);  // zero is absent
            sums += add;
            gaps += sub;
            if ((add || sub) && std::gcd(u, v) == 1) {
                std::cerr << "Primitive pair " << u << ' ' << v << '\n';
                primitive += add + sub;
            }
        }
    }
    std::cout << high.size() << ' ' << all.size() << ' ' << pairs << ' '
              << sums << ' ' << gaps << ' ' << primitive << '\n';
    return primitive ? 1 : 0;
}
