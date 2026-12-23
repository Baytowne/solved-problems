// The exact worst number of swaps for each network in a file.
//
// After some comparisons, all that matters is what is known about the order of the items now on the wires.
// Many inputs lead to the same knowledge, so for each case we keep only the largest number of swaps so far.
// Every comparison not already decided is followed both ways. A case is dropped only if it cannot reach the
// target even when every remaining comparison swaps.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
typedef array<uint16_t, 16> Order;  // o[i] has bit j set if wire j is known to hold a larger item than wire i
struct Hash {
    size_t operator()(const Order& o) const {
        uint64_t h = 1469598103934665603ull;
        for (int i = 0; i < 16; i += 4) {
            uint64_t w = o[i] | (uint64_t)o[i + 1] << 16 | (uint64_t)o[i + 2] << 32 | (uint64_t)o[i + 3] << 48;
            h = (h ^ w) * 0x9E3779B97F4A7C15ull;
            h ^= h >> 29;
        }
        return h;
    }
};
int n;
Order learn(Order o, int a, int b) {  // wire a holds the smaller item
    uint16_t above = o[b] | 1u << b;
    for (int i = 0; i < n; i++)
        if (i == a || (o[i] >> a & 1)) o[i] |= above;
    return o;
}
Order exchange(Order o, int a, int b) {
    swap(o[a], o[b]);
    for (int i = 0; i < n; i++)
        if ((o[i] >> a & 1) != (o[i] >> b & 1)) o[i] ^= 1u << a | 1u << b;
    return o;
}
int most(const vector<pair<int, int>>& net, int target) {  // the most swaps if at least target, else -1
    unordered_map<Order, int, Hash> now, next;
    now[Order{}] = 0;
    int left = net.size();
    for (auto [a, b] : net) {
        left--;
        next.clear();
        auto keep = [&](const Order& o, int s) {
            if (s + left < target) return;
            int& best = next.emplace(o, s).first->second;
            best = max(best, s);
        };
        for (auto& [o, s] : now) {
            bool less = o[a] >> b & 1, more = o[b] >> a & 1;
            if (!more) keep(less ? o : learn(o, a, b), s);
            if (!less) keep(exchange(more ? o : learn(o, b, a), a, b), s + 1);
        }
        swap(now, next);
    }
    int best = -1;
    for (auto& e : now) best = max(best, e.second);
    return best;
}
int main(int argc, char** argv) {
    FILE* f = argc > 1 ? fopen(argv[1], "r") : nullptr;
    if (!f) return fprintf(stderr, "usage: worst_case networks.txt\n"), 2;
    int claim, m, bad = 0;
    while (fscanf(f, "%d %d %d", &n, &claim, &m) == 3) {
        if (n < 2 || n > 16) return 2;
        vector<pair<int, int>> net(m);
        for (auto& c : net)
            if (fscanf(f, "%d %d", &c.first, &c.second) != 2 || c.first < 0 || c.first >= c.second || c.second >= n) return 2;
        for (int i = 0, x; i < n; i++)
            if (fscanf(f, "%d", &x) != 1) return 2;
        int above = most(net, claim + 1), worst = above >= 0 ? above : most(net, claim);
        bool ok = worst == claim;
        bad |= !ok;
        printf("%d items, %d comparisons: ", n, m);
        if (ok) printf("worst case %d swaps, exactly as claimed\n", worst);
        else if (above >= 0) printf("WRONG, %d swaps can happen\n", worst);
        else printf("WRONG, fewer than %d swaps\n", claim);
    }
    return bad;
}
