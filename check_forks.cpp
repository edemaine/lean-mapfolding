// Exhaustive check of the stronger conjecture in PackedTerminalFork.lean.
// Build with g++ -O3 -std=c++17. Supply an upper length or --words on stdin.
// Optional --cuts tests whether a minimum-split stack can span every junction.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>

namespace {
constexpr int maxLength = 30;
using Mask = std::uint32_t;
using Slots = std::array<Mask, 2 * maxLength + 3>;
bool ray(char c) { return c == 'N' || c == 'S'; }

struct Order {
    int low[maxLength + 1], high[maxLength + 1];

    bool inside(int x, int y) const {
        return low[y] < low[x] && high[x] < high[y];
    }
    // Caller checks ray type and page.
    bool split(int i, int j) const {
        return (inside(i, j) && inside(i + 1, j + 1)) ||
               (inside(i + 1, j) && inside(i, j + 1));
    }
};

void mark(Slots &faces, int x, int y, int index) {
    for (int s = std::min(x, y) + 1; s <= std::max(x, y); ++s)
        faces[s] |= Mask{1} << index;
}

struct Search {
    const std::string &word;
    bool checkCuts;
    static constexpr int impossible = std::numeric_limits<int>::max();
    int best = impossible;
    bool failed = false;
    Order witness{};

    bool fork(const Order &t) const {
        int n = static_cast<int>(word.size());
        for (int j = 0; j < n; ++j) if (ray(word[j]))
            for (int i = j % 2; i < n; i += 2) if (ray(word[i]) && t.split(i, j))
                for (int k = i + 2; k < n; k += 2)
                    if (ray(word[k]) && t.split(k, j) && !t.split(i, k) && !t.split(k, i))
                        return true;
        return false;
    }

    bool allSpanned(const Order &t) const {
        Mask covered = 0;
        int n = static_cast<int>(word.size());
        for (int i = 0; i < n; ++i) if (ray(word[i]))
            for (int j = i + 2; j < n; j += 2)
                if (ray(word[j]) && (t.split(i, j) || t.split(j, i)))
                    covered |= (Mask{1} << (j + 1)) - (Mask{1} << i);
        return covered == (Mask{1} << n) - 1;
    }

    void visit(const Order &t, int j, bool phase, int splits) {
        // Insertion preserves every comparison of old walls. Keep ties
        // until one failing witness is known at the current minimum.
        if (splits > best || (splits == best && failed) || best == 0) return;
        if (j == static_cast<int>(word.size())) {
            best = splits;
            failed = checkCuts ? allSpanned(t) : (splits >= 2 && fork(t));
            if (failed) witness = t;
            return;
        }

        // Slot s precedes old wall s. On each page a bit records which
        // side of a chord the slot is on. The two walls of j are free on
        // the current row page, so either adjacent slot gives their face.
        Slots seam{}, page{};
        for (int i = 0; i <= j; ++i) mark(seam, t.low[i], t.high[i], i);
        for (int i = j % 2; i < j; i += 2) {
            bool r = ray(word[i]);
            mark(page, t.low[i], r ? t.high[i+1] : t.low[i+1], i);
            mark(page, t.high[i], r ? t.low[i+1] : t.high[i+1], i+1);
        }

        int lo = t.low[j], hi = t.high[j], end = 2 * (j + 1);
        int amin = 0, amax = end, bmin = 0, bmax = end;
        char c = word[j];
        bool r = ray(c);
        if (c == 'E') { amin = lo + 1; bmax = hi; }
        else if (c == 'W') { amax = lo; bmin = hi + 1; }
        else if ((c == 'N') != phase) amin = hi + 1;
        else bmax = lo;

        for (int a = amin; a <= std::min(amax, bmax); ++a) {
            if (page[a] != page[r ? hi : lo]) continue;
            for (int b = std::max(a, bmin); b <= bmax; ++b) {
                if (page[b] != page[r ? lo : hi] || seam[a] != seam[b]) continue;
                auto move = [=](int x) { return x + (a <= x) + (b <= x); };
                Order u{};
                for (int i = 0; i <= j; ++i) {
                    u.low[i] = move(t.low[i]);
                    u.high[i] = move(t.high[i]);
                }
                u.low[j+1] = a;
                u.high[j+1] = b + 1;
                int cost = splits;
                if (r) for (int i = j % 2; i < j; i += 2)
                    if (ray(word[i])) cost += u.split(i, j) + u.split(j, i);
                visit(u, j + 1, phase != r, cost);
            }
        }
    }

    void run() {
        Order t{};
        t.high[0] = 1;
        visit(t, 0, false, 0);
    }
};

std::uint64_t tested = 0, foldable = 0, failures = 0;
void check(const std::string &w, bool verbose, bool checkCuts) {
    Search search{w, checkCuts};
    search.run();
    bool found = search.best != Search::impossible;
    ++tested;
    foldable += found;
    failures += search.failed;
    if (verbose || search.failed) {
        std::cout << w << ' ' << (found ? search.best : -1) << ' ' << search.failed;
        if (search.failed)
            for (std::size_t i = 0; i <= w.size(); ++i)
                std::cout << ' ' << search.witness.low[i] << ',' << search.witness.high[i];
        std::cout << '\n';
    }
}

void extend(std::string &w, int n, bool checkCuts) {
    if (static_cast<int>(w.size()) == n) {
        if (ray(w.back())) check(w, false, checkCuts);
        return;
    }
    for (char c : {'N', 'S', 'E', 'W'}) {
        if (w.back() == 'E' && !ray(c)) continue;
        if (w.back() == 'W' && c == 'W') continue;
        w.push_back(c);
        extend(w, n, checkCuts);
        w.pop_back();
    }
}
} // namespace

int main(int argc, char **argv) {
    bool checkCuts = argc == 3 && std::string(argv[2]) == "--cuts";
    if (argc != 2 && !checkCuts) return 2;
    std::string mode = argv[1];
    if (mode == "--words") {
        std::string w;
        while (std::cin >> w) {
            if (w.size() > maxLength || w.find_first_not_of("NSEW") != std::string::npos)
                return 2;
            check(w, true, checkCuts);
        }
    } else {
        if (mode.empty() || mode.size() > 2 || mode.find_first_not_of("0123456789") != std::string::npos)
            return 2;
        int limit = std::stoi(mode);
        if (limit < 3 || limit > maxLength) return 2;
        std::string w = "N";
        std::cout << "through words foldable failures\n";
        for (int n = 3; n <= limit; ++n) {
            extend(w, n, checkCuts);
            std::cout << n << ' ' << tested << ' ' << foldable << ' ' << failures << std::endl;
        }
    }
    return failures != 0;
}
