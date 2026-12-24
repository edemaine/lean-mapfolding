"""Finite experiments for Sweep.md. Run with a word, --extensions or --leaves."""

from collections import Counter
from functools import cache
from itertools import combinations
import sys


def stacks(word):
    """Generate bottom/top tunnel intervals for the first seam set to false.

    Deleting the last two walls recovers a unique predecessor. Insert them in
    every possible pair of slots, rejecting crossings on the affected pages.
    """
    def extend(tunnels, phase, pages):
        j = len(tunnels) - 1
        if j == len(word):
            yield tunnels
            return
        letter = word[j]
        ray = letter in "NS"
        low, high = tunnels[-1]
        for a, b in combinations(range(2 * len(tunnels) + 2), 2):
            # Old endpoints in [a,b-1) are inside the new seam.
            if letter == "W":
                if not a <= low < high < b - 1:
                    continue
            elif letter == "E":
                if not low < a <= b - 1 <= high:
                    continue
            elif (letter == "N") != phase:
                if a <= high:
                    continue
            elif b - 1 > low:
                continue
            if any((a <= u < b - 1) != (a <= v < b - 1) for u, v in tunnels):
                continue

            def move(u):
                return u + (a <= u) + (b - 1 <= u)

            old = tuple((move(u), move(v)) for u, v in tunnels)
            c, d = old[-1]
            new = ((c, b), (d, a)) if ray else ((c, a), (d, b))
            side = j % 2
            edges = tuple(tuple((move(u), move(v)) for u, v in page) for page in pages)
            if any((min(x, y) < u < max(x, y)) != (min(x, y) < v < max(x, y))
                   for x, y in new for u, v in edges[side]):
                continue
            links = list(edges)
            links[side] += new
            yield from extend(old + ((a, b),), phase ^ ray, links)

    yield from extend(((0, 1),), False, ((), ()))


def nesting(tunnels):
    return sum((b - a - 1) // 2 for a, b in tunnels)


def placement(word, tunnels):
    """Search all weak orders of the word points up to coordinate compression."""
    points = "*" + word + "*"
    left, right, levels = [], [], []
    direction, level = 1, 0
    for i, letter in enumerate(points[:-1]):
        if letter in "EW":
            direction *= -1
        level += direction * ((letter == "N") - (letter == "S"))
        levels.append(level)
        left.append(i + (direction < 0))
        right.append(i + (direction > 0))

    # A placement fixes the order of every live chain, outermost first.
    by_low = sorted(range(len(tunnels)), key=tunnels.__getitem__)
    predecessors = [set() for _ in points]
    for u, v in zip(left, right):
        predecessors[v].add(u)

    def slab(past):
        return [i for i in by_low if left[i] in past and right[i] not in past]

    def ends(live, endpoints, batch):
        for i, j in zip(live, live[1:]):
            if tunnels[i][1] < tunnels[j][1]:
                return False
            if endpoints[i] in batch and levels[i] != levels[j]:
                return False
        # Both incident gaps of a turn must be consecutive in this chain.
        incident = [k for k, i in enumerate(live) if endpoints[i] in batch]
        if len(batch) == 1 and len(incident) == 2:
            return incident[1] == incident[0] + 1
        return True

    def batches(past):
        rays = []
        for i, c in enumerate(points):
            if i in past or not predecessors[i] <= past:
                continue
            if c in "NS":
                rays.append(i)
            else:
                yield (i,)
        for size in range(1, len(rays) + 1):
            yield from combinations(rays, size)

    @cache
    def search(past):
        if len(past) == len(points):
            return ()
        live = slab(past)
        for batch in batches(past):
            after = past.union(batch)
            if ends(live, right, batch) and ends(slab(after), left, batch):
                rest = search(after)
                if rest is not None:
                    return (batch,) + rest
        return None

    events = search(frozenset())
    search.cache_clear()
    if events is not None:
        x = [0] * len(points)
        for t, batch in enumerate(events):
            for i in batch:
                x[i] = t
        return tuple(x)


def minimum_stacks(word):
    best = None
    candidates = []
    for tunnels in stacks(word):
        n = nesting(tunnels)
        if best is None or n < best:
            candidates.clear()
            best = n
        if n == best:
            candidates.append(tunnels)
    return candidates


def inside(tunnels, i, j):
    a, b = tunnels[i]
    low, high = tunnels[j]
    return low < a < b < high


def split_pairs(word, tunnels):
    """Count same-page ray pairs straddling both tunnels of the outer ray."""
    rays = [i for i, c in enumerate(word) if c in "NS"]
    return sum(1 for i in rays for j in rays if i % 2 == j % 2
               and any(inside(tunnels, i, j + k) and inside(tunnels, i + 1, j + 1 - k)
                       for k in (0, 1)))


def leaf_spans(word, tunnels):
    """Return canonical spans if all five conditions in PackedSpans hold."""
    from sweep import levels
    values = list(levels(word))
    leaves = [i for i, (a, b) in enumerate(tunnels) if b == a + 1]
    x = [0]
    left, right = [], []
    direction = 1
    for i, c in enumerate(word + "*"):
        width = sum(i == j or inside(tunnels, j, i) for j in leaves)
        x.append(x[-1] + direction * width)
        left.append(i + (direction < 0))
        right.append(i + (direction > 0))
        if c in "EW":
            direction *= -1

    points = "*" + word + "*"
    for i, j in combinations(range(len(tunnels)), 2):
        if inside(tunnels, j, i):
            i, j = j, i
        if inside(tunnels, i, j):
            if not x[left[j]] <= x[left[i]] < x[right[i]] <= x[right[j]]:
                return None
            for side in (left, right):
                if (points[side[i]] in "NS" and x[side[i]] == x[side[j]]
                        and values[i] != values[j]):
                    return None
        elif x[left[i]] < x[right[j]] and x[left[j]] < x[right[i]]:
            return None

    for i, c in enumerate(word):
        if c in "EW":
            inner, outer = (i, i + 1) if c == "W" else (i + 1, i)
            for j in range(len(tunnels)):
                if (inside(tunnels, inner, j) and inside(tunnels, j, outer)
                        and values[i] != values[j]):
                    return None
    base = min(x)
    return tuple(v - base for v in x)


def extensions(check_leaves=False):
    words = {"NWNENWN"}
    for _ in range(4):
        words = {w[:i] + c + w[i:] for w in words
                 for i in range(1, len(w) + 1) for c in "NSEW"}
        words = {w for w in words if w[-1] in "NS"
                 and all(pair not in w for pair in ("EE", "WW", "EW"))}
        foldable = 0
        for word in sorted(words):
            candidates = minimum_stacks(word)
            if candidates:
                foldable += 1
                if check_leaves:
                    scores = [(split_pairs(word, s), s) for s in candidates]
                    best = min(score for score, _ in scores)
                    for score, s in scores:
                        if score == best and leaf_spans(word, s) is None:
                            raise SystemExit(f"Leaf spans failed for {word} with {s}")
                elif not any(placement(word, s) for s in candidates):
                    raise SystemExit(f"No minimum stack admits a placement for {word}")
        print(len(word), len(words), foldable, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--extensions"]:
        extensions()
    elif sys.argv[1:] == ["--leaves"]:
        extensions(check_leaves=True)
    else:
        word = "NWNENWN" if len(sys.argv) == 1 else sys.argv[1].upper()
        if set(word) - set("NSEW"):
            raise SystemExit("Expected a junction word using N, S, E, W")
        print(Counter((nesting(s), placement(word, s) is not None) for s in stacks(word)))
