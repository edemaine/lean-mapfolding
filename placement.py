"""Finite experiments for Sweep.md. Run with a word, --extensions, --leaves or --cuts."""

from collections import Counter, deque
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


def splits(word, tunnels):
    """Yield same-page ray pairs straddling both tunnels of the outer ray."""
    rays = [i for i, c in enumerate(word) if c in "NS"]
    for i in rays:
        for j in rays:
            if i % 2 == j % 2 and any(
                    inside(tunnels, i, j + k) and inside(tunnels, i + 1, j + 1 - k)
                    for k in (0, 1)):
                yield i, j


def split_pairs(word, tunnels):
    return sum(1 for _ in splits(word, tunnels))


def exchange(tunnels, cuts):
    """Swap [a,b) with [b,c), as in StackExchange.lean."""
    a, b, c = cuts

    def move(x):
        return x + (c - b if a <= x < b else a - b if b <= x < c else 0)

    return tuple((move(x), move(y)) for x, y in tunnels)


def cut_moves(word, tunnels):
    """Yield (cuts, guaranteed split decrease) for reorders and ray bundles."""
    size = 2 * len(tunnels)
    # The face of a slot is the bit set of links enclosing it. Equal faces
    # at both ends mean that the intervening block is closed on that page.
    pages = [[], [], list(tunnels)]
    rays = []
    for i, letter in enumerate(word):
        ray = letter in "NS"
        if ray:
            rays.append(i)
        other = tunnels[i + 1][::-1] if ray else tunnels[i + 1]
        pages[i % 2].extend(zip(tunnels[i], other))
    faces = []
    for links in pages:
        slots = [0] * (size + 1)
        for k, (x, y) in enumerate(links):
            for p in range(min(x, y) + 1, max(x, y) + 1):
                slots[p] |= 1 << k
        faces.append(slots)

    seam = faces[2]
    groups = {}
    for i, face in enumerate(seam):
        groups.setdefault(face, []).append(i)
    for a, b in combinations(range(size + 1), 2):
        changed = seam[a] ^ seam[b]
        if not changed:
            continue
        # Pair the lost containers with the gained ones. Each pair must
        # be the ends of a ray, and all these rays must use the same page.
        first = (changed & -changed).bit_length() - 1
        page = first % 2
        if faces[page][a] != faces[page][b]:
            continue
        count = 0
        while changed:
            j = (changed & -changed).bit_length() - 1
            pair = 3 << j
            if (j % 2 != page or j not in rays or changed & pair != pair
                    or (seam[a] & pair).bit_count() != 1):
                break
            count += 1
            changed ^= pair
        if changed:
            continue
        opposite = faces[1 - page]
        for anchor in (a, b):
            for p in groups[seam[anchor]]:
                if a <= p <= b or opposite[p] != opposite[anchor]:
                    continue
                left, right = sorted((p, anchor))
                gain = 0
                for i in rays:
                    x, y = tunnels[i][0], tunnels[i + 1][0]
                    if (left <= x < right) != (left <= y < right):
                        # Bundle.uniform proves that the first ray suffices.
                        crosses = inside(tunnels, i, first) != inside(tunnels, i + 1, first)
                        gain += count if crosses else -count
                yield tuple(sorted((a, b, p))), gain

    # A reorder can expose a new cut without changing any containment.
    for group in groups.values():
        for a, b, c in combinations(group, 3):
            if all(f[a] == f[b] or f[b] == f[c] for f in faces[:2]):
                yield (a, b, c), 0


def improving_path(word, tunnels):
    """Look for a strict cut after zero or more neutral moves."""
    queue = deque([(tunnels, ())])
    seen = {tunnels}
    while queue:
        current, path = queue.popleft()
        for cuts, gain in cut_moves(word, current):
            if gain > 0:
                return path + (cuts,)
            if gain == 0:
                moved = exchange(current, cuts)
                if moved not in seen:
                    seen.add(moved)
                    queue.append((moved, path + (cuts,)))
    return None


def profile_obstruction(word, tunnels):
    """Return a failed test from Packed.spans_iff_cuts, or None on success."""
    from sweep import levels
    values = list(levels(word))
    leaves = [i for i, (lo, hi) in enumerate(tunnels) if hi == lo + 1]
    bits = [0]
    left, right = [], []
    forward = True
    for i, c in enumerate(word + "*"):
        mask = sum(1 << j for j in leaves if j == i or inside(tunnels, j, i))
        bits.append(bits[-1] ^ mask)
        left.append(i if forward else i + 1)
        right.append(i + 1 if forward else i)
        if c in "EW":
            forward = not forward
    # Normalize each bit to zero at the left end of its own leaf.
    base = sum(bits[left[j]] & (1 << j) for j in leaves)
    cuts = [v ^ base for v in bits]
    for g, (l, r) in enumerate(zip(left, right)):
        if cuts[l] & ~cuts[r]:
            return "direction", g
    for p, q in combinations(range(len(cuts)), 2):
        if cuts[p] & ~cuts[q] and cuts[q] & ~cuts[p]:
            return "incomparable", p, q
    for i in range(len(word)):
        for a, b in ((i, i + 1), (i + 1, i)):
            for g in range(len(tunnels)):
                if (inside(tunnels, a, g) and not inside(tunnels, b, g)
                        and values[a] != values[g]):
                    return "level", a, b, g
    return None


def residual_obstruction(word, tunnels):
    """Return a witness against Packed.Residual, independently of the walk."""
    from sweep import levels
    values = list(levels(word))
    for g in range(len(tunnels)):
        for page in (0, 1):
            j = g if g % 2 == page else g - 1
            paired = 0 <= j < len(word) and word[j] in "NS"
            outlets = []
            for i in range(page, len(word), 2):
                left, right = inside(tunnels, i, g), inside(tunnels, i + 1, g)
                if left != right:
                    outlets.append(i if left else i + 1)
            for a in outlets:
                for b in outlets:
                    if a != b and not inside(tunnels, a, b) and not inside(tunnels, b, a):
                        if not paired:
                            return "unpaired", g, page, a, b
                        break
                else:
                    if values[a] != values[g]:
                        return "level", g, page, a
    return None


def split_fork(word, tunnels):
    """Find two incomparable rays split across the same enclosing ray."""
    pairs = set(splits(word, tunnels))
    for j in sorted({j for _, j in pairs}):
        for i, k in combinations(sorted(i for i, r in pairs if r == j), 2):
            if (i, k) not in pairs and (k, i) not in pairs:
                return i, k, j
    return None


def split_level_obstruction(word, tunnels):
    """Return a split pair and the nested columns with unequal levels."""
    from sweep import levels
    values = list(levels(word))
    for i, j in splits(word, tunnels):
        for a in (i, i + 1):
            for g in (j, j + 1):
                if inside(tunnels, a, g) and values[a] != values[g]:
                    return i, j, a, g
    return None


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


def extensions(check_leaves=False, check_cuts=False):
    words = {"NWNENWN"}
    for _ in range(4):
        words = {w[:i] + c + w[i:] for w in words
                 for i in range(1, len(w) + 1) for c in "NSEW"}
        words = {w for w in words if w[-1] in "NS"
                 and all(pair not in w for pair in ("EE", "WW", "EW"))}
        foldable = 0
        paths = Counter()
        for word in sorted(words):
            candidates = minimum_stacks(word)
            if candidates:
                foldable += 1
                if check_cuts:
                    for s in candidates:
                        failure = profile_obstruction(word, s)
                        residual = residual_obstruction(word, s)
                        if residual is not None:
                            raise SystemExit(f"Residual failure {residual} for {word} with {s}")
                        if (failure is None) != (split_fork(word, s) is None):
                            raise SystemExit(f"Fork disagreement for {word} with {s}")
                        if failure is None and split_level_obstruction(word, s) is not None:
                            raise SystemExit(f"Split level disagreement for {word} with {s}")
                        if (failure is None) != (leaf_spans(word, s) is not None):
                            raise SystemExit(f"Profile disagreement for {word} with {s}")
                        if failure is not None:
                            path = improving_path(word, s)
                            if path is None:
                                raise SystemExit(f"No improving cut for {word} with {s}")
                            paths[len(path)] += 1
                elif check_leaves:
                    scores = [(split_pairs(word, s), s) for s in candidates]
                    best = min(score for score, _ in scores)
                    for score, s in scores:
                        if score == best and leaf_spans(word, s) is None:
                            raise SystemExit(f"Leaf spans failed for {word} with {s}")
                elif not any(placement(word, s) for s in candidates):
                    raise SystemExit(f"No minimum stack admits a placement for {word}")
        summary = [len(word), len(words), foldable]
        if check_cuts:
            summary.append(dict(paths))
        print(*summary, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--extensions"]:
        extensions()
    elif sys.argv[1:] == ["--leaves"]:
        extensions(check_leaves=True)
    elif sys.argv[1:] == ["--cuts"]:
        extensions(check_cuts=True)
    else:
        word = "NWNENWN" if len(sys.argv) == 1 else sys.argv[1].upper()
        if set(word) - set("NSEW"):
            raise SystemExit("Expected a junction word using N, S, E, W")
        print(Counter((nesting(s), placement(word, s) is not None) for s in stacks(word)))
