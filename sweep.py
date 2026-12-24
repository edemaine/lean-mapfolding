"""Construct a static stack from a checked ray diagram, without search.

Each run is (start, finish, height, [(x, 'N' or 'S'), ...]) in traversal
order. Ranks returned are in the two original rows with the initial seam
normalized as in Assignment.fromJunctions false. Rank zero is bottom.
"""


def levels(word):
    """Integer labels on gaps in traversal order, independent of the drawing."""
    direction = 1
    value = 0
    yield value
    for c in word:
        if c in "EW":
            direction *= -1
        else:
            value += direction if c == "N" else -direction
        yield value


def sweep(runs):
    """Assume a checked diagram. The assertions audit internal invariants."""
    word = ""
    gaps = []
    rays = {}
    for i, (a, b, h, marks) in enumerate(runs):
        if i:
            word += "E" if runs[i - 1][2] > h else "W"
        xs = [a] + [x for x, _ in marks] + [b]
        for x, label in marks:
            assert rays.setdefault(x, label) == label
            word += label
        gaps.extend((min(u, v), max(u, v), h) for u, v in zip(xs, xs[1:]))

    # Read off the sweep events. Every ray column acts on the innermost
    # suffix. Charge just its top marker to the first unaffected gap.
    events = []
    visible = {g: [] for g in range(-1, len(gaps))}
    level = list(levels(word))
    empty = {}
    live = []
    for x in sorted({x for a, b, _ in gaps for x in (a, b)}):
        new = sorted((g for g, (a, b, _) in enumerate(gaps) if a <= x < b),
                     key=lambda g: -gaps[g][2])
        incoming = [g for g in new if g not in live]
        outgoing = [g for g in live if g not in new]
        if x in rays:
            assert len(incoming) == len(outgoing) > 0
            prefix = live[:-len(outgoing)]
            assert live == prefix + outgoing and new == prefix + incoming
            assert all(level[g] == level[outgoing[0]] for g in outgoing)
            visible[prefix[-1] if prefix else -1].append((x, rays[x]))
        else:
            assert 1 <= len(incoming) + len(outgoing) <= 2
            assert not (incoming and outgoing)
            active, changing = (new, incoming) if incoming else (live, outgoing)
            i = active.index(changing[0])
            assert active[i:i + len(changing)] == changing
            # Also compare the first unchanged gap below this station, if any.
            assert all(level[g] == level[changing[0]]
                       for g in active[i:i + len(changing) + 1])
        events.append((x, new, incoming, outgoing))
        if new:
            empty[new[-1]] = x  # last slab with no gap below this gap
        live = new

    # Each frame has two permanent places on the spine. Real frames are
    # walls, virtual frames are reservations for returning ray columns.
    spine = []
    walls = {}
    page = {}
    pending = {}

    def frame(p, label=None):
        return (object(), object(), p, label)

    root = frame(0)
    spine.extend(root[:2])
    walls[-1] = root
    pending[-1] = []

    def top(g):
        return pending[g][-1] if pending[g] else walls[g]

    def insert(parent, frames, side=None, outside=False):
        left, right, _, _ = parent
        lo = spine.index(left) + 1
        hi = spine.index(right)
        if side is None:  # surround the existing interior
            spine[hi:hi] = [f[1] for f in reversed(frames)]
            spine[lo:lo] = [f[0] for f in frames]
        else:  # nest the whole batch in one fresh slot
            pos = hi + outside if side else lo - outside
            spine[pos:pos] = [f[0] for f in frames] + [f[1] for f in reversed(frames)]

    def reset(g, x):
        # Nothing remains below g. Prepay the part of its visible sum
        # still to come, so the counter is zero when g ends.
        pending[g].clear()
        total = sum(1 if c == "N" else -1 for t, c in visible[g] if t > x)
        for _ in range(abs(total)):
            parent = top(g)
            reserved = frame(1 - parent[2], "S" if total > 0 else "N")
            insert(parent, [reserved], True)
            pending[g].append(reserved)

    def create(gs, p):
        for g in gs:
            walls[g] = frame(p)
            page[g] = p
            pending[g] = []
        return [walls[g] for g in gs]

    live = []
    for x, new, incoming, outgoing in events:
        for g in outgoing:
            assert not pending[g]
        if x in rays:
            g = live[-len(outgoing) - 1] if len(live) > len(outgoing) else -1
            parent = top(g)
            p = parent[2]
            assert all(page[j] == p for j in outgoing)
            side = (rays[x] == "N") == (p == 0)
            batch = create(incoming, 1 - p)
            if parent[3] and parent[3] != rays[x]:
                pending[g].pop()
                insert(parent, batch, side, outside=True)
            else:
                reserved = frame(1 - p, rays[x])
                pending[g].append(reserved)
                insert(parent, [reserved] + batch, side)
        elif incoming:
            i = new.index(incoming[0])
            parent = top(new[i - 1] if i else -1)
            insert(parent, create(incoming, parent[2]))
        live = new
        if live and empty.get(live[-1]) == x:
            reset(live[-1], x)

    # Pages alternate along the word. Reflect if the sweep's arbitrary
    # starting page was opposite the normalized choice.
    real = {w for g in range(len(gaps)) for w in walls[g][:2]}
    order = [w for w in spine if w in real]
    rank = {w: i for i, w in enumerate(order)}
    rows = [[], []]
    phase = 0
    for i in range(len(gaps)):
        assert page[i] ^ page[0] == phase
        low, high = map(rank.get, walls[i][:2])
        if page[0]:
            low, high = len(order) - 1 - high, len(order) - 1 - low
        rows[phase].append(high)
        rows[1 - phase].append(low)
        if i < len(word) and word[i] in "NS":
            phase ^= 1
    return word, rows
