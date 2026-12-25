"""Independently enumerate the crease labels realized by static layer orders."""
from itertools import permutations, combinations
import sys


def realized(width):
    edges = [(j, j + width, 2) for j in range(width)]
    edges += [(row * width + j, row * width + j + 1, j % 2)
              for row in (0, 1) for j in range(width - 1)]
    pairs = [(a, b, c, d) for (a, b, side), (c, d, other) in combinations(edges, 2)
             if side == other]
    # Creases on the same side always have four distinct endpoints.
    assert all(len(set(t)) == 4 for t in pairs)
    assignments = set()
    valid = 0
    for rank in permutations(range(2 * width)):
        for a, b, c, d in pairs:
            x, y = rank[a], rank[b]
            if y < x:
                x, y = y, x
            # Exactly one endpoint inside the interval means a crossing.
            if (x < rank[c] < y) != (x < rank[d] < y):
                break
        else:
            valid += 1
            bits = 0
            for i, (a, b, _) in enumerate(edges):
                row, col = divmod(a, width)
                if (rank[a] < rank[b]) == ((row + col) % 2 == 0):
                    bits |= 1 << i
            assignments.add(bits)
    return assignments, valid


def main():
    actual = {tuple(map(int, line.split())) for line in sys.stdin if line.strip()}
    expected = set()
    total = 0
    for width in range(1, 6):
        codes, valid = realized(width)
        expected.update((width, code) for code in codes)
        total += 1 << (3 * width - 2)
        print(f"{width} columns, {valid} valid stacks, {len(codes)} foldable assignments")

    if actual != expected:
        raise SystemExit(f"Missing {sorted(expected - actual)[:10]}, "
                         f"unexpected {sorted(actual - expected)[:10]}")
    print(f"All {total} decisions agree with enumeration.")


if __name__ == "__main__":
    main()
