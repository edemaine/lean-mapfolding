"""Regression checks for the stack construction in Sweep.md."""

from itertools import combinations
from unittest import TestCase

from placement import leaf_spans, minimum_stacks, nesting, placement, split_pairs
from sweep import sweep


class SweepTest(TestCase):
    def check_stack(self, runs, expected):
        word, rows = sweep(runs)
        self.assertEqual(word, expected)
        n = len(word) + 1
        self.assertEqual(sorted(rows[0] + rows[1]), list(range(2 * n)))
        pages = [list(zip(*rows)), [], []]
        phase = 0
        for j, c in enumerate(word):
            a, b = sorted(row[j] for row in rows)
            u, v = sorted(row[j + 1] for row in rows)
            self.assertEqual(rows[phase][j], b)
            self.assertTrue({
                "E": a < u < v < b,
                "W": u < a < b < v,
                "N": v < a if phase else b < u,
                "S": b < u if phase else v < a,
            }[c])
            phase ^= int(c in "NS")
            pages[1 + j % 2].extend((row[j], row[j + 1]) for row in rows)
        self.assertGreater(rows[phase][-1], rows[1 - phase][-1])
        for arcs in pages:
            for (a, b), (u, v) in combinations(arcs, 2):
                a, b = sorted((a, b))
                self.assertEqual(a < u < b, a < v < b)
        return rows

    def test_different_batch_sizes(self):
        rows = self.check_stack([
            (4, 7, 3, [(6, "N")]), (7, 0, 2, [(6, "N"), (1, "S")]),
            (0, 8, 4, []), (8, 2, 1, [(6, "N")]), (2, 5, 0, [(3, "S")]),
        ], "NENSWENES")
        # This exact output is certified in MapFolding/SweepExamples.lean.
        self.assertEqual(rows, [[12, 13, 14, 11, 1, 0, 15, 10, 9, 6],
                                [3, 18, 17, 4, 2, 19, 16, 5, 8, 7]])

    def test_uncovered(self):
        self.check_stack([(2, 3, 1, []), (3, 0, 0, [(1, "N")]),
                          (0, 5, 2, [(4, "S")])], "ENWS")
        self.check_stack([(3, 5, 0, [(4, "N")]), (5, 1, 3, []),
                          (1, 2, 2, []), (2, 0, 1, []),
                          (0, 7, 4, [(6, "S")])], "NWEEWS")

    def test_aligned(self):
        self.check_stack([(1, 3, 1, [(2, "S")]), (3, 0, 2, [(2, "S")]),
                          (0, 4, 0, [(2, "S")])], "SWSES")

    def test_single_run(self):
        self.check_stack([(0, 1, 0, [])], "")
        self.check_stack([(0, 4, 0, [(1, "N"), (2, "N"), (3, "N")])], "NNN")

    def test_minimum_nesting_tie(self):
        # The two examples and their common minimum are proved in Lean.
        word = "NWNENWN"
        bad = ((1, 2), (13, 14), (8, 15), (0, 7), (4, 5), (10, 11), (9, 12), (3, 6))
        good = ((11, 12), (13, 14), (10, 15), (0, 9), (2, 3), (6, 7), (5, 8), (1, 4))
        candidates = minimum_stacks(word)
        self.assertIn(bad, candidates)
        self.assertIn(good, candidates)
        self.assertEqual(nesting(bad), 8)
        self.assertIsNone(placement(word, bad))
        self.assertEqual(placement(word, good), (5, 6, 7, 4, 0, 2, 3, 2, 1))
        self.assertEqual(len(candidates), 7)
        self.assertEqual(sum(placement(word, s) is not None for s in candidates), 5)
        self.assertEqual(split_pairs(word, bad), 4)
        self.assertEqual(split_pairs(word, good), 1)
        self.assertIsNone(leaf_spans(word, bad))
        self.assertEqual(leaf_spans(word, good), (2, 3, 4, 2, 0, 1, 2, 1, 0))

    def test_leaf_spans(self):
        for word in ("", "S", "EW", "SWSES", "NNWNENS", "NENSWENES", "NENWNNSESNNSWSSWN"):
            with self.subTest(word=word):
                candidates = minimum_stacks(word)
                best = min(split_pairs(word, s) for s in candidates)
                for s in candidates:
                    if split_pairs(word, s) == best:
                        self.assertIsNotNone(leaf_spans(word, s))
                        self.assertIsNotNone(placement(word, s))
