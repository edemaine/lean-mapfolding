"""Regression checks for the stack construction in Sweep.md."""

from itertools import combinations
from unittest import TestCase

from placement import (cut_moves, exchange, improving_path, inside, leaf_spans, minimum_stacks,
                       nesting, placement, profile_obstruction, residual_obstruction,
                       split_fork, split_level_obstruction, split_pairs, splits, stacks)
from sweep import sweep


class SweepTest(TestCase):
    def test_divided_pair_at_minimum_nesting(self):
        word = "NNNWNNNENNN"
        t = ((15, 16), (19, 20), (3, 4), (7, 8), (6, 11), (0, 5),
             (18, 23), (12, 17), (13, 14), (21, 22), (1, 2), (9, 10))
        orders = set(stacks(word))
        self.assertIn(t, orders)
        self.assertEqual(nesting(t), min(map(nesting, orders)))
        self.assertEqual(set(splits(word, t)), {(0, 6), (1, 5), (2, 4),
                                                 (8, 6), (9, 5), (10, 4)})
        # Both sides of ray 5 have a gap between two singleton passages.
        for g, ports in [(5, {2, 10}), (6, {1, 9}), (4, {3, 11}), (7, {0, 8})]:
            self.assertEqual({a for a in range(len(t)) if inside(t, a, g)}, ports)
        # The neighboring forks stop at the two endpoints of the word.
        # Each endpoint can move through its enclosing ray.
        for cut in [(3, 9, 11), (15, 17, 19)]:
            u = exchange(t, cut)
            self.assertIn(u, orders)
            self.assertEqual(split_pairs(word, u), 5)

    def test_double_passage_repair(self):
        word = "NNNNNSNWES"
        before = ((9, 10), (12, 13), (6, 7), (20, 21), (0, 1), (4, 5),
                  (14, 15), (17, 18), (2, 19), (3, 8), (11, 16))
        after = ((8, 9), (10, 11), (6, 7), (20, 21), (0, 1), (4, 5),
                 (14, 15), (17, 18), (2, 19), (3, 12), (13, 16))
        orders = set(stacks(word))
        self.assertIn(before, orders)
        self.assertIn(after, orders)
        # Each interior consists of two isolated columns, so both
        # incident links of each column leave on opposite pages.
        for g, ports in [(9, {2, 5}), (10, {1, 6})]:
            self.assertEqual({a for a in range(len(before)) if inside(before, a, g)}, ports)
        self.assertEqual(set(splits(word, before)), {(1, 9), (5, 9)})
        self.assertEqual(list(cut_moves(word, before)), [])
        self.assertEqual(set(splits(word, after)), {(5, 9)})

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
        current = bad
        for cuts, gain in [((7, 9, 13), 2), ((1, 3, 11), 0), ((9, 11, 13), 1)]:
            self.assertIn((cuts, gain), list(cut_moves(word, current)))
            current = exchange(current, cuts)
        self.assertEqual(current, good)

    def test_cut_costs(self):
        # Check the local test against independent enumeration and a full recount.
        for word in ("", "S", "EW", "SWSES", "NWNENWN", "NENSWENES", "NSNWNSESNWN"):
            orders = set(stacks(word))
            for stack in orders:
                for cuts, gain in cut_moves(word, stack):
                    new = exchange(stack, cuts)
                    self.assertIn(new, orders)
                    self.assertEqual(nesting(stack), nesting(new))
                    self.assertEqual(split_pairs(word, stack) - split_pairs(word, new), gain)

    def test_profile_obstructions(self):
        failures = set()
        for word in ("", "NNN", "NWNENWN", "NSWENS", "NNSWSEN", "NENSWENES"):
            for stack in stacks(word):
                failure = profile_obstruction(word, stack)
                self.assertEqual(failure is None, leaf_spans(word, stack) is not None)
                if failure:
                    failures.add(failure[0])
        self.assertEqual(failures, {"direction", "incomparable", "level"})
        stack = ((1, 6), (8, 9), (10, 11), (0, 13), (2, 3), (4, 5), (7, 12))
        self.assertEqual(profile_obstruction("NSWENS", stack), ("level", 1, 0, 6))

    def test_outlets_and_forks(self):
        failures = set()
        for word in ("", "NNN", "NWNENWN", "NSWENS", "NNSWSS", "NENSWENES"):
            orders = list(stacks(word))
            best = min(map(nesting, orders))
            for stack in orders:
                residual = residual_obstruction(word, stack)
                fork = split_fork(word, stack)
                self.assertEqual(leaf_spans(word, stack) is not None,
                                 residual is None and fork is None)
                if residual:
                    failures.add(residual[0])
                    self.assertGreater(nesting(stack), best)
                if fork:
                    failures.add("fork")
                if nesting(stack) == best and fork is None:
                    self.assertIsNone(split_level_obstruction(word, stack))
        self.assertEqual(failures, {"unpaired", "level", "fork"})
        wrapped = ((0, 3), (4, 7), (1, 2), (5, 6))
        self.assertIsNone(split_fork("NNN", wrapped))
        self.assertEqual(split_level_obstruction("NNN", wrapped), (2, 0, 2, 0))

    def test_simultaneous_transfer(self):
        word = "NESNNENSSESSNSSNWSSS"
        stack = ((3, 14), (15, 30), (16, 17), (18, 19), (20, 29), (4, 13), (9, 12),
                 (21, 24), (25, 28), (5, 8), (6, 7), (26, 27), (22, 23), (10, 11),
                 (1, 2), (31, 32), (33, 34), (0, 35), (40, 41), (36, 37), (38, 39))
        orders = minimum_stacks(word)
        self.assertEqual(len(orders), 36)
        self.assertIn(stack, orders)
        self.assertIsNone(leaf_spans(word, stack))
        self.assertIn(((13, 21, 29), 8), list(cut_moves(word, stack)))
        repaired = exchange(stack, (13, 21, 29))
        self.assertIn(repaired, orders)
        self.assertEqual(split_pairs(word, repaired), 4)
        self.assertIsNotNone(leaf_spans(word, repaired))
        for order in orders:
            if leaf_spans(word, order) is None:
                self.assertIsNotNone(improving_path(word, order))

    def test_neutral_first(self):
        word = "NESNNNNSSSSNWSESNSNS"
        stack = ((17, 20), (21, 28), (22, 23), (24, 25), (26, 27), (18, 19), (37, 38),
                 (35, 36), (33, 34), (39, 40), (1, 2), (5, 6), (7, 8), (0, 13),
                 (14, 41), (31, 32), (29, 30), (15, 16), (11, 12), (9, 10), (3, 4))
        self.assertIsNone(leaf_spans(word, stack))
        self.assertEqual(max(g for _, g in cut_moves(word, stack)), 0)
        path = improving_path(word, stack)
        self.assertEqual(len(path), 2)
        for cuts in path:
            stack = exchange(stack, cuts)
        self.assertEqual((nesting(stack), split_pairs(word, stack)), (23, 2))
        self.assertIsNotNone(leaf_spans(word, stack))

    def test_leaf_spans(self):
        for word in ("", "S", "EW", "SWSES", "NNWNENS", "NENSWENES", "NENWNNSESNNSWSSWN"):
            with self.subTest(word=word):
                candidates = minimum_stacks(word)
                best = min(split_pairs(word, s) for s in candidates)
                for s in candidates:
                    if split_pairs(word, s) == best:
                        self.assertIsNotNone(leaf_spans(word, s))
                        self.assertIsNotNone(placement(word, s))
