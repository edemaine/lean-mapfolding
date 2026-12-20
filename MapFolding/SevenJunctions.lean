import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile
import MapFolding.SixJunctions
import MapFolding.TwoTurnCorrectness
import MapFolding.RayTurnPairContraction
import MapFolding.TurnContraction
import MapFolding.AlternatingValleys

/-! Certificates for the seven-junction cases left by the turn-pair
reduction. Both negative decisions use checked LRAT refutations.
Positive decisions have explicit ray diagrams and static stacks. -/

namespace MapFolding.GluingCandidate

open List Cslib.Logic.PL

private structure FoldWitness where
  walls : Array (Nat × Nat)
  runs : List RayDiagram.Run

private def FoldWitness.word (w : FoldWitness) : List Junction := RayDiagram.word w.runs

private def FoldWitness.stack (w : FoldWitness) : Ranking (w.word.length+1) :=
  rankingOfWallPairs w.word.get (fun i => w.walls[i.val]?.getD (0,0))

private def FoldWitness.checked (w : FoldWitness) : Bool :=
  RayDiagram.check w.runs && checkStack (Assignment.fromJunctions false w.word.get) w.stack

private def positives : List FoldWitness := [
  -- NENNWEN
  ⟨#[(1, 8), (9, 12), (10, 11), (6, 7), (13, 14), (0, 15), (4, 5), (2, 3)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 6, 1, [(7, .north)]⟩]⟩,
  -- NENNWES
  ⟨#[(1, 8), (9, 12), (10, 11), (6, 7), (13, 14), (0, 15), (2, 3), (4, 5)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 0, 1, [(3, .north), (1, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 6, 0, [(7, .south)]⟩]⟩,
  -- NENSWEN
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (5, 6), (0, 15), (3, 4), (1, 2)],
    [⟨0, 8, 3, [(1, .north)]⟩, ⟨8, 2, 0, [(5, .north), (3, .south)]⟩, ⟨2, 7, 2, []⟩, ⟨7, 4, 1, [(5, .north)]⟩]⟩,
  -- NENSWES
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (5, 6), (0, 15), (1, 2), (3, 4)],
    [⟨2, 5, 1, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 6, 2, [(7, .south)]⟩]⟩,
  -- NENENWN
  ⟨#[(0, 11), (12, 15), (13, 14), (1, 10), (3, 4), (7, 8), (6, 9), (2, 5)],
    [⟨5, 8, 3, [(6, .north)]⟩, ⟨8, 0, 2, [(6, .north)]⟩, ⟨0, 4, 0, [(2, .north)]⟩, ⟨4, 1, 1, [(2, .north)]⟩]⟩,
  -- NENENWS
  ⟨#[(1, 6), (7, 12), (8, 11), (2, 5), (3, 4), (9, 10), (0, 13), (14, 15)],
    [⟨3, 7, 2, [(4, .north)]⟩, ⟨7, 2, 1, [(4, .north)]⟩, ⟨2, 8, 0, [(4, .north)]⟩, ⟨8, 0, 3, [(1, .south)]⟩]⟩,
  -- NENESWS
  ⟨#[(0, 11), (12, 15), (13, 14), (1, 10), (7, 8), (3, 4), (2, 5), (6, 9)],
    [⟨5, 8, 3, [(6, .north)]⟩, ⟨8, 0, 2, [(6, .north)]⟩, ⟨0, 4, 0, [(2, .south)]⟩, ⟨4, 1, 1, [(2, .south)]⟩]⟩,
  -- NENWNEN
  ⟨#[(0, 7), (8, 15), (11, 12), (3, 4), (1, 6), (9, 14), (10, 13), (2, 5)],
    [⟨0, 8, 3, [(1, .north)]⟩, ⟨8, 2, 0, [(4, .north)]⟩, ⟨2, 7, 2, [(4, .north)]⟩, ⟨7, 3, 1, [(4, .north)]⟩]⟩,
  -- NENWNES
  ⟨#[(1, 4), (11, 14), (12, 13), (2, 3), (0, 5), (6, 15), (7, 8), (9, 10)],
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, [(5, .north)]⟩, ⟨8, 6, 2, [(7, .south)]⟩]⟩,
  -- NENWNWS
  ⟨#[(2, 5), (8, 11), (9, 10), (3, 4), (1, 6), (7, 12), (0, 13), (14, 15)],
    [⟨3, 8, 1, [(4, .north)]⟩, ⟨8, 2, 0, [(4, .north)]⟩, ⟨2, 7, 2, [(4, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩,
  -- NENWSEN
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (6, 15), (0, 5), (3, 4), (1, 2)],
    [⟨1, 4, 2, [(2, .north)]⟩, ⟨4, 0, 1, [(2, .north)]⟩, ⟨0, 8, 3, [(5, .south)]⟩, ⟨8, 6, 0, [(7, .north)]⟩]⟩,
  -- NENWSES
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (4, 15), (0, 3), (1, 2), (5, 6)],
    [⟨2, 5, 1, [(3, .north)]⟩, ⟨5, 0, 0, [(3, .north)]⟩, ⟨0, 8, 3, [(6, .south)]⟩, ⟨8, 1, 2, [(6, .south)]⟩]⟩,
  -- NENWSWN
  ⟨#[(6, 9), (10, 13), (11, 12), (7, 8), (5, 14), (3, 4), (2, 15), (0, 1)],
    [⟨3, 6, 1, [(4, .north)]⟩, ⟨6, 2, 0, [(4, .north)]⟩, ⟨2, 8, 2, [(7, .south)]⟩, ⟨8, 0, 3, [(1, .north)]⟩]⟩,
  -- NENWENN
  ⟨#[(3, 10), (11, 14), (12, 13), (8, 9), (0, 15), (1, 2), (6, 7), (4, 5)],
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 5, 2, [(7, .north), (6, .north)]⟩]⟩,
  -- NENWENS
  ⟨#[(3, 10), (11, 14), (12, 13), (8, 9), (0, 15), (1, 2), (4, 5), (6, 7)],
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 5, 2, [(7, .north), (6, .south)]⟩]⟩,
  -- NENWESN
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (0, 15), (5, 6), (3, 4), (1, 2)],
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 5, 2, [(7, .south), (6, .north)]⟩]⟩,
  -- NENWESS
  ⟨#[(7, 10), (11, 14), (12, 13), (8, 9), (0, 15), (5, 6), (1, 2), (3, 4)],
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 5, 2, [(7, .south), (6, .south)]⟩]⟩,
  -- NESNWES
  ⟨#[(0, 1), (2, 15), (5, 6), (9, 10), (12, 13), (3, 14), (4, 7), (8, 11)],
    [⟨0, 8, 3, [(1, .north)]⟩, ⟨8, 2, 0, [(5, .south), (3, .north)]⟩, ⟨2, 7, 2, []⟩, ⟨7, 4, 1, [(5, .south)]⟩]⟩,
  -- NESESWN
  ⟨#[(3, 4), (5, 14), (6, 9), (10, 13), (11, 12), (7, 8), (2, 15), (0, 1)],
    [⟨2, 7, 2, [(3, .north)]⟩, ⟨7, 4, 1, [(5, .south)]⟩, ⟨4, 8, 0, [(5, .south)]⟩, ⟨8, 0, 3, [(1, .north)]⟩]⟩,
  -- NESWSES
  ⟨#[(0, 1), (2, 15), (5, 6), (11, 12), (9, 14), (3, 8), (4, 7), (10, 13)],
    [⟨0, 8, 3, [(1, .north)]⟩, ⟨8, 2, 0, [(4, .south)]⟩, ⟨2, 7, 2, [(4, .south)]⟩, ⟨7, 3, 1, [(4, .south)]⟩]⟩]

private structure RejectedWitness where
  word : List Junction
  geometry : solveWordCached word = false
  stack : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def negatives : List RejectedWitness := [
  ⟨[.north, .north, .east, .north, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 2, 3, 5, 6, 7, 8, 29, 39, 226, 230, 263, 277, 415, 551, 937, 952, 994,
          1036, 1111, 1380, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719,
          1720, 1724, 1726, 1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1838, 1870])
      refute_cnf_file "Certificates/SevenJunctions/NNENWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NNENWEN-stack"⟩,
  ⟨[.north, .north, .east, .north, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 2, 3, 5, 6, 7, 29, 33, 226, 263, 277, 358, 415, 449, 551, 937, 952, 994,
          1111, 1113, 1187, 1325, 1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719,
          1720, 1724, 1726, 1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1838, 1859])
      refute_cnf_file "Certificates/SevenJunctions/NNENWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NNENWES-stack"⟩,
  ⟨[.north, .north, .east, .south, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [2, 5, 6, 7, 33, 358, 415, 449, 937, 952, 994, 1111, 1113, 1187, 1325, 1380,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727, 1784,
          1789, 1800, 1807, 1812, 1818, 1838, 1859])
      refute_cnf_file "Certificates/SevenJunctions/NNESWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NNESWEN-stack"⟩,
  ⟨[.north, .north, .east, .south, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 3, 5, 6, 7, 8, 29, 39, 226, 277, 551, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1870])
      refute_cnf_file "Certificates/SevenJunctions/NNESWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NNESWES-stack"⟩,
  ⟨[.north, .south, .east, .north, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [2, 5, 6, 7, 8, 33, 58, 230, 358, 415, 449, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1838, 1870])
      refute_cnf_file "Certificates/SevenJunctions/NSENWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NSENWEN-stack"⟩,
  ⟨[.north, .south, .east, .north, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [2, 5, 6, 7, 33, 358, 415, 449, 937, 952, 994, 1111, 1113, 1187, 1325, 1380,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727, 1784,
          1789, 1800, 1807, 1812, 1818, 1838, 1859])
      refute_cnf_file "Certificates/SevenJunctions/NSENWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NSENWES-stack"⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 3, 5, 6, 7, 29, 226, 277, 551, 937, 952, 994, 1111, 1113, 1187, 1325,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727,
          1784, 1789, 1800, 1807, 1812, 1818, 1829, 1859])
      refute_cnf_file "Certificates/SevenJunctions/NSESWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NSESWEN-stack"⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 3, 5, 6, 7, 8, 29, 39, 226, 277, 551, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1870])
      refute_cnf_file "Certificates/SevenJunctions/NSESWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NSESWES-stack"⟩,
  ⟨[.north, .east, .north, .east, .south, .west, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [2, 3, 6, 7, 415, 474, 608, 805, 1130, 1187, 1306, 1380, 1647, 1715, 1716,
          1717, 1718, 1719, 1720, 1723, 1725, 1727, 1789, 1811, 1817, 1840, 1860])
      refute_cnf_file "Certificates/SevenJunctions/NENESWN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NENESWN-stack"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 2, 4, 5, 6, 7, 8, 29, 33, 39, 89, 108, 154, 222, 232, 239, 291, 415,
          455, 580, 724, 759, 801, 838, 880, 937, 950, 952, 994, 1036, 1050, 1092,
          1094, 1187, 1268, 1325, 1332, 1336, 1380, 1440, 1559, 1561, 1562, 1573,
          1595, 1669, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1726,
          1727, 1784, 1789, 1799, 1801, 1806, 1812, 1815, 1818, 1829, 1859, 1866,
          1870, 1871])
      refute_cnf_file "Certificates/SevenJunctions/NESNWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESNWEN-stack"⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 2, 5, 6, 7, 29, 222, 277, 415, 455, 952, 994, 1092, 1094, 1187, 1325,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1726, 1727,
          1784, 1789, 1799, 1806, 1812, 1818, 1829, 1859])
      refute_cnf_file "Certificates/SevenJunctions/NESSWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESSWEN-stack"⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 2, 5, 6, 7, 8, 29, 39, 222, 277, 415, 455, 759, 950, 952, 994, 1036,
          1092, 1380, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720,
          1723, 1726, 1727, 1784, 1789, 1799, 1806, 1812, 1818, 1829, 1870])
      refute_cnf_file "Certificates/SevenJunctions/NESSWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESSWES-stack"⟩,
  ⟨[.north, .east, .south, .east, .north, .west, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [2, 3, 6, 7, 415, 474, 608, 805, 1130, 1187, 1306, 1380, 1715, 1716, 1717,
          1718, 1719, 1720, 1725, 1727, 1789, 1811, 1817, 1840, 1860])
      refute_cnf_file "Certificates/SevenJunctions/NESENWS-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESENWS-stack"⟩,
  ⟨[.north, .east, .south, .west, .north, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 29, 222, 258, 744, 759, 801, 994, 1090, 1713, 1714, 1715, 1716,
          1717, 1718, 1723, 1725, 1784, 1789, 1799, 1805, 1828, 1848])
      refute_cnf_file "Certificates/SevenJunctions/NESWNEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWNEN-stack"⟩,
  ⟨[.north, .east, .south, .west, .north, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 29, 222, 258, 744, 759, 801, 994, 1090, 1713, 1714, 1715, 1716,
          1717, 1718, 1723, 1725, 1784, 1799, 1805, 1828, 1848])
      refute_cnf_file "Certificates/SevenJunctions/NESWNES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWNES-stack"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 6, 7, 29, 222, 258, 744, 759, 805, 1092, 1094, 1130, 1187, 1306,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1727,
          1784, 1789, 1799, 1805, 1811, 1817, 1828, 1858])
      refute_cnf_file "Certificates/SevenJunctions/NESWSEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWSEN-stack"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 7, 29, 222, 258, 744, 759, 801, 918, 922, 1306, 1323, 1338,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726,
          1784, 1789, 1798, 1805, 1811, 1816, 1828, 1858])
      refute_cnf_file "Certificates/SevenJunctions/NESWENN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWENN-stack"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 8, 29, 222, 258, 744, 759, 801, 918, 920, 994, 1134, 1516, 1531,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726, 1784,
          1789, 1798, 1805, 1811, 1816, 1828, 1849])
      refute_cnf_file "Certificates/SevenJunctions/NESWENS-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWENS-stack"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 7, 29, 222, 258, 744, 759, 801, 918, 922, 1306, 1323, 1338,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726,
          1784, 1789, 1798, 1805, 1811, 1816, 1828, 1858])
      refute_cnf_file "Certificates/SevenJunctions/NESWESN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWESN-stack"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 4, 5, 7, 8, 29, 37, 222, 258, 744, 759, 801, 862, 918, 1380, 1516,
          1531, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723,
          1725, 1726, 1784, 1789, 1798, 1805, 1811, 1816, 1828, 1869])
      refute_cnf_file "Certificates/SevenJunctions/NESWESS-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NESWESS-stack"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 1, 2, 3, 5, 6, 7, 29, 33, 35, 70, 222, 228, 415, 451, 476, 532, 608, 612,
          918, 937, 994, 1111, 1133, 1187, 1283, 1309, 1376, 1380, 1434, 1445, 1455,
          1495, 1559, 1560, 1562, 1563, 1613, 1684, 1721, 1813, 1846, 1847, 1848,
          1849, 1850, 1851, 1852, 1853, 1856, 1857, 1859, 1860, 1928, 1934, 1940,
          1949, 1950, 1955, 1959, 1961, 1965, 1966, 1971, 1975, 1977, 1988, 2010,
          2018, 2021])
      refute_cnf_file "Certificates/SevenJunctions/NWENWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NWENWEN-stack"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [0, 2, 3, 5, 6, 7, 29, 415, 528, 608, 612, 818, 918, 937, 994, 1111, 1181,
          1187, 1285, 1380, 1445, 1472, 1495, 1559, 1560, 1685, 1722, 1724, 1846,
          1847, 1848, 1849, 1850, 1851, 1852, 1853, 1856, 1857, 1859, 1860, 1928,
          1934, 1940, 1949, 1955, 1959, 1961, 1966, 1971, 1977, 2002, 2010, 2018])
      refute_cnf_file "Certificates/SevenJunctions/NWENWES-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NWENWES-stack"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north],
    by
      apply DiagramSAT.solveWordCached_eq_false_of_selected_unsatisfiable
        (indices := [1, 2, 3, 5, 6, 7, 35, 222, 415, 451, 532, 612, 918, 937, 994, 1111, 1187,
          1283, 1380, 1495, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1856,
          1857, 1859, 1860, 1928, 1934, 1940, 1949, 1955, 1959, 1966, 1971, 1977,
          1988, 2010])
      refute_cnf_file "Certificates/SevenJunctions/NWESWEN-geometry",
    by refute_cnf_file "Certificates/SevenJunctions/NWESWEN-stack"⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positives_checked : positives.all FoldWitness.checked = true := by decide +kernel

private def correct (w : List Junction) : Prop :=
  solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get)

private def classified (w : List Junction) : Bool :=
  positives.any (fun c => c.word == w) || negatives.any (fun c => c.word == w)

private theorem correct_of_classified {w : List Junction} (known : classified w = true) : correct w := by
  rcases Bool.or_eq_true_iff.mp known with positive | negative
  · obtain ⟨c,mem,eq⟩ := List.any_eq_true.mp positive
    have reads := beq_iff_eq.mp eq
    obtain ⟨diagram,stack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp positives_checked c mem)
    rw [← reads]
    exact iff_of_true ((AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨c.runs,rfl,diagram⟩)
      ⟨c.stack,(checkStack_iff _ _).mp stack⟩
  · obtain ⟨c,_,eq⟩ := List.any_eq_true.mp negative
    have reads := beq_iff_eq.mp eq
    rw [← reads]
    exact iff_of_false
      (by rw [c.geometry]; decide)
      (fun folded => c.stack ((DiagramSAT.stackProblem_satisfiable_iff _).mpr folded))

private theorem correct_reverse (w : List Junction) : correct (reverseWord w) ↔ correct w := by
  unfold correct
  rw [solveWordCached_reverseWord, ← flatFoldable_iff_reverseWord false w]

private theorem correct_reflect (w : List Junction) : correct (reflectWord w) ↔ correct w := by
  unfold correct
  rw [solveWordCached_reflectWord, ← flatFoldable_iff_reflectWord false w]

private def letter (i : Fin 4) : Junction := ![.north,.south,.east,.west] i
private def ray (b : Bool) : Junction := if b then .north else .south

private theorem letter_surjective : Function.Surjective letter := by
  intro j
  cases j
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem ray_surjective {j : Junction} (b : j.switchWalls = true) : ∃ a, ray a = j := by
  cases j
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩
  · cases b
  · cases b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem seven_classified : ∀ (l : Bool) (a b c d e : Fin 4) (r : Bool),
    let w := [ray l,letter a,letter b,letter c,letter d,letter e,ray r]
    ¬ [.east,.east] <:+: w → ¬ [.west,.west] <:+: w → ¬ [.east,.west] <:+: w →
    [.east,.west] <+ w → 2 < (w.filter (fun j => !j.switchWalls)).length →
    classified w = true ∨ classified (reflectWord w) = true ∨ classified (reverseWord w) = true ∨
      classified (reflectWord (reverseWord w)) = true := by decide +kernel

private theorem not_infix_equal {w : List Junction} (reduced : TurnContraction.NoEqualTurnPair w)
    (east : Bool) : ¬ [if east then .east else .west, if east then .east else .west] <:+: w := by
  rintro ⟨pre,post,read⟩
  exact reduced ⟨pre,post,east,by simpa only [List.append_assoc, List.cons_append, List.nil_append] using read.symm⟩

private theorem correct_of_seven_with_ray_ends (l a b c d e r : Junction)
    (lRay : l.switchWalls = true) (rRay : r.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair [l,a,b,c,d,e,r])
    (valley : [.east,.west] <+ [l,a,b,c,d,e,r])
    (many : 2 < ([l,a,b,c,d,e,r].filter fun j => !j.switchWalls).length) :
    correct [l,a,b,c,d,e,r] := by
  let w := [l,a,b,c,d,e,r]
  by_cases blocked : RayBoundedAlternatingValleys w
  · exact iff_of_false (by rw [blocked.solveWordCached_eq_false]; decide) (blocked.not_flatFoldable false)
  have separated : ¬ [.east,.west] <:+: w :=
    RayBoundedAlternatingValleys.not_infix_east_west blocked reduced (List.infix_refl w)
      (by simpa [w] using lRay) (by simpa [w] using rRay)
  obtain ⟨l,rfl⟩ := ray_surjective lRay
  obtain ⟨r,rfl⟩ := ray_surjective rRay
  obtain ⟨a,rfl⟩ := letter_surjective a
  obtain ⟨b,rfl⟩ := letter_surjective b
  obtain ⟨c,rfl⟩ := letter_surjective c
  obtain ⟨d,rfl⟩ := letter_surjective d
  obtain ⟨e,rfl⟩ := letter_surjective e
  rcases seven_classified l a b c d e r (not_infix_equal reduced true) (not_infix_equal reduced false)
    separated valley many with direct | reflected | reversed | both
  · exact correct_of_classified direct
  · exact (correct_reflect w).mp (correct_of_classified reflected)
  · exact (correct_reverse w).mp (correct_of_classified reversed)
  · exact (correct_reverse w).mp ((correct_reflect (reverseWord w)).mp (correct_of_classified both))

private theorem terminal_letter {j : Junction} (nonray : j.switchWalls ≠ true) :
    ∀ a ∈ [j], a = .east ∨ a = .west := by
  intro a mem
  rw [List.mem_singleton.mp mem]
  cases j <;> simp_all [Junction.switchWalls]

/-- Both decision procedures agree on all words of length at most seven. -/
theorem solveWordCached_iff_flatFoldable_of_length_le_seven (w : List Junction) (len : w.length ≤ 7) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get) := by
  by_cases six : w.length ≤ 6
  · exact solveWordCached_iff_flatFoldable_of_length_le_six w six
  by_cases reduced : TurnContraction.NoEqualTurnPair w
  · by_cases valley : [.east,.west] <+ w
    · by_cases few : (w.filter fun j => !j.switchWalls).length ≤ 2
      · exact solveWordCached_iff_flatFoldable_of_at_most_two_turns false w few
      have seven : w.length = 7 := by omega
      rcases w with _ | ⟨l,_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨r,tail⟩⟩⟩⟩⟩⟩⟩ <;> simp at seven
      subst tail
      by_cases left : l.switchWalls = true
      · by_cases right : r.switchWalls = true
        · exact correct_of_seven_with_ray_ends l a b c d e r left right reduced valley (Nat.lt_of_not_ge few)
        · have result : correct ([] ++ ([l,a,b,c,d,e] ++ [r])) :=
            solveWordCached_iff_flatFoldable_of_core_length_le_six [] [l,a,b,c,d,e] [r] (by simp)
              (by simp) (terminal_letter right)
          exact result
      · have result : correct ([l] ++ ([a,b,c,d,e,r] ++ [])) :=
          solveWordCached_iff_flatFoldable_of_core_length_le_six [l] [a,b,c,d,e,r] [] (by simp)
            (terminal_letter left) (by simp)
        simpa [correct] using result
    · exact iff_of_true (solveWordCached_of_no_east_before_west valley) (flatFoldable_of_no_east_before_west false valley)
  · obtain ⟨pre,post,east,rfl⟩ := not_not.mp reduced
    rw [solveWordCached_turn_pair_iff, TurnContraction.flatFoldable_turn_pair_iff]
    exact solveWordCached_iff_flatFoldable_of_length_le_six _ (by simp at len ⊢; omega)

end MapFolding.GluingCandidate
