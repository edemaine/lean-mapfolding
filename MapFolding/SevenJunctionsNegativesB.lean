import MapFolding.SevenJunctionsNegativesCore

/-! Checked LRAT refutation certificates for seven-junction negative cases (part B). -/

namespace MapFolding.GluingCandidate.SevenJunctionsInternal

open List Cslib.Logic.PL

private def wNWENWEN : List Junction := [.north, .west, .east, .north, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWENWEN_geometry : solveWordCached wNWENWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 2, 3, 5, 6, 7, 29, 33, 35, 70, 222, 228, 415, 451, 476, 532, 608, 612,
          918, 937, 994, 1111, 1133, 1187, 1283, 1309, 1376, 1380, 1434, 1445, 1455,
          1495, 1559, 1560, 1562, 1563, 1613, 1684, 1721, 1813, 1846, 1847, 1848,
          1849, 1850, 1851, 1852, 1853, 1856, 1857, 1859, 1860, 1928, 1934, 1940,
          1949, 1950, 1955, 1959, 1961, 1965, 1966, 1971, 1975, 1977, 1988, 2010,
          2018, 2021]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NWENWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWENWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNWENWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWENWEN-stack"

private def wNESENWS : List Junction := [.north, .east, .south, .east, .north, .west, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESENWS_geometry : solveWordCached wNESENWS = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [2, 3, 6, 7, 415, 474, 608, 805, 1130, 1187, 1306, 1380, 1715, 1716, 1717,
          1718, 1719, 1720, 1725, 1727, 1789, 1811, 1817, 1840, 1860]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESENWS-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESENWS_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESENWS.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESENWS-stack"

private def wNESWNEN : List Junction := [.north, .east, .south, .west, .north, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWNEN_geometry : solveWordCached wNESWNEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 29, 222, 258, 744, 759, 801, 994, 1090, 1713, 1714, 1715, 1716,
          1717, 1718, 1723, 1725, 1784, 1789, 1799, 1805, 1828, 1848]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWNEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWNEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWNEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWNEN-stack"

private def wNESWNES : List Junction := [.north, .east, .south, .west, .north, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWNES_geometry : solveWordCached wNESWNES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 29, 222, 258, 744, 759, 801, 994, 1090, 1713, 1714, 1715, 1716,
          1717, 1718, 1723, 1725, 1784, 1799, 1805, 1828, 1848]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWNES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWNES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWNES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWNES-stack"

private def wNESWSEN : List Junction := [.north, .east, .south, .west, .south, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWSEN_geometry : solveWordCached wNESWSEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 6, 7, 29, 222, 258, 744, 759, 805, 1092, 1094, 1130, 1187, 1306,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1727,
          1784, 1789, 1799, 1805, 1811, 1817, 1828, 1858]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWSEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWSEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWSEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWSEN-stack"

private def wNESWENN : List Junction := [.north, .east, .south, .west, .east, .north, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWENN_geometry : solveWordCached wNESWENN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 7, 29, 222, 258, 744, 759, 801, 918, 922, 1306, 1323, 1338,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726,
          1784, 1789, 1798, 1805, 1811, 1816, 1828, 1858]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWENN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWENN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWENN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWENN-stack"

private def wNESWENS : List Junction := [.north, .east, .south, .west, .east, .north, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWENS_geometry : solveWordCached wNESWENS = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 8, 29, 222, 258, 744, 759, 801, 918, 920, 994, 1134, 1516, 1531,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726, 1784,
          1789, 1798, 1805, 1811, 1816, 1828, 1849]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWENS-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWENS_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWENS.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWENS-stack"

private def wNESWESN : List Junction := [.north, .east, .south, .west, .east, .south, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWESN_geometry : solveWordCached wNESWESN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 7, 29, 222, 258, 744, 759, 801, 918, 922, 1306, 1323, 1338,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1725, 1726,
          1784, 1789, 1798, 1805, 1811, 1816, 1828, 1858]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWESN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWESN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWESN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWESN-stack"

private def wNESWESS : List Junction := [.north, .east, .south, .west, .east, .south, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWESS_geometry : solveWordCached wNESWESS = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 4, 5, 7, 8, 29, 37, 222, 258, 744, 759, 801, 862, 918, 1380, 1516,
          1531, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723,
          1725, 1726, 1784, 1789, 1798, 1805, 1811, 1816, 1828, 1869]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESWESS-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESWESS_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESWESS.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWESS-stack"

private def wNWENWES : List Junction := [.north, .west, .east, .north, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWENWES_geometry : solveWordCached wNWENWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 2, 3, 5, 6, 7, 29, 415, 528, 608, 612, 818, 918, 937, 994, 1111, 1181,
          1187, 1285, 1380, 1445, 1472, 1495, 1559, 1560, 1685, 1722, 1724, 1846,
          1847, 1848, 1849, 1850, 1851, 1852, 1853, 1856, 1857, 1859, 1860, 1928,
          1934, 1940, 1949, 1955, 1959, 1961, 1966, 1971, 1977, 2002, 2010, 2018]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NWENWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWENWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNWENWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWENWES-stack"

private def wNWESWEN : List Junction := [.north, .west, .east, .south, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWESWEN_geometry : solveWordCached wNWESWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [1, 2, 3, 5, 6, 7, 35, 222, 415, 451, 532, 612, 918, 937, 994, 1111, 1187,
          1283, 1380, 1495, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1856,
          1857, 1859, 1860, 1928, 1934, 1940, 1949, 1955, 1959, 1966, 1971, 1977,
          1988, 2010]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NWESWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NWESWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNWESWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWESWEN-stack"

def negativeWordsB : List (List Junction) := [
  wNWENWEN, wNESENWS, wNESWNEN, wNESWNES, wNESWSEN, wNESWENN, wNESWENS, wNESWESN, wNESWESS, wNWENWES, wNWESWEN]

def negativesB : List RejectedWitness := [
  ⟨wNWENWEN, neg_NWENWEN_geometry, neg_NWENWEN_stack⟩,
  ⟨wNESENWS, neg_NESENWS_geometry, neg_NESENWS_stack⟩,
  ⟨wNESWNEN, neg_NESWNEN_geometry, neg_NESWNEN_stack⟩,
  ⟨wNESWNES, neg_NESWNES_geometry, neg_NESWNES_stack⟩,
  ⟨wNESWSEN, neg_NESWSEN_geometry, neg_NESWSEN_stack⟩,
  ⟨wNESWENN, neg_NESWENN_geometry, neg_NESWENN_stack⟩,
  ⟨wNESWENS, neg_NESWENS_geometry, neg_NESWENS_stack⟩,
  ⟨wNESWESN, neg_NESWESN_geometry, neg_NESWESN_stack⟩,
  ⟨wNESWESS, neg_NESWESS_geometry, neg_NESWESS_stack⟩,
  ⟨wNWENWES, neg_NWENWES_geometry, neg_NWENWES_stack⟩,
  ⟨wNWESWEN, neg_NWESWEN_geometry, neg_NWESWEN_stack⟩]

theorem negativesB_map_word : negativesB.map RejectedWitness.word = negativeWordsB := rfl

end MapFolding.GluingCandidate.SevenJunctionsInternal
