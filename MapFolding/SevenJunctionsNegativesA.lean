import MapFolding.SevenJunctionsNegativesCore

/-! Checked LRAT refutation certificates for seven-junction negative cases (part A). -/

namespace MapFolding.GluingCandidate.SevenJunctionsInternal

open List Cslib.Logic.PL

private def wNNENWEN : List Junction := [.north, .north, .east, .north, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNENWEN_geometry : solveWordCached wNNENWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 2, 3, 5, 6, 7, 8, 29, 39, 226, 230, 263, 277, 415, 551, 937, 952, 994,
          1036, 1111, 1380, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719,
          1720, 1724, 1726, 1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1838, 1870]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NNENWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNENWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNNENWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNENWEN-stack"

private def wNNENWES : List Junction := [.north, .north, .east, .north, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNENWES_geometry : solveWordCached wNNENWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 2, 3, 5, 6, 7, 29, 33, 226, 263, 277, 358, 415, 449, 551, 937, 952, 994,
          1111, 1113, 1187, 1325, 1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719,
          1720, 1724, 1726, 1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1838, 1859]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NNENWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNENWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNNENWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNENWES-stack"

private def wNNESWEN : List Junction := [.north, .north, .east, .south, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNESWEN_geometry : solveWordCached wNNESWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [2, 5, 6, 7, 33, 358, 415, 449, 937, 952, 994, 1111, 1113, 1187, 1325, 1380,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727, 1784,
          1789, 1800, 1807, 1812, 1818, 1838, 1859]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NNESWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNESWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNNESWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNESWEN-stack"

private def wNNESWES : List Junction := [.north, .north, .east, .south, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNESWES_geometry : solveWordCached wNNESWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 3, 5, 6, 7, 8, 29, 39, 226, 277, 551, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1870]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NNESWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NNESWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNNESWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNESWES-stack"

private def wNSENWEN : List Junction := [.north, .south, .east, .north, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSENWEN_geometry : solveWordCached wNSENWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [2, 5, 6, 7, 8, 33, 58, 230, 358, 415, 449, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1838, 1870]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NSENWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSENWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNSENWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSENWEN-stack"

private def wNSENWES : List Junction := [.north, .south, .east, .north, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSENWES_geometry : solveWordCached wNSENWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [2, 5, 6, 7, 33, 358, 415, 449, 937, 952, 994, 1111, 1113, 1187, 1325, 1380,
          1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727, 1784,
          1789, 1800, 1807, 1812, 1818, 1838, 1859]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NSENWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSENWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNSENWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSENWES-stack"

private def wNSESWEN : List Junction := [.north, .south, .east, .south, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSESWEN_geometry : solveWordCached wNSESWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 3, 5, 6, 7, 29, 226, 277, 551, 937, 952, 994, 1111, 1113, 1187, 1325,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726, 1727,
          1784, 1789, 1800, 1807, 1812, 1818, 1829, 1859]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NSESWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSESWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNSESWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSESWEN-stack"

private def wNSESWES : List Junction := [.north, .south, .east, .south, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSESWES_geometry : solveWordCached wNSESWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 3, 5, 6, 7, 8, 29, 39, 226, 277, 551, 937, 952, 994, 1036, 1111, 1380,
          1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1724, 1726,
          1727, 1784, 1789, 1800, 1807, 1812, 1818, 1829, 1870]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NSESWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NSESWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNSESWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSESWES-stack"

private def wNENESWN : List Junction := [.north, .east, .north, .east, .south, .west, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NENESWN_geometry : solveWordCached wNENESWN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [2, 3, 6, 7, 415, 474, 608, 805, 1130, 1187, 1306, 1380, 1647, 1715, 1716,
          1717, 1718, 1719, 1720, 1723, 1725, 1727, 1789, 1811, 1817, 1840, 1860]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NENESWN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NENESWN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNENESWN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NENESWN-stack"

private def wNESSWEN : List Junction := [.north, .east, .south, .south, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESSWEN_geometry : solveWordCached wNESSWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 2, 5, 6, 7, 29, 222, 277, 415, 455, 952, 994, 1092, 1094, 1187, 1325,
          1380, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1726, 1727,
          1784, 1789, 1799, 1806, 1812, 1818, 1829, 1859]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESSWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESSWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESSWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESSWEN-stack"

private def wNESSWES : List Junction := [.north, .east, .south, .south, .west, .east, .south]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESSWES_geometry : solveWordCached wNESSWES = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 2, 5, 6, 7, 8, 29, 39, 222, 277, 415, 455, 759, 950, 952, 994, 1036,
          1092, 1380, 1561, 1562, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720,
          1723, 1726, 1727, 1784, 1789, 1799, 1806, 1812, 1818, 1829, 1870]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESSWES-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESSWES_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESSWES.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESSWES-stack"

def negativeWordsA : List (List Junction) := [
  wNNENWEN, wNNENWES, wNNESWEN, wNNESWES, wNSENWEN, wNSENWES, wNSESWEN, wNSESWES, wNENESWN, wNESSWEN, wNESSWES]

def negativesA : List RejectedWitness := [
  ⟨wNNENWEN, neg_NNENWEN_geometry, neg_NNENWEN_stack⟩,
  ⟨wNNENWES, neg_NNENWES_geometry, neg_NNENWES_stack⟩,
  ⟨wNNESWEN, neg_NNESWEN_geometry, neg_NNESWEN_stack⟩,
  ⟨wNNESWES, neg_NNESWES_geometry, neg_NNESWES_stack⟩,
  ⟨wNSENWEN, neg_NSENWEN_geometry, neg_NSENWEN_stack⟩,
  ⟨wNSENWES, neg_NSENWES_geometry, neg_NSENWES_stack⟩,
  ⟨wNSESWEN, neg_NSESWEN_geometry, neg_NSESWEN_stack⟩,
  ⟨wNSESWES, neg_NSESWES_geometry, neg_NSESWES_stack⟩,
  ⟨wNENESWN, neg_NENESWN_geometry, neg_NENESWN_stack⟩,
  ⟨wNESSWEN, neg_NESSWEN_geometry, neg_NESSWEN_stack⟩,
  ⟨wNESSWES, neg_NESSWES_geometry, neg_NESSWES_stack⟩]

theorem negativesA_map_word : negativesA.map RejectedWitness.word = negativeWordsA := rfl

end MapFolding.GluingCandidate.SevenJunctionsInternal
