import MapFolding.SevenJunctionsNegativesCore

/-! Checked LRAT refutation certificates for NESNWEN. -/

namespace MapFolding.GluingCandidate.SevenJunctionsInternal

open List Cslib.Logic.PL

private def wNESNWEN : List Junction := [.north, .east, .south, .north, .west, .east, .north]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESNWEN_geometry : solveWordCached wNESNWEN = false := by
  apply solveWordCached_eq_false_of_fastSelected_unsatisfiable
    (indices := [0, 1, 2, 4, 5, 6, 7, 8, 29, 33, 39, 89, 108, 154, 222, 232, 239, 291, 415,
          455, 580, 724, 759, 801, 838, 880, 937, 950, 952, 994, 1036, 1050, 1092,
          1094, 1187, 1268, 1325, 1332, 1336, 1380, 1440, 1559, 1561, 1562, 1573,
          1595, 1669, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1723, 1726,
          1727, 1784, 1789, 1799, 1801, 1806, 1812, 1815, 1818, 1829, 1859, 1866,
          1870, 1871]) (by decide)
  refute_cnf_file "Certificates/SevenJunctions/NESNWEN-geometry"
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem neg_NESNWEN_stack :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false wNESNWEN.get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESNWEN-stack"

def negativeWordsNESNWEN : List (List Junction) := [
  wNESNWEN]

def negativesNESNWEN : List RejectedWitness := [
  ⟨wNESNWEN, neg_NESNWEN_geometry, neg_NESNWEN_stack⟩]

theorem negativesNESNWEN_map_word : negativesNESNWEN.map RejectedWitness.word = negativeWordsNESNWEN := rfl

end MapFolding.GluingCandidate.SevenJunctionsInternal
