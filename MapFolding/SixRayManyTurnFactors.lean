import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile

/-! LRAT refutations of additional factors in the six-ray classification. -/

namespace MapFolding.GluingCandidate

open Cslib.Logic.PL

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem factor0 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESENENNWEN"

private theorem factor1 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESENENSWES"

private theorem factor2 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESENENWNES"

private theorem factor3 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESENENWSEN"

private theorem factor4 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESESNWEN"

private theorem factor5 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESESSWEN"

private theorem factor6 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESESSWES"

private theorem factor7 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESESWSEN"

private theorem factor8 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .west, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESWENSWES"

private theorem factor9 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .west, .east, .north, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESWENSWN"

private theorem factor10 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESWSESWEN"

private theorem factor11 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESWSESWES"

private theorem factor12 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESESWSESWN"

private theorem factor13 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNENENWEN"

private theorem factor14 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNESESWEN"

private theorem factor15 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .east, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWESESEN"

private theorem factor16 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWESNWEN"

private theorem factor17 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .east, .south, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWESWSWES"

private theorem factor18 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .north, .west, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWNWNWEN"

private theorem factor19 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .north, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWNWSWEN"

private theorem factor20 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .north, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESNWNWSWES"

private theorem factor21 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSENENWEN"

private theorem factor22 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSENENWES"

private theorem factor23 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSESESWEN"

private theorem factor24 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSESESWES"

private theorem factor25 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .south, .west, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSWSWNWEN"

private theorem factor26 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .south, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSWSWSWEN"

private theorem factor27 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .south, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESSWSWSWES"

private theorem factor28 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSESESEN"

private theorem factor29 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSESWSEN"

private theorem factor30 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSESWSWEN"

private theorem factor31 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSESWSWES"

private theorem factor32 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWENENWEN"

private theorem factor33 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .east, .north, .east, .north, .west, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWENENWS"

private theorem factor34 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWESESWEN"

private theorem factor35 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWESESWN"

private theorem factor36 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWSNWEN"

private theorem factor37 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWSSWEN"

private theorem factor38 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWSSWES"

private theorem factor39 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NESWSWSWSEN"

private theorem factor40 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENENENWEN"

private theorem factor41 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENENENWES"

private theorem factor42 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENESESWEN"

private theorem factor43 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENESESWES"

private theorem factor44 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNENWEN"

private theorem factor45 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNENWES"

private theorem factor46 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .west, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNWNWEN"

private theorem factor47 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNWNWES"

private theorem factor48 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNWSWEN"

private theorem factor49 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .north, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNENWNWSWES"

private theorem factor50 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .south, .west, .south, .west, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNESWSWNWEN"

private theorem factor51 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .south, .west, .south, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNESWSWNWES"

private theorem factor52 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .east, .south, .north, .west, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNWESNWESEN"

private theorem factor53 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .north, .west, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNWNWESNWEN"

private theorem factor54 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .north, .west, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNWNWNENWEN"

private theorem factor55 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .north, .west, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NNWNWNENWES"

private theorem factor56 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .north, .west, .north, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSENWNWSWEN"

private theorem factor57 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .north, .west, .north, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSENWNWSWES"

private theorem factor58 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESENENWEN"

private theorem factor59 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESENENWES"

private theorem factor60 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESESESWEN"

private theorem factor61 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESESESWES"

private theorem factor62 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSESWEN"

private theorem factor63 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSESWES"

private theorem factor64 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .west, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSWNWEN"

private theorem factor65 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSWNWES"

private theorem factor66 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSWSWEN"

private theorem factor67 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .south, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSESWSWSWES"

private theorem factor68 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .west, .south, .west, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSWSWENSWES"

private theorem factor69 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .west, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSWSWSESWEN"

private theorem factor70 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .west, .south, .west, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NSWSWSESWES"

private theorem factor71 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENENNWEN"

private theorem factor72 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENENNWES"

private theorem factor73 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENENSWES"

private theorem factor74 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENENWNES"

private theorem factor75 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .west, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENWESNWEN"

private theorem factor76 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .west, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENWNENWEN"

private theorem factor77 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .west, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENENWNENWES"

private theorem factor78 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENESESNWEN"

private theorem factor79 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENESESSWES"

private theorem factor80 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENESESWNES"

private theorem factor81 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENESESWSEN"

private theorem factor82 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNENENWEN"

private theorem factor83 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNENENWES"

private theorem factor84 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNESESWEN"

private theorem factor85 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNESESWES"

private theorem factor86 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .south, .west, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNSWENES"

private theorem factor87 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .west, .north, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNWNENES"

private theorem factor88 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .west, .north, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENNWNWNWES"

private theorem factor89 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSESESWES"

private theorem factor90 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .north, .west, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSNWESEN"

private theorem factor91 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .east, .north, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSWENENES"

private theorem factor92 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .east, .north, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSWENSEN"

private theorem factor93 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSWENSWES"

private theorem factor94 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSWSESEN"

private theorem factor95 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .south, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENSWSWNWES"

private theorem factor96 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNENENES"

private theorem factor97 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNENWNES"

private theorem factor98 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNENWNWES"

private theorem factor99 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNWESESWES"

private theorem factor100 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .north, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNWNNWES"

private theorem factor101 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNWNWNES"

private theorem factor102 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWENWNWSSWEN"

private theorem factor103 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .north, .east, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESENENWNES"

private theorem factor104 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .north, .east, .north, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESENENWSEN"

private theorem factor105 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .south, .east, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESESESSWEN"

private theorem factor106 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESESESWSEN"

private theorem factor107 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESESWSESWEN"

private theorem factor108 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESSENENWES"

private theorem factor109 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESSESESWEN"

private theorem factor110 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .north, .west, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESSNWESEN"

private theorem factor111 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .west, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESSWSESEN"

private theorem factor112 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .east, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESWSESESEN"

private theorem factor113 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESWSESWSEN"

private theorem factor114 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESWSWESESWEN"

private theorem factor115 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .west, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWESWSWSWSEN"

private theorem factor116 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .south, .east, .south, .north, .west, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWSESNWESEN"

private theorem factor117 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .south, .east, .south, .west, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWSESWSESEN"

private theorem factor118 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .south, .west, .east, .north, .south, .west, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SixRayManyTurns/NWSWENSWENES"

private def factors :
    Array {w : List Junction // ¬ (DiagramSAT.stackProblem
      (Assignment.fromJunctions false w.get)).Satisfiable} := #[
  ⟨[.north, .east, .south, .east, .north, .east, .north, .north, .west, .east, .north], factor0⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .south, .west, .east, .south], factor1⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .north, .east, .south], factor2⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .south, .east, .north], factor3⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .north, .west, .east, .north], factor4⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .south, .west, .east, .north], factor5⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .south, .west, .east, .south], factor6⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .south, .east, .north], factor7⟩,
  ⟨[.north, .east, .south, .east, .south, .west, .east, .north, .south, .west, .east, .south], factor8⟩,
  ⟨[.north, .east, .south, .east, .south, .west, .east, .north, .south, .west, .north], factor9⟩,
  ⟨[.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north], factor10⟩,
  ⟨[.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .south], factor11⟩,
  ⟨[.north, .east, .south, .east, .south, .west, .south, .east, .south, .west, .north], factor12⟩,
  ⟨[.north, .east, .south, .north, .east, .north, .east, .north, .west, .east, .north], factor13⟩,
  ⟨[.north, .east, .south, .north, .east, .south, .east, .south, .west, .east, .north], factor14⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .south, .east, .north], factor15⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .north, .west, .east, .north], factor16⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .west, .south, .west, .east, .south], factor17⟩,
  ⟨[.north, .east, .south, .north, .west, .north, .west, .north, .west, .east, .north], factor18⟩,
  ⟨[.north, .east, .south, .north, .west, .north, .west, .south, .west, .east, .north], factor19⟩,
  ⟨[.north, .east, .south, .north, .west, .north, .west, .south, .west, .east, .south], factor20⟩,
  ⟨[.north, .east, .south, .south, .east, .north, .east, .north, .west, .east, .north], factor21⟩,
  ⟨[.north, .east, .south, .south, .east, .north, .east, .north, .west, .east, .south], factor22⟩,
  ⟨[.north, .east, .south, .south, .east, .south, .east, .south, .west, .east, .north], factor23⟩,
  ⟨[.north, .east, .south, .south, .east, .south, .east, .south, .west, .east, .south], factor24⟩,
  ⟨[.north, .east, .south, .south, .west, .south, .west, .north, .west, .east, .north], factor25⟩,
  ⟨[.north, .east, .south, .south, .west, .south, .west, .south, .west, .east, .north], factor26⟩,
  ⟨[.north, .east, .south, .south, .west, .south, .west, .south, .west, .east, .south], factor27⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .south, .east, .north], factor28⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .south, .east, .north], factor29⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .south, .west, .east, .north], factor30⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .south, .west, .east, .south], factor31⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .east, .north, .west, .east, .north], factor32⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .east, .north, .east, .north, .west, .south], factor33⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .east, .north], factor34⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .north], factor35⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .north, .west, .east, .north], factor36⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .south, .west, .east, .north], factor37⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .south, .west, .east, .south], factor38⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .south, .east, .north], factor39⟩,
  ⟨[.north, .north, .east, .north, .east, .north, .east, .north, .west, .east, .north], factor40⟩,
  ⟨[.north, .north, .east, .north, .east, .north, .east, .north, .west, .east, .south], factor41⟩,
  ⟨[.north, .north, .east, .north, .east, .south, .east, .south, .west, .east, .north], factor42⟩,
  ⟨[.north, .north, .east, .north, .east, .south, .east, .south, .west, .east, .south], factor43⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .east, .north, .west, .east, .north], factor44⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .east, .north, .west, .east, .south], factor45⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .west, .north, .west, .east, .north], factor46⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .west, .north, .west, .east, .south], factor47⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .west, .south, .west, .east, .north], factor48⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .west, .south, .west, .east, .south], factor49⟩,
  ⟨[.north, .north, .east, .south, .west, .south, .west, .north, .west, .east, .north], factor50⟩,
  ⟨[.north, .north, .east, .south, .west, .south, .west, .north, .west, .east, .south], factor51⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .west, .east, .south, .east, .north], factor52⟩,
  ⟨[.north, .north, .west, .north, .west, .east, .south, .north, .west, .east, .north], factor53⟩,
  ⟨[.north, .north, .west, .north, .west, .north, .east, .north, .west, .east, .north], factor54⟩,
  ⟨[.north, .north, .west, .north, .west, .north, .east, .north, .west, .east, .south], factor55⟩,
  ⟨[.north, .south, .east, .north, .west, .north, .west, .south, .west, .east, .north], factor56⟩,
  ⟨[.north, .south, .east, .north, .west, .north, .west, .south, .west, .east, .south], factor57⟩,
  ⟨[.north, .south, .east, .south, .east, .north, .east, .north, .west, .east, .north], factor58⟩,
  ⟨[.north, .south, .east, .south, .east, .north, .east, .north, .west, .east, .south], factor59⟩,
  ⟨[.north, .south, .east, .south, .east, .south, .east, .south, .west, .east, .north], factor60⟩,
  ⟨[.north, .south, .east, .south, .east, .south, .east, .south, .west, .east, .south], factor61⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north], factor62⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .east, .south, .west, .east, .south], factor63⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .west, .north, .west, .east, .north], factor64⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .west, .north, .west, .east, .south], factor65⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .west, .south, .west, .east, .north], factor66⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .west, .south, .west, .east, .south], factor67⟩,
  ⟨[.north, .south, .west, .south, .west, .east, .north, .south, .west, .east, .south], factor68⟩,
  ⟨[.north, .south, .west, .south, .west, .south, .east, .south, .west, .east, .north], factor69⟩,
  ⟨[.north, .south, .west, .south, .west, .south, .east, .south, .west, .east, .south], factor70⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .north, .west, .east, .north], factor71⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .north, .west, .east, .south], factor72⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .south, .west, .east, .south], factor73⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .west, .north, .east, .south], factor74⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .west, .east, .south, .north, .west, .east, .north], factor75⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .east, .north, .west, .east, .north], factor76⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .west, .north, .east, .north, .west, .east, .south], factor77⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .north, .west, .east, .north], factor78⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .south, .west, .east, .south], factor79⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .north, .east, .south], factor80⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .south, .east, .north], factor81⟩,
  ⟨[.north, .west, .east, .north, .north, .east, .north, .east, .north, .west, .east, .north], factor82⟩,
  ⟨[.north, .west, .east, .north, .north, .east, .north, .east, .north, .west, .east, .south], factor83⟩,
  ⟨[.north, .west, .east, .north, .north, .east, .south, .east, .south, .west, .east, .north], factor84⟩,
  ⟨[.north, .west, .east, .north, .north, .east, .south, .east, .south, .west, .east, .south], factor85⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .west, .east, .north, .east, .south], factor86⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .north, .east, .north, .east, .south], factor87⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .north, .west, .north, .west, .east, .south], factor88⟩,
  ⟨[.north, .west, .east, .north, .south, .east, .south, .east, .south, .west, .east, .south], factor89⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .west, .east, .south, .east, .north], factor90⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .east, .north, .east, .south], factor91⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .south, .east, .north], factor92⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .south, .west, .east, .south], factor93⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .south, .east, .south, .east, .north], factor94⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .south, .west, .north, .west, .east, .south], factor95⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .east, .north, .east, .south], factor96⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .north, .east, .south], factor97⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .north, .west, .east, .south], factor98⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .east, .south, .east, .south, .west, .east, .south], factor99⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .north, .west, .east, .south], factor100⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .west, .north, .east, .south], factor101⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .south, .south, .west, .east, .north], factor102⟩,
  ⟨[.north, .west, .east, .south, .east, .north, .east, .north, .west, .north, .east, .south], factor103⟩,
  ⟨[.north, .west, .east, .south, .east, .north, .east, .north, .west, .south, .east, .north], factor104⟩,
  ⟨[.north, .west, .east, .south, .east, .south, .east, .south, .south, .west, .east, .north], factor105⟩,
  ⟨[.north, .west, .east, .south, .east, .south, .east, .south, .west, .south, .east, .north], factor106⟩,
  ⟨[.north, .west, .east, .south, .east, .south, .west, .south, .east, .south, .west, .east, .north], factor107⟩,
  ⟨[.north, .west, .east, .south, .south, .east, .north, .east, .north, .west, .east, .south], factor108⟩,
  ⟨[.north, .west, .east, .south, .south, .east, .south, .east, .south, .west, .east, .north], factor109⟩,
  ⟨[.north, .west, .east, .south, .south, .north, .west, .east, .south, .east, .north], factor110⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .south, .east, .south, .east, .north], factor111⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .east, .south, .east, .north], factor112⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .west, .south, .east, .north], factor113⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .west, .east, .south, .east, .south, .west, .east, .north], factor114⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .west, .south, .west, .south, .east, .north], factor115⟩,
  ⟨[.north, .west, .south, .east, .south, .north, .west, .east, .south, .east, .north], factor116⟩,
  ⟨[.north, .west, .south, .east, .south, .west, .south, .east, .south, .east, .north], factor117⟩,
  ⟨[.north, .west, .south, .west, .east, .north, .south, .west, .east, .north, .east, .south], factor118⟩,
]

/-- Return the refuted factor at a certificate index. -/
def sixManyTurnFactor (i : Nat) : Option {w : List Junction //
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false w.get)).Satisfiable} :=
  factors[i]?

end MapFolding.GluingCandidate
