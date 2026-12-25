import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile

/-! Static stack refutations for the five-ray reduction. -/

namespace MapFolding.GluingCandidate.FiveRayCertificatesInternal

open Cslib.Logic.PL

structure Refutation where
  word : List Junction
  unsat : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem refutation0 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESENENWEN"

private theorem refutation1 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESENENWES"

private theorem refutation2 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWEN"

private theorem refutation3 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWES"

private theorem refutation4 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .east, .south, .east, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESESESWN"

private theorem refutation5 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESNWEN-stack"

private theorem refutation6 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESNWESEN"

private theorem refutation7 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .north, .west, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESNWS"

private theorem refutation8 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESSWEN-stack"

private theorem refutation9 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESSWES-stack"

private theorem refutation10 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESSWN"

private theorem refutation11 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWEN"

private theorem refutation12 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWES"

private theorem refutation13 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWN"

private theorem refutation14 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NESWSEN-stack"

private theorem refutation15 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESEN"

private theorem refutation16 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWEN"

private theorem refutation17 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWES"

private theorem refutation18 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .east, .south, .west, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSESWN"

private theorem refutation19 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSN"

private theorem refutation20 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSS"

private theorem refutation21 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSWSWEN"

private theorem refutation22 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .east, .south, .west, .south, .west, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NESWSWSWES"

private theorem refutation23 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNENWEN-stack"

private theorem refutation24 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NNENWES-stack"

private theorem refutation25 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .east, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NNWESNWEN"

private theorem refutation26 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NNWNENWEN"

private theorem refutation27 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .north, .west, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NNWNENWES"

private theorem refutation28 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSESWEN-stack"

private theorem refutation29 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NSESWES-stack"

private theorem refutation30 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NSWSESWEN"

private theorem refutation31 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .south, .west, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NSWSESWES"

private theorem refutation32 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENENENWEN"

private theorem refutation33 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENENENWES"

private theorem refutation34 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENESESWEN"

private theorem refutation35 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENESESWES"

private theorem refutation36 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENNNWEN"

private theorem refutation37 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENNNWES"

private theorem refutation38 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENNSWES"

private theorem refutation39 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWENNWEN"

private theorem refutation40 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWENNWES"

private theorem refutation41 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENNWNES"

private theorem refutation42 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENSNWEN"

private theorem refutation43 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENSSWEN"

private theorem refutation44 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENSWENES"

private theorem refutation45 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWENSWES"

private theorem refutation46 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENSWSEN"

private theorem refutation47 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWENWEN-stack"

private theorem refutation48 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWENWES-stack"

private theorem refutation49 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENES"

private theorem refutation50 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENWEN"

private theorem refutation51 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNENWES"

private theorem refutation52 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWENWNES"

private theorem refutation53 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNWNWES"

private theorem refutation54 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .north, .west, .north, .west, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWENWNWSWEN"

private theorem refutation55 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .north, .east, .north, .west, .east, .south].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESENENWES"

private theorem refutation56 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .east, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESESESWEN"

private theorem refutation57 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESSSWEN"

private theorem refutation58 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWESSWEN"

private theorem refutation59 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESSWSEN"

private theorem refutation60 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/SevenJunctions/NWESWEN-stack"

private theorem refutation61 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FourRayCompleteness/NWESWSEN"

private theorem refutation62 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .east, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESWSESEN"

private theorem refutation63 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .east, .south, .west, .south, .east, .south, .west, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWESWSESWEN"

private theorem refutation64 :
    ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false [.north, .west, .south, .east, .south, .west, .south, .east, .north].get)).Satisfiable := by
  refute_cnf_file "Certificates/FiveRayCompleteness/NWSESWSEN"

def refutations : List Refutation := [
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .east, .north], refutation0⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .east, .south], refutation1⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .east, .north], refutation2⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .east, .south], refutation3⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .north], refutation4⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .north], refutation5⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .north], refutation6⟩,
  ⟨[.north, .east, .south, .north, .west, .south], refutation7⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .north], refutation8⟩,
  ⟨[.north, .east, .south, .south, .west, .east, .south], refutation9⟩,
  ⟨[.north, .east, .south, .south, .west, .north], refutation10⟩,
  ⟨[.north, .east, .south, .west, .east, .north], refutation11⟩,
  ⟨[.north, .east, .south, .west, .east, .south], refutation12⟩,
  ⟨[.north, .east, .south, .west, .north], refutation13⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .north], refutation14⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .north], refutation15⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .east, .north], refutation16⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .east, .south], refutation17⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .north], refutation18⟩,
  ⟨[.north, .east, .south, .west, .south, .north], refutation19⟩,
  ⟨[.north, .east, .south, .west, .south, .south], refutation20⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .east, .north], refutation21⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .east, .south], refutation22⟩,
  ⟨[.north, .north, .east, .north, .west, .east, .north], refutation23⟩,
  ⟨[.north, .north, .east, .north, .west, .east, .south], refutation24⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .west, .east, .north], refutation25⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .west, .east, .north], refutation26⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .west, .east, .south], refutation27⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .north], refutation28⟩,
  ⟨[.north, .south, .east, .south, .west, .east, .south], refutation29⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .west, .east, .north], refutation30⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .west, .east, .south], refutation31⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .north], refutation32⟩,
  ⟨[.north, .west, .east, .north, .east, .north, .east, .north, .west, .east, .south], refutation33⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .north], refutation34⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .east, .south, .west, .east, .south], refutation35⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .west, .east, .north], refutation36⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .west, .east, .south], refutation37⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .west, .east, .south], refutation38⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .north], refutation39⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .south], refutation40⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .north, .east, .south], refutation41⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .west, .east, .north], refutation42⟩,
  ⟨[.north, .west, .east, .north, .south, .south, .west, .east, .north], refutation43⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .north, .east, .south], refutation44⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .south], refutation45⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .south, .east, .north], refutation46⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north], refutation47⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south], refutation48⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .east, .south], refutation49⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .north], refutation50⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .north, .west, .east, .south], refutation51⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .south], refutation52⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .north, .west, .east, .south], refutation53⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .west, .south, .west, .east, .north], refutation54⟩,
  ⟨[.north, .west, .east, .south, .east, .north, .east, .north, .west, .east, .south], refutation55⟩,
  ⟨[.north, .west, .east, .south, .east, .south, .east, .south, .west, .east, .north], refutation56⟩,
  ⟨[.north, .west, .east, .south, .south, .south, .west, .east, .north], refutation57⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .east, .north], refutation58⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .south, .east, .north], refutation59⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north], refutation60⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .north], refutation61⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .east, .north], refutation62⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .south, .west, .east, .north], refutation63⟩,
  ⟨[.north, .west, .south, .east, .south, .west, .south, .east, .north], refutation64⟩
  ]

end MapFolding.GluingCandidate.FiveRayCertificatesInternal
