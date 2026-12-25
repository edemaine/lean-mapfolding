import MapFolding.FiveRayCertificates
import MapFolding.SixRayFourTurnCertificatesDiagrams

/-! Checked drawings and refuted factors for the six-ray, four-turn reduction. -/

namespace MapFolding.GluingCandidate

open Cslib.Logic.PL

/-- A word whose static folding constraints have a checked refutation. -/
structure RayWordRefutation where
  word : List Junction
  unsat : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def sixFourTurnRefutations : List RayWordRefutation := [
  ⟨[.north, .east, .south, .east, .north, .east, .north, .north, .west, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENNWS"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .south, .west, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENSWN"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .north, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENWNN"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .north, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENWNS"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENWSN"⟩,
  ⟨[.north, .east, .south, .east, .north, .east, .north, .west, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESENENWSS"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .north, .west, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESESESNWS"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .south, .west, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESESESSWN"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESESESWSN"⟩,
  ⟨[.north, .east, .south, .east, .south, .east, .south, .west, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESESESWSS"⟩,
  ⟨[.north, .east, .south, .north, .east, .north, .east, .north, .west, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNENENWS"⟩,
  ⟨[.north, .east, .south, .north, .south, .west, .east, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNSWENES"⟩,
  ⟨[.north, .east, .south, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNSWES"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWESESN"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .east, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWESESS"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWESNES"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .north, .west, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWESNWS"⟩,
  ⟨[.north, .east, .south, .north, .west, .east, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWESS"⟩,
  ⟨[.north, .east, .south, .north, .west, .north, .east, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWNENES"⟩,
  ⟨[.north, .east, .south, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESNWNES"⟩,
  ⟨[.north, .east, .south, .south, .east, .south, .east, .south, .west, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSESESWN"⟩,
  ⟨[.north, .east, .south, .south, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSNWEN"⟩,
  ⟨[.north, .east, .south, .south, .north, .west, .east, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSNWESEN"⟩,
  ⟨[.north, .east, .south, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSSWEN"⟩,
  ⟨[.north, .east, .south, .south, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESSSWES"⟩,
  ⟨[.north, .east, .south, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSWSEN"⟩,
  ⟨[.north, .east, .south, .south, .west, .south, .east, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESSWSESEN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESESN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .east, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESESS"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESS"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESWSN"⟩,
  ⟨[.north, .east, .south, .west, .south, .east, .south, .west, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSESWSS"⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .south, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSWSWSN"⟩,
  ⟨[.north, .east, .south, .west, .south, .west, .south, .west, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NESWSWSWSS"⟩,
  ⟨[.north, .north, .east, .north, .south, .west, .east, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNENSWENES"⟩,
  ⟨[.north, .north, .east, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNENSWES"⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .east, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNENWNENES"⟩,
  ⟨[.north, .north, .east, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNENWNES"⟩,
  ⟨[.north, .north, .south, .west, .east, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNSWENSWES"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NNWESNNWEN"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .north, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWESNNWES"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWESNSWES"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .west, .east, .south, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWESNWESS"⟩,
  ⟨[.north, .north, .west, .east, .south, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWESNWNES"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NNWNENNWEN"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .north, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWNENNWES"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWNENSWES"⟩,
  ⟨[.north, .north, .west, .north, .east, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NNWNENWNES"⟩,
  ⟨[.north, .south, .east, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSESSWEN"⟩,
  ⟨[.north, .south, .east, .south, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NSESSWES"⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSESWSEN"⟩,
  ⟨[.north, .south, .east, .south, .west, .south, .east, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSESWSESEN"⟩,
  ⟨[.north, .south, .north, .west, .east, .south, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSNWESNWEN"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSWSESNWEN"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSWSESSWEN"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NSWSESSWES"⟩,
  ⟨[.north, .south, .west, .south, .east, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NSWSESWSEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNNNWEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .north, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNNNWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNNSWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNNWNES"⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .north, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNSNWEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNSSWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNSWNES"⟩,
  ⟨[.north, .west, .east, .north, .north, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNSWSEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .north, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENNWNNES"⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .north, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENSNNWES"⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENSNSWES"⟩,
  ⟨[.north, .west, .east, .north, .south, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENSNWNES"⟩,
  ⟨[.north, .west, .east, .north, .south, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWENSSSWEN"⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .south, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWENSWSNES"⟩,
  ⟨[.north, .west, .east, .south, .south, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWESSNWNES"⟩,
  ⟨[.north, .west, .east, .south, .south, .north, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWESSNWSEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWESSSSWEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWESSSWSEN"⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .south, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWESSWSSEN"⟩,
  ⟨[.north, .west, .south, .east, .south, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/SixRayFourTurns/NWSESNWNES"⟩,
  ⟨[.north, .west, .south, .east, .south, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/SixRayFourTurns/NWSESSWSEN"⟩
  ]

/-- Turn blocks between successive rays in the remaining four-turn patterns. -/
def sixFourTurnBlocks : Fin 90 → List (Fin 4) := ![
  [0, 0, 0, 3, 3],
  [0, 0, 1, 3, 1],
  [0, 0, 1, 3, 2],
  [0, 0, 2, 1, 3],
  [0, 0, 2, 3, 2],
  [0, 0, 3, 0, 3],
  [0, 0, 3, 2, 1],
  [0, 0, 3, 3, 0],
  [0, 1, 0, 3, 1],
  [0, 1, 0, 3, 2],
  [0, 1, 1, 1, 2],
  [0, 1, 2, 1, 1],
  [0, 1, 2, 1, 2],
  [0, 1, 2, 2, 2],
  [0, 1, 3, 0, 1],
  [0, 1, 3, 0, 2],
  [0, 1, 3, 1, 0],
  [0, 1, 3, 2, 0],
  [0, 2, 0, 1, 3],
  [0, 2, 0, 3, 2],
  [0, 2, 1, 0, 3],
  [0, 2, 1, 2, 1],
  [0, 2, 1, 3, 0],
  [0, 2, 2, 1, 2],
  [0, 2, 3, 0, 2],
  [0, 2, 3, 2, 0],
  [0, 3, 0, 0, 3],
  [0, 3, 0, 2, 1],
  [0, 3, 0, 3, 0],
  [0, 3, 2, 0, 1],
  [0, 3, 2, 1, 0],
  [0, 3, 3, 0, 0],
  [1, 0, 0, 3, 1],
  [1, 0, 0, 3, 2],
  [1, 0, 1, 1, 2],
  [1, 0, 2, 1, 1],
  [1, 0, 2, 1, 2],
  [1, 0, 2, 2, 2],
  [1, 0, 3, 0, 1],
  [1, 0, 3, 0, 2],
  [1, 0, 3, 1, 0],
  [1, 0, 3, 2, 0],
  [1, 1, 0, 1, 2],
  [1, 1, 1, 0, 2],
  [1, 1, 1, 2, 0],
  [1, 2, 0, 1, 1],
  [1, 2, 0, 1, 2],
  [1, 2, 0, 2, 2],
  [1, 2, 1, 0, 1],
  [1, 2, 1, 0, 2],
  [1, 2, 1, 1, 0],
  [1, 2, 1, 2, 0],
  [1, 2, 2, 0, 2],
  [1, 2, 2, 2, 0],
  [1, 3, 0, 0, 1],
  [1, 3, 0, 0, 2],
  [1, 3, 0, 1, 0],
  [1, 3, 0, 2, 0],
  [1, 3, 1, 0, 0],
  [1, 3, 2, 0, 0],
  [2, 0, 0, 1, 3],
  [2, 0, 0, 3, 2],
  [2, 0, 1, 0, 3],
  [2, 0, 1, 2, 1],
  [2, 0, 1, 3, 0],
  [2, 0, 2, 1, 2],
  [2, 0, 3, 0, 2],
  [2, 0, 3, 2, 0],
  [2, 1, 0, 0, 3],
  [2, 1, 0, 2, 1],
  [2, 1, 0, 3, 0],
  [2, 1, 2, 0, 1],
  [2, 1, 2, 1, 0],
  [2, 1, 3, 0, 0],
  [2, 2, 0, 1, 2],
  [2, 2, 1, 0, 2],
  [2, 2, 1, 2, 0],
  [2, 3, 0, 0, 2],
  [2, 3, 0, 2, 0],
  [2, 3, 2, 0, 0],
  [3, 0, 0, 0, 3],
  [3, 0, 0, 2, 1],
  [3, 0, 0, 3, 0],
  [3, 0, 2, 0, 1],
  [3, 0, 2, 1, 0],
  [3, 0, 3, 0, 0],
  [3, 2, 0, 0, 1],
  [3, 2, 0, 1, 0],
  [3, 2, 1, 0, 0],
  [3, 3, 0, 0, 0]
  ]

private def sixFourTurnChoices : Fin 90 → Array Nat := ![
  #[764, 780, 972, 778, 782, 968, 776, 760, 764, 780, 972, 778, 782, 968, 776, 760, 764, 780, 972, 778, 782, 968, 776, 760, 764, 780, 972, 778, 782, 968, 776, 760],
  #[380, 380, 396, 396, 188, 188, 204, 204, 200, 200, 184, 184, 460, 460, 476, 476, 472, 472, 456, 456, 188, 188, 204, 204, 200, 200, 184, 184, 392, 392, 376, 376],
  #[380, 202, 396, 396, 188, 186, 204, 204, 200, 200, 184, 184, 460, 186, 476, 476, 472, 472, 456, 456, 188, 186, 204, 204, 200, 200, 184, 184, 392, 392, 376, 376],
  #[428, 444, 188, 204, 200, 184, 990, 842, 846, 986, 188, 204, 200, 184, 492, 508, 504, 488, 188, 204, 200, 184, 990, 842, 846, 986, 188, 204, 200, 184, 440, 424],
  #[2183, 202, 190, 2691, 2615, 186, 206, 2259, 2247, 202, 190, 2627, 2679, 186, 206, 2195, 2215, 202, 190, 2659, 2647, 186, 206, 2227, 2279, 202, 190, 2595, 2711, 186, 206, 2163],
  #[636, 652, 5569, 730, 412, 5537, 940, 650, 654, 936, 5505, 857, 728, 5473, 648, 632, 636, 652, 5041, 730, 633, 5009, 940, 650, 654, 936, 4977, 408, 728, 4945, 648, 632],
  #[5585, 844, 202, 202, 190, 190, 988, 5553, 5521, 984, 186, 186, 206, 206, 840, 5489, 5057, 844, 202, 202, 190, 190, 988, 5025, 4993, 984, 186, 186, 206, 206, 840, 4961],
  #[764, 764, 780, 780, 972, 972, 778, 778, 782, 782, 968, 968, 776, 776, 760, 760, 764, 764, 780, 780, 972, 972, 778, 778, 782, 782, 968, 968, 776, 776, 760, 760],
  #[809, 809, 793, 793, 5441, 5425, 5409, 5393, 92, 92, 108, 5361, 140, 140, 156, 156, 152, 152, 136, 136, 4913, 104, 88, 88, 585, 585, 569, 4881, 4865, 4849, 4833, 4817],
  #[809, 809, 793, 793, 2903, 186, 206, 2579, 92, 202, 190, 2915, 140, 186, 156, 156, 152, 152, 136, 136, 2935, 186, 88, 88, 585, 585, 190, 2883, 3095, 186, 206, 2435],
  #[3767, 539, 220, 4547, 4439, 216, 4775, 3875, 3863, 4787, 220, 4451, 4535, 216, 76, 3779, 3799, 72, 220, 4515, 4471, 216, 4807, 3843, 3895, 4755, 220, 4419, 4567, 216, 559, 3747],
  #[5457, 841, 825, 825, 314, 314, 314, 314, 220, 220, 220, 220, 236, 236, 252, 5377, 4929, 248, 232, 232, 216, 216, 216, 216, 334, 334, 334, 334, 617, 617, 601, 4897],
  #[3287, 507, 825, 825, 314, 216, 314, 314, 220, 234, 220, 220, 236, 216, 300, 3299, 3319, 296, 232, 232, 216, 216, 216, 216, 334, 234, 220, 334, 617, 216, 527, 3267],
  #[87, 139, 63, 355, 314, 314, 314, 314, 220, 220, 220, 220, 343, 75, 78, 99, 119, 74, 95, 323, 216, 216, 216, 216, 334, 334, 334, 334, 375, 43, 159, 67],
  #[472, 472, 472, 472, 456, 456, 456, 456, 188, 188, 188, 188, 204, 204, 204, 204, 200, 200, 200, 200, 184, 184, 184, 184, 392, 392, 392, 392, 376, 376, 376, 376],
  #[472, 472, 472, 472, 456, 456, 456, 456, 188, 138, 188, 188, 204, 90, 204, 204, 200, 200, 200, 200, 184, 184, 184, 184, 392, 392, 392, 392, 376, 376, 376, 376],
  #[472, 472, 472, 472, 456, 456, 456, 456, 188, 188, 188, 188, 204, 204, 204, 204, 200, 200, 200, 200, 184, 184, 184, 184, 392, 392, 392, 392, 376, 376, 376, 376],
  #[472, 472, 472, 472, 456, 456, 456, 456, 188, 458, 186, 186, 204, 204, 204, 378, 200, 200, 200, 200, 184, 184, 184, 184, 392, 392, 392, 392, 376, 376, 376, 376],
  #[380, 396, 188, 204, 200, 184, 460, 476, 472, 456, 188, 204, 200, 184, 392, 376, 380, 396, 188, 204, 200, 184, 460, 476, 472, 456, 188, 204, 200, 184, 392, 376],
  #[2311, 202, 190, 2979, 2743, 186, 206, 2483, 2471, 202, 190, 2755, 2967, 186, 206, 2323, 2343, 202, 190, 2947, 2775, 186, 206, 2451, 2503, 202, 190, 2723, 2999, 186, 206, 2291],
  #[905, 889, 5953, 873, 92, 5921, 140, 156, 152, 136, 5889, 88, 750, 5857, 958, 666, 670, 954, 5329, 746, 92, 5297, 140, 156, 152, 136, 5265, 88, 761, 5233, 745, 729],
  #[5969, 921, 475, 475, 220, 220, 236, 5937, 5905, 232, 216, 216, 238, 238, 1036, 5873, 5345, 1032, 234, 234, 220, 220, 236, 5313, 5281, 232, 216, 216, 495, 495, 777, 5249],
  #[504, 504, 488, 488, 188, 188, 204, 204, 200, 200, 184, 184, 990, 990, 842, 842, 846, 846, 986, 986, 188, 188, 204, 204, 200, 200, 184, 184, 440, 440, 424, 424],
  #[3127, 443, 220, 4067, 3927, 216, 238, 3363, 3351, 234, 220, 3939, 4055, 216, 254, 3139, 3159, 250, 220, 4035, 3959, 216, 238, 3331, 3383, 234, 220, 3907, 4087, 216, 463, 3107],
  #[759, 154, 94, 1795, 1623, 219, 142, 931, 919, 138, 110, 1635, 1783, 90, 158, 771, 791, 154, 94, 1763, 1655, 106, 142, 899, 951, 138, 239, 1603, 1815, 90, 158, 739],
  #[382, 474, 202, 202, 190, 190, 462, 394, 398, 458, 186, 186, 206, 206, 478, 378, 382, 474, 202, 202, 190, 190, 462, 394, 398, 458, 186, 186, 206, 206, 478, 378],
  #[588, 604, 5825, 620, 684, 5793, 700, 618, 5681, 5665, 5649, 5633, 702, 5601, 924, 602, 606, 920, 5201, 698, 681, 5153, 665, 649, 622, 696, 5105, 680, 616, 5073, 600, 584],
  #[5841, 668, 154, 154, 94, 94, 748, 5809, 5777, 5761, 5745, 5729, 142, 142, 956, 5617, 5217, 952, 138, 138, 287, 287, 713, 5185, 5137, 744, 90, 90, 158, 158, 664, 5089],
  #[636, 636, 652, 652, 414, 5715, 730, 730, 5127, 5713, 5697, 5171, 940, 940, 650, 650, 654, 654, 936, 936, 697, 5169, 408, 408, 728, 728, 5121, 410, 648, 648, 632, 632],
  #[382, 382, 474, 474, 202, 202, 202, 202, 190, 190, 190, 190, 462, 462, 394, 394, 398, 398, 458, 458, 186, 186, 186, 186, 206, 206, 206, 206, 478, 478, 378, 378],
  #[430, 506, 844, 844, 202, 202, 202, 202, 190, 190, 190, 190, 988, 988, 494, 442, 446, 490, 984, 984, 186, 186, 186, 186, 206, 206, 206, 206, 840, 840, 510, 426],
  #[764, 764, 764, 764, 780, 780, 780, 780, 972, 972, 972, 972, 778, 778, 778, 778, 782, 782, 782, 782, 968, 968, 968, 968, 776, 776, 776, 776, 760, 760, 760, 760],
  #[393, 393, 377, 377, 4721, 361, 345, 345, 201, 201, 185, 4657, 4641, 4625, 4609, 4593, 1569, 1553, 1521, 1505, 1473, 1457, 1425, 1409, 705, 689, 657, 641, 609, 593, 561, 545],
  #[393, 393, 377, 377, 2823, 186, 345, 345, 201, 201, 190, 2867, 3047, 186, 206, 2419, 1585, 202, 190, 1537, 1489, 186, 206, 1441, 721, 202, 190, 673, 625, 186, 206, 577],
  #[3719, 329, 220, 4499, 4391, 216, 4705, 3827, 3815, 4577, 220, 4403, 4487, 216, 169, 3731, 1393, 1377, 220, 1361, 1345, 216, 1329, 1313, 529, 513, 220, 497, 481, 216, 465, 449],
  #[4737, 425, 409, 409, 168, 168, 168, 168, 120, 120, 120, 120, 313, 313, 297, 4689, 2097, 2081, 2049, 2033, 1969, 1953, 1921, 1905, 1249, 1233, 1201, 1185, 1121, 1105, 1073, 1057],
  #[3207, 491, 409, 409, 168, 168, 168, 168, 120, 120, 120, 120, 313, 216, 479, 3251, 2113, 475, 220, 2065, 1985, 216, 238, 1937, 1265, 234, 220, 1217, 1137, 216, 495, 1089],
  #[23, 123, 15, 291, 168, 168, 168, 168, 120, 120, 120, 120, 279, 27, 111, 35, 55, 2145, 2129, 259, 247, 2017, 2001, 131, 151, 1297, 1281, 227, 311, 1169, 1153, 3],
  #[152, 152, 152, 152, 136, 136, 136, 136, 281, 281, 249, 4673, 88, 88, 88, 88, 1889, 1873, 1841, 1825, 1713, 1697, 1681, 1665, 1025, 1009, 977, 961, 865, 849, 817, 801],
  #[152, 152, 152, 152, 136, 136, 136, 136, 281, 281, 265, 1731, 88, 88, 88, 88, 887, 154, 94, 1857, 1745, 1729, 142, 995, 1041, 138, 287, 993, 881, 90, 158, 833],
  #[152, 152, 152, 152, 136, 136, 136, 136, 233, 217, 104, 104, 88, 88, 88, 88, 1809, 1793, 1777, 1761, 1649, 1633, 1617, 1601, 945, 929, 913, 897, 785, 769, 753, 737],
  #[152, 152, 152, 152, 136, 136, 136, 136, 398, 458, 186, 186, 88, 88, 88, 88, 382, 474, 202, 202, 190, 190, 462, 394, 398, 458, 186, 186, 206, 206, 478, 378],
  #[3559, 330, 220, 4371, 4247, 216, 318, 3699, 3687, 314, 220, 4259, 4359, 216, 334, 3571, 433, 330, 220, 417, 401, 216, 318, 385, 209, 314, 220, 193, 177, 216, 334, 161],
  #[1159, 121, 105, 2147, 2007, 122, 172, 1299, 1287, 168, 120, 2019, 2135, 25, 9, 1171, 305, 289, 273, 257, 241, 122, 172, 225, 145, 168, 120, 129, 49, 33, 17, 1],
  #[153, 137, 72, 72, 220, 220, 316, 332, 328, 312, 216, 216, 89, 73, 57, 41, 369, 353, 337, 321, 220, 220, 316, 332, 328, 312, 216, 216, 113, 97, 81, 65],
  #[328, 328, 328, 328, 312, 312, 312, 312, 216, 216, 216, 216, 216, 216, 216, 216, 4337, 4321, 4289, 4273, 4209, 4193, 4177, 4161, 3649, 3633, 3601, 3585, 3521, 3505, 3473, 3457],
  #[328, 328, 328, 328, 312, 216, 312, 312, 216, 216, 216, 216, 216, 216, 216, 216, 3543, 330, 220, 4305, 4225, 216, 318, 3619, 3665, 314, 220, 3617, 3537, 216, 334, 3489],
  #[328, 328, 328, 328, 312, 312, 312, 312, 216, 216, 216, 216, 216, 216, 216, 216, 183, 4369, 4353, 419, 407, 4257, 4241, 195, 215, 3697, 3681, 387, 439, 3569, 3553, 163],
  #[489, 489, 473, 473, 232, 232, 232, 232, 216, 216, 216, 216, 216, 216, 216, 216, 4145, 4129, 4113, 4097, 4017, 4001, 3985, 3969, 3441, 3425, 3409, 3393, 3233, 3217, 3185, 3169],
  #[489, 489, 473, 473, 232, 232, 232, 232, 216, 168, 120, 216, 216, 216, 216, 216, 1143, 411, 319, 2067, 1991, 122, 172, 1219, 1271, 168, 120, 1939, 2119, 3249, 3201, 1091],
  #[457, 441, 248, 248, 232, 232, 232, 232, 216, 216, 216, 216, 216, 216, 216, 216, 4081, 4065, 4049, 4033, 3953, 3937, 3921, 3905, 3377, 3361, 3345, 3329, 3153, 3137, 3121, 3105],
  #[521, 505, 296, 296, 232, 232, 232, 232, 216, 216, 216, 216, 216, 216, 216, 216, 623, 827, 234, 234, 220, 220, 316, 332, 328, 312, 216, 216, 3313, 3297, 3281, 3265],
  #[471, 331, 175, 1379, 1335, 4579, 4711, 515, 216, 216, 216, 216, 216, 216, 216, 216, 487, 4497, 4481, 1363, 1351, 4401, 4385, 499, 535, 3825, 3809, 1315, 1399, 3729, 3713, 451],
  #[553, 537, 74, 74, 4801, 4785, 4769, 4753, 216, 216, 216, 216, 216, 216, 216, 216, 4561, 4545, 4529, 4513, 4465, 4449, 4433, 4417, 3889, 3873, 3857, 3841, 3793, 3777, 3761, 3745],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 3073, 3057, 3025, 3009, 2849, 2833, 2801, 2785, 2561, 2545, 2529, 2513, 2401, 2385, 2369, 2353],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 631, 379, 3041, 1539, 1495, 2865, 2817, 675, 727, 347, 207, 1443, 1591, 2417, 399, 579],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 2993, 2977, 2961, 2945, 2769, 2753, 2737, 2721, 2497, 2481, 2465, 2449, 2337, 2321, 2305, 2289],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 3089, 795, 138, 138, 2929, 2913, 2897, 2881, 591, 2577, 90, 90, 158, 158, 815, 2433],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 2705, 2689, 2673, 2657, 2641, 2625, 2609, 2593, 2273, 2257, 2241, 2225, 2209, 2193, 2177, 2161],
  #[200, 200, 200, 200, 200, 200, 200, 200, 184, 184, 184, 184, 184, 184, 184, 184, 398, 398, 458, 458, 186, 186, 186, 186, 206, 206, 206, 206, 478, 478, 378, 378],
  #[380, 396, 188, 204, 200, 184, 460, 476, 472, 456, 188, 204, 200, 184, 392, 376, 380, 396, 188, 204, 200, 184, 460, 476, 472, 456, 188, 204, 200, 184, 392, 376],
  #[2375, 202, 190, 3059, 2807, 186, 206, 2547, 2535, 202, 190, 2835, 3031, 186, 206, 2387, 2407, 202, 190, 3011, 2855, 186, 206, 2515, 2567, 202, 190, 2787, 3079, 186, 206, 2355],
  #[1071, 1227, 6423, 589, 92, 6499, 140, 156, 152, 136, 6487, 88, 1151, 6435, 797, 813, 809, 793, 6455, 6195, 92, 6467, 140, 156, 152, 136, 6519, 88, 585, 6403, 6599, 6083],
  #[6759, 621, 330, 330, 220, 220, 236, 6835, 6823, 232, 216, 216, 318, 318, 829, 6771, 6791, 825, 314, 314, 220, 220, 236, 6803, 6855, 232, 216, 216, 334, 334, 617, 6739],
  #[380, 380, 396, 396, 188, 188, 204, 204, 200, 200, 184, 184, 460, 460, 476, 476, 472, 472, 456, 456, 188, 188, 204, 204, 200, 200, 184, 184, 392, 392, 376, 376],
  #[3191, 491, 220, 4131, 3991, 216, 238, 3427, 3415, 234, 220, 4003, 4119, 216, 479, 3219, 3239, 475, 220, 4099, 4023, 216, 238, 3395, 3447, 234, 220, 3971, 4151, 216, 495, 3171],
  #[823, 154, 94, 1875, 1687, 283, 142, 1011, 983, 138, 255, 1699, 1847, 90, 158, 851, 871, 154, 94, 1827, 1719, 4675, 142, 963, 1031, 138, 287, 1667, 1895, 90, 158, 803],
  #[382, 474, 202, 202, 190, 190, 462, 394, 398, 458, 186, 186, 206, 206, 478, 378, 382, 474, 202, 202, 190, 190, 462, 394, 398, 458, 186, 186, 206, 206, 478, 378],
  #[991, 1211, 6263, 6163, 1119, 6371, 1167, 1051, 1039, 1179, 6359, 205, 349, 6275, 381, 397, 393, 377, 6295, 345, 201, 6339, 6567, 6051, 6071, 6547, 6391, 6115, 6183, 6243, 6583, 6003],
  #[6631, 1257, 411, 411, 319, 319, 1241, 6707, 6695, 317, 122, 122, 172, 172, 413, 6643, 6663, 409, 168, 168, 120, 120, 313, 6675, 6721, 6705, 6689, 6673, 6657, 6641, 6625, 6609],
  #[670, 670, 954, 954, 719, 5763, 746, 746, 92, 92, 5751, 285, 140, 140, 156, 156, 152, 152, 136, 136, 281, 5731, 88, 88, 5143, 5811, 5783, 5187, 5223, 5619, 5847, 5091],
  #[623, 623, 827, 827, 234, 234, 234, 234, 220, 220, 220, 220, 316, 316, 332, 332, 328, 328, 312, 312, 216, 216, 216, 216, 6849, 6833, 6817, 6801, 6785, 6769, 6753, 6737],
  #[783, 923, 1032, 1032, 234, 234, 234, 234, 220, 220, 220, 220, 236, 236, 477, 493, 489, 473, 232, 232, 216, 216, 216, 216, 5287, 5939, 5911, 5315, 5351, 5875, 5975, 5251],
  #[846, 846, 846, 846, 986, 986, 986, 986, 188, 188, 188, 188, 204, 204, 204, 204, 200, 200, 200, 200, 184, 184, 184, 184, 4999, 5555, 5527, 5027, 5063, 5491, 5591, 4963],
  #[3479, 330, 220, 4323, 4183, 216, 318, 3635, 3607, 314, 220, 4195, 4295, 216, 334, 3507, 3527, 330, 220, 4275, 4215, 216, 318, 3587, 3655, 314, 220, 4163, 4343, 216, 334, 3459],
  #[1079, 427, 303, 2083, 1927, 122, 172, 1235, 1207, 168, 120, 1955, 2055, 315, 415, 1107, 1127, 411, 319, 2035, 1975, 122, 172, 1187, 1255, 168, 120, 1907, 2103, 4691, 4743, 1059],
  #[607, 843, 250, 250, 220, 220, 316, 332, 328, 312, 216, 216, 238, 238, 831, 619, 623, 827, 234, 234, 220, 220, 316, 332, 328, 312, 216, 216, 4935, 5379, 5463, 4899],
  #[567, 395, 4615, 1555, 1431, 203, 351, 691, 663, 363, 191, 1459, 1527, 4627, 383, 595, 615, 379, 4647, 1507, 1479, 4659, 4727, 643, 711, 347, 207, 1411, 1575, 4595, 399, 547],
  #[4839, 811, 154, 154, 94, 94, 5415, 587, 575, 5427, 106, 106, 142, 142, 799, 4851, 4871, 795, 138, 138, 4919, 5363, 5447, 4883, 591, 5395, 90, 90, 158, 158, 815, 4819],
  #[382, 382, 474, 474, 202, 202, 202, 202, 190, 190, 190, 190, 462, 462, 394, 394, 398, 398, 458, 458, 186, 186, 186, 186, 206, 206, 206, 206, 478, 478, 378, 378],
  #[959, 1193, 6215, 1131, 1087, 6323, 6529, 6035, 6023, 6321, 6305, 6099, 6151, 6225, 6209, 5987, 975, 1129, 6145, 6129, 1097, 6097, 1081, 1003, 1017, 6033, 6017, 1001, 969, 5985, 953, 937],
  #[6577, 1209, 379, 379, 6561, 1177, 1161, 6545, 6385, 6369, 6353, 6337, 6289, 6273, 6257, 6241, 6177, 6161, 347, 347, 207, 207, 1113, 6113, 6065, 1049, 1033, 6049, 399, 399, 985, 6001],
  #[606, 606, 920, 920, 671, 5667, 698, 698, 5111, 5795, 5655, 5155, 5207, 5603, 5831, 5075, 622, 622, 696, 696, 687, 5635, 680, 680, 616, 616, 5687, 651, 600, 600, 584, 584],
  #[6593, 1225, 795, 795, 138, 138, 138, 138, 6513, 6497, 6481, 6465, 6449, 6433, 6417, 6401, 591, 591, 1145, 6193, 90, 90, 90, 90, 158, 158, 158, 158, 815, 815, 1065, 6081],
  #[751, 891, 952, 952, 138, 138, 138, 138, 5271, 5923, 5895, 5299, 5335, 5859, 5959, 5235, 767, 875, 744, 744, 90, 90, 90, 90, 158, 158, 158, 158, 664, 664, 911, 731],
  #[654, 654, 654, 654, 936, 936, 936, 936, 4983, 5539, 5511, 5011, 5047, 5475, 5575, 4947, 728, 728, 728, 728, 639, 859, 410, 410, 648, 648, 648, 648, 632, 632, 632, 632],
  #[398, 398, 398, 398, 458, 458, 458, 458, 186, 186, 186, 186, 186, 186, 186, 186, 206, 206, 206, 206, 206, 206, 206, 206, 478, 478, 478, 478, 378, 378, 378, 378],
  #[398, 398, 398, 398, 458, 458, 458, 458, 186, 186, 186, 186, 186, 186, 186, 186, 206, 206, 206, 206, 206, 206, 206, 206, 478, 478, 478, 478, 378, 378, 378, 378],
  #[446, 446, 490, 490, 984, 984, 984, 984, 186, 186, 186, 186, 186, 186, 186, 186, 206, 206, 206, 206, 206, 206, 206, 206, 840, 840, 840, 840, 510, 510, 426, 426],
  #[782, 782, 782, 782, 782, 782, 782, 782, 968, 968, 968, 968, 968, 968, 968, 968, 776, 776, 776, 776, 776, 776, 776, 776, 760, 760, 760, 760, 760, 760, 760, 760]
  ]

def sixFourTurnChoice (shape : Fin 90) (a b c d e : Bool) : Nat :=
  let rays := (((a.toNat * 2 + b.toNat) * 2 + c.toNat) * 2 + d.toNat) * 2 + e.toNat
  (sixFourTurnChoices shape)[rays]?.getD 0

/-- Check a diagram or refuted factor at the indexed entry in the chosen orientation. -/
def rayWordCertified
    (diagram : Nat → Option (List Junction × List RayDiagram.Run))
    (refutation : Nat → Option RayWordRefutation) (w : List Junction) (code : Nat) : Bool :=
  let word := fiveRayOrientedWord w code
  if code / 4 % 2 = 0 then (diagram (code / 8)).any (fun d => d.1 == word)
  else (refutation (code / 8)).any (fun c => decide (c.word <:+: word))

private def completeWord (w : List Junction) : Prop :=
  FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true

private theorem complete_after_orientation (w : List Junction) (code : Nat) :
    completeWord (fiveRayOrientedWord w code) ↔ completeWord w := by
  have reverse (u : List Junction) : completeWord (reverseWord u) ↔ completeWord u := by
    unfold completeWord
    rw [solveWordCached_reverseWord, ← flatFoldable_iff_reverseWord false u]
  have reflect (u : List Junction) : completeWord (reflectWord u) ↔ completeWord u := by
    unfold completeWord
    rw [solveWordCached_reflectWord, ← flatFoldable_iff_reflectWord false u]
  by_cases direction : code % 2 = 0 <;> by_cases side : code / 2 % 2 = 0 <;>
    simp [fiveRayOrientedWord, direction, side, reverse, reflect]

theorem complete_of_rayWordCertified
    {diagram : Nat → Option (List Junction × List RayDiagram.Run)}
    {refutation : Nat → Option RayWordRefutation}
    (valid : ∀ i d, diagram i = some d → (RayDiagram.word d.2 == d.1 && RayDiagram.check d.2) = true)
    {w : List Junction} {code : Nat}
    (certified : rayWordCertified diagram refutation w code = true) : completeWord w := by
  let v := fiveRayOrientedWord w code
  apply (complete_after_orientation w code).mp
  change completeWord v
  unfold rayWordCertified at certified
  split at certified
  · cases entry : diagram (code / 8) with
    | none => simp [entry] at certified
    | some d =>
      have read : d.1 = v := by simpa only [entry, Option.any_some, beq_iff_eq] using certified
      obtain ⟨same, checked⟩ := Bool.and_eq_true_iff.mp (valid _ d entry)
      exact fun _ => (AcceptedGap.solveWordCached_iff_diagram _).mpr
        ⟨d.2, (beq_iff_eq.mp same).trans read, checked⟩
  · cases entry : refutation (code / 8) with
    | none => simp [entry] at certified
    | some c =>
      have fact : c.word <:+: v := by
        simpa only [entry, Option.any_some, decide_eq_true_eq] using certified
      obtain ⟨leading, trailing, read⟩ := fact
      rw [← read, List.append_assoc]
      exact fun layout => (c.unsat ((DiagramSAT.stackProblem_satisfiable_iff _).mpr
        (flatFoldable_of_factor false leading c.word trailing layout))).elim

/-- The low bit selects the existing certificate table or the new data.
The remaining bits use the format of the five-ray certificates. -/
def sixFourTurnCertified (w : List Junction) (choice : Nat) : Bool :=
  let code := choice / 2
  if choice % 2 = 0 then fiveRayCertified w code
  else rayWordCertified (fun i => SixRayFourTurnCertificatesInternal.diagrams[i]?) (fun i => sixFourTurnRefutations[i]?) w code

theorem complete_of_sixFourTurnCertified {w : List Junction} {choice : Nat}
    (certified : sixFourTurnCertified w choice = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  unfold sixFourTurnCertified at certified
  split at certified
  · exact complete_of_fiveRayCertified certified folded
  · refine complete_of_rayWordCertified (fun i d entry => ?_) certified folded
    obtain ⟨bound, hit⟩ := List.getElem?_eq_some_iff.mp entry
    exact List.all_eq_true.mp SixRayFourTurnCertificatesInternal.diagrams_checked d (List.mem_iff_getElem.mpr ⟨i, bound, hit⟩)

end MapFolding.GluingCandidate
