import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile
import MapFolding.SixJunctions
import MapFolding.TwoTurnCorrectness
import MapFolding.RayTurnPairContraction
import MapFolding.TurnContraction
import MapFolding.AlternatingValleys

import MapFolding.SevenJunctionsNegativesA
import MapFolding.SevenJunctionsNegativesB
import MapFolding.SevenJunctionsNegativesNESNWEN
/-! Certificates for the seven-junction cases left by the turn-pair
reduction. Both negative decisions use checked LRAT refutations.
Positive decisions have explicit ray diagrams and static stacks. -/

namespace MapFolding.GluingCandidate

open List Cslib.Logic.PL SevenJunctionsInternal

private structure FoldWitness where
  walls : Array (Nat × Nat)
  runs : List RayDiagram.Run

private def FoldWitness.word (w : FoldWitness) : List Junction := RayDiagram.word w.runs

private def FoldWitness.stack (w : FoldWitness) : Ranking (w.word.length+1) :=
  rankingOfWallPairs w.word.get (fun i => w.walls[i.val]?.getD (0,0))

private def FoldWitness.checked (w : FoldWitness) : Bool :=
  RayDiagram.check w.runs && checkStack (Assignment.fromJunctions false w.word.get) w.stack

private def positives1 : List FoldWitness := [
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
    [⟨5, 8, 3, [(6, .north)]⟩, ⟨8, 0, 2, [(6, .north)]⟩, ⟨0, 4, 0, [(2, .north)]⟩, ⟨4, 1, 1, [(2, .north)]⟩]⟩]

private def positives2 : List FoldWitness := [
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
    [⟨3, 8, 1, [(4, .north)]⟩, ⟨8, 2, 0, [(4, .north)]⟩, ⟨2, 7, 2, [(4, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩]

private def positives3 : List FoldWitness := [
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
    [⟨1, 4, 1, [(2, .north)]⟩, ⟨4, 0, 0, [(2, .north)]⟩, ⟨0, 8, 3, []⟩, ⟨8, 5, 2, [(7, .north), (6, .south)]⟩]⟩]

private def positives4 : List FoldWitness := [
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

private def positives : List FoldWitness :=
  positives1 ++ positives2 ++ positives3 ++ positives4

private def negativeWords : List (List Junction) :=
  negativeWordsA ++ negativeWordsB ++ negativeWordsNESNWEN

private def negatives : List RejectedWitness :=
  negativesA ++ negativesB ++ negativesNESNWEN

private theorem negatives_map_word : negatives.map RejectedWitness.word = negativeWords := by
  simp only [negatives, negativeWords, List.map_append,
    negativesA_map_word, negativesB_map_word, negativesNESNWEN_map_word]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positives1_checked : positives1.all FoldWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positives2_checked : positives2.all FoldWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positives3_checked : positives3.all FoldWitness.checked = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem positives4_checked : positives4.all FoldWitness.checked = true := by decide +kernel

private theorem positives_checked : positives.all FoldWitness.checked = true := by
  simp only [positives, List.all_append, positives1_checked, positives2_checked,
    positives3_checked, positives4_checked, Bool.and_self]

private def correct (w : List Junction) : Prop :=
  solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get)

private def classified (w : List Junction) : Bool :=
  positives.any (fun c => c.word == w) || negativeWords.any (fun u => u == w)

private theorem correct_of_classified {w : List Junction} (known : classified w = true) : correct w := by
  rcases Bool.or_eq_true_iff.mp known with positive | negative
  · obtain ⟨c,mem,eq⟩ := List.any_eq_true.mp positive
    have reads := beq_iff_eq.mp eq
    obtain ⟨diagram,stack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp positives_checked c mem)
    rw [← reads]
    exact iff_of_true ((AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨c.runs,rfl,diagram⟩)
      ⟨c.stack,(checkStack_iff _ _).mp stack⟩
  · obtain ⟨u,mem,eq⟩ := List.any_eq_true.mp negative
    have reads := beq_iff_eq.mp eq
    rw [← negatives_map_word] at mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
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

private def allJunctions : List Junction := [.north, .south, .east, .west]
private def allRays : List Junction := [.north, .south]

private theorem mem_allJunctions (j : Junction) : j ∈ allJunctions := by
  cases j <;> decide

private theorem mem_allRays {j : Junction} (h : j.switchWalls = true) : j ∈ allRays := by
  cases j <;> first | decide | cases h

private def isBadPair : Junction → Junction → Bool
  | .east, .east => true
  | .west, .west => true
  | .east, .west => true
  | _, _ => false

private def hasBadPair : List Junction → Bool
  | a :: b :: rest => isBadPair a b || hasBadPair (b :: rest)
  | _ => false

private theorem infix_of_hasBadPair : ∀ {w : List Junction}, hasBadPair w = true →
    [.east, .east] <:+: w ∨ [.west, .west] <:+: w ∨ [.east, .west] <:+: w
  | [], h => by cases h
  | [_], h => by cases h
  | a :: b :: rest, h => by
    rcases Bool.or_eq_true_iff.mp h with head | tail
    · cases a <;> cases b <;> first
        | exact absurd head Bool.false_ne_true
        | exact Or.inl ⟨[], rest, rfl⟩
        | exact Or.inr (Or.inl ⟨[], rest, rfl⟩)
        | exact Or.inr (Or.inr ⟨[], rest, rfl⟩)
    · rcases infix_of_hasBadPair tail with ⟨p, q, eq⟩ | ⟨p, q, eq⟩ | ⟨p, q, eq⟩
      · exact Or.inl ⟨a :: p, q, by rw [List.cons_append, List.cons_append, eq]⟩
      · exact Or.inr (Or.inl ⟨a :: p, q, by rw [List.cons_append, List.cons_append, eq]⟩)
      · exact Or.inr (Or.inr ⟨a :: p, q, by rw [List.cons_append, List.cons_append, eq]⟩)

private def hasEastWest : Bool → List Junction → Bool
  | _, [] => false
  | false, .east :: rest => hasEastWest true rest
  | false, _ :: rest => hasEastWest false rest
  | true, .west :: _ => true
  | true, _ :: rest => hasEastWest true rest

private theorem hasEastWest_true_of_mem_west : ∀ {w : List Junction},
    .west ∈ w → hasEastWest true w = true
  | [], h => by cases h
  | .west :: _, _ => rfl
  | .north :: rest, h => hasEastWest_true_of_mem_west (w := rest) ((List.mem_cons.mp h).resolve_left (by decide))
  | .south :: rest, h => hasEastWest_true_of_mem_west (w := rest) ((List.mem_cons.mp h).resolve_left (by decide))
  | .east :: rest, h => hasEastWest_true_of_mem_west (w := rest) ((List.mem_cons.mp h).resolve_left (by decide))

private theorem hasEastWest_of_sublist : ∀ {w : List Junction},
    [.east, .west] <+ w → hasEastWest false w = true
  | [], h => by cases h
  | .east :: rest, h => by
    cases h with
    | cons _ sub =>
      exact hasEastWest_true_of_mem_west (w := rest) (sub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    | cons_cons _ sub =>
      exact hasEastWest_true_of_mem_west (w := rest) (sub.subset (List.mem_cons_self ..))
  | .north :: rest, h => by
    cases h with
    | cons _ sub => exact hasEastWest_of_sublist (w := rest) sub
  | .south :: rest, h => by
    cases h with
    | cons _ sub => exact hasEastWest_of_sublist (w := rest) sub
  | .west :: rest, h => by
    cases h with
    | cons _ sub => exact hasEastWest_of_sublist (w := rest) sub

private def turnCount : List Junction → Nat
  | [] => 0
  | j :: rest => (if j.switchWalls then 0 else 1) + turnCount rest

private theorem turnCount_eq : ∀ (w : List Junction),
    turnCount w = (w.filter fun j => !j.switchWalls).length
  | [] => rfl
  | .north :: rest => by
    change 0 + turnCount rest = (rest.filter fun j => !j.switchWalls).length
    rw [Nat.zero_add, turnCount_eq rest]
  | .south :: rest => by
    change 0 + turnCount rest = (rest.filter fun j => !j.switchWalls).length
    rw [Nat.zero_add, turnCount_eq rest]
  | .east :: rest => by
    change 1 + turnCount rest = (rest.filter fun j => !j.switchWalls).length + 1
    rw [turnCount_eq rest, Nat.add_comm]
  | .west :: rest => by
    change 1 + turnCount rest = (rest.filter fun j => !j.switchWalls).length + 1
    rw [turnCount_eq rest, Nat.add_comm]

private def checkWord (w : List Junction) : Bool :=
  if hasBadPair w || !hasEastWest false w || turnCount w ≤ 2 then true
  else classified w || classified (reflectWord w) ||
    classified (reverseWord w) || classified (reflectWord (reverseWord w))

private def checkSeven (l a : Junction) : Bool :=
  allJunctions.all fun b =>
    allJunctions.all fun c =>
      allJunctions.all fun d =>
        allJunctions.all fun e =>
          allRays.all fun r =>
            checkWord [l, a, b, c, d, e, r]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_NN : checkSeven .north .north = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_NS : checkSeven .north .south = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_NE : checkSeven .north .east = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_NW : checkSeven .north .west = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_SN : checkSeven .south .north = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_SS : checkSeven .south .south = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_SE : checkSeven .south .east = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checkSeven_SW : checkSeven .south .west = true := by decide +kernel

private theorem checkSeven_all (l a : Junction) (hl : l.switchWalls = true) :
    checkSeven l a = true := by
  cases l with
  | north =>
    cases a with
    | north => exact checkSeven_NN
    | south => exact checkSeven_NS
    | east => exact checkSeven_NE
    | west => exact checkSeven_NW
  | south =>
    cases a with
    | north => exact checkSeven_SN
    | south => exact checkSeven_SS
    | east => exact checkSeven_SE
    | west => exact checkSeven_SW
  | east => cases hl
  | west => cases hl

private theorem seven_classified (l a b c d e r : Junction)
    (lRay : l.switchWalls = true) (rRay : r.switchWalls = true)
    (noEE : ¬ [.east,.east] <:+: [l,a,b,c,d,e,r])
    (noWW : ¬ [.west,.west] <:+: [l,a,b,c,d,e,r])
    (noEW : ¬ [.east,.west] <:+: [l,a,b,c,d,e,r])
    (valley : [.east,.west] <+ [l,a,b,c,d,e,r])
    (many : 2 < ([l,a,b,c,d,e,r].filter (fun j => !j.switchWalls)).length) :
    classified [l,a,b,c,d,e,r] = true ∨ classified (reflectWord [l,a,b,c,d,e,r]) = true ∨
      classified (reverseWord [l,a,b,c,d,e,r]) = true ∨
      classified (reflectWord (reverseWord [l,a,b,c,d,e,r])) = true := by
  have h := checkSeven_all l a lRay
  unfold checkSeven at h
  have h := List.all_eq_true.mp h b (mem_allJunctions b)
  have h := List.all_eq_true.mp h c (mem_allJunctions c)
  have h := List.all_eq_true.mp h d (mem_allJunctions d)
  have h := List.all_eq_true.mp h e (mem_allJunctions e)
  have h := List.all_eq_true.mp h r (mem_allRays rRay)
  have hBad : hasBadPair [l,a,b,c,d,e,r] = false := by
    cases hb : hasBadPair [l,a,b,c,d,e,r] with
    | false => rfl
    | true =>
      rcases infix_of_hasBadPair hb with h1 | h2 | h3
      · exact absurd h1 noEE
      · exact absurd h2 noWW
      · exact absurd h3 noEW
  have hEW : hasEastWest false [l,a,b,c,d,e,r] = true := hasEastWest_of_sublist valley
  have hTurns : ¬ (turnCount [l,a,b,c,d,e,r] ≤ 2) := by
    rw [turnCount_eq]; omega
  unfold checkWord at h
  simp only [hBad, hEW, Bool.not_true, Bool.or_false, decide_eq_false hTurns,
    Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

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
      (by simpa only [w, List.head?_cons, Option.any_some] using lRay)
      (by simpa only [w, List.getLast?_cons_cons, List.getLast?_singleton, Option.any_some] using rRay)
  rcases seven_classified l a b c d e r lRay rRay (not_infix_equal reduced true)
    (not_infix_equal reduced false) separated valley many with direct | reflected | reversed | both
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
