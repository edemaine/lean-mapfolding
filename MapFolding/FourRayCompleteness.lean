import MapFolding.IndexedDiagramSAT
import MapFolding.CertificateFile
import MapFolding.TurnContraction
import MapFolding.RayReflection
import MapFolding.RayReversal
import MapFolding.SevenJunctions

/-! Checked witnesses and static refutations for the reduced completeness cases with at most four rays. -/

namespace MapFolding.GluingCandidate

open List Cslib.Logic.PL

private def diagrams : List (List RayDiagram.Run) := [
  -- NENENWEN
  [⟨3, 7, 3, [(4, .north)]⟩, ⟨7, 5, 2, [(6, .north)]⟩, ⟨5, 8, 1, [(6, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 0, [(1, .north)]⟩],
  -- NENENWES
  [⟨3, 7, 3, [(4, .north)]⟩, ⟨7, 5, 2, [(6, .north)]⟩, ⟨5, 8, 1, [(6, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 0, [(1, .south)]⟩],
  -- NENWENEN
  [⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 2, [(2, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 4, 1, [(7, .north)]⟩, ⟨4, 6, 0, [(5, .north)]⟩],
  -- NENWENES
  [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 4, 3, [(7, .north)]⟩, ⟨4, 6, 2, [(5, .south)]⟩],
  -- NENWENWN
  [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 7, 4, []⟩, ⟨7, 4, 0, [(5, .north)]⟩, ⟨4, 6, 3, [(5, .north)]⟩],
  -- NENWESEN
  [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 4, []⟩, ⟨8, 4, 3, [(7, .south)]⟩, ⟨4, 6, 2, [(5, .north)]⟩],
  -- NENWESES
  [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 4, []⟩, ⟨6, 4, 3, [(5, .south)]⟩, ⟨4, 7, 2, [(5, .south)]⟩],
  -- NENWESWS
  [⟨1, 3, 2, [(2, .north)]⟩, ⟨3, 0, 1, [(2, .north)]⟩, ⟨0, 7, 4, []⟩, ⟨7, 4, 0, [(5, .south)]⟩, ⟨4, 6, 3, [(5, .south)]⟩],
  -- NENWNWEN
  [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 5, 0, [(6, .north)]⟩, ⟨5, 7, 2, [(6, .north)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 1, [(3, .north)]⟩],
  -- NENWNWES
  [⟨3, 6, 2, [(5, .north)]⟩, ⟨6, 2, 1, [(5, .north)]⟩, ⟨2, 7, 3, [(5, .north)]⟩, ⟨7, 0, 4, []⟩, ⟨0, 4, 0, [(1, .south)]⟩],
  -- NENWSWEN
  [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 8, 2, [(7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 3, [(1, .north)]⟩],
  -- NENWSWES
  [⟨4, 6, 1, [(5, .north)]⟩, ⟨6, 3, 0, [(5, .north)]⟩, ⟨3, 8, 2, [(7, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 3, [(1, .south)]⟩],
  -- NESESWEN
  [⟨3, 7, 3, [(4, .north)]⟩, ⟨7, 5, 1, [(6, .south)]⟩, ⟨5, 8, 0, [(6, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 2, [(1, .north)]⟩],
  -- NESESWES
  [⟨3, 7, 3, [(4, .north)]⟩, ⟨7, 5, 1, [(6, .south)]⟩, ⟨5, 8, 0, [(6, .south)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 2, [(1, .south)]⟩],
  -- NESWSWEN
  [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 5, 1, [(6, .south)]⟩, ⟨5, 7, 2, [(6, .south)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 0, [(3, .north)]⟩],
  -- NESWSWES
  [⟨0, 8, 4, [(1, .north)]⟩, ⟨8, 5, 1, [(6, .south)]⟩, ⟨5, 7, 2, [(6, .south)]⟩, ⟨7, 2, 3, []⟩, ⟨2, 4, 0, [(3, .south)]⟩],
  -- NWENENWEN
  [⟨4, 7, 3, [(6, .north)]⟩, ⟨7, 1, 4, []⟩, ⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 8, 5, []⟩, ⟨8, 5, 2, [(6, .north)]⟩],
  -- NWENENWES
  [⟨4, 8, 2, [(5, .north)]⟩, ⟨8, 1, 4, []⟩, ⟨1, 3, 3, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 6, 1, [(7, .south)]⟩],
  -- NWENSWEN
  [⟨6, 8, 1, [(7, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 5, 0, [(2, .north), (4, .south)]⟩, ⟨5, 1, 3, []⟩, ⟨1, 3, 2, [(2, .north)]⟩],
  -- NWENWNEN
  [⟨5, 7, 0, [(6, .north)]⟩, ⟨7, 0, 4, []⟩, ⟨0, 4, 1, [(2, .north)]⟩, ⟨4, 1, 3, [(2, .north)]⟩, ⟨1, 3, 2, [(2, .north)]⟩],
  -- NWENWNWES
  [⟨7, 9, 0, [(8, .north)]⟩, ⟨9, 0, 5, []⟩, ⟨0, 3, 1, [(2, .north)]⟩, ⟨3, 1, 2, [(2, .north)]⟩, ⟨1, 6, 4, []⟩, ⟨6, 4, 3, [(5, .south)]⟩],
  -- NWESESWEN
  [⟨3, 6, 0, [(5, .north)]⟩, ⟨6, 1, 3, []⟩, ⟨1, 4, 2, [(2, .south)]⟩, ⟨4, 0, 1, [(2, .south)]⟩, ⟨0, 9, 5, []⟩, ⟨9, 7, 4, [(8, .north)]⟩],
  -- NWESNWES
  [⟨5, 7, 1, [(6, .north)]⟩, ⟨7, 3, 2, []⟩, ⟨3, 8, 0, [(4, .south), (6, .north)]⟩, ⟨8, 0, 4, []⟩, ⟨0, 2, 3, [(1, .south)]⟩],
  -- NWESWSES
  [⟨5, 7, 3, [(6, .north)]⟩, ⟨7, 0, 4, []⟩, ⟨0, 4, 0, [(2, .south)]⟩, ⟨4, 1, 2, [(2, .south)]⟩, ⟨1, 3, 1, [(2, .south)]⟩]]

private structure StaticRefutation where
  word : List Junction
  unsat : ¬ (DiagramSAT.stackProblem (Assignment.fromJunctions false word.get)).Satisfiable

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def refutations : List StaticRefutation := [
  ⟨[.north, .east, .north, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NENESWEN"⟩,
  ⟨[.north, .east, .north, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NENESWES"⟩,
  ⟨[.north, .east, .north, .west, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NENWENWEN"⟩,
  ⟨[.north, .east, .north, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NENWENWES"⟩,
  ⟨[.north, .east, .north, .west, .east, .north, .west, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NENWENWS"⟩,
  ⟨[.north, .east, .north, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NENWESWEN"⟩,
  ⟨[.north, .east, .north, .west, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NENWESWES"⟩,
  ⟨[.north, .east, .north, .west, .east, .south, .west, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NENWESWN"⟩,
  ⟨[.north, .east, .south, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESENWEN"⟩,
  ⟨[.north, .east, .south, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESENWES"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWENEN"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWENES"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWENWEN"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWENWES"⟩,
  ⟨[.north, .east, .south, .west, .east, .north, .west, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWENWS"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWESEN"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWESES"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWESWEN"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWESWES"⟩,
  ⟨[.north, .east, .south, .west, .east, .south, .west, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWESWN"⟩,
  ⟨[.north, .east, .south, .west, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NESWNWEN"⟩,
  ⟨[.north, .east, .south, .west, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NESWNWES"⟩,
  ⟨[.north, .north, .west, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NNWENWEN"⟩,
  ⟨[.north, .north, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NNWENWES"⟩,
  ⟨[.north, .north, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NNWESWEN"⟩,
  ⟨[.north, .north, .west, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NNWESWES"⟩,
  ⟨[.north, .south, .west, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NSWENWEN"⟩,
  ⟨[.north, .south, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NSWENWES"⟩,
  ⟨[.north, .south, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NSWESWEN"⟩,
  ⟨[.north, .south, .west, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NSWESWES"⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENESWEN"⟩,
  ⟨[.north, .west, .east, .north, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENESWES"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENNWEN"⟩,
  ⟨[.north, .west, .east, .north, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENNWES"⟩,
  ⟨[.north, .west, .east, .north, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENSWES"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWENEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWENES"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWENWEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWENWES"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWESEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWESES"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWESWEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .east, .south, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWESWES"⟩,
  ⟨[.north, .west, .east, .north, .west, .north, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWNES"⟩,
  ⟨[.north, .west, .east, .north, .west, .south, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWSEN"⟩,
  ⟨[.north, .west, .east, .north, .west, .south, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWSES"⟩,
  ⟨[.north, .west, .east, .north, .west, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWENWSWEN"⟩,
  ⟨[.north, .west, .east, .south, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWESENWES"⟩,
  ⟨[.north, .west, .east, .south, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESSWEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWENEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWENES"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .north, .west, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWENWES"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .south, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWESEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .south, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWESES"⟩,
  ⟨[.north, .west, .east, .south, .west, .east, .south, .west, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWESWEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .north, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWNEN"⟩,
  ⟨[.north, .west, .east, .south, .west, .north, .east, .south], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWNES"⟩,
  ⟨[.north, .west, .east, .south, .west, .south, .east, .north], by refute_cnf_file "Certificates/FourRayCompleteness/NWESWSEN"⟩]

private theorem diagrams_checked : diagrams.all RayDiagram.check = true := by decide +kernel

private def covered (w : List Junction) : Bool :=
  diagrams.any (fun d => RayDiagram.word d == w) || refutations.any (fun c => c.word == w)

private def complete (w : List Junction) : Prop :=
  FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true

private theorem complete_of_covered {w : List Junction} (classification : covered w = true) :
    complete w := by
  rcases Bool.or_eq_true_iff.mp classification with accepted | rejected
  · obtain ⟨drawing, member, word⟩ := List.any_eq_true.mp accepted
    have valid := List.all_eq_true.mp diagrams_checked drawing member
    exact fun _ => (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨drawing, beq_iff_eq.mp word, valid⟩
  · obtain ⟨certificate, _, word⟩ := List.any_eq_true.mp rejected
    have read := beq_iff_eq.mp word
    exact fun fold => (certificate.unsat ((DiagramSAT.stackProblem_satisfiable_iff _).mpr (read.symm ▸ fold))).elim

private theorem complete_reverse (w : List Junction) : complete (reverseWord w) ↔ complete w := by
  unfold complete
  rw [solveWordCached_reverseWord, ← flatFoldable_iff_reverseWord false w]

private theorem complete_reflect (w : List Junction) : complete (reflectWord w) ↔ complete w := by
  unfold complete
  rw [solveWordCached_reflectWord, ← flatFoldable_iff_reflectWord false w]

private def turnBlock (i : Fin 4) : List Junction := ![[], [.east], [.west], [.west, .east]] i
private def ray (b : Bool) : Junction := if b then .north else .south

private theorem ray_surjective {j : Junction} (b : j.switchWalls = true) : ∃ a, ray a = j := by
  cases j
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · cases b
  · cases b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem four_rays_classified : ∀ (a b c : Fin 4) (r s t : Bool),
    let w := [Junction.north] ++ turnBlock a ++ [ray r] ++ turnBlock b ++ [ray s] ++ turnBlock c ++ [ray t]
    [.east, .west] <+ w → 3 < (w.filter (fun j => !j.switchWalls)).length →
    covered w = true ∨ covered (reflectWord w) = true ∨ covered (reverseWord w) = true ∨
      covered (reflectWord (reverseWord w)) = true := by decide +kernel

private theorem not_infix_equal {w : List Junction} (reduced : TurnContraction.NoEqualTurnPair w)
    (east : Bool) : ¬ [if east then .east else .west, if east then .east else .west] <:+: w := by
  rintro ⟨pre, post, read⟩
  exact reduced ⟨pre, post, east, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using read.symm⟩

private theorem split_next_ray (w : List Junction) (last : w.getLast?.any Junction.switchWalls = true) :
    ∃ (block : List Junction) (j : Junction) (tail : List Junction), w = block ++ j :: tail ∧ j.switchWalls = true ∧
      ∀ k ∈ block, k.switchWalls = false := by
  induction w with
  | nil => contradiction
  | cons j tail ih =>
    cases ray : j.switchWalls
    · cases tail with
      | nil => simp [ray] at last
      | cons next rest =>
        obtain ⟨block, k, suffix, read, rayK, turns⟩ := ih (by simpa using last)
        refine ⟨j :: block, k, suffix, by rw [read]; rfl, rayK, ?_⟩
        intro p mem
        rcases List.mem_cons.mp mem with rfl | more
        · exact ray
        · exact turns p more
    · exact ⟨[], j, tail, rfl, ray, by simp⟩

private theorem last_ray_of_suffix {pre tail : List Junction} (present : tail ≠ [])
    (last : (pre ++ tail).getLast?.any Junction.switchWalls = true) :
    tail.getLast?.any Junction.switchWalls = true := by
  have read : tail.getLast? = some (tail.getLast present) := List.getLast?_eq_some_getLast _
  rw [List.getLast?_append, read] at last
  simpa only [Option.some_or, read] using last

private theorem turnBlock_of_factor {b w : List Junction}
    (part : b <:+: w) (turns : ∀ j ∈ b, j.switchWalls = false)
    (noEE : ¬ [.east, .east] <:+: w) (noWW : ¬ [.west, .west] <:+: w)
    (noEW : ¬ [.east, .west] <:+: w) :
    ∃ i : Fin 4, turnBlock i = b := by
  have kind (j : Junction) (turn : j.switchWalls = false) : j = .east ∨ j = .west := by
    cases j <;> simp_all [Junction.switchWalls]
  have allowedPair {j k : Junction} (jTurn : j.switchWalls = false) (kTurn : k.switchWalls = false)
      (pair : [j, k] <:+: b) : j = .west ∧ k = .east := by
    have known := pair.trans part
    rcases kind j jTurn with rfl | rfl <;> rcases kind k kTurn with rfl | rfl
    · exact (noEE known).elim
    · exact (noEW known).elim
    · exact ⟨rfl, rfl⟩
    · exact (noWW known).elim
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · exact ⟨0, rfl⟩
  · rcases kind a (turns a (by simp)) with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · obtain ⟨rfl, rfl⟩ := allowedPair (turns a (by simp)) (turns b (by simp)) (List.infix_refl _)
    exact ⟨3, rfl⟩
  · have first := allowedPair (turns a (by simp)) (turns b (by simp)) ⟨[], c :: tail, rfl⟩
    have next := allowedPair (turns b (by simp)) (turns c (by simp)) ⟨[a], tail, rfl⟩
    exact (Junction.noConfusion (first.2.symm.trans next.1))

private theorem turnBlock_length : ∀ i : Fin 4, (turnBlock i).length ≤ 2 := by decide +kernel

/-- A reduced north-opening word with ray endpoints and at most four
rays satisfies the remaining completeness implication. -/
theorem solveWordCached_complete_of_reduced_four_rays {w : List Junction}
    (count : (w.filter Junction.switchWalls).length ≤ 4) (head : w.head? = some .north)
    (last : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (separated : ¬ [.east, .west] <:+: w)
    (valley : [.east, .west] <+ w) (many : 3 < (w.filter (fun j => !j.switchWalls)).length) :
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true := by
  by_cases small : w.length ≤ 7
  · exact (solveWordCached_iff_flatFoldable_of_length_le_seven w small).mpr
  obtain ⟨l, w₁, rfl⟩ := List.exists_cons_of_ne_nil (l := w) (by intro eq; simp [eq] at small)
  have headNorth : l = .north := by simpa using head
  subst l
  have tail₁ : w₁ ≠ [] := by intro eq; simp [eq] at small
  have last₁ := last_ray_of_suffix (pre := [Junction.north]) tail₁ last
  obtain ⟨x, r, w₂, read₁, rayR, turnsX⟩ := split_next_ray _ last₁
  have whole₁ : Junction.north :: w₁ = [Junction.north] ++ x ++ r :: w₂ := by rw [read₁]; rfl
  have known {b : List Junction} (part : b <:+: Junction.north :: w₁)
      (turns : ∀ j ∈ b, j.switchWalls = false) : ∃ i : Fin 4, turnBlock i = b :=
    turnBlock_of_factor part turns (not_infix_equal reduced true) (not_infix_equal reduced false) separated
  obtain ⟨a, blockA⟩ := known ⟨[Junction.north], r :: w₂, whole₁.symm⟩ turnsX
  have ax : x.length ≤ 2 := blockA ▸ turnBlock_length a
  have tail₂ : w₂ ≠ [] := by
    intro eq
    rw [whole₁, eq] at small
    simp only [List.length_append, List.length_cons, List.length_nil] at small
    omega
  have last₂ := last_ray_of_suffix (pre := x ++ [r]) tail₂ (by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, ← read₁] using last₁)
  obtain ⟨y, s, w₃, read₂, rayS, turnsY⟩ := split_next_ray _ last₂
  have whole₂ : Junction.north :: w₁ = ([Junction.north] ++ x ++ [r]) ++ y ++ s :: w₃ := by
    rw [whole₁, read₂]
    simp [List.append_assoc]
  obtain ⟨b, blockB⟩ := known ⟨[Junction.north] ++ x ++ [r], s :: w₃, whole₂.symm⟩ turnsY
  have bys : y.length ≤ 2 := blockB ▸ turnBlock_length b
  have tail₃ : w₃ ≠ [] := by
    intro eq
    rw [whole₂, eq] at small
    simp only [List.length_append, List.length_cons, List.length_nil] at small
    omega
  have last₃ := last_ray_of_suffix (pre := y ++ [s]) tail₃ (by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, ← read₂] using last₂)
  obtain ⟨z, t, rest, read₃, rayT, turnsZ⟩ := split_next_ray _ last₃
  have whole₃ : Junction.north :: w₁ = ([Junction.north] ++ x ++ [r] ++ y ++ [s]) ++ z ++ t :: rest := by
    rw [whole₂, read₃]
    simp [List.append_assoc]
  obtain ⟨c, blockC⟩ := known ⟨[Junction.north] ++ x ++ [r] ++ y ++ [s], t :: rest, whole₃.symm⟩ turnsZ
  have zeroFilter {b : List Junction} (turns : ∀ j ∈ b, j.switchWalls = false) :
      b.filter Junction.switchWalls = [] :=
    List.filter_eq_nil_iff.mpr (fun j member => Bool.eq_false_iff.mp (turns j member))
  have noMore : (rest.filter Junction.switchWalls).length = 0 := by
    rw [whole₃] at count
    simp only [List.filter_append, List.filter_cons, List.filter_nil, zeroFilter turnsX,
      zeroFilter turnsY, zeroFilter turnsZ, rayR, rayS, rayT, show Junction.north.switchWalls = true from rfl,
      ↓reduceIte, List.length_append, List.length_nil, List.length_cons] at count
    omega
  have empty : rest = [] := by
    by_contra nonempty
    have endRay := last_ray_of_suffix (pre := [Junction.north] ++ x ++ [r] ++ y ++ [s] ++ z ++ [t]) nonempty (by
      rw [whole₃] at last
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using last)
    have rayLast : (rest.getLast nonempty).switchWalls = true := by
      rwa [List.getLast?_eq_some_getLast _, Option.any_some] at endRay
    have member := List.mem_filter.mpr ⟨List.getLast_mem nonempty, rayLast⟩
    exact (List.length_pos_of_mem member).ne' noMore
  obtain ⟨r, rfl⟩ := ray_surjective rayR
  obtain ⟨s, rfl⟩ := ray_surjective rayS
  obtain ⟨t, rfl⟩ := ray_surjective rayT
  let v := [Junction.north] ++ turnBlock a ++ [ray r] ++ turnBlock b ++ [ray s] ++ turnBlock c ++ [ray t]
  have read : Junction.north :: w₁ = v := by
    rw [whole₃, ← blockA, ← blockB, ← blockC, empty]
  change complete (Junction.north :: w₁)
  rw [read]
  rcases four_rays_classified a b c r s t (by change [.east, .west] <+ v; rwa [← read])
    (by change 3 < (v.filter (fun j => !j.switchWalls)).length; rwa [← read]) with direct | reflected | reversed | both
  · exact complete_of_covered direct
  · exact (complete_reflect v).mp (complete_of_covered reflected)
  · exact (complete_reverse v).mp (complete_of_covered reversed)
  · exact (complete_reverse v).mp ((complete_reflect (reverseWord v)).mp (complete_of_covered both))

end MapFolding.GluingCandidate
