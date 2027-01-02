import MapFolding.GluingSearch
import CslibFrontier.Foundations.Relation.Acyclic

/-!
The horizontal inequalities of a gluing tree. Coordinates are indexed by
the letters of the word, with an endpoint at each end. A finite contact
uses the coordinate of its station and the two ends of its marker gap.
-/

namespace MapFolding.GluingCandidate

/-- A marker or station index, including the initial and final endpoints. -/
abbrev WordPoint (word : List Junction) := Fin (word.length + 2)

def gapLeft (word : List Junction) (g : Fin (word.length + 1)) : WordPoint word :=
  if goingRight word g.val then g.castSucc else g.succ

def gapRight (word : List Junction) (g : Fin (word.length + 1)) : WordPoint word :=
  if goingRight word g.val then g.succ else g.castSucc

def InGap {word : List Junction} (x : WordPoint word → Nat) (s : WordPoint word)
    (g : Fin (word.length + 1)) : Prop :=
  x (gapLeft word g) < x s ∧ x s < x (gapRight word g)

theorem runNumber_mono (word : List Junction) : Monotone (runNumber word) :=
  fun _ _ le => (List.take_sublist_take_left le).countP_le

variable {word : List Junction} {exterior : WordPoint word}

private abbrev vertices (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).length

private abbrev candidate (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).get

/-- An acyclic relation on a finite type admits a bounded, injective ranking. -/
theorem exists_injective_rank_iff {n : Nat} (r : Fin n → Fin n → Prop) :
    Relation.Acyclic r ↔ ∃ rank : Fin n → Nat,
      Function.Injective rank ∧ (∀ a, rank a < n * n) ∧ ∀ a b, r a b → rank a < rank b := by
  constructor
  · intro acyclic
    obtain ⟨rank, bounded, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank acyclic Finset.univ (by simp)
    have rankBound (a : Fin n) : rank a < n := by simpa using bounded a (Finset.mem_univ a)
    let coordinate (a : Fin n) := rank a * n + a.val
    have next (a : Fin n) : coordinate a < (rank a + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left a.isLt _
    have separated {a b : Fin n} (lt : rank a < rank b) : coordinate a < coordinate b :=
      (next a).trans_le ((Nat.mul_le_mul_right n lt).trans (Nat.le_add_right _ _))
    refine ⟨coordinate, ?_, fun a => (next a).trans_le (Nat.mul_le_mul_right n (rankBound a)), ?_⟩
    · intro a b eq
      rcases Nat.lt_trichotomy (rank a) (rank b) with ab | same | ba
      · exact ((separated ab).ne eq).elim
      · exact Fin.ext (Nat.add_left_cancel (by simpa only [coordinate, same] using eq))
      · exact ((separated ba).ne eq.symm).elim
    · exact fun a b step => separated (increasing a b step)
  · rintro ⟨rank, _, _, increasing⟩
    exact Cslib.ForMathlib.Relation.acyclic_of_rank increasing

namespace Horizontal

/-- Inequalities from traversal, finite contacts, strips, caps, and the
order on each face of the exterior boundary. -/
inductive Before (t : HiddenTree.Tree (vertices word exterior) 3) :
    WordPoint word → WordPoint word → Prop
  | gap (g : Fin (word.length + 1)) : Before t (gapLeft word g) (gapRight word g)
  | opening {s : WordPoint word} (station : IsStation word s) (other : s ≠ exterior) :
      Before t exterior s
  | contactLeft {v : Fin (vertices word exterior)} (mem : t.Contains v) {g}
      (contact : (candidate word exterior v).state.gluing.topGap = some g ∨
        (candidate word exterior v).state.gluing.bottomGap = some g) :
      Before t (gapLeft word g) (candidate word exterior v).candidate.station
  | contactRight {v : Fin (vertices word exterior)} (mem : t.Contains v) {g}
      (contact : (candidate word exterior v).state.gluing.topGap = some g ∨
        (candidate word exterior v).state.gluing.bottomGap = some g) :
      Before t (candidate word exterior v).candidate.station (gapRight word g)
  | exteriorOrder {v u : Fin (vertices word exterior)} (atV : t.Contains v) (atU : t.Contains u)
      (sameFace : ((candidate word exterior v).state.gluing.topGap = none ∧
          (candidate word exterior u).state.gluing.topGap = none) ∨
        ((candidate word exterior v).state.gluing.bottomGap = none ∧
          (candidate word exterior u).state.gluing.bottomGap = none))
      {i j : Nat} (rankV : (candidate word exterior v).candidate.rank? = some i)
      (rankU : (candidate word exterior u).candidate.rank? = some j) (order : i < j) :
      Before t (candidate word exterior v).candidate.station (candidate word exterior u).candidate.station
  | strip {v u : Fin (vertices word exterior)} {p q : Fin 3}
      (joined : t.Edge v p u ∨ t.Edge u q v)
      (out : (separation (candidate word exterior)).portOf v u = some p)
      (back : (separation (candidate word exterior)).portOf u v = some q)
      (strip : PortStrip word (candidate word exterior v).state (candidate word exterior u).state
        ((candidate word exterior v).port p) ((candidate word exterior u).port q))
      (direction : mouth word (candidate word exterior v).state.gluing
        ((candidate word exterior v).port p) = some strip.left) :
      Before t (candidate word exterior v).candidate.station (candidate word exterior u).candidate.station
  | cap {v : Fin (vertices word exterior)} (mem : t.Contains v) {p : Fin 3}
      (inactive : (candidate word exterior v).active p = false) {m endMouth g}
      (read : mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some m)
      (closed : finiteCap word m = some endMouth) (upper : m.upper = some g) :
      Before t (if m.rightward then (candidate word exterior v).candidate.station else
        (runEnd word g m.rightward).station) (if m.rightward then (runEnd word g m.rightward).station else
        (candidate word exterior v).candidate.station)

/-- Acyclic horizontal constraints admit coordinates below the word's
number of markers and stations. -/
theorem exists_coordinates_iff (t : HiddenTree.Tree (vertices word exterior) 3) :
    Relation.Acyclic (Before t) ↔
      ∃ x : WordPoint word → Nat, (∀ s, x s < word.length + 2) ∧
        ∀ a b, Before t a b → x a < x b := by
  simpa using Cslib.ForMathlib.Relation.acyclic_iff_exists_rank (r := Before t) Finset.univ (by simp)

/-- Along a matched ray, several marker indices can share one coordinate.
The strict inequalities between their classes are the images of the
inequalities between individual word points. -/
def ClassBefore {n : Nat} (t : HiddenTree.Tree (vertices word exterior) 3)
    (classify : WordPoint word → Fin n) (a b : Fin n) : Prop :=
  ∃ s u, classify s = a ∧ classify u = b ∧ Before t s u

/-- A prescribed grouping of coincident markers admits distinct coordinates
for its classes exactly when the induced strict inequalities are acyclic. -/
theorem exists_class_coordinates_iff {n : Nat} (t : HiddenTree.Tree (vertices word exterior) 3)
    (classify : WordPoint word → Fin n) : Relation.Acyclic (ClassBefore t classify) ↔
      ∃ x : Fin n → Nat, Function.Injective x ∧ (∀ a, x a < n * n) ∧
        ∀ s u, Before t s u → x (classify s) < x (classify u) := by
  rw [exists_injective_rank_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, injective, bounded, increasing⟩
    exact ⟨x, injective, bounded, fun s u step => increasing _ _ ⟨s, u, rfl, rfl, step⟩⟩
  · rintro ⟨x, injective, bounded, ordered⟩
    refine ⟨x, injective, bounded, ?_⟩
    rintro a b ⟨s, u, rfl, rfl, step⟩
    exact ordered s u step

/-- Every finite contact lies inside its indicated marker gap in a
coordinate assignment satisfying the horizontal constraints. -/
theorem contact_in_gap {t : HiddenTree.Tree (vertices word exterior) 3}
    {x : WordPoint word → Nat} (ordered : ∀ a b, Before t a b → x a < x b)
    {v : Fin (vertices word exterior)} (mem : t.Contains v) {g}
    (contact : (candidate word exterior v).state.gluing.topGap = some g ∨
      (candidate word exterior v).state.gluing.bottomGap = some g) :
    InGap x (candidate word exterior v).candidate.station g :=
  ⟨ordered _ _ (.contactLeft mem contact), ordered _ _ (.contactRight mem contact)⟩

/-- The step inequalities enforce strict traversal order through a run,
even when several adjacent gap intervals belong to the same strip wall. -/
theorem run_coordinate_order_of_gaps
    {x : WordPoint word → Nat} (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {first last : Fin (word.length + 1)} (le : first.val ≤ last.val)
    (same : runNumber word first.val = runNumber word last.val) :
    if goingRight word first.val then x first.castSucc < x last.succ else x last.succ < x first.castSucc := by
  have bound (i : Nat) (le : i ≤ last.val) : i < word.length + 1 := le.trans_lt last.isLt
  let after (i : Nat) (le : i ≤ last.val) := (⟨i, bound i le⟩ : Fin (word.length + 1)).succ
  have direction (i : Nat) (lo : first.val ≤ i) (hi : i ≤ last.val) :
      goingRight word i = goingRight word first.val := by
    have low := runNumber_mono word lo
    have high := runNumber_mono word hi
    exact congrArg (fun r : Nat => r % 2 == 0) (Nat.le_antisymm (high.trans_eq same.symm) low)
  have path (i : Nat) (lo : first.val ≤ i) : ∀ hi : i ≤ last.val,
      if goingRight word first.val then x first.castSucc < x (after i hi) else x (after i hi) < x first.castSucc := by
    induction i, lo using Nat.le_induction with
    | base =>
      intro hi
      rw [show after first.val hi = first.succ from Fin.ext rfl]
      have step := ordered first
      cases dir : goingRight word first.val <;> simpa [gapLeft, gapRight, dir] using step
    | succ i lo ih =>
      intro hi
      have prev := ih (Nat.le_of_succ_le hi)
      let g : Fin (word.length + 1) := ⟨i + 1, bound (i + 1) hi⟩
      have step := ordered g
      have go : goingRight word g.val = goingRight word first.val :=
        direction (i + 1) (Nat.le_succ_of_le lo) hi
      have left : g.castSucc = after i (Nat.le_of_succ_le hi) := Fin.ext rfl
      have right : g.succ = after (i + 1) hi := rfl
      cases dir : goingRight word first.val <;>
        simp [gapLeft, gapRight, go, dir, left, right] at step <;>
        simp [dir] at prev ⊢ <;> omega
  exact path last.val le (Nat.le_refl _)

theorem run_coordinate_order {t : HiddenTree.Tree (vertices word exterior) 3}
    {x : WordPoint word → Nat} (ordered : ∀ a b, Before t a b → x a < x b)
    {first last : Fin (word.length + 1)} (le : first.val ≤ last.val)
    (same : runNumber word first.val = runNumber word last.val) :
    if goingRight word first.val then x first.castSucc < x last.succ else x last.succ < x first.castSucc :=
  run_coordinate_order_of_gaps (fun g => ordered _ _ (.gap g)) le same

/-- The active port of an accepted tree points toward its neighbour in
the horizontal order. Its opposite port has the reverse direction. -/
theorem port_before (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (vertices word exterior) 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (vertices word exterior)} (mem : t.Contains v) (p : Fin 3)
    (active : (candidate word exterior v).active p = true) :
    ∃ u q m, (t.Edge v p u ∨ t.Edge u q v) ∧
      mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some m ∧
      let a := (candidate word exterior v).candidate.station
      let b := (candidate word exterior u).candidate.station
      if m.rightward then Before t a b else Before t b a := by
  let cs := candidate word exterior
  obtain ⟨u, q, joined, _, _, out, back, forward | backward⟩ :=
    accepted_port_neighbor capOK valid mem p active
  all_goals
    have witness : Nonempty (PortStrip word (cs v).state (cs u).state ((cs v).port p) ((cs u).port q)) := by
      first
      | exact edge_portStrip cs out back forward
      | exact (edge_portStrip cs back out backward).map PortStrip.swap
    obtain ⟨strip⟩ := witness
    have dir := readStrip_fields strip.read
    rcases strip.mouths with firstMouth | secondMouth
    · exact ⟨u, q, strip.left, joined, firstMouth.1, by
        simpa [dir.1] using Before.strip joined out back strip firstMouth.1⟩
    · exact ⟨u, q, strip.right, joined, secondMouth.1, by
        simpa [dir.2.1] using Before.strip joined.symm back out strip.swap secondMouth.2.1⟩

/-- If both walls of an inactive mouth are finite, the exterior cap
alternatives cannot account for the mouth. -/
private theorem finite_cap_of_check {state : CandidateState word.length} {p : Port}
    {m : Mouth word.length} (read : mouth word state.gluing p = some m)
    (top : m.upper.isSome = true) (bottom : m.lower.isSome = true)
    (checked : checkCap word exterior state p = true) : checkFiniteCap word state p = true := by
  have wall : state.gluing.topGap.isSome = true ∨ state.gluing.bottomGap.isSome = true := by
    cases incident : incidentGaps word state.gluing.station with
    | none => simp [mouth, incident] at read
    | some gaps =>
      obtain ⟨direction, up, down⟩ := gaps
      cases p <;> simp [mouth, incident] at read
      · exact Or.inl (by simpa [← read] using top)
      · exact Or.inr (by simpa [← read] using bottom)
      · exact Or.inl (by simpa [← read] using top)
  have noExtreme : (state.gluing.topGap.isNone && state.gluing.bottomGap.isNone) = false := by
    rcases wall with h | h
    · cases g : state.gluing.topGap <;> simp [g] at h ⊢
    · cases g : state.gluing.bottomGap <;> simp [g] at h ⊢
  have noOpening : checkOpeningStrip word exterior state p = false := by
    have bounded : m.lower.isNone = false := by cases h : m.lower <;> simp_all
    cases h : incidentGaps word exterior with
    | none => simp [checkOpeningStrip, h]
    | some gaps =>
      obtain ⟨direction, up, down⟩ := gaps
      cases direction <;> simp [checkOpeningStrip, h, read, bounded]
  simpa only [checkCap, noExtreme, noOpening, Bool.false_and, Bool.or_false] using checked

/-- An inactive finite mouth in an accepted tree points toward the turn
where its two walls end. -/
theorem cap_before {t : HiddenTree.Tree (vertices word exterior) 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior
      (fun v p => checkCap word exterior v.state (v.port p))) t)
    {v : Fin (vertices word exterior)} (mem : t.Contains v) (p : Fin 3)
    (inactive : (candidate word exterior v).active p = false)
    {m : Mouth word.length} {upper lower : Fin (word.length + 1)}
    (read : mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some m)
    (top : m.upper = some upper) (bottom : m.lower = some lower) :
    let a := (candidate word exterior v).candidate.station
    let b := (runEnd word upper m.rightward).station
    if m.rightward then Before t a b else Before t b a := by
  have accepted := accepted_inactive_cap (fun v p => checkCap word exterior v.state (v.port p))
    valid mem p inactive
  have closed := finite_cap_of_check read (by simp [top]) (by simp [bottom]) accepted
  cases endMouth : finiteCap word m with
  | none =>
    change checkFiniteCap word (candidate word exterior v).state ((candidate word exterior v).port p) = true at closed
    simp only [checkFiniteCap, read, endMouth, Bool.false_eq_true] at closed
  | some target => cases dir : m.rightward <;> simpa [dir] using Before.cap mem inactive read endMouth top

end Horizontal

/-- The runs of a word are numbered in traversal order. -/
abbrev RunIndex (word : List Junction) := Fin (runNumber word word.length + 1)

/-- Identify the run containing the gap before the given letter. -/
def gapRun (word : List Junction) (g : Fin (word.length + 1)) : RunIndex word :=
  ⟨runNumber word g.val, Nat.lt_succ_of_le (runNumber_mono word (Nat.le_of_lt_succ g.isLt))⟩

namespace Vertical

/-- Turn letters and finite mouth walls give strict inequalities between
run heights. Gaps of the same run refer to the same height. -/
inductive Below (t : HiddenTree.Tree (vertices word exterior) 3) : RunIndex word → RunIndex word → Prop
  | east (j : Fin word.length) (turn : word[j.val] = .east) :
      Below t (gapRun word j.succ) (gapRun word j.castSucc)
  | west (j : Fin word.length) (turn : word[j.val] = .west) :
      Below t (gapRun word j.castSucc) (gapRun word j.succ)
  | walls {v : Fin (vertices word exterior)} (mem : t.Contains v) (p : Fin 3)
      {m : Mouth word.length} {upper lower : Fin (word.length + 1)}
      (read : mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some m)
      (top : m.upper = some upper) (bottom : m.lower = some lower) :
      Below t (gapRun word lower) (gapRun word upper)

/-- Distinct integer heights exist exactly when the required vertical
inequalities are acyclic. -/
theorem exists_heights_iff (t : HiddenTree.Tree (vertices word exterior) 3) :
    Relation.Acyclic (Below t) ↔
      ∃ height : RunIndex word → Nat, Function.Injective height ∧
        (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
        ∀ a b, Below t a b → height a < height b := by
  simpa [Nat.pow_two] using exists_injective_rank_iff (Below t)

end Vertical

/-- The two finite walls of a checked strip keep their run identities
from the left mouth through to the right mouth. -/
theorem PortStrip.wall_runs {v u : CandidateState word.length} {p q : Port}
    (s : PortStrip word v u p q) {a b c d : Fin (word.length + 1)}
    (topLeft : s.left.upper = some a) (topRight : s.right.upper = some b)
    (bottomLeft : s.left.lower = some c) (bottomRight : s.right.lower = some d) :
    gapRun word a = gapRun word b ∧ gapRun word c = gapRun word d := by
  obtain ⟨top, bottom⟩ := s.wall_spans
  rw [topLeft, topRight] at top
  rw [bottomLeft, bottomRight] at bottom
  exact ⟨Fin.ext top.1, Fin.ext bottom.1⟩

end MapFolding.GluingCandidate
