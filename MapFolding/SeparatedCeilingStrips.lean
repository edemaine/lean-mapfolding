import MapFolding.CeilingContactStrip
import Mathlib.Data.List.SplitBy

/-! Separate the lower components of a ceiling at open intervals. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly
variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}

/-- All contacts of a ceiling admit a strict geometric order. -/
theorem exists_geometrically_ordered_ceiling_contacts
    (checked : check (drawWord x height) = true) (g : Fin (word.length + 1)) :
    ∃ contacts : List (CeilingContact (gapSegment order injective g)),
      contacts.Pairwise (fun a b => a.val.val.spanLeft < b.val.val.spanLeft) ∧
      ∀ A : CeilingContact (gapSegment order injective g), A ∈ contacts := by
  classical
  let Contact := CeilingContact (gapSegment order injective g)
  let seg := Equiv.ofBijective (gapSegment order injective) (gapSegment_bijective order injective)
  let index (A : Contact) := seg.symm A.val.val.ofBelowHeight
  let : Fintype Contact := Fintype.ofInjective index fun _ _ eq =>
    Subtype.ext (Subtype.ext (ofBelowHeight_injective (seg.symm.injective eq)))
  have keyInj : Function.Injective (fun A : Contact => A.val.val.spanLeft) := by
    intro A B same
    change A.val.val.spanLeft = B.val.val.spanLeft at same
    by_contra ne
    have apart := below_top_spans_separated checked (fun eq => ne (Subtype.ext eq))
    have aWidth := A.val.val.ofBelowHeight.span_nonempty checked
    have bWidth := B.val.val.ofBelowHeight.span_nonempty checked
    rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at aWidth bWidth
    omega
  obtain ⟨rank, inj, cmp⟩ := exists_rank_of_coordinates rfl keyInj
  let e := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Fintype.card_fin _).symm⟩)
  refine ⟨List.ofFn e.symm, ?_, fun A => List.mem_ofFn.mpr ⟨e A, e.symm_apply_apply A⟩⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj before
  simp only [List.getElem_ofFn]
  apply (cmp _ _).mp
  change e (e.symm _) < e (e.symm _)
  simpa only [Equiv.apply_symm_apply, Fin.lt_def] using before

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting
open GluingCandidate RayDiagram RayDiagram.Segment

variable {runs : List Run} {roof : Segment runs}

/-- Split a geometric ordering of lower components at every open
interval between consecutive spans. -/
theorem split_ceiling_contacts_into_strips
    (checked : check runs = true)
    (contacts : List (CeilingContact roof))
    (ordered : contacts.Pairwise (fun a b => a.val.val.spanLeft < b.val.val.spanLeft)) :
    ∃ strips : List (List (CeilingContact roof)),
      strips.flatten = contacts ∧
      (∀ strip ∈ strips, strip ≠ [] ∧
        strip.IsChain (fun a b => a.val.val.spanRight = b.val.val.spanLeft)) ∧
      strips.Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.val.val.spanRight ≤ q.val.val.spanLeft) ∧
      strips.IsChain (fun a b => ∃ ha hb,
        (a.getLast ha).val.val.spanRight < (b.head hb).val.val.spanLeft) := by
  let touch (a b : CeilingContact roof) := a.val.val.spanRight == b.val.val.spanLeft
  let strips := contacts.splitBy touch
  have flatten : strips.flatten = contacts := List.flatten_splitBy touch contacts
  have separated : strips.Pairwise
      (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.val.val.spanRight ≤ q.val.val.spanLeft) := by
    have cross := (List.pairwise_flatten.mp (flatten.symm ▸ ordered)).2
    apply cross.imp
    intro a b before p pm q qm
    have earliest := before p pm q qm
    have diff : p.val ≠ q.val := fun eq =>
      earliest.ne (congrArg (fun A : LowerComponent roof => A.val.spanLeft) eq)
    have disjoint := below_top_spans_separated checked diff
    have wide := q.val.val.ofBelowHeight.span_nonempty checked
    rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at wide
    exact disjoint.resolve_right ((earliest.trans wide).not_ge)
  refine ⟨strips, flatten, ?_, separated, ?_⟩
  · intro strip mem
    exact ⟨List.ne_nil_of_mem_splitBy mem,
      (List.isChain_of_mem_splitBy mem).imp (fun _ _ h => beq_iff_eq.mp h)⟩
  have split := List.isChain_getLast_head_splitBy touch contacts
  rw [List.isChain_iff_getElem] at split ⊢
  intro i hi
  obtain ⟨ha, hb, different⟩ := split i hi
  have before := List.pairwise_iff_getElem.mp separated i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
  have lo := before _ (List.getLast_mem ha) _ (List.head_mem hb)
  exact ⟨ha, hb, lt_of_le_of_ne lo (fun eq => Bool.false_ne_true (different.symm.trans (beq_iff_eq.mpr eq)))⟩

private theorem span_positive (checked : check runs = true) (p : CeilingContact roof) :
    p.val.val.spanLeft < p.val.val.spanRight := by
  have wide := p.val.val.ofBelowHeight.span_nonempty checked
  rwa [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at wide

private theorem span_right_le_strip_last (checked : check runs = true)
    {strip : List (CeilingContact roof)}
    (ordered : strip.Pairwise (fun p q => p.val.val.spanRight ≤ q.val.val.spanLeft))
    (hn : strip ≠ []) {p : CeilingContact roof} (mem : p ∈ strip) :
    p.val.val.spanRight ≤ (strip.getLast hn).val.val.spanRight := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.getLast_eq_getElem hn]
  by_cases last : i = strip.length - 1
  · subst i
    exact le_rfl
  · have before : i < strip.length - 1 := by omega
    exact ((List.pairwise_iff_getElem.mp ordered i (strip.length - 1) hi (by omega) before).trans
      (span_positive checked _).le)

private theorem strip_head_le_span_left (checked : check runs = true)
    {strip : List (CeilingContact roof)}
    (ordered : strip.Pairwise (fun p q => p.val.val.spanRight ≤ q.val.val.spanLeft))
    (hn : strip ≠ []) {p : CeilingContact roof} (mem : p ∈ strip) :
    (strip.head hn).val.val.spanLeft ≤ p.val.val.spanLeft := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.head_eq_getElem hn]
  by_cases head : i = 0
  · subst i
    exact le_rfl
  · have before : 0 < i := by omega
    exact (span_positive checked _).le.trans
      (List.pairwise_iff_getElem.mp ordered 0 i (before.trans hi) hi before)

/-- Nonconsecutive strips are also separated by a strict interval.
In particular adjacent gaps from separate strips cannot share a cut. -/
theorem pairwise_strict_separation_of_contact_strips
    (checked : check runs = true) (strips : List (List (CeilingContact roof)))
    (abutting : strips.IsChain (fun a b => ∃ ha hb,
      (a.getLast ha).val.val.spanRight < (b.head hb).val.val.spanLeft))
    (ordered : ∀ strip ∈ strips, strip.Pairwise (fun p q => p.val.val.spanRight ≤ q.val.val.spanLeft)) :
    strips.Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.val.val.spanRight < q.val.val.spanLeft) := by
  let earlier (a b : List (CeilingContact roof)) := a ≠ [] ∧ b ≠ [] ∧
    ∀ p ∈ a, ∀ q ∈ b, p.val.val.spanRight < q.val.val.spanLeft
  let _ : IsTrans _ earlier := by
    constructor
    intro a b c ab bc
    refine ⟨ab.1, bc.2.1, ?_⟩
    intro p pm q qm
    let center := b.head ab.2.1
    have mem : center ∈ b := List.head_mem _
    exact (ab.2.2 p pm center mem).trans ((span_positive checked center).trans (bc.2.2 center mem q qm))
  have chain : strips.IsChain earlier := by
    rw [List.isChain_iff_getElem] at abutting ⊢
    intro i hi
    obtain ⟨ha, hb, between⟩ := abutting i hi
    have ordA := ordered _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
    have ordB := ordered _ (List.getElem_mem hi)
    refine ⟨ha, hb, fun p pm q qm => ?_⟩
    exact (span_right_le_strip_last checked ordA ha pm).trans_lt
      (between.trans_le (strip_head_le_span_left checked ordB hb qm))
  exact (List.isChain_iff_pairwise.mp chain).imp (fun h => h.2.2)

end MapFolding.RayFaceAccounting
namespace MapFolding.RayFaceAccounting
open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}

/-- Partition all lower contacts into touching chains separated by
strict gaps. No condition is needed on whether the ceiling is covered. -/
theorem exists_disjoint_ceiling_contact_strips
    (checked : check (drawWord x height) = true) (g : Fin (word.length + 1)) :
    ∃ strips : List (List (CeilingContact (gapSegment order injective g))),
      (∀ A : CeilingContact (gapSegment order injective g), ∃ S ∈ strips, A ∈ S) ∧
      (∀ S ∈ strips, S ≠ [] ∧ S.IsChain (fun a b => a.val.val.spanRight = b.val.val.spanLeft)) ∧
      strips.Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.val.val.spanRight < q.val.val.spanLeft) := by
  obtain ⟨contacts, sorted, all⟩ := exists_geometrically_ordered_ceiling_contacts (order := order)
    (injective := injective) checked g
  obtain ⟨strips, flatten, touching, _, between⟩ :=
    split_ceiling_contacts_into_strips checked contacts sorted
  have ordered : contacts.Pairwise (fun p q => p.val.val.spanRight ≤ q.val.val.spanLeft) := by
    apply sorted.imp
    intro p q before
    have distinct : p.val ≠ q.val := fun eq =>
      before.ne (congrArg (fun A : LowerComponent (gapSegment order injective g) => A.val.spanLeft) eq)
    exact (below_top_spans_separated checked distinct).resolve_right
      ((before.trans (span_positive checked q)).not_ge)
  refine ⟨strips, fun A => List.mem_flatten.mp (flatten.symm ▸ all A), touching, ?_⟩
  exact pairwise_strict_separation_of_contact_strips checked strips between (List.pairwise_flatten.mp
    (show strips.flatten.Pairwise _ from flatten.symm ▸ ordered)).1

end MapFolding.RayFaceAccounting

namespace MapFolding.ComponentAssembly
open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting RayParity StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat}

/-- Split the lower gaps into strips separated by empty intervals.
Each retained link and each open overlap lies within a single strip. -/
theorem lower_strip_partition
    (checked : check (drawWord x height) = true)
    {lower : Finset (Gap word)}
    (strips : Fin (m + 1) → List (CeilingContact (gapSegment order injective g)))
    (each : ∀ p ∈ lower, ∃ i, ∃ A ∈ strips i,
      (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (apart : ∀ {i k : Fin (m + 1)}, i < k → ∀ A ∈ strips i, ∀ B ∈ strips k,
      A.val.val.spanRight < B.val.val.spanLeft) :
    ∃ index : Gap word → Fin (m + 1),
      (∀ i p, p ∈ lower →
        (index p = i ↔ ∃ A ∈ strips i, (gapSegment order injective p).Within A.val.val.ofBelowHeight)) ∧
      (∀ {p q}, p ∈ lower → q ∈ lower → GapOverlap x p q → index p = index q) ∧
      ∀ j, RetainedCut lower j → index j.castSucc = index j.succ := by
  classical
  let index (p : Gap word) := if h : p ∈ lower then Classical.choose (each p h) else 0
  have belongs {p : Gap word} (mem : p ∈ lower) :
      ∃ A ∈ strips (index p), (gapSegment order injective p).Within A.val.val.ofBelowHeight := by
    simpa only [index, dite_eq_left mem] using Classical.choose_spec (each p mem)
  have separated {i k} (different : i ≠ k) {A B} (am : A ∈ strips i) (bm : B ∈ strips k) :
      A.val.val.spanRight < B.val.val.spanLeft ∨ B.val.val.spanRight < A.val.val.spanLeft :=
    (lt_or_gt_of_ne different).imp (fun before => apart before A am B bm) (fun after => apart after B bm A am)
  have ends {p : Gap word} {A : CeilingContact (gapSegment order injective g)}
      (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight) :
      A.val.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.val.spanRight := by
    have bounds := span_bounds own
    rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
    exact bounds
  refine ⟨index, ?_, ?_, ?_⟩
  · intro i p pm
    refine ⟨fun eq => eq ▸ belongs pm, fun h => ?_⟩
    by_contra different
    obtain ⟨A, am, ownA⟩ := belongs pm
    obtain ⟨B, bm, ownB⟩ := h
    have betweenA := ends ownA
    have betweenB := ends ownB
    have positive := order.gaps p
    rcases separated different am bm with left | right <;> omega
  · intro p q pm qm overlap
    by_contra different
    obtain ⟨A, am, ownA⟩ := belongs pm
    obtain ⟨B, bm, ownB⟩ := belongs qm
    have betweenA := ends ownA
    have betweenB := ends ownB
    unfold GapOverlap at overlap
    rcases separated different am bm with left | right <;> omega
  · intro j kept
    have sides : (leftTunnelColumn word j ∈ lower ∧ rightTunnelColumn word j ∈ lower) := by
      cases dir : goingRight word j.val
      · simpa only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] using
          And.intro kept.2 kept.1
      · simpa only [leftTunnelColumn, rightTunnelColumn, dir, ↓reduceIte] using
          And.intro kept.1 kept.2
    have agree : index (leftTunnelColumn word j) = index (rightTunnelColumn word j) := by
      by_contra different
      obtain ⟨A, am, ownA⟩ := belongs sides.1
      obtain ⟨B, bm, ownB⟩ := belongs sides.2
      have gap := separated different am bm
      have bothA := ends ownA
      have bothB := ends ownB
      have wideA := order.gaps (leftTunnelColumn word j)
      have wideB := order.gaps (rightTunnelColumn word j)
      have distinct : A.val ≠ B.val := by
        intro equal
        have eq := congrArg (fun C : LowerComponent (gapSegment order injective g) => C.val.spanLeft) equal
        have eq' := congrArg (fun C : LowerComponent (gapSegment order injective g) => C.val.spanRight) equal
        omega
      obtain ⟨_, stop, start⟩ := lower_spans_touch_at_cut checked distinct ownA ownB
      omega
    cases dir : goingRight word j.val
    · simpa only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] using agree.symm
    · simpa only [leftTunnelColumn, rightTunnelColumn, dir, ↓reduceIte] using agree

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly
open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} {columns : Finset (Gap word)} {m : Nat}

/-- Independent strips can be packed in disjoint wall intervals.
Every comparison and exposed port internal to a strip is preserved. -/
theorem assemble_independent_strip_orders
    (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (index : Gap word → Fin (m + 1))
    (overlap : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q → index p = index q)
    (separate : ∀ j, RetainedCut columns j → index j.castSucc = index j.succ)
    (stripOrder : ∀ i : Fin (m + 1), PartialWallOrder first word.get (columns.filter fun p => index p = i))
    (nesting : ∀ i {p q}, p ∈ columns.filter (fun p => index p = i) → q ∈ columns.filter (fun p => index p = i) →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (stripOrder i).coord p) (coordinateInterval (stripOrder i).coord q))
    (exposed : ∀ i j, ¬ RetainedCut (columns.filter fun p => index p = i) j →
      ∀ {p}, p ∈ columns.filter (fun p => index p = i) → (p = j.castSucc ∨ p = j.succ) →
      ∀ a, (stripOrder i).Exposed (j.val % 2) (a, p)) :
    ∃ walls : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q)) ∧
      (∀ i, SameComparisons (columns.filter fun p => index p = i) walls.coord (stripOrder i).coord) ∧
      (∀ i {p : Wall word.length}, p.2 ∈ columns.filter (fun p => index p = i) → ∀ parity,
        (stripOrder i).Exposed parity p → walls.Exposed parity p) := by
  let sections : RayChainSections first x columns m :=
    ⟨index, fun _ => 0, fun _ => true, fun {_ _} => overlap,
      fun j kept cross => (cross (separate j kept)).elim⟩
  let parts (i) : sections.ChildOrder height i := ⟨stripOrder i, nesting i, exposed i⟩
  obtain ⟨combined, nest, compare, _, exposure⟩ :=
    sections.assemble_with_rank_comparisons drawing injective parts id
      (fun _ _ eq => eq) (fun k _ => Nat.lt_succ_self k)
      (fun j k u v kept _ cross _ _ _ _ => (cross (separate j kept)).elim)
      (fun j k u v kept _ cross _ _ _ _ => (cross (separate j kept)).elim)
  refine ⟨combined, nest, compare, ?_⟩
  intro i p mem parity free
  exact exposure i mem parity free (fun j k kept _ cross _ _ => (cross (separate j kept)).elim)

end MapFolding.ComponentAssembly

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word}

/-- A strip partition of the components meeting a ceiling. Adjacent
strips have a positive gap between their spans. -/
structure SeparatedCeilingStrips (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (n : Nat) where
  contacts : Fin (n + 1) → Nat
  chain (i) : CeilingContactStrip order injective g (contacts i)
  covers : ∀ A : CeilingContact (gapSegment order injective g), ∃ i k, (chain i).component k = A
  apart : ∀ {i j : Fin (n + 1)}, i < j →
    ∀ u v, ((chain i).component u).val.val.spanRight < ((chain j).component v).val.val.spanLeft

theorem exists_separated_ceiling_strips
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g))) :
    ∃ n, Nonempty (SeparatedCeilingStrips order injective g n) := by
  classical
  obtain ⟨strips, all, localProperties, separated⟩ :=
    exists_disjoint_ceiling_contact_strips (order := order) (injective := injective) checked g
  have someStrip : strips ≠ [] := by
    intro empty
    obtain ⟨A⟩ := nonempty
    obtain ⟨S, mem, _⟩ := all A
    exact List.not_mem_nil (empty ▸ mem)
  obtain ⟨n, len⟩ := Nat.exists_eq_succ_of_ne_zero ((List.length_pos_iff.mpr someStrip).ne')
  let select (i : Fin (n + 1)) := strips[i.val]'(len.symm ▸ i.isLt)
  have chosen (i) : select i ∈ strips := List.getElem_mem _
  have localFacts (i) := localProperties (select i) (chosen i)
  let count (i) := (select i).length - 1
  have range (i) : count i + 1 = (select i).length := by
    have pos := List.length_pos_iff.mpr (localFacts i).1
    dsimp [count]
    omega
  let component (i) (j : Fin (count i + 1)) :=
    (select i)[j.val]'(range i ▸ j.isLt)
  have ordered (i) : StrictMono fun j => (component i j).val.val.spanLeft := by
    let earlier (a b : CeilingContact (gapSegment order injective g)) := a.val.val.spanLeft < b.val.val.spanLeft
    have adj : (select i).IsChain earlier := (localFacts i).2.imp (fun a b touch => by
      change a.val.val.spanLeft < b.val.val.spanLeft
      exact (span_positive checked a).trans_eq touch)
    let _ : IsTrans _ earlier := ⟨fun _ _ _ a b => a.trans b⟩
    have allPairs := List.isChain_iff_pairwise.mp adj
    intro j k before
    exact List.pairwise_iff_getElem.mp allPairs j.val k.val (range i ▸ j.isLt) (range i ▸ k.isLt) before
  let chain (i) := CeilingContactStrip.of_touching_contacts order injective stations checked
    (component i) (ordered i) (fun k => List.isChain_iff_getElem.mp (localFacts i).2 k.val (range i ▸ k.succ.isLt))
  refine ⟨n, ⟨⟨count, chain, ?_, ?_⟩⟩⟩
  · intro A
    obtain ⟨S, sm, am⟩ := all A
    obtain ⟨i, iBound, rfl⟩ := List.mem_iff_getElem.mp sm
    let t : Fin (n + 1) := ⟨i, by rw [len] at iBound; exact iBound⟩
    obtain ⟨k, kBound, atK⟩ := List.mem_iff_getElem.mp am
    have inStrip : k < count t + 1 := by rw [range]; exact kBound
    exact ⟨t, ⟨k, inStrip⟩, atK⟩
  · intro i j before u v
    apply List.pairwise_iff_getElem.mp separated i.val j.val (len.symm ▸ i.isLt) (len.symm ▸ j.isLt) before
    · exact List.getElem_mem (range i ▸ u.isLt)
    · exact List.getElem_mem (range j ▸ v.isLt)

/-- The strict descendants of a ceiling, grouped below its height. -/
noncomputable def strictLowerColumns (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) : Finset (Gap word) := by
  classical
  exact Finset.univ.filter fun p =>
    (gapSegment order injective p).height < (gapSegment order injective g).height ∧
      (gapSegment order injective p).Within (gapSegment order injective g)

@[simp] theorem mem_strictLowerColumns {p : Gap word} :
    p ∈ strictLowerColumns order injective g ↔
      (gapSegment order injective p).height < (gapSegment order injective g).height ∧
        (gapSegment order injective p).Within (gapSegment order injective g) := by
  classical
  simp [strictLowerColumns]

theorem contact_within_ceiling (checked : check (drawWord x height) = true)
    (A : CeilingContact (gapSegment order injective g)) :
    A.val.val.ofBelowHeight.Within (gapSegment order injective g) := by
  obtain ⟨b, under, ov⟩ := (contact_iff_span_overlap checked A.val.val).mpr A.property
  have low := (mem_belowHeight.mp A.val.val.runMem).2
  exact (connects_to_highest_iff_contact checked).mpr ⟨b, under.symm.mono (Nat.le_pred_of_lt low), ov⟩

theorem exists_contact_of_mem_strictLowerColumns
    (checked : check (drawWord x height) = true) {p : Gap word} (pm : p ∈ strictLowerColumns order injective g) :
    ∃ A : CeilingContact (gapSegment order injective g),
      (gapSegment order injective p).Within A.val.val.ofBelowHeight := by
  obtain ⟨low, inside⟩ := mem_strictLowerColumns.mp pm
  let pCut := (gapSegment order injective p).toBelowHeight low
  have same : pCut.ofBelowHeight = gapSegment order injective p := ofBelowHeight_toBelowHeight _ _
  obtain ⟨A, own⟩ := exists_top_belowHeight checked pCut
  obtain ⟨b, path, hit⟩ := (connects_to_highest_iff_contact checked).mp (same.symm ▸ inside)
  have aLow := (mem_belowHeight.mp A.val.runMem).2
  have pathA := (own.symm.mono (Nat.le_pred_of_lt aLow)).trans path
  have contact : MeetsCeiling (gapSegment order injective g) A :=
    (contact_iff_span_overlap checked A.val).mp ⟨b, A.property.contains_connected pathA, hit⟩
  exact ⟨⟨A, contact⟩, same ▸ within_ofBelowHeight_iff.mpr own⟩

variable {n : Nat} (strips : SeparatedCeilingStrips order injective g n)

/-- The descendants of the ceiling are partitioned by strip. Cross-strip
links are absent, allowing all strip orders to assemble independently. -/
theorem SeparatedCeilingStrips.partition
    (checked : check (drawWord x height) = true) :
    ∃ index : Gap word → Fin (n + 1),
      (∀ i p, p ∈ (strips.chain i).lowerColumns ↔ p ∈ strictLowerColumns order injective g ∧ index p = i) ∧
      (∀ {p q}, p ∈ strictLowerColumns order injective g → q ∈ strictLowerColumns order injective g →
        GapOverlap x p q → index p = index q) ∧
      ∀ j, RetainedCut (strictLowerColumns order injective g) j → index j.castSucc = index j.succ := by
  let list (i) := List.ofFn (strips.chain i).component
  have incl {i} {p : Gap word} (mem : p ∈ (strips.chain i).lowerColumns) :
      p ∈ strictLowerColumns order injective g := by
    obtain ⟨t, own⟩ := (strips.chain i).mem_lowerColumns.mp mem
    let A := (strips.chain i).component t
    have low := (mem_belowHeight.mp A.val.val.runMem).2
    exact mem_strictLowerColumns.mpr ⟨own.height_le.trans_lt low, own.trans (contact_within_ceiling checked A)⟩
  have membership (i p) : p ∈ (strips.chain i).lowerColumns ↔ ∃ A ∈ list i,
      (gapSegment order injective p).Within A.val.val.ofBelowHeight := by
    rw [(strips.chain i).mem_lowerColumns]
    constructor
    · rintro ⟨t, own⟩
      exact ⟨(strips.chain i).component t, List.mem_ofFn.mpr ⟨t, rfl⟩, own⟩
    · rintro ⟨A, mem, own⟩
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp mem
      exact ⟨t, own⟩
  obtain ⟨index, member, overlap, separate⟩ := lower_strip_partition checked list (by
    intro p pm
    obtain ⟨A, own⟩ := exists_contact_of_mem_strictLowerColumns checked pm
    obtain ⟨i, k, rfl⟩ := strips.covers A
    exact ⟨i, _, List.mem_ofFn.mpr ⟨k, rfl⟩, own⟩) (by
    intro i j before A am B bm
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp am
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp bm
    exact strips.apart before u v)
  exact ⟨index, fun i p => ⟨fun mem => ⟨incl mem, (member i p (incl mem)).mpr ((membership i p).mp mem)⟩,
    fun ⟨pm, same⟩ => (membership i p).mpr ((member i p pm).mp same)⟩, fun {_ _} => overlap, separate⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} {columns : Finset (Gap word)} {m : Nat}

theorem assemble_separated_strips
    (drawing : WordDrawingOrder x height) (injective : Function.Injective height)
    (index : Gap word → Fin (m + 1))
    (part : Fin (m + 1) → Finset (Gap word))
    (member : ∀ i p, p ∈ part i ↔ p ∈ columns ∧ index p = i)
    (overlap : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q → index p = index q)
    (separate : ∀ j, RetainedCut columns j → index j.castSucc = index j.succ)
    (stripOrder : ∀ i, PartialWallOrder first word.get (part i))
    (nesting : ∀ i {p q}, p ∈ part i → q ∈ part i →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (stripOrder i).coord p) (coordinateInterval (stripOrder i).coord q))
    (exposed : ∀ i j, ¬ RetainedCut (part i) j → ∀ {p}, p ∈ part i → (p = j.castSucc ∨ p = j.succ) →
      ∀ a, (stripOrder i).Exposed (j.val % 2) (a, p)) :
    ∃ walls : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q)) ∧
      (∀ i, SameComparisons (part i) walls.coord (stripOrder i).coord) ∧
      (∀ i {p : Wall word.length}, p.2 ∈ part i → ∀ parity,
        (stripOrder i).Exposed parity p → walls.Exposed parity p) := by
  classical
  let filtered (i) := columns.filter fun p => index p = i
  have same (i) : part i = filtered i := by
    ext p
    change p ∈ part i ↔ p ∈ columns.filter (fun q => index q = i)
    rw [Finset.mem_filter]
    exact member i p
  let layout (i) : PartialWallOrder first word.get (filtered i) := same i ▸ stripOrder i
  have cast_props {a b : Finset (Gap word)} (h : a = b)
      (old : PartialWallOrder first word.get a) :
      (h ▸ old : PartialWallOrder first word.get b).coord = old.coord ∧
      ∀ parity p, (h ▸ old : PartialWallOrder first word.get b).Exposed parity p ↔ old.Exposed parity p := by
    subst b
    exact ⟨rfl, fun _ _ => Iff.rfl⟩
  have coords (i) : (layout i).coord = (stripOrder i).coord := (cast_props (same i) (stripOrder i)).1
  have free (i) parity p : (layout i).Exposed parity p ↔ (stripOrder i).Exposed parity p :=
    (cast_props (same i) (stripOrder i)).2 parity p
  have inFilter (i) {p : Gap word} (mem : p ∈ part i) : p ∈ columns.filter (fun q => index q = i) := by
    rw [Finset.mem_filter]
    exact (member i p).mp mem
  obtain ⟨walls, nest, compare, expose⟩ :=
    assemble_independent_strip_orders drawing injective index (fun {_ _} => overlap) separate layout
      (by
        intro i p q pm qm ov low
        rw [coords]
        exact nesting i ((same i).symm ▸ pm) ((same i).symm ▸ qm) ov low)
      (by
        intro i j leaves p mem inc a
        exact (free i _ _).mpr (exposed i j ((same i).symm ▸ leaves) ((same i).symm ▸ mem) inc a))
  refine ⟨walls, nest, ?_, ?_⟩
  · intro i p q pm qm
    rw [← coords]
    exact compare i (inFilter i pm) (inFilter i qm)
  · intro i p pm parity h
    exact expose i (inFilter i pm) parity ((free i _ _).mpr h)

end MapFolding.ComponentAssembly
