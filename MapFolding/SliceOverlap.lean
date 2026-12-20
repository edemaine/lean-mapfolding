import MapFolding.HeightCut

/-! Clipping a diagram preserves the overlap graph induced by the
segments that meet the window in positive length. -/

namespace MapFolding.RayDiagram.Segment

variable {runs : List Run} {lo hi : Nat}

/-- The old segments with positive-length pieces in a window. -/
abbrev InWindow (runs : List Run) (lo hi : Nat) :=
  {s : Segment runs // max lo s.left < min hi s.right}

/-- Intersect an old segment with a window in which it has positive
length. -/
def clip (valid : RunConditions runs) (s : InWindow runs lo hi) : Segment (slice runs lo hi) := by
  have ordered := List.all_eq_true.mp valid.ordered s.val.run s.val.runMem
  have bounds := Run.segment_endpoints_mem s.val.segmentMem
  have loBound := (s.val.run.point_between_edges ordered bounds.1).1
  have hiBound := (s.val.run.point_between_edges ordered bounds.2).2
  have width : max lo s.val.run.left < min hi s.val.run.right := by have := s.property; omega
  exact ⟨s.val.run.clipped lo hi, max lo s.val.left, min hi s.val.right,
    mem_slice.mpr ⟨s.val.run, s.val.runMem, width, rfl⟩,
    Run.clip_segment ordered s.val.segmentMem s.property⟩

@[simp] theorem clip_height (valid : RunConditions runs) (s : InWindow runs lo hi) :
    (clip valid s).height = s.val.height := Run.clipped_height ..

/-- The two traversal coordinates are clamped to the window in their
original order. -/
theorem clip_traversalEndpoints (valid : RunConditions runs) (s : InWindow runs lo hi) :
    (clip valid s).traversalEndpoints =
      (min hi (max lo s.val.traversalEndpoints.1), min hi (max lo s.val.traversalEndpoints.2)) := by
  have pos := s.property
  have includes : max lo s.val.run.left < min hi s.val.run.right := by
    have ordered := List.all_eq_true.mp valid.ordered s.val.run s.val.runMem
    obtain ⟨l, r⟩ := Run.segment_endpoints_mem s.val.segmentMem
    have left := (s.val.run.point_between_edges ordered l).1
    have right := (s.val.run.point_between_edges ordered r).2
    omega
  have direction : (clip valid s).run.forward = s.val.run.forward := (Run.clipped_bounds includes).2.2
  change (s.val.run.clipped lo hi).forward = s.val.run.forward at direction
  have start : min hi (max lo s.val.left) = max lo s.val.left := Nat.min_eq_right (by omega)
  have finish : max lo s.val.right = s.val.right := Nat.max_eq_right (by omega)
  cases df : s.val.run.forward <;>
    simp [traversalEndpoints, direction, df, clip, start, finish]

/-- A run height and its ordered traversal endpoints uniquely
identify a segment in a diagram with distinct run heights. -/
theorem eq_of_traversalData (valid : RunConditions runs) {a b : Segment runs} (height : a.height = b.height)
    (endpoints : a.traversalEndpoints = b.traversalEndpoints) : a = b := by
  have same := List.inj_on_of_nodup_map valid.heights a.runMem b.runMem height
  have direction := congrArg Run.forward same
  have both : (a.left, a.right) = (b.left, b.right) := by
    cases dir : a.run.forward <;> simp_all [traversalEndpoints, Prod.mk.injEq]
  cases a
  cases b
  cases same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  rfl

/-- Clipping both intervals to the same window preserves whether they
overlap, provided both remain nonempty. -/
theorem overlaps_clip_iff (valid : RunConditions runs) (a b : InWindow runs lo hi) :
    (clip valid a).Overlaps (clip valid b) ↔ a.val.Overlaps b.val := by
  change max lo a.val.left < min hi b.val.right ∧ max lo b.val.left < min hi a.val.right ↔
    a.val.left < b.val.right ∧ b.val.left < a.val.right
  have wa := a.property
  have wb := b.property
  omega

/-- Each segment of a slice comes from an old segment. -/
theorem clip_surjective (valid : RunConditions runs) :
    Function.Surjective (clip valid (lo := lo) (hi := hi)) := by
  intro s
  rcases s with ⟨r, left, right, mem, segment⟩
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  obtain ⟨a, b, ab, rfl, rfl, wide⟩ :=
    (Run.clipped_segments_iff_intersects (List.all_eq_true.mp valid.ordered r old) positive).mp segment
  exact ⟨⟨⟨r, a, b, old, ab⟩, wide⟩, rfl⟩

/-- Distinct old segments cannot have the same positive-length piece. -/
theorem clip_injective (valid : RunConditions runs) :
    Function.Injective (clip valid (lo := lo) (hi := hi)) := by
  intro a b same
  have hr := congrArg height same
  rw [clip_height, clip_height] at hr
  have runEq : a.val.run = b.val.run :=
    List.inj_on_of_nodup_map valid.heights a.val.runMem b.val.runMem hr
  have asp := a.property
  have bsp := b.property
  have left := congrArg left same
  have right := congrArg right same
  change max lo a.val.left = max lo b.val.left at left
  change min hi a.val.right = min hi b.val.right at right
  have both : (a.val.left, a.val.right) = (b.val.left, b.val.right) := by
    by_contra ne
    have orderA := List.all_eq_true.mp valid.ordered a.val.run a.val.runMem
    have apart := a.val.run.segments_separated orderA a.val.segmentMem (runEq.symm ▸ b.val.segmentMem) ne
    omega
  apply Subtype.ext
  rcases a with ⟨⟨r, aLeft, aRight, am, ab⟩, aw⟩
  rcases b with ⟨⟨s, c, d, sm, cd⟩, cw⟩
  dsimp at runEq both
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
  subst s
  rfl

/-- The positive intersections of the old segments enumerate the slice. -/
noncomputable def clipEquiv (valid : RunConditions runs) :
    InWindow runs lo hi ≃ Segment (slice runs lo hi) :=
  Equiv.ofBijective (clip valid) ⟨clip_injective valid, clip_surjective valid⟩

/-- Connectivity within the slice is exactly connectivity in the old
overlap graph restricted to the segments retained by clipping. -/
theorem connectedBelow_clip_iff (valid : RunConditions runs) (a b : InWindow runs lo hi) (h : Nat) :
    (clip valid a).ConnectedBelow h (clip valid b) ↔ a.val.height ≤ h ∧ b.val.height ≤ h ∧
      Relation.ReflTransGen (fun p q : InWindow runs lo hi => p.val.OverlapsBelow h q.val) a b := by
  rw [ConnectedBelow, clip_height, clip_height]
  let e := clipEquiv valid (lo := lo) (hi := hi)
  have edges (p q : InWindow runs lo hi) :
      (e p).OverlapsBelow h (e q) ↔ p.val.OverlapsBelow h q.val := by
    change (clip valid p).OverlapsBelow h (clip valid q) ↔ _
    simp only [OverlapsBelow, clip_height, overlaps_clip_iff]
  apply and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  change Relation.ReflTransGen (OverlapsBelow h) (e a) (e b) ↔ _
  constructor
  · intro path
    have reverseEdge (p q : Segment (slice runs lo hi)) (pq : p.OverlapsBelow h q) :
        (e.symm p).val.OverlapsBelow h (e.symm q).val :=
      (edges (e.symm p) (e.symm q)).mp (by simpa using pq)
    have result := Relation.ReflTransGen.lift (p := fun p q => p.val.OverlapsBelow h q.val)
      e.symm reverseEdge (e a) (e b) path
    simpa only [Function.onFun, Equiv.symm_apply_apply] using result
  · intro path
    exact Relation.ReflTransGen.lift e (fun p q => (edges p q).mpr) a b path

private theorem retain_walk_of_single_boundary_vertex {α : Type} {rel : α → α → Prop}
    {keep : α → Prop} (boundary : {a : α // keep a})
    (edge_out : ∀ {a b}, rel a b → keep a → ¬ keep b → a = boundary.val)
    (edge_in : ∀ {a b}, rel a b → ¬ keep a → keep b → b = boundary.val)
    {a b : {a : α // keep a}} (path : Relation.ReflTransGen rel a.val b.val) :
    Relation.ReflTransGen (fun p q : {a : α // keep a} => rel p.val q.val) a b := by
  let reaches (q : {a : α // keep a}) : Prop :=
    Relation.ReflTransGen (fun p q : {a : α // keep a} => rel p.val q.val) a q
  have maintain {q : α} (walk : Relation.ReflTransGen rel a.val q) :
      (∀ h : keep q, reaches ⟨q, h⟩) ∧ (¬ keep q → reaches boundary) := by
    induction walk with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => (h a.property).elim⟩
    | @tail p q _ edge ih =>
      refine ⟨?_, ?_⟩
      · intro hq
        by_cases hp : keep p
        · exact (ih.1 hp).tail edge
        · have eq : (⟨q, hq⟩ : {a : α // keep a}) = boundary := Subtype.ext (edge_in edge hp hq)
          exact eq.symm ▸ ih.2 hp
      · intro hq
        by_cases hp : keep p
        · have eq : (⟨p, hp⟩ : {a : α // keep a}) = boundary := Subtype.ext (edge_out edge hp hq)
          exact eq ▸ ih.1 hp
        · exact ih.2 hp
  exact (maintain path).1 b.property

/-- If all edges to discarded segments meet one retained segment,
connectivity between retained segments survives clipping. -/
theorem connectedBelow_clip_iff_of_single_boundary_segment (valid : RunConditions runs)
    (boundary a b : InWindow runs lo hi) (h : Nat)
    (exits : ∀ (s t : Segment runs), s.OverlapsBelow h t → max lo s.left < min hi s.right →
      ¬ (max lo t.left < min hi t.right) → s = boundary.val) :
    (clip valid a).ConnectedBelow h (clip valid b) ↔ a.val.ConnectedBelow h b.val := by
  rw [connectedBelow_clip_iff, ConnectedBelow]
  apply and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro path
    exact Relation.ReflTransGen.lift Subtype.val (fun _ _ p => p) a b path
  · intro path
    exact retain_walk_of_single_boundary_vertex boundary (fun {_ _} => exits _ _)
      (fun {_ _} edge nt hs => exits _ _ ⟨edge.2.1, edge.1, edge.2.2.symm⟩ hs nt) path

/-- Under a single retained boundary segment, the within relation of
two retained segments is unchanged by clipping. -/
theorem within_clip_iff_of_single_boundary_segment (valid : RunConditions runs)
    (boundary a b : InWindow runs lo hi)
    (exits : ∀ (s t : Segment runs), s.OverlapsBelow b.val.height t → max lo s.left < min hi s.right →
      ¬ (max lo t.left < min hi t.right) → s = boundary.val) :
    (clip valid a).Within (clip valid b) ↔ a.val.Within b.val := by
  rw [Within, clip_height]
  exact connectedBelow_clip_iff_of_single_boundary_segment valid boundary a b b.val.height exits

/-- Cutting a window at a line that crosses just one segment keeps
the original overlap connectivity on each side. Any path leaving a
slice and returning to it must pass twice through the crossing segment. -/
theorem connectedBelow_clip_iff_of_single_crossing
    (valid : RunConditions runs) {line : Nat} {boundary : Segment runs}
    (bounds : ∀ s : Segment runs, lo ≤ s.left ∧ s.right ≤ hi)
    (cross : boundary.left < line ∧ line < boundary.right)
    (separated : ∀ s : Segment runs, s ≠ boundary → s.right ≤ line ∨ line ≤ s.left)
    (onLeft : Bool) (h : Nat) :
    let start := if onLeft then lo else line
    let finish := if onLeft then line else hi
    ∀ a b : InWindow runs start finish,
      (clip valid a).ConnectedBelow h (clip valid b) ↔ a.val.ConnectedBelow h b.val := by
  have br := bounds boundary
  cases onLeft <;> dsimp <;> intro a b
  · apply connectedBelow_clip_iff_of_single_boundary_segment valid ⟨boundary, (show max line boundary.left < min hi boundary.right by omega)⟩ a b h
    intro s t edge sIn tOut
    by_contra! sNe
    have tNe : t ≠ boundary := fun eq => tOut (eq.symm ▸ (show max line boundary.left < min hi boundary.right by omega))
    have sBounds := separated s sNe
    have tBounds := separated t tNe
    have tInside := bounds t
    have tWidth := t.run.segment_lt (List.all_eq_true.mp valid.ordered t.run t.runMem) t.segmentMem
    have overlap := edge.2.2
    unfold Overlaps at overlap
    omega
  · apply connectedBelow_clip_iff_of_single_boundary_segment valid ⟨boundary, (show max lo boundary.left < min line boundary.right by omega)⟩ a b h
    intro s t edge sIn tOut
    by_contra! sNe
    have tNe : t ≠ boundary := fun eq => tOut (eq.symm ▸ (show max lo boundary.left < min line boundary.right by omega))
    have sBounds := separated s sNe
    have tBounds := separated t tNe
    have tInside := bounds t
    have tWidth := t.run.segment_lt (List.all_eq_true.mp valid.ordered t.run t.runMem) t.segmentMem
    have overlap := edge.2.2
    unfold Overlaps at overlap
    omega

/-- An overlap root retained by a single-crossing slice stays a root
in that slice. -/
theorem isTop_clip_of_single_crossing
    (valid : RunConditions runs) {line : Nat} {boundary : Segment runs}
    (bounds : ∀ s : Segment runs, lo ≤ s.left ∧ s.right ≤ hi)
    (cross : boundary.left < line ∧ line < boundary.right)
    (separated : ∀ s : Segment runs, s ≠ boundary → s.right ≤ line ∨ line ≤ s.left)
    (onLeft : Bool)
    (a : InWindow runs (if onLeft then lo else line) (if onLeft then line else hi))
    (root : a.val.IsTop) : (clip valid a).IsTop := by
  intro y hy
  obtain ⟨b, rfl⟩ := clip_surjective valid y
  have retained := connectedBelow_clip_iff_of_single_crossing valid bounds cross separated onLeft b.val.height a b
  have conn : (clip valid a).ConnectedBelow b.val.height (clip valid b) := by
    simpa only [Within, clip_height] using hy
  have eq : a.val = b.val := root _ (retained.mp conn)
  exact congrArg (clip valid) (Subtype.ext eq)

end MapFolding.RayDiagram.Segment
