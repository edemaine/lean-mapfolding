import MapFolding.RayFaceAccounting
import Mathlib.Data.Fintype.EquivFin

/-! A balance certificate pairs opposite rays visible to the same covered
gap. The pairs can be tracked separately from the choice of ceiling. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity RayGeometry

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- A ray is visible to at most one gap. -/
theorem VisibleToGap.unique (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {j : Fin word.length} {g k : Fin (word.length + 1)}
    (atG : VisibleToGap x height j g) (atK : VisibleToGap x height j k) : g = k := by
  have spans (a : Fin (word.length + 1)) (inside : InGap x (markerPoint j) a) :
      x (runLeftPoint a).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint a).val := by
    have ends := Horizontal.gap_in_run_span_of_gaps order.gaps a
    exact ⟨ends.1.trans inside.1.le, inside.2.le.trans ends.2⟩
  rcases lt_trichotomy (height (gapRun word g)) (height (gapRun word k)) with lt | eq | gt
  · exact (atK.2.2.2 ⟨g, atG.2.2.1, lt, spans g atG.2.1⟩).elim
  · by_contra distinct
    let a := gapSegment order injective g
    let b := gapSegment order injective k
    have same : a.run = b.run := RayDiagram.drawWord_run_eq_of_height injective a.runMem b.runMem
      ((gapSegment_height order injective g).trans (eq.trans (gapSegment_height order injective k).symm))
    have ends : (a.left, a.right) ≠ (b.left, b.right) := fun e =>
      distinct (gap_eq_of_height_endpoints order injective eq (congrArg Prod.fst e) (congrArg Prod.snd e))
    have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 _ a.runMem
    have separate := a.run.segments_separated ordered a.segmentMem (same ▸ b.segmentMem) ends
    have ha : a.left < x (markerPoint j) ∧ x (markerPoint j) < a.right := atG.2.1
    have hb : b.left < x (markerPoint j) ∧ x (markerPoint j) < b.right := atK.2.1
    omega
  · exact (atG.2.2.2 ⟨k, atK.2.2.1, gt, spans k atK.2.1⟩).elim

/-- The markers of one color visible to the given gap. -/
abbrev VisibleRays (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) (color : RayMatching.Ray) :=
  { j : Fin word.length // VisibleToGap x height j g ∧ toRay (word.get j) = some color }

theorem indexedVisibleBalance_eq_card_sub (g : Fin (word.length + 1)) :
    indexedVisibleBalance x height g =
      (Fintype.card (VisibleRays x height g .north) : Int) -
        Fintype.card (VisibleRays x height g .south) := by
  classical
  have weight (j : Fin word.length) (visible : VisibleToGap x height j g) :
      signedRay (word.get j) =
        (if toRay (word.get j) = some .north then (1 : Int) else 0) -
        (if toRay (word.get j) = some .south then (1 : Int) else 0) := by
    have ray := visible.1
    cases word.get j <;> simp [Junction.switchWalls, signedRay, toRay, RayMatching.Ray.turn] at ray ⊢
  rw [Fintype.card_subtype, Fintype.card_subtype]
  unfold indexedVisibleBalance
  rw [Finset.sum_congr rfl (fun j hj => weight j (Finset.mem_filter.mp hj).2),
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  simp only [Finset.filter_filter]

/-- A gap balances exactly when its visible north and south markers can
be paired. -/
theorem indexedVisibleBalance_eq_zero_iff_pairing (g : Fin (word.length + 1)) :
    indexedVisibleBalance x height g = 0 ↔ Nonempty (VisibleRays x height g .north ≃ VisibleRays x height g .south) := by
  classical
  rw [indexedVisibleBalance_eq_card_sub, sub_eq_zero, Int.natCast_inj, Fintype.card_eq]

/-- The markers with the specified color that see a covered gap. -/
abbrev ConstrainedRays (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (color : RayMatching.Ray) :=
  { j : Fin word.length // toRay (word.get j) = some color ∧
    ∃ g, GapCovered x height g ∧ VisibleToGap x height j g }

private noncomputable def constrainedRaysByGap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (color : RayMatching.Ray) :
    (Σ g : {g // GapCovered x height g}, VisibleRays x height g.val color) ≃
      ConstrainedRays x height color :=
  Equiv.ofBijective (fun ⟨g, j⟩ => ⟨j, j.property.2, g, g.property, j.property.1⟩) (by
    constructor
    · rintro ⟨g, j⟩ ⟨k, l⟩ equal
      have same := congrArg Subtype.val equal
      have gaps : g = k := Subtype.ext (j.property.1.unique order injective (same.symm ▸ l.property.1))
      subst k
      have marks : j = l := Subtype.ext same
      cases marks
      rfl
    · rintro ⟨j, color, g, covered, visible⟩
      exact ⟨⟨⟨g, covered⟩, ⟨j, visible, color⟩⟩, rfl⟩)

private def visibleRaysInConstrained {g : Fin (word.length + 1)} (covered : GapCovered x height g)
    (color : RayMatching.Ray) : VisibleRays x height g color ≃
      {j : ConstrainedRays x height color // VisibleToGap x height j.val g} where
  toFun j := ⟨⟨j.val, j.property.2, g, covered, j.property.1⟩, j.property.1⟩
  invFun j := ⟨j.val.val, j.property, j.val.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single pairing of the constrained rays certifies segment balance
when each pair sees the same covered gap. -/
theorem check_iff_constrained_ray_pairing (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) :
    RayDiagram.check (RayDiagram.drawWord x height) = true ↔
      RayDiagram.GeometryValid (RayDiagram.drawWord x height) ∧
      ∃ pair : ConstrainedRays x height .north ≃ ConstrainedRays x height .south,
        ∀ (j : ConstrainedRays x height .north) (g : Fin (word.length + 1)),
          GapCovered x height g → VisibleToGap x height j.val g → VisibleToGap x height (pair j).val g := by
  rw [check_iff_indexed_balance order injective]
  apply and_congr_right
  intro _
  constructor
  · intro balances
    let pairAt (g : {g // GapCovered x height g}) : VisibleRays x height g.val .north ≃
        VisibleRays x height g.val .south :=
      Classical.choice ((indexedVisibleBalance_eq_zero_iff_pairing g.val).mp (balances g.val g.property))
    let north := constrainedRaysByGap order injective .north
    let south := constrainedRaysByGap order injective .south
    refine ⟨north.symm.trans ((Equiv.sigmaCongrRight pairAt).trans south), fun j g covered visible => ?_⟩
    let a : {h // GapCovered x height h} := ⟨g, covered⟩
    let marker : VisibleRays x height g .north := ⟨j.val, visible, j.property.1⟩
    have read : north ⟨a, marker⟩ = j := rfl
    change VisibleToGap x height (south ((Equiv.sigmaCongrRight pairAt) (north.symm j))).val g
    rw [← read, north.symm_apply_apply]
    exact (pairAt a marker).property.1
  · rintro ⟨pair, sees⟩ g covered
    have views (j : ConstrainedRays x height .north) :
        VisibleToGap x height j.val g ↔ VisibleToGap x height (pair j).val g := by
      refine ⟨fun h => sees j g covered h, ?_⟩
      intro right
      obtain ⟨k, kCovered, left⟩ := j.property.2
      have eq := right.unique order injective (sees j k kCovered left)
      rwa [eq]
    let restricted := pair.subtypeEquiv
      (p := fun j => VisibleToGap x height j.val g) (q := fun j => VisibleToGap x height j.val g) views
    exact (indexedVisibleBalance_eq_zero_iff_pairing g).mpr
      ⟨(visibleRaysInConstrained covered .north).trans
        (restricted.trans (visibleRaysInConstrained covered .south).symm)⟩

/-- A geometrically valid redraw is checked if its constrained rays retain
whole pairs of an old pairing and the two members still see a common gap.
An entire pair may move to another ceiling or cease to see a covered gap. -/
theorem check_of_retained_ray_pairs (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {original : List Junction} {oldX : WordPoint original → Nat} {oldHeight : RunIndex original → Nat}
    (oldPair : ConstrainedRays oldX oldHeight .north ≃ ConstrainedRays oldX oldHeight .south)
    (north : ConstrainedRays x height .north ↪ ConstrainedRays oldX oldHeight .north)
    (south : ConstrainedRays x height .south ↪ ConstrainedRays oldX oldHeight .south)
    (wholePairs : Set.range (fun j => oldPair (north j)) = Set.range south)
    (together : ∀ j k, oldPair (north j) = south k → ∀ g, GapCovered x height g →
      VisibleToGap x height j.val g → VisibleToGap x height k.val g) :
    RayDiagram.check (RayDiagram.drawWord x height) = true := by
  have mates (j : ConstrainedRays x height .north) : ∃ k, south k = oldPair (north j) := by
    have hit : oldPair (north j) ∈ Set.range (fun j => oldPair (north j)) := ⟨j, rfl⟩
    rwa [wholePairs] at hit
  let mate (j : ConstrainedRays x height .north) := Classical.choose (mates j)
  have read (j : ConstrainedRays x height .north) : south (mate j) = oldPair (north j) :=
    Classical.choose_spec (mates j)
  have bijective : Function.Bijective mate := by
    constructor
    · intro a b eq
      exact north.injective (oldPair.injective ((read a).symm.trans ((congrArg south eq).trans (read b))))
    · intro k
      have hit : south k ∈ Set.range south := ⟨k, rfl⟩
      rw [← wholePairs] at hit
      obtain ⟨j, eq⟩ := hit
      exact ⟨j, south.injective ((read j).trans eq)⟩
  exact (check_iff_constrained_ray_pairing order injective).mpr
    ⟨geometry, Equiv.ofBijective mate bijective, fun j g covered visible =>
      together j (mate j) (read j).symm g covered visible⟩

/-- Visible markers under one gap have distinct abscissas. -/
theorem VisibleToGap.eq_of_same_x (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)} {i j : Fin word.length}
    (a : VisibleToGap x height i g) (b : VisibleToGap x height j g)
    (sameX : x (markerPoint i) = x (markerPoint j)) : i = j := by
  have spans {k : Fin word.length} (ray : (word.get k).switchWalls = true) :
      x (runLeftPoint k.castSucc).val ≤ x (markerPoint k) ∧
        x (markerPoint k) ≤ x (runRightPoint k.castSucc).val := by
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay k).symm.trans ray)
    obtain ⟨r, mem, atHeight, marked⟩ := RayDiagram.drawWord_mark_of_order order read
    obtain ⟨s, hs, heightEq, left, right⟩ :=
      RayDiagram.drawWord_run_of_gap_of_order order.gaps injective k.castSucc
    have same := RayDiagram.drawWord_run_eq_of_height injective mem hs (atHeight.trans heightEq.symm)
    have inside := r.mark_inside ((RayDiagram.drawWord_localGeometry_of_order order).2.1 _ mem) marked
    rw [← same] at left right
    exact ⟨left ▸ inside.1.le, right ▸ inside.2.le⟩
  rcases lt_trichotomy (height (gapRun word i.castSucc)) (height (gapRun word j.castSucc)) with lt | eq | gt
  · exact (a.2.2.2 ⟨j.castSucc, lt, b.2.2.1, sameX ▸ spans b.1⟩).elim
  · exact ray_eq_of_same_height_and_x order.gaps injective a.1 b.1 eq sameX
  · exact (b.2.2.2 ⟨i.castSucc, gt, a.2.2.1, sameX.symm ▸ spans a.1⟩).elim

private theorem exists_adjacent_opposites {α : Type*} [DecidableEq α]
    (position : α → Nat) (sign : α → Int) (s : Finset α)
    (distinct : Set.InjOn position ↑s) (unit : ∀ a ∈ s, sign a = 1 ∨ sign a = -1)
    (balance : ∑ a ∈ s, sign a = 0) (nonempty : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, position a < position b ∧ sign a = -sign b ∧
      ∀ c ∈ s, ¬ (position a < position c ∧ position c < position b) := by
  classical
  have positive : ∃ a ∈ s, sign a = 1 := by
    by_contra! missing
    have negative := Finset.sum_neg
      (fun a ha => show sign a < 0 from (unit a ha).resolve_left (missing a ha) ▸ by decide) nonempty
    omega
  have negative : ∃ b ∈ s, sign b = -1 := by
    by_contra! missing
    have positive := Finset.sum_pos
      (fun a ha => show 0 < sign a from (unit a ha).resolve_right (missing a ha) ▸ by decide) nonempty
    omega
  let candidate (d : Nat) :=
    ∃ a ∈ s, ∃ b ∈ s, position a < position b ∧ sign a = -sign b ∧ position b - position a = d
  have existsCandidate : ∃ d, candidate d := by
    obtain ⟨a, ha, pos⟩ := positive
    obtain ⟨b, hb, neg⟩ := negative
    have ne : position a ≠ position b := by
      intro eq
      have same := distinct ha hb eq
      rw [same, neg] at pos
      omega
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨_, a, ha, b, hb, lt, by omega, rfl⟩
    · exact ⟨_, b, hb, a, ha, gt, by omega, rfl⟩
  let d := Nat.find existsCandidate
  obtain ⟨a, ha, b, hb, lt, opposite, dist⟩ := Nat.find_spec existsCandidate
  refine ⟨a, ha, b, hb, lt, opposite, fun c hc ⟨ac, cb⟩ => ?_⟩
  have smaller : ∀ m, candidate m → d ≤ m := fun _ => Nat.find_min' existsCandidate
  have colors : sign a = sign c ∨ sign a = -sign c := by
    rcases unit a ha with ha | ha <;> rcases unit c hc with hc | hc <;> omega
  rcases colors with equal | flips
  · have bound := smaller _ ⟨c, hc, b, hb, cb, equal.symm.trans opposite, rfl⟩
    change position b - position a = d at dist
    omega
  · have bound := smaller _ ⟨a, ha, c, hc, ac, flips, rfl⟩
    change position b - position a = d at dist
    omega

private theorem exists_noncrossing_opposites {α : Type*} [DecidableEq α]
    (position : α → Nat) (sign : α → Int) (s : Finset α) (distinct : Set.InjOn position ↑s)
    (unit : ∀ a ∈ s, sign a = 1 ∨ sign a = -1) (balance : ∑ a ∈ s, sign a = 0) :
    ∃ pairs : List (α × α),
      (pairs.flatMap fun (a, b) => [a, b]).Nodup ∧
      (pairs.flatMap fun (a, b) => [a, b]).toFinset = s ∧
      (∀ p ∈ pairs, position p.1 < position p.2 ∧ sign p.1 = -sign p.2) ∧
      pairs.Pairwise (fun p q => ¬ Alternates (position p.1) (position p.2) (position q.1) (position q.2)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨[], by simp⟩
    obtain ⟨a, ha, b, hb, lt, opposite, adjacent⟩ :=
      exists_adjacent_opposites position sign s distinct unit balance nonempty
    have different : b ≠ a := fun h => (ne_of_lt lt) (congrArg position h.symm)
    have bMem : b ∈ s.erase a := Finset.mem_erase.mpr ⟨different, hb⟩
    let remaining := (s.erase a).erase b
    have subs : remaining ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have sumBalance : ∑ c ∈ remaining, sign c = 0 := by
      have first := s.sum_erase_add sign ha
      have second := (s.erase a).sum_erase_add sign bMem
      change (∑ c ∈ remaining, sign c) + sign b = _ at second
      omega
    obtain ⟨pairs, nodup, members, oriented, noncrossing⟩ := ih remaining
      ((Finset.erase_ssubset bMem).trans (Finset.erase_ssubset ha))
      (fun _ hm _ hn => distinct (subs hm) (subs hn)) (fun c hc => unit c (subs hc)) sumBalance
    have inRemaining {c : α} : c ∈ pairs.flatMap (fun (a, b) => [a, b]) ↔ c ∈ remaining := by
      rw [← members, List.mem_toFinset]
    have restored : insert a (insert b remaining) = s := by
      rw [show insert b remaining = s.erase a from Finset.insert_erase bMem, Finset.insert_erase ha]
    refine ⟨(a, b) :: pairs, ?_, ?_, ?_, List.pairwise_cons.mpr ⟨?_, noncrossing⟩⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, inRemaining]
      have notA : a ∉ remaining := fun mem => Finset.notMem_erase a s (Finset.mem_of_mem_erase mem)
      exact ⟨fun h => h.elim different.symm notA, Finset.notMem_erase b (s.erase a), nodup⟩
    · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.toFinset_cons, members] using restored
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | rest
      · exact ⟨lt, opposite⟩
      · exact oriented p rest
    · intro p hp
      have pLeft : p.1 ∈ remaining := inRemaining.mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have pRight : p.2 ∈ remaining := inRemaining.mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have pOrder := (oriented p hp).1
      simp only [Alternates, min_eq_left lt.le, max_eq_right lt.le, min_eq_left pOrder.le, max_eq_right pOrder.le]
      exact fun h => h.elim (fun ab => adjacent p.1 (subs pLeft) ⟨ab.1, ab.2.1⟩)
        (fun ba => adjacent p.2 (subs pRight) ⟨ba.2.1, ba.2.2⟩)

private def visibleMarkers (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Finset (Fin word.length) :=
  Finset.univ.filter (fun j => VisibleToGap x height j g)

private theorem mem_visibleMarkers {g : Fin (word.length + 1)} {j : Fin word.length} :
    j ∈ visibleMarkers x height g ↔ VisibleToGap x height j g := by
  simp [visibleMarkers]

private theorem visibleMarkers_distinct (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) :
    Set.InjOn (fun j => x (markerPoint j)) ↑(visibleMarkers x height g) := by
  intro i hi j hj same
  exact (mem_visibleMarkers.mp hi).eq_of_same_x order injective (mem_visibleMarkers.mp hj) same

private theorem signed_unit_of_visible (g : Fin (word.length + 1)) (j : Fin word.length)
    (mem : j ∈ visibleMarkers x height g) :
    signedRay (word.get j) = 1 ∨ signedRay (word.get j) = -1 := by
  generalize read : word.get j = letter
  have ray : letter.switchWalls = true := read ▸ (mem_visibleMarkers.mp mem).1
  cases letter <;> simp [signedRay, Junction.switchWalls, toRay, RayMatching.Ray.turn] at ray ⊢

/-- A nonempty balanced set of visible rays has two adjacent rays with
opposite labels in horizontal order. -/
theorem exists_adjacent_visible_opposite_rays (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Fin (word.length + 1)}
    (balanced : indexedVisibleBalance x height g = 0) (nonempty : ∃ j, VisibleToGap x height j g) :
    ∃ j k, VisibleToGap x height j g ∧ VisibleToGap x height k g ∧
      x (markerPoint j) < x (markerPoint k) ∧ word.get j ≠ word.get k ∧
      ∀ l, VisibleToGap x height l g → ¬ (x (markerPoint j) < x (markerPoint l) ∧ x (markerPoint l) < x (markerPoint k)) := by
  have someMark : (visibleMarkers x height g).Nonempty := by
    obtain ⟨j, sees⟩ := nonempty
    exact ⟨j, mem_visibleMarkers.mpr sees⟩
  obtain ⟨j, hj, k, hk, lt, sign, adj⟩ :=
    exists_adjacent_opposites (fun j => x (markerPoint j)) (fun j => signedRay (word.get j))
      (visibleMarkers x height g) (visibleMarkers_distinct order injective g)
      (signed_unit_of_visible g) balanced someMark
  have seesJ := mem_visibleMarkers.mp hj
  have seesK := mem_visibleMarkers.mp hk
  have jr := seesJ.1
  have kr := seesK.1
  refine ⟨j, k, seesJ, seesK, lt, ?_, fun l sees => adj l (mem_visibleMarkers.mpr sees)⟩
  intro same
  rw [← same] at sign
  rcases signed_unit_of_visible g j hj with pos | neg <;> omega

/-- Opposite markers visible to a balanced gap admit a pairing whose
horizontal intervals are disjoint or nested. -/
theorem exists_noncrossing_visible_ray_pairs (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1))
    (balanced : indexedVisibleBalance x height g = 0) :
    ∃ pairs : List (Fin word.length × Fin word.length),
      (pairs.flatMap fun (a, b) => [a, b]).Nodup ∧
      (∀ j, j ∈ pairs.flatMap (fun (a, b) => [a, b]) ↔ VisibleToGap x height j g) ∧
      (∀ p ∈ pairs, x (markerPoint p.1) < x (markerPoint p.2) ∧
        signedRay (word.get p.1) = -signedRay (word.get p.2)) ∧
      pairs.Pairwise (fun p q => ¬ Alternates (x (markerPoint p.1)) (x (markerPoint p.2))
        (x (markerPoint q.1)) (x (markerPoint q.2))) := by
  let markers := visibleMarkers x height g
  have mem (j : Fin word.length) : j ∈ markers ↔ VisibleToGap x height j g := mem_visibleMarkers
  obtain ⟨pairs, nodup, members, oriented, noncrossing⟩ :=
    exists_noncrossing_opposites (fun j => x (markerPoint j)) (fun j => signedRay (word.get j))
      markers (visibleMarkers_distinct order injective g) (signed_unit_of_visible g) balanced
  exact ⟨pairs, nodup, fun j => by rw [← mem, ← members, List.mem_toFinset], oriented, noncrossing⟩

section BalancedCuts

open GluingCandidate RayDiagram RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

private theorem pairwise_of_two_members {α : Type*} {R : α → α → Prop} {xs : List α}
    (rel : xs.Pairwise R) (symm : ∀ {a b}, R a b → R b a)
    {p q : α} (pm : p ∈ xs) (qm : q ∈ xs) (ne : p ≠ q) : R p q := by
  induction xs with
  | nil => simp at pm
  | cons a tail ih =>
    have ⟨head, rest⟩ := List.pairwise_cons.mp rel
    rcases List.mem_cons.mp pm with rfl | left
    · exact head q ((List.mem_cons.mp qm).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp qm with rfl | right
    · exact symm (head p left)
    · exact ih rest left right

private theorem sum_selected_paired {α : Type*} [Fintype α] [DecidableEq α]
    (pairs : List (α × α)) (members window : α → Prop) [DecidablePred members] [DecidablePred window]
    (weight : α → Int) (nodup : (pairs.flatMap fun (a, b) => [a, b]).Nodup)
    (read : ∀ a, a ∈ pairs.flatMap (fun (p, q) => [p, q]) ↔ members a)
    (weights : ∀ p ∈ pairs, weight p.1 = -weight p.2)
    (select : ∀ p ∈ pairs, window p.1 ↔ window p.2) :
    ∑ a ∈ Finset.univ.filter (fun a => members a ∧ window a), weight a = 0 := by
  let selected := (pairs.flatMap fun (a, b) => [a, b]).filter fun a => decide (window a)
  have same : selected.toFinset = Finset.univ.filter (fun a => members a ∧ window a) := by
    ext a
    simp only [selected, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, read]
  rw [← same, List.sum_toFinset _ (nodup.filter _)]
  clear same selected nodup read
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    have eq := weights p List.mem_cons_self
    have both := select p List.mem_cons_self
    have rest := ih (fun q qm => weights q (List.mem_cons_of_mem _ qm))
      (fun q qm => select q (List.mem_cons_of_mem _ qm))
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, rest, add_zero]
    by_cases included : window p.1
    · simp only [included, both.mp included, decide_true, List.filter_cons, ite_true, List.filter_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    · have absent : ¬ window p.2 := fun mem => included (both.mpr mem)
      simp [included, absent]

/-- Pair the leftmost visible ray with its partner in a noncrossing
pairing. Cutting at the two partners leaves zero balance in each of
the three open intervals. -/
theorem exists_balanced_visible_cut_pair (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {g : Fin (w.length + 1)} (balanced : indexedVisibleBalance x h g = 0)
    (present : ∃ j, VisibleToGap x h j g) :
    ∃ j k : Fin w.length, VisibleToGap x h j g ∧ VisibleToGap x h k g ∧
      x (markerPoint j) < x (markerPoint k) ∧ signedRay (w.get j) = -signedRay (w.get k) ∧
      (∀ i, VisibleToGap x h i g → x (markerPoint j) ≤ x (markerPoint i)) ∧
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g ∧
        x (markerPoint j) < x (markerPoint i) ∧ x (markerPoint i) < x (markerPoint k)), signedRay (w.get i)) = 0 ∧
      (∑ i ∈ Finset.univ.filter (fun i => VisibleToGap x h i g ∧
        x (markerPoint k) < x (markerPoint i) ∧ x (markerPoint i) < x (gapRight w g)), signedRay (w.get i)) = 0 := by
  classical
  let pos (j : Fin w.length) := x (markerPoint j)
  let weight (j : Fin w.length) := signedRay (w.get j)
  let rays := Finset.univ.filter (fun j => VisibleToGap x h j g)
  have someRay : rays.Nonempty := by
    obtain ⟨j, visible⟩ := present
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, visible⟩⟩
  obtain ⟨j, jm, min⟩ := Finset.exists_min_image rays pos someRay
  have seenJ : VisibleToGap x h j g := (Finset.mem_filter.mp jm).2
  obtain ⟨pairs, distinct, members, oriented, noncrossing⟩ :=
    exists_noncrossing_visible_ray_pairs order injective g balanced
  obtain ⟨q, qm, jEndpoint⟩ := List.mem_flatMap.mp ((members j).mpr seenJ)
  have seen (p : Fin w.length × Fin w.length) (pm : p ∈ pairs) :
      VisibleToGap x h p.1 g ∧ VisibleToGap x h p.2 g :=
    ⟨(members _).mp (List.mem_flatMap.mpr ⟨p, pm, by simp⟩),
      (members _).mp (List.mem_flatMap.mpr ⟨p, pm, by simp⟩)⟩
  have minimal (i : Fin w.length) (vis : VisibleToGap x h i g) : pos j ≤ pos i :=
    min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, vis⟩)
  have left : j = q.1 := by
    rcases (show j = q.1 ∨ j = q.2 by simpa using jEndpoint) with eq | eq
    · exact eq
    · exact ((oriented q qm).1.not_ge (eq ▸ minimal q.1 (seen q qm).1)).elim
  let k := q.2
  have jBeforeK : pos j < pos k := left.symm ▸ (oriented q qm).1
  have sign : weight j = -weight k := left.symm ▸ (oriented q qm).2
  have unequal (p : Fin w.length × Fin w.length) (pm : p ∈ pairs) (ne : p ≠ q) :
      pos p.1 ≠ pos j ∧ pos p.2 ≠ pos j ∧ pos p.1 ≠ pos k ∧ pos p.2 ≠ pos k := by
    have apart : [p.1, p.2].Disjoint [q.1, q.2] := by
      have pairwise := (List.nodup_flatMap.mp distinct).2
      apply pairwise_of_two_members pairwise (fun d => d.symm) pm qm ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro eq
      have same := (seen p pm).1.eq_of_same_x order injective seenJ eq
      exact apart (a := j) (by simp [← same]) (by simp [left])
    · intro eq
      have same := (seen p pm).2.eq_of_same_x order injective seenJ eq
      exact apart (a := j) (by simp [← same]) (by simp [left])
    · intro eq
      have same := (seen p pm).1.eq_of_same_x order injective (seen q qm).2 eq
      exact apart (a := k) (by simp [k, ← same]) (by simp [k])
    · intro eq
      have same := (seen p pm).2.eq_of_same_x order injective (seen q qm).2 eq
      exact apart (a := k) (by simp [k, ← same]) (by simp [k])
  have fit (p : Fin w.length × Fin w.length) (pm : p ∈ pairs) :
      ((pos j < pos p.1 ∧ pos p.1 < pos k) ↔ (pos j < pos p.2 ∧ pos p.2 < pos k)) ∧
      ((pos k < pos p.1 ∧ pos p.1 < x (gapRight w g)) ↔
        (pos k < pos p.2 ∧ pos p.2 < x (gapRight w g))) := by
    by_cases same : p = q
    · subst p
      rw [← left, ← show k = q.2 from rfl]
      omega
    obtain ⟨ap, bp, aq, bq⟩ := unequal p pm same
    have avoids := pairwise_of_two_members noncrossing
      (fun perm => by unfold Alternates at *; exact fun hit => perm (hit.elim Or.inr Or.inl))
      pm qm same
    change ¬ Alternates (pos p.1) (pos p.2) (pos q.1) (pos q.2) at avoids
    rw [← left, ← show k = q.2 from rfl] at avoids
    have pp : pos p.1 < pos p.2 := (oriented p pm).1
    simp only [Alternates, min_eq_left pp.le, max_eq_right pp.le,
      min_eq_left jBeforeK.le, max_eq_right jBeforeK.le] at avoids
    have leftmost := minimal p.1 (seen p pm).1
    have hi₁ : pos p.1 < x (gapRight w g) := (seen p pm).1.2.1.2
    have hi₂ : pos p.2 < x (gapRight w g) := (seen p pm).2.2.1.2
    omega
  refine ⟨j, k, seenJ, (seen q qm).2, jBeforeK, sign, minimal, ?_, ?_⟩
  · exact sum_selected_paired pairs (fun i => VisibleToGap x h i g)
      (fun i => pos j < pos i ∧ pos i < pos k) weight distinct members
      (fun p pm => (oriented p pm).2) (fun p pm => (fit p pm).1)
  · exact sum_selected_paired pairs (fun i => VisibleToGap x h i g)
      (fun i => pos k < pos i ∧ pos i < x (gapRight w g)) weight distinct members
      (fun p pm => (oriented p pm).2) (fun p pm => (fit p pm).2)

end BalancedCuts

end MapFolding.RayFaceAccounting
