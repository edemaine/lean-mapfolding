import MapFolding.FourGapRayChains
import MapFolding.SingleDisjointPair

/-! In the remaining four-gap case, the fourth tunnel lies to one side
of the ray and its nearer endpoint terminates the word. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion RayParity

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private def IsWordEndpoint (p : WordPoint word) : Prop :=
  p.val = 0 ∨ p.val = word.length + 1

private theorem cut_at_nonterminal {p : WordPoint word} (notEnd : ¬ IsWordEndpoint p) :
    ∃ t : Fin word.length, markerPoint t = p := by
  have lo : p.val ≠ 0 := fun eq => notEnd (Or.inl eq)
  have hi : p.val ≠ word.length + 1 := fun eq => notEnd (Or.inr eq)
  have bound := p.isLt
  exact ⟨⟨p.val - 1, by omega⟩, Fin.ext (by change p.val - 1 + 1 = p.val; omega)⟩

private theorem cut_incident_at_endpoint {p : WordPoint word} {t : Fin word.length} {q : Gap word}
    (atCut : markerPoint t = p) (endpt : p = q.castSucc ∨ p = q.succ) :
    GapIncident q t := by
  rcases endpt with eq | eq
  · have pos : t.val + 1 = q.val := congrArg Fin.val (atCut.trans eq)
    exact Or.inr (Fin.ext pos.symm)
  · have pos : t.val + 1 = q.val + 1 := congrArg Fin.val (atCut.trans eq)
    exact Or.inl (Fin.ext (Nat.succ.inj pos).symm)

private theorem incident_at_gapLeft (q : Gap word) : gapLeft word q = q.castSucc ∨ gapLeft word q = q.succ := by
  cases dir : goingRight word q.val <;> simp [gapLeft, dir]

private theorem incident_at_gapRight (q : Gap word) : gapRight word q = q.castSucc ∨ gapRight word q = q.succ := by
  cases dir : goingRight word q.val <;> simp [gapRight, dir]

private theorem not_through_own_endpoint {p : WordPoint word} {q : Gap word}
    (endpt : p = q.castSucc ∨ p = q.succ) : ¬ InGap x p q := by
  cases dir : goingRight word q.val <;> rcases endpt with rfl | rfl <;>
    simp [InGap, gapLeft, gapRight, dir]

private theorem other_at_incident_cut {q : Gap word} {t : Fin word.length} (atQ : GapIncident q t) :
    ∃ p, GapIncident p t ∧ p ≠ q := by
  have distinct : t.castSucc ≠ t.succ := by
    intro eq
    have pos : t.val = t.val + 1 := congrArg Fin.val eq
    omega
  rcases atQ with rfl | rfl
  · exact ⟨t.succ, Or.inr rfl, distinct.symm⟩
  · exact ⟨t.castSucc, Or.inl rfl, distinct⟩

private theorem Blocks.internal_cut_at_through_endpoint
    {t : Fin word.length} {q h : Gap word} (atQ : GapIncident q t)
    (qm : q ∈ blocks.columns i) (pass : InGap x (markerPoint t) h) :
    RetainedCut (blocks.columns i) t := by
  have same : blocks.index t.castSucc = blocks.index t.succ := by
    by_contra different
    exact ((blocks.atBoundary t different).2.1.separated h).elim pass.2.not_ge pass.1.not_ge
  rcases atQ with rfl | rfl
  · exact ⟨qm, blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same)⟩
  · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same.symm), qm⟩

/-- The three gaps at the unique internal ray, and the fourth gap
strictly to one side of its marker. -/
structure FourGapSingleRay (height : RunIndex word → Nat) (g d : Gap word) (r : Fin word.length) where
  visible : VisibleToGap x height r g
  columns : blocks.columns i = {leftTunnelColumn word r, rightTunnelColumn word r, g, d}
  dNeLeft : d ≠ leftTunnelColumn word r
  dNeRight : d ≠ rightTunnelColumn word r
  dNeCeiling : d ≠ g
  onlyRay : ∀ t, RetainedCut (blocks.columns i) t → (word.get t).switchWalls = true → t = r
  fourthSide : x (gapRight word d) < x (markerPoint r) ∨ x (markerPoint r) < x (gapLeft word d)

private theorem same_x_as_ray_not_station
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    {p : WordPoint word} {r : Fin word.length} (ray : (word.get r).switchWalls = true)
    (same : x p = x (markerPoint r)) : ¬ IsStation word p :=
  fun station => markerPoint_not_station ((switchWalls_eq_isRay r).symm.trans ray)
    (stations station same ▸ station)

/-- If a four-gap component has two disjoint pairs and a unique internal
ray, the ceiling and the remaining gap have different roles: only the
ceiling passes through the ray. -/
theorem Blocks.exists_four_gap_single_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (size : (blocks.columns i).card = 4)
    (pairs : blocks.HasTwoDisjointPairs i)
    {r : Fin word.length} (ray : (word.get r).switchWalls = true)
    (kept : RetainedCut (blocks.columns i) r)
    (only : ∀ t, RetainedCut (blocks.columns i) t → (word.get t).switchWalls = true → t = r) :
    ∃ g d, Nonempty (FourGapSingleRay blocks (i := i) height g d r) := by
  obtain ⟨t, g, same, visible, gm, aligned⟩ :=
    blocks.exists_ceiling_of_internal_ray order injective stations checked top kept ray
  have tEq := only t (aligned t same) visible.1
  subst t
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  have am : a ∈ blocks.columns i := by
    cases dir : goingRight word r.val
    · simpa [a, leftTunnelColumn, dir] using kept.2
    · simpa [a, leftTunnelColumn, dir] using kept.1
  have bm : b ∈ blocks.columns i := by
    cases dir : goingRight word r.val
    · simpa [b, rightTunnelColumn, dir] using kept.1
    · simpa [b, rightTunnelColumn, dir] using kept.2
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r ray
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  have wa := order.gaps a
  have wb := order.gaps b
  have ab : a ≠ b := by
    intro eq
    rw [← eq] at bStart
    omega
  have gin := visible.2.1
  unfold InGap at gin
  have ag : a ≠ g := by intro eq; rw [eq] at aEnd; omega
  have bg : b ≠ g := by intro eq; rw [eq] at bStart; omega
  let three : Finset (Gap word) := {a, b, g}
  have small : three.card < (blocks.columns i).card := by
    rw [size]
    exact lt_of_le_of_lt Finset.card_le_three (by decide)
  obtain ⟨d, dm, dNot⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have da : d ≠ a := fun eq => dNot (by simp [three, eq])
  have db : d ≠ b := fun eq => dNot (by simp [three, eq])
  have dg : d ≠ g := fun eq => dNot (by simp [three, eq])
  have columns := blocks.columns_eq_four_of_mem size.le am bm gm dm ab ag da.symm bg db.symm dg.symm
  have noEnd {p : WordPoint word} (endpt : p = d.castSucc ∨ p = d.succ) :
      x p ≠ x (markerPoint r) := by
    intro eq
    obtain ⟨u, atU, rayU⟩ := exists_ray_of_not_station (same_x_as_ray_not_station stations ray eq)
    have uEq := only u (aligned u ((congrArg x atU).trans eq)) rayU
    have incident := cut_incident_at_endpoint (uEq ▸ atU) endpt
    cases dir : goingRight word r.val
    · have h : d = r.castSucc ∨ d = r.succ := incident
      exact h.elim (by simpa [b, rightTunnelColumn, dir] using db)
        (by simpa [a, leftTunnelColumn, dir] using da)
    · have h : d = r.castSucc ∨ d = r.succ := incident
      exact h.elim (by simpa [a, leftTunnelColumn, dir] using da)
        (by simpa [b, rightTunnelColumn, dir] using db)
  have noThrough : ¬ InGap x (markerPoint r) d := by
    intro pass
    have ain : GapOverlap x a g := by unfold GapOverlap; omega
    have bin : GapOverlap x b g := by unfold GapOverlap; omega
    have adin : GapOverlap x a d := by unfold GapOverlap InGap at *; omega
    have bdin : GapOverlap x b d := by unfold GapOverlap InGap at *; omega
    have gdin : GapOverlap x g d := by unfold GapOverlap InGap at *; omega
    have cases_mem {q : Gap word} (mem : q ∈ blocks.columns i) :
        q = a ∨ q = b ∨ q = g ∨ q = d := by
      simpa only [columns, Finset.mem_insert, Finset.mem_singleton] using mem
    have onlyPair {p q : Gap word} (pm : p ∈ blocks.columns i) (qm : q ∈ blocks.columns i)
        (ne : p ≠ q) (disjoint : ¬ GapOverlap x p q) : p = a ∧ q = b ∨ p = b ∧ q = a := by
      rcases cases_mem pm with rfl | rfl | rfl | rfl <;>
        rcases cases_mem qm with rfl | rfl | rfl | rfl <;>
        first | exact (ne rfl).elim | exact (disjoint ain).elim | exact (disjoint ain.symm).elim |
          exact (disjoint bin).elim | exact (disjoint bin.symm).elim |
          exact (disjoint adin).elim | exact (disjoint adin.symm).elim |
          exact (disjoint bdin).elim | exact (disjoint bdin.symm).elim |
          exact (disjoint gdin).elim | exact (disjoint gdin.symm).elim |
          exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    obtain ⟨p, pm, q, qm, pq, pqApart, u, um, v, vm, uv, uvApart, distinct⟩ := pairs
    rcases onlyPair pm qm pq pqApart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases onlyPair um vm uv uvApart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact distinct (Or.inl ⟨rfl, rfl⟩) | exact distinct (Or.inr ⟨rfl, rfl⟩)
  refine ⟨g, d, ⟨visible, columns, da, db, dg, only, ?_⟩⟩
  have leftNe := noEnd (incident_at_gapLeft d)
  have rightNe := noEnd (incident_at_gapRight d)
  unfold InGap at noThrough
  omega

private theorem FourGapSingleRay.exists_fourth_overlap
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    ∃ q ∈ blocks.columns i, q ≠ d ∧ GapOverlap x d q := by
  classical
  by_contra! none
  have dm : d ∈ blocks.columns i := by simp [chain.columns]
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  have path := overlap_walk_of_same_top order injective checked
    ((top d g).mp ((blocks.mem_columns.mp dm).symm.trans (blocks.mem_columns.mp gm)))
  have stays {p : Gap word} (path : Relation.ReflTransGen (GapOverlap x) d p) : p = d := by
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      rw [ih] at edge
      by_contra different
      exact none _ (blocks.mem_columns.mpr
        ((blocks.mem_columns.mp dm).trans (blocks.overlaps edge))) different edge
  exact chain.dNeCeiling (stays path).symm

private theorem FourGapSingleRay.terminal_of_overlaps_through
    {g d q : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (qm : q ∈ blocks.columns i)
    {p : WordPoint word} (endpt : p = q.castSucc ∨ p = q.succ) (away : x p ≠ x (markerPoint r))
    (somePass : ∃ h, InGap x p h)
    (passes : ∀ h ∈ blocks.columns i, h ≠ q → GapOverlap x q h → InGap x p h) :
    IsWordEndpoint p := by
  by_contra nonterminal
  obtain ⟨t, atT⟩ := cut_at_nonterminal nonterminal
  have atQ := cut_incident_at_endpoint atT endpt
  obtain ⟨h, pass⟩ := somePass
  have kept := blocks.internal_cut_at_through_endpoint atQ qm (atT ▸ pass)
  have turn : (word.get t).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
    away (congrArg x (atT.symm.trans (congrArg markerPoint (chain.onlyRay t kept ray))))
  have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases atQ with l | l
  · have neq : t.succ ≠ q := fun eq => by
      have pos : t.val + 1 = t.val := congrArg Fin.val (eq.trans l)
      omega
    have passEnd := passes t.succ kept.2 neq (l ▸ overlap)
    exact not_through_own_endpoint (Or.inl atT.symm) passEnd
  · have neq : t.castSucc ≠ q := fun eq => by
      have pos : t.val = t.val + 1 := congrArg Fin.val (eq.trans l)
      omega
    have passEnd := passes t.castSucc kept.1 neq (l ▸ overlap.symm)
    exact not_through_own_endpoint (Or.inr atT.symm) passEnd

/-- The endpoint of the fourth gap nearer the ray has to terminate the
word. Every gap meeting it from the component passes through that point,
so the endpoint cannot be another turn or a separator. -/
theorem FourGapSingleRay.near_endpoint_terminal
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    (x (gapRight word d) < x (markerPoint r) ∧ IsWordEndpoint (gapRight word d)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧ IsWordEndpoint (gapLeft word d)) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  have inside := chain.visible.2.1
  unfold InGap at inside
  obtain ⟨q, qm, qd, overlaps⟩ := chain.exists_fourth_overlap blocks order injective checked top
  have dm : d ∈ blocks.columns i := by simp [chain.columns]
  have choices {t : Gap word} (tm : t ∈ blocks.columns i) (td : t ≠ d) :
      t = a ∨ t = b ∨ t = g := by
    have alternatives : t = a ∨ t = b ∨ t = g ∨ t = d := by
      simpa only [chain.columns, a, b, Finset.mem_insert, Finset.mem_singleton] using tm
    exact alternatives.imp_right fun alt => alt.imp_right fun rest => rest.resolve_right td
  have terminal {p : WordPoint word} (endpt : p = d.castSucc ∨ p = d.succ)
      (away : x p ≠ x (markerPoint r))
      (passes : ∀ h ∈ blocks.columns i, h ≠ d → GapOverlap x d h → InGap x p h) :
      IsWordEndpoint p :=
    chain.terminal_of_overlaps_through blocks order dm endpt away ⟨q, passes q qm qd overlaps⟩ passes
  rcases chain.fourthSide with before | after
  · refine Or.inl ⟨before, terminal (incident_at_gapRight d) before.ne ?_⟩
    intro h hm hd overlap
    rcases choices hm hd with rfl | rfl | rfl <;> unfold GapOverlap at overlap <;> unfold InGap <;> omega
  · refine Or.inr ⟨after, terminal (incident_at_gapLeft d) after.ne.symm ?_⟩
    intro h hm hd overlap
    rcases choices hm hd with rfl | rfl | rfl <;> unfold GapOverlap at overlap <;> unfold InGap <;> omega

private theorem other_crossing_of_same_end_sides (side : Gap word → Bool)
    (sameEnds : side 0 = side (Fin.last word.length)) {j : Fin word.length}
    (cross : side j.castSucc ≠ side j.succ) :
    ∃ k : Fin word.length, k ≠ j ∧ side k.castSucc ≠ side k.succ := by
  classical
  by_contra! none
  have value (q : Gap word) : side q = if q.val ≤ j.val then side 0 else side j.succ := by
    induction q using Fin.induction with
    | zero => simp
    | succ k ih =>
      by_cases eq : k = j
      · subst k
        simp
      · have same := none k eq
        have both : k.succ.val ≤ j.val ↔ k.castSucc.val ≤ j.val := by
          have different : k.val ≠ j.val := fun h => eq (Fin.ext h)
          change k.val + 1 ≤ j.val ↔ k.val ≤ j.val
          omega
        simp only [← same, ih, both]
  have atCut := value j.castSucc
  have atLast := value (Fin.last word.length)
  simp at atCut
  have jLt := j.isLt
  simp [Nat.not_le_of_gt jLt] at atLast
  exact cross (atCut.trans (sameEnds.trans atLast))

private theorem Blocks.word_endpoint_of_unique_extreme (order : WordDrawingOrder x height)
    (startMem : (0 : Gap word) ∈ blocks.columns i) (finishMem : Fin.last word.length ∈ blocks.columns i)
    {g : Gap word} (gm : g ∈ blocks.columns i) (left : Bool)
    (unique : ∀ q ∈ blocks.columns i, q ≠ g →
      if left then x (gapLeft word g) < x (gapLeft word q) else x (gapRight word q) < x (gapRight word g)) :
    IsWordEndpoint (if left then gapLeft word g else gapRight word g) := by
  let edge (p : Gap word) := if left then gapLeft word p else gapRight word p
  change IsWordEndpoint (edge g)
  by_contra notEnd
  obtain ⟨j, atJ⟩ := cut_at_nonterminal notEnd
  have incident : GapIncident g j := cut_incident_at_endpoint atJ (by
    cases left
    · exact incident_at_gapRight g
    · exact incident_at_gapLeft g)
  have crosses : blocks.index j.castSucc ≠ blocks.index j.succ := by
    intro same
    have kept : RetainedCut (blocks.columns i) j := by
      rcases incident with rfl | rfl
      · exact ⟨gm, blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans same)⟩
      · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans same.symm), gm⟩
    obtain ⟨q, atQ, qg⟩ := other_at_incident_cut incident
    have qm : q ∈ blocks.columns i := atQ.elim (fun eq => eq.symm ▸ kept.1) (fun eq => eq.symm ▸ kept.2)
    have strict := unique q qm qg
    have qAt := marker_at_end_of_incident_gap (x := x) atQ
    have width := order.gaps q
    rw [atJ] at qAt
    cases left <;> simp [edge] at strict qAt <;> omega
  obtain ⟨ray, sep, _⟩ := blocks.atBoundary j crosses
  let side := DiagramSeparator.rightBlock x (x (markerPoint j))
  have memberSide {p : Gap word} (pm : p ∈ blocks.columns i) : side p = left := by
    have width := order.gaps p
    have inside : if left then x (markerPoint j) ≤ x (gapLeft word p)
        else x (gapRight word p) ≤ x (markerPoint j) := by
      rw [atJ]
      by_cases eq : p = g
      · subst p
        cases left <;> simp [edge]
      · have strict := unique p pm eq
        cases left <;> simp [edge] at strict ⊢ <;> omega
    cases left <;> simp [side, DiagramSeparator.rightBlock] at inside ⊢ <;> omega
  have sideCross := sep.joinsBlocks_iff.mpr ⟨ray, rfl⟩
  obtain ⟨k, ne, kCross⟩ := other_crossing_of_same_end_sides side
    ((memberSide startMem).trans (memberSide finishMem).symm) sideCross
  obtain ⟨kRay, kAt⟩ := sep.joinsBlocks_iff.mp kCross
  let q := if left then rightTunnelColumn word k else leftTunnelColumn word k
  obtain ⟨kEnd, kStart⟩ := adjacent_ray_gaps k kRay
  have endEq : edge q = markerPoint k := by
    cases left <;> simp [edge, q, kEnd, kStart]
  have xEq : x (edge q) = x (edge g) := (congrArg x endEq).trans (kAt.trans (congrArg x atJ))
  have overlap : GapOverlap x g q := by
    have gw := order.gaps g
    have qw := order.gaps q
    unfold GapOverlap
    cases left <;> simp [edge] at xEq <;> omega
  have qm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
  have qg : q = g := by
    by_contra different
    have strict := unique q qm different
    cases left <;> simp [edge] at xEq strict <;> omega
  rw [qg] at endEq
  have markerEq := endEq.symm.trans atJ.symm
  apply ne (Fin.ext ?_)
  have pos : k.val + 1 = j.val + 1 := congrArg Fin.val markerEq
  omega

private theorem terminal_gap_of_endpoint {p : WordPoint word} {q : Gap word}
    (incident : p = q.castSucc ∨ p = q.succ) :
    (p.val = 0 → q = 0) ∧ (p.val = word.length + 1 → q = Fin.last word.length) := by
  have bound := q.isLt
  rcases incident with rfl | rfl <;> constructor <;> intro eq <;> apply Fin.ext <;>
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at eq ⊢ <;> omega

private theorem Blocks.both_ends_mem_of_two_terminals
    {p q : WordPoint word} {a b : Gap word}
    (atA : p = a.castSucc ∨ p = a.succ) (atB : q = b.castSucc ∨ q = b.succ)
    (am : a ∈ blocks.columns i) (bm : b ∈ blocks.columns i)
    (ep : IsWordEndpoint p) (eq : IsWordEndpoint q) (ne : p ≠ q) :
    (0 : Gap word) ∈ blocks.columns i ∧ Fin.last word.length ∈ blocks.columns i := by
  have aEnds := terminal_gap_of_endpoint atA
  have bEnds := terminal_gap_of_endpoint atB
  rcases ep with leftA | rightA <;> rcases eq with leftB | rightB
  · exact (ne (Fin.ext (leftA.trans leftB.symm))).elim
  · exact ⟨aEnds.1 leftA ▸ am, bEnds.2 rightB ▸ bm⟩
  · exact ⟨bEnds.1 leftB ▸ bm, aEnds.2 rightA ▸ am⟩
  · exact (ne (Fin.ext (rightA.trans rightB.symm))).elim

private theorem not_third_word_endpoint {p q u : WordPoint word}
    (ep : IsWordEndpoint p) (eq : IsWordEndpoint q) (pq : p ≠ q) (pu : p ≠ u) (qu : q ≠ u) :
    ¬ IsWordEndpoint u := by
  intro eu
  rcases ep with pl | pr <;> rcases eq with ql | qr <;> rcases eu with ul | ur <;>
    first | exact pq (Fin.ext (pl.trans ql.symm)) | exact pq (Fin.ext (pr.trans qr.symm)) |
      exact pu (Fin.ext (pl.trans ul.symm)) | exact pu (Fin.ext (pr.trans ur.symm)) |
      exact qu (Fin.ext (ql.trans ul.symm)) | exact qu (Fin.ext (qr.trans ur.symm))

/-- A ceiling with just one internal ray below it in its component
cannot be covered. Balance would supply a second internal ray. -/
theorem FourGapSingleRay.uncovered
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) : ¬ GapCovered x height g := by
  intro covered
  obtain ⟨k, kept, visible, opposite, _⟩ := blocks.exists_opposite_ray_of_covered_ceiling order injective
    checked (i := i) (by simp [chain.columns]) covered chain.visible
  exact opposite (congrArg word.get (chain.onlyRay k kept visible.1))

/-- With a unique internal ray in a four-gap component, the ceiling is
uncovered on the side of the fourth gap. It contains the entire ray gap
on that side, and its other end lies within the far ray gap. -/
theorem FourGapSingleRay.ceiling_bounds
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    let a := leftTunnelColumn word r
    let b := rightTunnelColumn word r
    (x (gapRight word d) < x (markerPoint r) ∧
      x (gapLeft word g) < x (gapLeft word a) ∧ x (gapRight word g) ≤ x (gapRight word b)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧
      x (gapRight word b) < x (gapRight word g) ∧ x (gapLeft word a) ≤ x (gapLeft word g)) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  have am : a ∈ blocks.columns i := by simp [a, chain.columns]
  have bm : b ∈ blocks.columns i := by simp [b, chain.columns]
  have dm : d ∈ blocks.columns i := by simp [chain.columns]
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  have aw := order.gaps a
  have bw := order.gaps b
  have dw := order.gaps d
  have inside := chain.visible.2.1
  unfold InGap at inside
  have noCover := chain.uncovered blocks order injective checked
  have noSpan : ¬ (x (gapLeft word a) ≤ x (gapLeft word g) ∧
      x (gapRight word g) ≤ x (gapRight word b)) := by
    rintro ⟨lo, hi⟩
    apply noCover
    intro p plo phi
    obtain ⟨runA, runB⟩ := adjacent_ray_runs r chain.visible.1
    obtain ⟨_, sameRight⟩ := run_endpoints_eq (runA.trans runB.symm)
    have lower := (Horizontal.gap_in_run_span_of_gaps order.gaps a).1
    have upper := (Horizontal.gap_in_run_span_of_gaps order.gaps b).2
    rw [← sameRight] at upper
    refine ⟨a, ?_, lower.trans (lo.trans plo), phi.trans_le (hi.trans upper)⟩
    rw [runA]
    exact chain.visible.2.2.1
  have choices {p : Gap word} (mem : p ∈ blocks.columns i) :
      p = a ∨ p = b ∨ p = g ∨ p = d := by
    simpa only [chain.columns, a, b, Finset.mem_insert, Finset.mem_singleton] using mem
  rcases chain.near_endpoint_terminal blocks order injective checked top with ⟨before, near⟩ | ⟨after, near⟩
  · have cap : x (gapRight word g) ≤ x (gapRight word b) := by
      by_contra! beyond
      have pass : InGap x (gapRight word b) g := by unfold InGap; omega
      have endB := chain.terminal_of_overlaps_through blocks order bm (incident_at_gapRight b)
        (by omega) ⟨g, pass⟩ (by
          intro h hm hb overlap
          rcases choices hm with rfl | rfl | rfl | rfl
          · unfold GapOverlap at overlap; omega
          · exact (hb rfl).elim
          · exact pass
          · unfold GapOverlap at overlap; omega)
      obtain ⟨startMem, finishMem⟩ := blocks.both_ends_mem_of_two_terminals (incident_at_gapRight d)
        (incident_at_gapRight b) dm bm near endB (fun eq => by have := congrArg x eq; omega)
      have terminal := blocks.word_endpoint_of_unique_extreme order startMem finishMem gm false (by
        intro h hm hg
        rcases choices hm with rfl | rfl | rfl | rfl
        · simp; omega
        · exact beyond
        · exact (hg rfl).elim
        · simp; omega)
      change IsWordEndpoint (gapRight word g) at terminal
      exact not_third_word_endpoint near endB (fun eq => by have := congrArg x eq; omega)
        (fun eq => by have := congrArg x eq; omega) (fun eq => by have := congrArg x eq; omega) terminal
    exact Or.inl ⟨before, lt_of_not_ge (fun lo => noSpan ⟨lo, cap⟩), cap⟩
  · have cap : x (gapLeft word a) ≤ x (gapLeft word g) := by
      by_contra! beyond
      have pass : InGap x (gapLeft word a) g := by unfold InGap; omega
      have endA := chain.terminal_of_overlaps_through blocks order am (incident_at_gapLeft a)
        (by omega) ⟨g, pass⟩ (by
          intro h hm ha overlap
          rcases choices hm with rfl | rfl | rfl | rfl
          · exact (ha rfl).elim
          · unfold GapOverlap at overlap; omega
          · exact pass
          · unfold GapOverlap at overlap; omega)
      obtain ⟨startMem, finishMem⟩ := blocks.both_ends_mem_of_two_terminals (incident_at_gapLeft d)
        (incident_at_gapLeft a) dm am near endA (fun eq => by have := congrArg x eq; omega)
      have terminal := blocks.word_endpoint_of_unique_extreme order startMem finishMem gm true (by
        intro h hm hg
        rcases choices hm with rfl | rfl | rfl | rfl
        · exact beyond
        · simp; omega
        · exact (hg rfl).elim
        · simp; omega)
      change IsWordEndpoint (gapLeft word g) at terminal
      exact not_third_word_endpoint near endA (fun eq => by have := congrArg x eq; omega)
        (fun eq => by have := congrArg x eq; omega) (fun eq => by have := congrArg x eq; omega) terminal
    exact Or.inr ⟨after, lt_of_not_ge (fun hi => noSpan ⟨cap, hi⟩), cap⟩

private theorem Blocks.terminal_if_no_other_endpoint
    {p : WordPoint word} {q h : Gap word}
    (endpt : p = q.castSucc ∨ p = q.succ) (qm : q ∈ blocks.columns i) (through : InGap x p h)
    (alone : ∀ b ∈ blocks.columns i, b ≠ q → x p ≠ x (gapLeft word b) ∧ x p ≠ x (gapRight word b)) :
    IsWordEndpoint p := by
  by_contra nonterminal
  obtain ⟨t, atT⟩ := cut_at_nonterminal nonterminal
  have atQ := cut_incident_at_endpoint atT endpt
  have kept := blocks.internal_cut_at_through_endpoint atQ qm (atT ▸ through)
  obtain ⟨b, atB, different⟩ := other_at_incident_cut atQ
  have mem : b ∈ blocks.columns i := atB.elim (fun eq => eq.symm ▸ kept.1) (fun eq => eq.symm ▸ kept.2)
  obtain ⟨noLeft, noRight⟩ := alone b mem different
  have what := marker_at_end_of_incident_gap (x := x) atB
  rw [atT] at what
  exact what.elim noLeft noRight

private theorem Blocks.no_unique_extreme_after_two_terminals (order : WordDrawingOrder x height)
    {p q : WordPoint word} {a b t : Gap word}
    (atA : p = a.castSucc ∨ p = a.succ) (atB : q = b.castSucc ∨ q = b.succ)
    (am : a ∈ blocks.columns i) (bm : b ∈ blocks.columns i)
    (ep : IsWordEndpoint p) (eq : IsWordEndpoint q) (pq : x p ≠ x q)
    (tm : t ∈ blocks.columns i) (left : Bool)
    (unique : ∀ w ∈ blocks.columns i, w ≠ t →
      if left then x (gapLeft word t) < x (gapLeft word w) else x (gapRight word w) < x (gapRight word t))
    (different : if left then x p ≠ x (gapLeft word t) ∧ x q ≠ x (gapLeft word t)
      else x p ≠ x (gapRight word t) ∧ x q ≠ x (gapRight word t)) : False := by
  have ne : p ≠ q := fun h => pq (congrArg x h)
  obtain ⟨startMem, finishMem⟩ := blocks.both_ends_mem_of_two_terminals atA atB am bm ep eq ne
  have terminal := blocks.word_endpoint_of_unique_extreme order startMem finishMem tm left unique
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at different terminal <;>
    exact not_third_word_endpoint ep eq ne (fun h => different.1 (congrArg x h))
      (fun h => different.2 (congrArg x h)) terminal

/-- The ceiling spans both ends of the component. On the side without
the fourth gap it ends exactly with the ray gap. The fourth gap
overlaps the ceiling and is wholly inside its horizontal span. -/
theorem FourGapSingleRay.full_ceiling_bounds
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    let a := leftTunnelColumn word r
    let b := rightTunnelColumn word r
    (x (gapRight word d) < x (markerPoint r) ∧
      x (gapLeft word g) < x (gapLeft word a) ∧ x (gapRight word g) = x (gapRight word b) ∧
      x (gapLeft word g) ≤ x (gapLeft word d)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧
      x (gapRight word b) < x (gapRight word g) ∧ x (gapLeft word a) = x (gapLeft word g) ∧
      x (gapRight word d) ≤ x (gapRight word g)) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  have am : a ∈ blocks.columns i := by simp [a, chain.columns]
  have bm : b ∈ blocks.columns i := by simp [b, chain.columns]
  have dm : d ∈ blocks.columns i := by simp [chain.columns]
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  have aw := order.gaps a
  have bw := order.gaps b
  have dw := order.gaps d
  have gInside := chain.visible.2.1
  unfold InGap at gInside
  have cases_mem {p : Gap word} (mem : p ∈ blocks.columns i) :
      p = a ∨ p = b ∨ p = g ∨ p = d := by
    simpa only [chain.columns, a, b, Finset.mem_insert, Finset.mem_singleton] using mem
  obtain ⟨q, qm, qd, overlap⟩ := chain.exists_fourth_overlap blocks order injective checked top
  have near := chain.near_endpoint_terminal blocks order injective checked top
  rcases chain.ceiling_bounds blocks order injective checked top with ⟨before, openLeft, rightCap⟩ |
    ⟨after, openRight, leftCap⟩
  · change x (gapLeft word g) < x (gapLeft word a) at openLeft
    change x (gapRight word g) ≤ x (gapRight word b) at rightCap
    have dNear := (near.resolve_right (fun alt => by omega)).2
    have dOverlaps : GapOverlap x d g := by
      rcases cases_mem qm with rfl | rfl | rfl | rfl
      · unfold GapOverlap at overlap ⊢; omega
      · unfold GapOverlap at overlap; omega
      · exact overlap
      · exact (qd rfl).elim
    unfold GapOverlap at dOverlaps
    have rightEq : x (gapRight word g) = x (gapRight word b) := by
      by_contra different
      have strict := lt_of_le_of_ne rightCap different
      have pass : InGap x (gapRight word g) b := by unfold InGap; omega
      have terminal := blocks.terminal_if_no_other_endpoint (incident_at_gapRight g) gm pass (by
        intro h hm hg
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hg rfl).elim
        · omega)
      apply blocks.no_unique_extreme_after_two_terminals order (incident_at_gapRight d) (incident_at_gapRight g)
        dm gm dNear terminal (by omega) bm false
      · intro h hm hb
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · simp; omega
        · exact (hb rfl).elim
        · exact strict
        · simp; omega
      · simp; omega
    have leftCap : x (gapLeft word g) ≤ x (gapLeft word d) := by
      by_contra! past
      have pass : InGap x (gapLeft word g) d := by unfold InGap; omega
      have terminal := blocks.terminal_if_no_other_endpoint (incident_at_gapLeft g) gm pass (by
        intro h hm hg
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hg rfl).elim
        · omega)
      apply blocks.no_unique_extreme_after_two_terminals order (incident_at_gapRight d) (incident_at_gapLeft g)
        dm gm dNear terminal (by omega) dm true
      · intro h hm hd
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · simp; omega
        · simp; omega
        · exact past
        · exact (hd rfl).elim
      · simp; omega
    exact Or.inl ⟨before, openLeft, rightEq, leftCap⟩
  · change x (gapRight word b) < x (gapRight word g) at openRight
    change x (gapLeft word a) ≤ x (gapLeft word g) at leftCap
    have dNear := (near.resolve_left (fun alt => by omega)).2
    have dOverlaps : GapOverlap x d g := by
      rcases cases_mem qm with rfl | rfl | rfl | rfl
      · unfold GapOverlap at overlap; omega
      · unfold GapOverlap at overlap ⊢; omega
      · exact overlap
      · exact (qd rfl).elim
    unfold GapOverlap at dOverlaps
    have leftEq : x (gapLeft word a) = x (gapLeft word g) := by
      by_contra different
      have strict := lt_of_le_of_ne leftCap different
      have pass : InGap x (gapLeft word g) a := by unfold InGap; omega
      have terminal := blocks.terminal_if_no_other_endpoint (incident_at_gapLeft g) gm pass (by
        intro h hm hg
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hg rfl).elim
        · omega)
      apply blocks.no_unique_extreme_after_two_terminals order (incident_at_gapLeft d) (incident_at_gapLeft g)
        dm gm dNear terminal (by omega) am true
      · intro h hm ha
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · exact (ha rfl).elim
        · simp; omega
        · exact strict
        · simp; omega
      · simp; omega
    have rightCap : x (gapRight word d) ≤ x (gapRight word g) := by
      by_contra! past
      have pass : InGap x (gapRight word g) d := by unfold InGap; omega
      have terminal := blocks.terminal_if_no_other_endpoint (incident_at_gapRight g) gm pass (by
        intro h hm hg
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact (hg rfl).elim
        · omega)
      apply blocks.no_unique_extreme_after_two_terminals order (incident_at_gapLeft d) (incident_at_gapRight g)
        dm gm dNear terminal (by omega) dm false
      · intro h hm hd
        rcases cases_mem hm with rfl | rfl | rfl | rfl
        · simp; omega
        · simp; omega
        · exact past
        · exact (hd rfl).elim
      · simp; omega
    exact Or.inr ⟨after, openRight, leftEq, rightCap⟩


/-- The only gap through the ray spans the entire component horizontally. -/
theorem FourGapSingleRay.ceiling_contains_columns
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {q : Gap word} (mem : q ∈ blocks.columns i) :
    x (gapLeft word g) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word g) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  obtain ⟨aRight, bLeft⟩ := adjacent_ray_gaps r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x aRight
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x bLeft
  have gin := chain.visible.2.1
  unfold InGap at gin
  have dw := order.gaps d
  have choices : q = a ∨ q = b ∨ q = g ∨ q = d := by
    simpa only [chain.columns, a, b, Finset.mem_insert, Finset.mem_singleton] using mem
  have span := chain.full_ceiling_bounds blocks order injective checked top
  change (x (gapRight word d) < x (markerPoint r) ∧
      x (gapLeft word g) < x (gapLeft word a) ∧ x (gapRight word g) = x (gapRight word b) ∧
      x (gapLeft word g) ≤ x (gapLeft word d)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧
      x (gapRight word b) < x (gapRight word g) ∧ x (gapLeft word a) = x (gapLeft word g) ∧
      x (gapRight word d) ≤ x (gapRight word g)) at span
  rcases span with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases choices with rfl | rfl | rfl | rfl <;> omega

private theorem marker_at_ceiling_end_of_crossing {g q : Gap word} {j : Fin word.length}
    (cross : blocks.index j.castSucc ≠ blocks.index j.succ) (port : GapIncident q j)
    (bounds : x (gapLeft word g) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word g)) :
    x (markerPoint j) = x (gapLeft word g) ∨ x (markerPoint j) = x (gapRight word g) := by
  have sep := (blocks.atBoundary j cross).2.1.separated g
  have width := (blocks.atBoundary j cross).2.1.ordered q
  have atEnd := marker_at_end_of_incident_gap (x := x) port
  omega

/-- Every external port sees the ceiling at its own interface, so it
lies on the opposite folded side from a retained turn of the ceiling. -/
theorem FourGapSingleRay.port_opposite_ceiling_turn
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {j k : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    {q : Gap word} (port : GapIncident q j) (qm : q ∈ blocks.columns i)
    (turn : (word.get k).switchWalls = false) (atCeiling : GapIncident g k) :
    j.val % 2 ≠ k.val % 2 := by
  intro side
  have ray := (blocks.atBoundary j cross).1
  obtain ⟨p, endpoint, atJ⟩ : ∃ p : WordPoint word,
      (p = g.castSucc ∨ p = g.succ) ∧ x p = x (markerPoint j) := by
    rcases marker_at_ceiling_end_of_crossing blocks cross port
      (chain.ceiling_contains_columns blocks order injective checked top qm) with atLeft | atRight
    · exact ⟨gapLeft word g, incident_at_gapLeft g, atLeft.symm⟩
    · exact ⟨gapRight word g, incident_at_gapRight g, atRight.symm⟩
  obtain ⟨t, atT, tRay⟩ := exists_ray_of_not_station (same_x_as_ray_not_station stations ray atJ)
  have aligned := (congrArg x atT).trans atJ
  have tSide := (RayStationStack.aligned_agree order injective stations checked tRay ray aligned).2
  have ne : t ≠ k := fun eq => Bool.false_ne_true (turn.symm.trans (eq ▸ tRay))
  obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts ne (tSide.trans side)
  have portG := cut_incident_at_endpoint atT endpoint
  rcases portG with eq | eq <;> rcases atCeiling with other | other
  exacts [ll (eq.symm.trans other), lr (eq.symm.trans other),
    rl (eq.symm.trans other), rr (eq.symm.trans other)]

/-- The two exterior interfaces of a one-ray four-gap component
have the folded sides of the two ends of its spanning ceiling. -/
theorem FourGapSingleRay.opposite_interface_sides
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) : u.val % 2 ≠ v.val % 2 := by
  let a := rightTunnelColumn word u
  let b := leftTunnelColumn word v
  have ab := blocks.gap_bounds_of_adjacent_interfaces uCross vCross (entry.trans exit.symm)
    (g := g) ((blocks.mem_columns.mp (by simp [chain.columns] : g ∈ blocks.columns i)).symm.trans entry.symm)
  have boundsA := chain.ceiling_contains_columns blocks order injective checked top (blocks.mem_columns.mpr entry.symm)
  have boundsB := chain.ceiling_contains_columns blocks order injective checked top (blocks.mem_columns.mpr exit.symm)
  have uStart := (adjacent_ray_gaps u (blocks.atBoundary u uCross).1).2
  have vEnd := (adjacent_ray_gaps v (blocks.atBoundary v vCross).1).1
  rw [uStart] at boundsA
  rw [vEnd] at boundsB
  have sameU := RayStationStack.coincident_point_parity order injective stations checked (le_antisymm ab.1 boundsA.1)
  have sameV := RayStationStack.coincident_point_parity order injective stations checked (le_antisymm boundsB.2 ab.2)
  have flip : (gapLeft word g).val % 2 ≠ (gapRight word g).val % 2 := by
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir] <;> omega
  change (u.val + 1) % 2 = (gapLeft word g).val % 2 at sameU
  change (v.val + 1) % 2 = (gapRight word g).val % 2 at sameV
  omega


/-- The fourth gap overlaps the ceiling and is disjoint from at least
one ray gap. If it is below the ceiling and overlaps a ray gap, both
its ends are strictly inside the ceiling. -/
theorem FourGapSingleRay.fourth_overlap_geometry
    {g d : Gap word} {r : Fin word.length} (chain : FourGapSingleRay blocks (i := i) height g d r)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b)) :
    let a := leftTunnelColumn word r
    let b := rightTunnelColumn word r
    GapOverlap x d g ∧ (¬ GapOverlap x d a ∨ ¬ GapOverlap x d b) ∧
    (height (gapRun word d) < height (gapRun word g) → (GapOverlap x d a ∨ GapOverlap x d b) →
      x (gapLeft word g) < x (gapLeft word d) ∧ x (gapRight word d) < x (gapRight word g)) := by
  let a := leftTunnelColumn word r
  let b := rightTunnelColumn word r
  obtain ⟨endA, startB⟩ := adjacent_ray_gaps r chain.visible.1
  obtain ⟨runA, runB⟩ := adjacent_ray_runs r chain.visible.1
  have aEnd : x (gapRight word a) = x (markerPoint r) := congrArg x endA
  have bStart : x (gapLeft word b) = x (markerPoint r) := congrArg x startB
  obtain ⟨_, sameRight⟩ := run_endpoints_eq (runA.trans runB.symm)
  have aLo := (Horizontal.gap_in_run_span_of_gaps order.gaps a).1
  have bHi := (Horizontal.gap_in_run_span_of_gaps order.gaps b).2
  rw [← sameRight] at bHi
  have dSpan := Horizontal.gap_in_run_span_of_gaps order.gaps d
  have aLow : height (gapRun word a) < height (gapRun word g) := by
    rw [runA]
    exact chain.visible.2.2.1
  have gin := chain.visible.2.1
  unfold InGap at gin
  obtain ⟨q, qm, qd, overlap⟩ := chain.exists_fourth_overlap blocks order injective checked top
  have cases_mem : q = a ∨ q = b ∨ q = g ∨ q = d := by
    simpa only [chain.columns, a, b, Finset.mem_insert, Finset.mem_singleton] using qm
  have span := chain.full_ceiling_bounds blocks order injective checked top
  change (x (gapRight word d) < x (markerPoint r) ∧
      x (gapLeft word g) < x (gapLeft word a) ∧ x (gapRight word g) = x (gapRight word b) ∧
      x (gapLeft word g) ≤ x (gapLeft word d)) ∨
    (x (markerPoint r) < x (gapLeft word d) ∧
      x (gapRight word b) < x (gapRight word g) ∧ x (gapLeft word a) = x (gapLeft word g) ∧
      x (gapRight word d) ≤ x (gapRight word g)) at span
  rcases span with ⟨dLeft, aLeft, gRight, dLo⟩ | ⟨dRight, bRight, gLeft, dHi⟩
  · have db : ¬ GapOverlap x d b := by unfold GapOverlap; omega
    have dg : GapOverlap x d g := by
      rcases cases_mem with rfl | rfl | rfl | rfl
      · unfold GapOverlap at overlap ⊢; omega
      · exact (db overlap).elim
      · exact overlap
      · exact (qd rfl).elim
    refine ⟨dg, Or.inr db, fun dLow hits => ⟨?_, by omega⟩⟩
    have da := hits.resolve_right db
    unfold GapOverlap at da
    by_contra! le
    apply chain.uncovered blocks order injective checked
    intro p lo hi
    by_cases early : x p < x (gapLeft word a)
    · exact ⟨d, dLow, dSpan.1.trans (le.trans lo), (early.trans da.2).trans_le dSpan.2⟩
    · exact ⟨a, aLow, aLo.trans (le_of_not_gt early), hi.trans_le (gRight.trans_le bHi)⟩
  · have da : ¬ GapOverlap x d a := by unfold GapOverlap; omega
    have dg : GapOverlap x d g := by
      rcases cases_mem with rfl | rfl | rfl | rfl
      · exact (da overlap).elim
      · unfold GapOverlap at overlap ⊢; omega
      · exact overlap
      · exact (qd rfl).elim
    refine ⟨dg, Or.inl da, fun dLow hits => ⟨by omega, ?_⟩⟩
    have db := hits.resolve_left da
    unfold GapOverlap at db
    by_contra! le
    apply chain.uncovered blocks order injective checked
    intro p lo hi
    by_cases prior : x p < x (gapRight word b)
    · exact ⟨a, aLow, aLo.trans (gLeft.trans_le lo), prior.trans_le bHi⟩
    · exact ⟨d, dLow, (dSpan.1.trans db.1.le).trans (le_of_not_gt prior), hi.trans_le (le.trans dSpan.2)⟩

end MapFolding.ComponentAssembly
