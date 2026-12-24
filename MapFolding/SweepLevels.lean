import MapFolding.CeilingComponents
import MapFolding.RayBalancePairing

/-! A local criterion for the converse. Track the nearest gap below
each covered gap, one horizontal unit at a time. A station changes
no level, while a visible ray contributes exactly its signed step. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayParity

abbrev Column (w : List Junction) := Fin (w.length + 1)

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- The word determines these levels before any coordinates are chosen.
A westward traversal reads the signed ray steps in reverse. -/
def level (w : List Junction) : Column w → Int :=
  Fin.induction 0 fun j prev =>
    if goingRight w j.val then prev + signedRay (w.get j) else prev - signedRay (w.get j)

theorem level_step (j : Fin w.length) :
    level w (rightTunnelColumn w j) = level w (leftTunnelColumn w j) + signedRay (w.get j) := by
  cases d : goingRight w j.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, d, Bool.false_eq_true, ↓reduceIte,
      level, Fin.induction_succ]
  omega

def Live (x : WordPoint w → Nat) (t : Nat) (g : Column w) : Prop :=
  x (gapLeft w g) ≤ t ∧ t < x (gapRight w g)

abbrev altitude (h : RunIndex w → Nat) (g : Column w) := h (gapRun w g)

/-- The lower neighbor of g on the open slab (t,t+1). -/
structure Near (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (g : Column w) (t : Nat) (a : Column w) : Prop where
  live : Live x t a
  below : altitude h a < altitude h g
  closest : ∀ b, Live x t b → altitude h b < altitude h g → altitude h b ≤ altitude h a

variable {g a b : Column w} {t : Nat}

theorem exists_near (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (covered : GapCovered x h g) (live : Live x t g) : ∃ a, Near x h g t a := by
  classical
  let s := Finset.univ.filter fun a => Live x t a ∧ altitude h a < altitude h g
  obtain ⟨i, low, onI⟩ := exists_lower_gap_covering order inj covered live.1 live.2
  obtain ⟨a, mem, best⟩ := Finset.exists_max_image s (altitude h)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, onI, low⟩⟩
  obtain ⟨active, lt⟩ := (Finset.mem_filter.mp mem).2
  exact ⟨a, active, lt, fun b hb lb => best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, lb⟩)⟩

theorem Live.eq_of_altitude (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (ha : Live x t a) (hb : Live x t b) (same : altitude h a = altitude h b) : a = b := by
  by_contra ne
  exact DiagramCut.gap_run_ne_of_overlap order.gaps ne
    ⟨ha.1.trans_lt hb.2, hb.1.trans_lt ha.2⟩ (inj same)

theorem Near.unique (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (ha : Near x h g t a) (hb : Near x h g t b) : a = b :=
  ha.live.eq_of_altitude order inj hb.live
    (le_antisymm (hb.closest _ ha.live ha.below) (ha.closest _ hb.live hb.below))

/-- At either end of a gap, its level must agree with its immediate
lower neighbor if present. This test only needs a single slab. -/
structure LocalLevels (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop where
  ends : ∀ {g t a}, Live x t g → Near x h g t a →
    (x (gapLeft w g) = t ∨ x (gapRight w g) = t+1) → level w a = level w g

theorem nearest_at_visible (order : WordDrawingOrder x h) (inj : Function.Injective h)
    {j : Fin w.length} (ray : VisibleToGap x h j g) (atJ : x (markerPoint j) = t+1)
    (ha : Near x h g t a) (hb : Near x h g (t+1) b) :
    a = leftTunnelColumn w j ∧ b = rightTunnelColumn w j := by
  have upper {k : Column w} (low : altitude h k < altitude h g)
      (lo : x (gapLeft w k) ≤ t+1) (hi : t+1 ≤ x (gapRight w k)) :
      altitude h k ≤ altitude h j.castSucc := by
    obtain ⟨l,r⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps k
    apply le_of_not_gt
    intro lt
    exact ray.2.2.2 ⟨k, lt, low, atJ.symm ▸ l.trans lo, atJ.symm ▸ hi.trans r⟩
  obtain ⟨l,r⟩ := adjacent_ray_gaps j ray.1
  obtain ⟨hl,hr⟩ := adjacent_ray_runs j ray.1
  have left := order.gaps (leftTunnelColumn w j)
  have right := order.gaps (rightTunnelColumn w j)
  have e := (congrArg x l).trans atJ
  have f := (congrArg x r).trans atJ
  have al : Live x t (leftTunnelColumn w j) := by unfold Live; omega
  have br : Live x (t+1) (rightTunnelColumn w j) := by unfold Live; omega
  have yl := congrArg h hl
  have yr := congrArg h hr
  exact ⟨ha.live.eq_of_altitude order inj al
    (le_antisymm ((upper ha.below (Nat.le.step ha.live.1) ha.live.2).trans_eq yl.symm)
      (ha.closest _ al (yl.trans_lt ray.2.2.1))),
    hb.live.eq_of_altitude order inj br
      (le_antisymm ((upper hb.below hb.live.1 hb.live.2.le).trans_eq yr.symm)
        (hb.closest _ br (yr.trans_lt ray.2.2.1)))⟩

theorem endpoint_run {a : Column w} {p : WordPoint w}
    (endpoint : gapLeft w a = p ∨ gapRight w a = p)
    {j : Fin w.length} (mark : markerPoint j = p) (ray : (w.get j).switchWalls = true) :
    gapRun w a = gapRun w j.castSucc := by
  have atA : markerPoint j = a.castSucc ∨ markerPoint j = a.succ := by
    subst p
    cases d : goingRight w a.val <;> simpa [gapLeft, gapRight, d, eq_comm, or_comm] using endpoint
  rcases atA with left | right
  · have e := congrArg Fin.val left.symm
    have eq : a = j.succ := Fin.ext e
    exact eq.symm ▸ (ray_same_run j ray).symm
  · have eq : a = j.castSucc := Fin.ext (Nat.succ.inj (congrArg Fin.val right.symm))
    rw [eq]

/-- A disappearing or appearing nearest neighbor at a nonstation
abscissa forces a visible marker on this ceiling. -/
theorem visible_of_near_endpoint (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (geo : GeometryValid (drawWord x h)) {u : Nat} (near : Near x h g u a)
    {p : WordPoint w} (endpoint : gapLeft w a = p ∨ gapRight w a = p)
    (notStation : ¬ IsStation w p) (inside : InGap x p g)
    (adj : u = x p ∨ u+1 = x p) :
    ∃ j, VisibleToGap x h j g ∧ x (markerPoint j) = x p := by
  obtain ⟨i, mark, ray⟩ := exists_ray_of_not_station notStation
  have ya : altitude h a = altitude h i.castSucc := congrArg h (endpoint_run endpoint mark ray)
  subst p
  obtain ⟨j, k, atJ, sees, top, lowest⟩ := RayStationStack.exists_visible_at_ray_of_through
    order inj stations geo.2 ray ⟨g, inside⟩
  have through : InGap x (markerPoint i) k := by
    have e := sees.2.1
    unfold InGap at e ⊢
    rwa [atJ] at e
  have active {d : Column w} (within : InGap x (markerPoint i) d) : Live x u d := by
    unfold InGap at within
    unfold Live
    omega
  have same : k = g := by
    apply Live.eq_of_altitude order inj (active through) (active inside)
    apply le_antisymm (lowest _ inside)
    by_contra! lt
    have bound := near.closest k (active through) lt
    exact (lt_of_le_of_lt (ya.trans_le (top _ ray rfl)) sees.2.2.1).not_ge bound
  exact ⟨j, same ▸ sees, atJ⟩

variable (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (geo : GeometryValid (drawWord x h)) (locality : LocalLevels x h)

include order inj locality in
/-- When a neighbor persists across a station, anything that buries
it in the other slab is born or dies there. The lowest discrepancy
would contradict the endpoint test. -/
theorem common_neighbor_level {u : Nat} (adj : t+1 = u ∨ u+1 = t)
    (ha : Near x h g t a) (hb : Near x h g u b) (also : Live x t b) :
    level w a = level w b := by
  classical
  have le := ha.closest _ also hb.below
  by_contra ne
  let s := Finset.univ.filter fun c => Live x t c ∧ altitude h b ≤ altitude h c ∧
    altitude h c < altitude h g ∧ level w c ≠ level w b
  obtain ⟨c, mem, least⟩ := Finset.exists_min_image s (altitude h)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.live, le, ha.below, ne⟩⟩
  obtain ⟨lc, above, low, diff⟩ := (Finset.mem_filter.mp mem).2
  have strict := lt_of_le_of_ne above fun eq =>
    diff (congrArg (level w) (lc.eq_of_altitude order inj also eq.symm))
  have absent : ¬ Live x u c := fun hu => strict.not_ge (hb.closest _ hu low)
  have endpt : x (gapLeft w c) = t ∨ x (gapRight w c) = t+1 := by
    unfold Live at lc absent
    omega
  let lower := Finset.univ.filter fun d => Live x t d ∧ altitude h d < altitude h c
  obtain ⟨d, md, best⟩ := Finset.exists_max_image lower (altitude h)
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, also, strict⟩⟩
  obtain ⟨ld, lt⟩ := (Finset.mem_filter.mp md).2
  have near : Near x h c t d :=
    ⟨ld, lt, fun i li hi => best i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, li, hi⟩)⟩
  have atD := locality.ends lc near endpt
  exact lt.not_ge (least d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ld,
    near.closest b also strict, lt.trans low, atD ▸ diff⟩))

theorem station_not_two_sided (gaps : ∀ g, x (gapLeft w g) < x (gapRight w g))
    (turns : ∀ {j : Fin w.length}, (w.get j).switchWalls = false → GapOverlap x j.castSucc j.succ)
    (same : gapRight w a = gapLeft w b) (station : IsStation w (gapRight w a)) : False := by
  have disjoint : ¬ GapOverlap x a b := fun ov => (by unfold GapOverlap at ov; rw [same] at ov; exact lt_irrefl _ ov.2)
  have one {i j : Column w} (endpoints : i.succ = j.castSucc)
      (atI : IsStation w i.succ) (apart : ¬ GapOverlap x i j) : False := by
    have vals := congrArg (fun p : WordPoint w => p.val) endpoints
    simp only [Fin.val_succ, Fin.val_castSucc] at vals
    let k : Fin w.length := ⟨i.val, by have := j.isLt; omega⟩
    have left : k.castSucc = i := Fin.ext rfl
    have right : k.succ = j := Fin.ext vals
    have mark : markerPoint k = i.succ := Fin.ext rfl
    cases ray : (w.get k).switchWalls
    · exact apart (left ▸ right ▸ turns ray)
    · exact markerPoint_not_station ((switchWalls_eq_isRay k).symm.trans ray) (mark.symm ▸ atI)
  have different : a ≠ b := fun eq => disjoint (eq ▸ ⟨gaps _, gaps _⟩)
  unfold gapRight at station same
  unfold gapLeft at same
  split at same <;> rename_i dir <;> split at same
  · apply one same _ disjoint
    simpa only [dir, ↓reduceIte] using station
  · exact different (Fin.succ_injective _ same)
  · exact different (Fin.castSucc_injective _ same)
  · apply one same.symm _ (fun ov => disjoint ov.symm)
    rw [← same]; simpa only [dir, Bool.false_eq_true, ↓reduceIte] using station

include order inj stations geo locality in
theorem level_stable (lg : Live x t g) (rg : Live x (t+1) g)
    (ha : Near x h g t a) (hb : Near x h g (t+1) b)
    (none : ¬ ∃ j, VisibleToGap x h j g ∧ x (markerPoint j) = t+1) :
    level w b = level w a := by
  by_cases station : ∃ p, IsStation w p ∧ x p = t+1
  · obtain ⟨p, st, eq⟩ := station
    have la := ha.live
    have lb := hb.live
    by_cases also : Live x t b
    · exact (common_neighbor_level order inj locality (.inl rfl) ha hb also).symm
    by_cases other : Live x (t+1) a
    · exact common_neighbor_level order inj locality (.inr rfl) hb ha other
    have ra : x p = x (gapRight w a) := by unfold Live at la other; omega
    have left : x p = x (gapLeft w b) := by unfold Live at lb also; omega
    exact (station_not_two_sided order.gaps (RayStationStack.incident_gaps_overlap_of_turn order)
      ((stations st ra).symm.trans (stations st left))
      (stations st ra ▸ st)).elim
  have pass {u : Nat} {k : Column w} (near : Near x h g u k)
      (side : u = t ∨ u = t+1) {p : WordPoint w}
      (edge : gapLeft w k = p ∨ gapRight w k = p) : x p ≠ t+1 := by
    intro eq
    have inside : InGap x p g := by unfold InGap; rw [eq]; exact ⟨lg.1.trans_lt (Nat.lt_succ_self _), rg.2⟩
    obtain ⟨j, vis, atJ⟩ := visible_of_near_endpoint order inj stations geo near edge
      (fun st => station ⟨_, st, eq⟩) inside (by omega)
    exact none ⟨j, vis, atJ.trans eq⟩
  have ar := pass ha (.inl rfl) (.inr rfl)
  have bl := pass hb (.inr rfl) (.inl rfl)
  have l := ha.live
  have r := hb.live
  have la : Live x (t+1) a := by unfold Live at *; omega
  have lb : Live x t b := by unfold Live at *; omega
  exact congrArg (level w) (lb.eq_of_altitude order inj ha.live
    (le_antisymm (ha.closest _ lb hb.below) (hb.closest _ la ha.below)))

def prefixCharge (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Column w) (t : Nat) : Int :=
  ∑ j ∈ Finset.univ.filter (fun j => VisibleToGap x h j g),
    if x (markerPoint j) ≤ t then signedRay (w.get j) else 0

include order inj stations geo locality in
theorem charge_step (lg : Live x t g) (rg : Live x (t+1) g)
    (ha : Near x h g t a) (hb : Near x h g (t+1) b) :
    prefixCharge x h g (t+1) - prefixCharge x h g t = level w b - level w a := by
  unfold prefixCharge
  rw [← Finset.sum_sub_distrib]
  have unchanged (j : Fin w.length) (different : x (markerPoint j) ≠ t+1) :
      (if x (markerPoint j) ≤ t+1 then signedRay (w.get j) else 0) -
      (if x (markerPoint j) ≤ t then signedRay (w.get j) else 0) = 0 := by
    simp only [show x (markerPoint j) ≤ t+1 ↔ x (markerPoint j) ≤ t by omega, sub_self]
  by_cases hit : ∃ j, VisibleToGap x h j g ∧ x (markerPoint j) = t+1
  · obtain ⟨j, vis, atJ⟩ := hit
    obtain ⟨rfl, rfl⟩ := nearest_at_visible order inj vis atJ ha hb
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, vis⟩)]
    · simp [atJ, level_step]
    · intro k hk ne
      exact unchanged k fun eq => ne (VisibleToGap.eq_of_same_x order inj
        (Finset.mem_filter.mp hk).2 vis (eq.trans atJ.symm))
  · rw [level_stable order inj stations geo locality lg rg ha hb hit, sub_self]
    exact Finset.sum_eq_zero fun j hj => unchanged j fun atJ =>
      hit ⟨j, (Finset.mem_filter.mp hj).2, atJ⟩

include order inj stations geo locality in
theorem charge_eq_difference (covered : GapCovered x h g)
    (live : Live x t g) (near : Near x h g t a) :
    prefixCharge x h g t = level w a - level w g := by
  induction t using Nat.strong_induction_on generalizing a with
  | ind t ih =>
    by_cases start : x (gapLeft w g) = t
    · rw [locality.ends live near (.inl start), sub_self]
      unfold prefixCharge
      apply Finset.sum_eq_zero
      intro j hj
      have lt := (Finset.mem_filter.mp hj).2.2.1.1
      rw [start] at lt
      exact ite_eq_right lt.not_ge
    · have bounds := live
      unfold Live at bounds
      have prior : Live x (t-1) g := by unfold Live; omega
      obtain ⟨b, hb⟩ := exists_near order inj covered prior
      have step := charge_step (a := b) (b := a) order inj stations geo locality prior
      rw [show t-1+1=t by omega] at step
      have delta := step live hb near
      have old := ih (t-1) (by omega) prior hb
      omega

include order inj stations geo locality in
theorem check_of_local_levels : check (drawWord x h) = true := by
  refine (check_iff_indexed_balance order inj).mpr ⟨geo, ?_⟩
  intro g covered
  let t := x (gapRight w g) - 1
  have live : Live x t g := by
    have := order.gaps g
    unfold Live t
    omega
  have last : x (gapRight w g) = t+1 := by have := order.gaps g; unfold t; omega
  obtain ⟨a, near⟩ := exists_near order inj covered live
  have final := charge_eq_difference order inj stations geo locality covered live near
  rw [locality.ends live near (.inr last), sub_self] at final
  rw [← final]
  unfold indexedVisibleBalance prefixCharge
  apply Finset.sum_congr rfl
  intro j hj
  have lt := (Finset.mem_filter.mp hj).2.2.1.2
  rw [last] at lt
  simp [Nat.le_of_lt_succ lt]

/-- Level parity records the page on the geometric right of a gap. -/
theorem level_mod_two (g : Column w) :
    level w g % 2 = ((g.val : Int) + if goingRight w g.val then 0 else 1) % 2 := by
  induction g using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have dir := directions_step j
    change goingRight w j.succ.val =
      if (toRay (w.get j)).isSome then goingRight w j.val else !goingRight w j.val at dir
    have next : level w j.succ = if goingRight w j.val then
        level w j.castSucc + signedRay (w.get j) else level w j.castSucc - signedRay (w.get j) :=
      Fin.induction_succ ..
    rw [next, dir]
    cases e : goingRight w j.val <;> cases k : w.get j <;>
      simp only [Fin.val_castSucc, Fin.val_succ, e, signedRay, toRay, Option.map,
        Option.getD, RayMatching.Ray.turn, Option.isSome, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> omega

theorem left_level_mod_two {j : Fin w.length} (ray : (w.get j).switchWalls = true) :
    level w (leftTunnelColumn w j) % 2 = (j.val : Int) % 2 := by
  rw [level_mod_two]
  have dir := directions_step j
  rw [show (toRay w[j.val]).isSome = true from (switchWalls_eq_isRay j).symm.trans ray] at dir
  simp only [Fin.val_succ, ↓reduceIte] at dir
  cases d : goingRight w j.val <;>
    simp only [leftTunnelColumn, dir, Fin.val_castSucc, d, Bool.false_eq_true, ↓reduceIte,
      Fin.val_succ] <;> omega

end MapFolding.RayDiagram.Sweep
