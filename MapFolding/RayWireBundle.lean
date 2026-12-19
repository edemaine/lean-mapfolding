import MapFolding.RayTurnContraction
import MapFolding.WireBundle

/-! Carry all rays and probes that end inside an erased ceiling through
the two splices of a monotone triple turn. -/

namespace MapFolding.RayDiagram

open WireColumns

namespace WireInventory

variable {runs : List Run}

/-- The wires active in the strict interior of a run at its height. -/
noncomputable def interiorWires (inventory : WireInventory runs) (r : Run) : Finset (Fin inventory.count) := by
  classical
  exact Finset.univ.filter fun i =>
    inventory.layout.Active i r.height ∧ r.left < inventory.column i ∧ inventory.column i < r.right

theorem mem_interiorWires {inventory : WireInventory runs} {r : Run} {i : Fin inventory.count} :
    i ∈ inventory.interiorWires r ↔
      inventory.layout.Active i r.height ∧ r.left < inventory.column i ∧ inventory.column i < r.right := by
  classical
  simp [interiorWires]

private theorem connector_comparison {inventory : WireInventory runs} {r : Run}
    {a b j : Fin inventory.count}
    (ends : (inventory.column a = r.start ∧ inventory.column b = r.finish) ∨
      (inventory.column a = r.finish ∧ inventory.column b = r.start))
    (ja : j ≠ a) (jb : j ≠ b) (atJ : inventory.layout.Active j r.height)
    (out : j ∉ inventory.interiorWires r)
    {x : Nat} (left : r.left ≤ x) (right : x ≤ r.right) :
    x < inventory.column j ↔ inventory.column b < inventory.column j := by
  have no : ¬ (r.left < inventory.column j ∧ inventory.column j < r.right) :=
    fun inside => out (mem_interiorWires.mpr ⟨atJ, inside⟩)
  have neqA : inventory.column j ≠ inventory.column a := fun eq => ja (inventory.distinct eq)
  have neqB : inventory.column j ≠ inventory.column b := fun eq => jb (inventory.distinct eq)
  simp only [Run.left, Run.right] at no left right
  rcases ends with ⟨aEq, bEq⟩ | ⟨aEq, bEq⟩
  all_goals rw [aEq] at neqA; rw [bEq] at neqB ⊢; omega

private theorem endpoint_bounds {r : Run} {x : Nat} (endpoint : x = r.start ∨ x = r.finish) :
    r.left ≤ x ∧ x ≤ r.right := by
  unfold Run.left Run.right
  rcases endpoint with rfl | rfl <;> omega

private theorem endpoint_not_interior {inventory : WireInventory runs} {r : Run} {i : Fin inventory.count}
    (endpoint : inventory.column i = r.start ∨ inventory.column i = r.finish) :
    i ∉ inventory.interiorWires r := by
  intro member
  have inside := (mem_interiorWires.mp member).2
  unfold Run.left Run.right at inside
  rcases endpoint with eq | eq <;> rw [eq] at inside <;> omega

end WireInventory

namespace TurnChain

open WireInventory

/-- Splice three connectors while carrying every wire that ends in the
interior of either middle run. The interiors determine the two groups. -/
theorem CeilingWires.exists_bundle_splice {t : TurnChain} {inventory : WireInventory t.runs}
    {probeRoofs : List Run} (wires : t.CeilingWires inventory probeRoofs)
    {a b c : Fin inventory.count} (ab : a ≠ b) (bc : b ≠ c)
    {r s : Run} (rErased : r ∈ [t.b, t.c]) (sErased : s ∈ [t.b, t.c]) (levels : r.height < s.height)
    (aTop : inventory.layout.high a = r.height) (cLow : inventory.layout.low c = s.height)
    (cap : Nat) (guide : inventory.layout.high c ≤ cap)
    (rEnds : (inventory.column a = r.start ∧ inventory.column b = r.finish) ∨
      (inventory.column a = r.finish ∧ inventory.column b = r.start))
    (sEnds : (inventory.column b = s.start ∧ inventory.column c = s.finish) ∨
      (inventory.column b = s.finish ∧ inventory.column c = s.start)) :
    let first := insert a (inventory.interiorWires r)
    let arrivals := inventory.interiorWires s
    ∃ fused : Layout (Fin inventory.count),
      (∀ y, ¬ fused.Active b y ∧ ¬ fused.Active c y) ∧
      (∀ i, i ≠ b → i ≠ c → fused.low i = inventory.layout.low i) ∧
      (∀ i, i ≠ b → i ≠ c →
        fused.high i = if i ∈ first ∪ arrivals then cap else inventory.layout.high i) ∧
      ∀ i j y, fused.Active i y → fused.Active j y →
        (fused.x i y < fused.x j y ↔ if y ≤ r.height then inventory.column i < inventory.column j
          else if y ≤ s.height then Layout.bundleOrder inventory.column first b i j
          else Layout.twoBundleOrder inventory.column first arrivals b c i j) := by
  dsimp only
  have ends {q : Run} (erased : q ∈ [t.b, t.c]) (i : Fin inventory.count) (mem : i ∈ inventory.interiorWires q) :
      inventory.layout.high i = q.height := by
    obtain ⟨live, lo, hi⟩ := mem_interiorWires.mp mem
    exact (wires.stops q erased i live lo hi).1
  have ac : a ≠ c := fun eq => by
    have bound := inventory.nonempty c
    rw [← eq, aTop, eq, cLow] at bound
    omega
  have notArrival {i} (endHeight : inventory.layout.high i = r.height) : i ∉ inventory.interiorWires s := by
    intro mem
    have bound := (mem_interiorWires.mp mem).1.2
    rw [endHeight] at bound
    omega
  have notR_B := endpoint_not_interior
    (rEnds.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  have notS_B := endpoint_not_interior
    (sEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have notS_C := endpoint_not_interior
    (sEnds.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  have notR_C : c ∉ inventory.interiorWires r := by
    intro mem
    have bound := (mem_interiorWires.mp mem).1.1
    rw [cLow] at bound
    omega
  have endsFirst (i) (mem : i ∈ insert a (inventory.interiorWires r)) : inventory.layout.high i = r.height := by
    rcases Finset.mem_insert.mp mem with rfl | interior
    · exact aTop
    · exact ends rErased i interior
  have separate : Disjoint (insert a (inventory.interiorWires r)) (inventory.interiorWires s) :=
    Finset.disjoint_left.mpr fun _ mR mS => notArrival (endsFirst _ mR) mS
  let extendHigh i := if i = c then cap else inventory.layout.high i
  let extended : Layout (Fin inventory.count) :=
    ⟨inventory.layout.low, extendHigh, fun i _ => inventory.column i,
      fun ne _ _ _ _ eq => ne (inventory.distinct eq), fun _ _ _ _ _ _ _ _ lt => lt⟩
  have offC : c ∉ insert a (inventory.interiorWires r) := by simp [ac.symm, notR_C]
  have sameActivity {i y} (notC : i ≠ c) : extended.Active i y ↔ inventory.layout.Active i y := by
    simp [extended, extendHigh, Layout.Active, notC]
  have aliveC : extended.Active c s.height := by
    have bound : s.height ≤ cap := (cLow ▸ inventory.nonempty c).trans guide
    exact ⟨cLow ▸ le_rfl, by simpa [extended, extendHigh] using bound⟩
  have clearFirst (i) (mi : i ∈ insert a (inventory.interiorWires r)) (j)
      (mj : j ∉ insert a (inventory.interiorWires r)) (jb : j ≠ b) (live : extended.Active j r.height) :
      inventory.column i < inventory.column j ↔ inventory.column b < inventory.column j := by
    have jc : j ≠ c := fun eq => by
      subst j
      have atR : inventory.layout.low c ≤ r.height := live.1
      omega
    have original := (sameActivity jc).mp live
    have ja : j ≠ a := fun eq => mj (eq ▸ Finset.mem_insert_self _ _)
    have outside : j ∉ inventory.interiorWires r := fun h => mj (Finset.mem_insert_of_mem h)
    have bounds : r.left ≤ inventory.column i ∧ inventory.column i ≤ r.right := by
      rcases Finset.mem_insert.mp mi with rfl | atR
      · exact endpoint_bounds (rEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      · exact ⟨(mem_interiorWires.mp atR).2.1.le, (mem_interiorWires.mp atR).2.2.le⟩
    exact connector_comparison rEnds ja jb original outside bounds.1 bounds.2
  have clearSecond (i) (mi : i = b ∨ i ∈ inventory.interiorWires s) (j)
      (_ : j ∉ insert a (inventory.interiorWires r)) (out : j ∉ inventory.interiorWires s)
      (jb : j ≠ b) (jc : j ≠ c) (live : extended.Active j s.height) :
      inventory.column i < inventory.column j ↔ inventory.column c < inventory.column j := by
    have bounds : s.left ≤ inventory.column i ∧ inventory.column i ≤ s.right := by
      rcases mi with rfl | atS
      · exact endpoint_bounds (sEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      · exact ⟨(mem_interiorWires.mp atS).2.1.le, (mem_interiorWires.mp atS).2.2.le⟩
    exact connector_comparison sEnds jb jc ((sameActivity jc).mp live) out bounds.1 bounds.2
  have firstEnd (i) (mem : i ∈ insert a (inventory.interiorWires r)) : extended.high i = r.height := by
    have ic : i ≠ c := fun eq => offC (eq ▸ mem)
    simpa [extended, extendHigh, ic] using endsFirst i mem
  have secondEnd (i) (mem : i ∈ inventory.interiorWires s) : extended.high i = s.height := by
    have ic : i ≠ c := fun eq => notS_C (eq ▸ mem)
    simpa [extended, extendHigh, ic] using ends sErased i mem
  obtain ⟨fused, inactive, low, high, order⟩ := extended.exists_two_bundle_splices
    inventory.column inventory.distinct (insert a (inventory.interiorWires r))
    (inventory.interiorWires s) b c bc (by simp [ab.symm, notR_B]) offC notS_B notS_C
    separate r.height s.height levels
    (fun i hi => endsFirst i hi ▸ inventory.nonempty i)
    (fun _ hi => (mem_interiorWires.mp hi).1.1) firstEnd secondEnd aliveC clearFirst clearSecond
  exact ⟨fused, inactive, low, fun i ib ic => by
    simpa [extended, extendHigh, ic] using high i ib ic, order⟩

/-- Fix abscissas after carrying the ceiling wires through both splices.
On the original wire lifetimes the reassignment is a splice map. On the
extended lifetimes the reassignment also realizes the two bundle orders. -/
theorem CeilingWires.exists_bundle_spliceMap {t : TurnChain} {inventory : WireInventory t.runs}
    {probeRoofs : List Run} (wires : t.CeilingWires inventory probeRoofs)
    {a b c : Fin inventory.count} (ab : a ≠ b) (bc : b ≠ c)
    {r s : Run} (rErased : r ∈ [t.b, t.c]) (sErased : s ∈ [t.b, t.c]) (levels : r.height < s.height)
    (aTop : inventory.layout.high a = r.height) (bLow : inventory.layout.low b = r.height)
    (bTop : inventory.layout.high b = s.height) (cLow : inventory.layout.low c = s.height)
    (cap : Nat) (guide : inventory.layout.high c ≤ cap)
    (rEnds : (inventory.column a = r.start ∧ inventory.column b = r.finish) ∨
      (inventory.column a = r.finish ∧ inventory.column b = r.start))
    (sEnds : (inventory.column b = s.start ∧ inventory.column c = s.finish) ∨
      (inventory.column b = s.finish ∧ inventory.column c = s.start)) :
    let first := insert a (inventory.interiorWires r)
    let arrivals := inventory.interiorWires s
    let top i := if i ∈ first ∪ arrivals then cap else inventory.layout.high i
    ∃ map : WireInventory.SpliceMap inventory [inventory.column a, inventory.column b, inventory.column c]
        r.height s.height,
      ∀ i j y, i ≠ b → i ≠ c → j ≠ b → j ≠ c →
        inventory.layout.low i ≤ y → y ≤ top i → inventory.layout.low j ≤ y → y ≤ top j →
        (map.column (inventory.column i) < map.column (inventory.column j) ↔
          if y ≤ r.height then inventory.column i < inventory.column j
          else if y ≤ s.height then Layout.bundleOrder inventory.column first b i j
          else Layout.twoBundleOrder inventory.column first arrivals b c i j) := by
  classical
  obtain ⟨fused, _, low, high, cmp⟩ :=
    wires.exists_bundle_splice ab bc rErased sErased levels aTop cLow cap guide rEnds sEnds
  obtain ⟨ranks, inj, _, rankOrder⟩ := fused.exists_fixed_columns
  let first := insert a (inventory.interiorWires r)
  let arrivals := inventory.interiorWires s
  let top i := if i ∈ first ∪ arrivals then cap else inventory.layout.high i
  have ac : a ≠ c := fun eq => by
    have bound := inventory.nonempty c
    rw [← eq, aTop, eq, cLow] at bound
    omega
  have liveNew {i y} (ib : i ≠ b) (ic : i ≠ c) (lo : inventory.layout.low i ≤ y) (hi : y ≤ top i) :
      fused.Active i y := ⟨low i ib ic ▸ lo, high i ib ic ▸ hi⟩
  have stops {i : Fin inventory.count} {q : Run} (hq : q ∈ [t.b, t.c])
      (member : i ∈ inventory.interiorWires q) : inventory.layout.high i = q.height := by
    obtain ⟨atQ, left, right⟩ := mem_interiorWires.mp member
    exact (wires.stops q hq i atQ left right).1
  have belowC : s.height ≤ cap := (cLow ▸ inventory.nonempty c).trans guide
  have endFirst {i : Fin inventory.count} (mem : i ∈ first) : inventory.layout.high i = r.height := by
    rcases Finset.mem_insert.mp mem with eq | atR
    · exact eq.symm ▸ aTop
    · exact stops rErased atR
  have longEnough (i : Fin inventory.count) : inventory.layout.high i ≤ top i := by
    by_cases member : i ∈ first ∪ arrivals
    · rw [show top i = cap from ite_eq_left member]
      rcases Finset.mem_union.mp member with f | g
      · rw [endFirst f]
        exact levels.le.trans belowC
      · rw [stops sErased g]
        exact belowC
    · rw [show top i = inventory.layout.high i from ite_eq_right member]
  have noFirst {i y} (after : r.height < y) (atY : inventory.layout.Active i y) :
      i ∉ first := fun mem => after.not_ge (endFirst mem ▸ atY.2)
  have noArrivals {i y} (after : s.height < y) (atY : inventory.layout.Active i y) :
      i ∉ arrivals := fun mem => after.not_ge (stops sErased mem ▸ atY.2)
  let merged (i : Fin inventory.count) := i = a ∨ i = b ∨ i = c
  let rep (i : Fin inventory.count) := if merged i then a else i
  let map := inventory.remapColumns (ranks ∘ rep)
  have read (i : Fin inventory.count) : map (inventory.column i) = ranks (rep i) :=
    inventory.remapColumns_at _ i
  have kept {i : Fin inventory.count} (ib : i ≠ b) (ic : i ≠ c) : rep i = i := by
    by_cases atA : i = a
    · simp [rep, merged, atA]
    · simp [rep, merged, ib, ic, atA]
  have aFirst : a ∈ first := Finset.mem_insert_self _ _
  have repActive {i y} (atY : inventory.layout.Active i y) : fused.Active (rep i) y := by
    by_cases im : merged i
    · have lo : inventory.layout.low a ≤ y := by
        have loa := inventory.nonempty a
        rcases im with rfl | rfl | rfl
        · exact atY.1
        · rw [aTop] at loa
          exact loa.trans (bLow ▸ atY.1)
        · rw [aTop] at loa
          exact loa.trans (levels.le.trans (cLow ▸ atY.1))
      have hi : y ≤ top a := by
        have eq : top a = cap := ite_eq_left (Finset.mem_union_left _ aFirst)
        rw [eq]
        rcases im with rfl | rfl | rfl
        · exact (aTop ▸ atY.2).trans (levels.le.trans belowC)
        · exact (bTop ▸ atY.2).trans belowC
        · exact atY.2.trans guide
      rw [show rep i = a by simp [rep, im]]
      exact liveNew ab ac lo hi
    · have ib : i ≠ b := fun h => im (Or.inr (Or.inl h))
      have ic : i ≠ c := fun h => im (Or.inr (Or.inr h))
      rw [kept ib ic]
      exact liveNew ib ic atY.1 (atY.2.trans (longEnough i))
  have isMerged (i : Fin inventory.count) :
      inventory.column i ∈ [inventory.column a, inventory.column b, inventory.column c] ↔ merged i := by
    simp [merged, inventory.distinct.eq_iff]
  refine ⟨⟨map, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [read, read, inj.eq_iff, isMerged, isMerged, inventory.distinct.eq_iff]
    by_cases im : merged i <;> by_cases jm : merged j
    · simp [rep, im, jm]
    · have apart : a ≠ j := fun eq => jm (Or.inl eq.symm)
      have different : i ≠ j := fun eq => jm (eq ▸ im)
      simp [rep, im, jm, apart, different]
    · have apart : i ≠ a := fun eq => im (Or.inl eq)
      have different : i ≠ j := fun eq => im (eq.symm ▸ jm)
      simp [rep, im, jm, apart, different]
    · simp [rep, im, jm]
  · rintro x z y noR noS ⟨i, rfl, iLive⟩ ⟨j, rfl, jLive⟩
    rw [read, read, rankOrder _ _ _ (repActive iLive) (repActive jLive),
      cmp _ _ _ (repActive iLive) (repActive jLive)]
    by_cases before : y ≤ r.height
    · have unchanged {k : Fin inventory.count} (live : inventory.layout.Active k y) : rep k = k := by
        have kb : k ≠ b := fun eq => by rw [eq] at live; have lo := live.1; omega
        have kc : k ≠ c := fun eq => by rw [eq] at live; have lo := live.1; omega
        exact kept kb kc
      simp [before, unchanged iLive, unchanged jLive]
    · rw [ite_eq_right before]
      have afterR : r.height < y := Nat.lt_of_not_ge before
      by_cases middle : y ≤ s.height
      · rw [ite_eq_left middle]
        have exactlyB {k : Fin inventory.count} (live : inventory.layout.Active k y) (member : merged k) :
            k = b := by
          rcases member with rfl | rfl | rfl
          · have hi := live.2
            omega
          · rfl
          · have lo := live.1
            omega
        have notFirst {k : Fin inventory.count} (live : inventory.layout.Active k y) (outside : ¬ merged k) :
            rep k ∉ first := by
          rw [kept (fun eq => outside (Or.inr (Or.inl eq))) (fun eq => outside (Or.inr (Or.inr eq)))]
          exact noFirst afterR live
        change Layout.bundleOrder inventory.column first b (rep i) (rep j) ↔ _
        by_cases im : merged i <;> by_cases jm : merged j
        · rw [show rep i = a by simp [rep, im], show rep j = a by simp [rep, jm],
            exactlyB iLive im, exactlyB jLive jm]
          simp [Layout.bundleOrder, aFirst]
        · have jrep := kept (fun eq => jm (Or.inr (Or.inl eq))) (fun eq => jm (Or.inr (Or.inr eq)))
          have no := jrep ▸ notFirst jLive jm
          rw [show rep i = a by simp [rep, im], jrep, exactlyB iLive im]
          simp [Layout.bundleOrder, aFirst, no]
        · have irep := kept (fun eq => im (Or.inr (Or.inl eq))) (fun eq => im (Or.inr (Or.inr eq)))
          have no := irep ▸ notFirst iLive im
          rw [irep, show rep j = a by simp [rep, jm], exactlyB jLive jm]
          simp [Layout.bundleOrder, aFirst, no]
        · have irep := kept (fun eq => im (Or.inr (Or.inl eq))) (fun eq => im (Or.inr (Or.inr eq)))
          have jrep := kept (fun eq => jm (Or.inr (Or.inl eq))) (fun eq => jm (Or.inr (Or.inr eq)))
          have ni := irep ▸ notFirst iLive im
          have nj := jrep ▸ notFirst jLive jm
          rw [irep, jrep]
          simp [Layout.bundleOrder, ni, nj]
      · rw [ite_eq_right middle]
        have afterS : s.height < y := Nat.lt_of_not_ge middle
        have exactlyC {k : Fin inventory.count} (live : inventory.layout.Active k y) (member : merged k) :
            k = c := by
          rcases member with rfl | rfl | rfl
          · have hi := live.2; omega
          · have hi := live.2; omega
          · rfl
        have noGroup {k : Fin inventory.count} (live : inventory.layout.Active k y) (outside : ¬ merged k) :
            rep k ∉ first ∪ arrivals := by
          rw [kept (fun eq => outside (Or.inr (Or.inl eq))) (fun eq => outside (Or.inr (Or.inr eq)))]
          simp [noFirst afterR live, noArrivals afterS live]
        have aGroup : a ∈ first ∪ arrivals := Finset.mem_union_left _ aFirst
        change Layout.twoBundleOrder inventory.column first arrivals b c (rep i) (rep j) ↔ _
        by_cases im : merged i <;> by_cases jm : merged j
        · rw [show rep i = a by simp [rep, im], show rep j = a by simp [rep, jm],
            exactlyC iLive im, exactlyC jLive jm]
          simp [Layout.twoBundleOrder, Layout.bundleOrder, aFirst, aGroup]
        · have jrep := kept (fun eq => jm (Or.inr (Or.inl eq))) (fun eq => jm (Or.inr (Or.inr eq)))
          have no := jrep ▸ noGroup jLive jm
          rw [show rep i = a by simp [rep, im], jrep, exactlyC iLive im]
          simp [Layout.twoBundleOrder, aGroup, no]
        · have irep := kept (fun eq => im (Or.inr (Or.inl eq))) (fun eq => im (Or.inr (Or.inr eq)))
          have no := irep ▸ noGroup iLive im
          rw [irep, show rep j = a by simp [rep, jm], exactlyC jLive jm]
          simp [Layout.twoBundleOrder, aGroup, no]
        · have irep := kept (fun eq => im (Or.inr (Or.inl eq))) (fun eq => im (Or.inr (Or.inr eq)))
          have jrep := kept (fun eq => jm (Or.inr (Or.inl eq))) (fun eq => jm (Or.inr (Or.inr eq)))
          have ni := irep ▸ noGroup iLive im
          have nj := jrep ▸ noGroup jLive jm
          rw [irep, jrep]
          simp [Layout.twoBundleOrder, ni, nj]
  · intro i j y ib ic jb jc li hi lj hj
    change map (inventory.column i) < map (inventory.column j) ↔ _
    rw [read, read, kept ib ic, kept jb jc,
      rankOrder _ _ _ (liveNew ib ic li hi) (liveNew jb jc lj hj)]
    exact cmp _ _ _ (liveNew ib ic li hi) (liveNew jb jc lj hj)

/-- Two wires ending inside the same erased run have the same comparisons
with the points of every retained run above it. -/
def CeilingOrder (t : TurnChain) (inventory : WireInventory t.runs) (column : Nat → Nat) : Prop :=
  ∀ q ∈ [t.b, t.c], ∀ i ∈ inventory.interiorWires q, ∀ j ∈ inventory.interiorWires q,
    ∀ r ∈ t.retained, q.height < r.height → ∀ p ∈ r.points,
      (column (inventory.column i) < column p ↔ column (inventory.column j) < column p) ∧
      (column p < column (inventory.column i) ↔ column p < column (inventory.column j))

private theorem inside_same_side {r : Run} {x y p : Nat}
    (atX : r.left < x ∧ x < r.right) (atY : r.left < y ∧ y < r.right)
    (endpoint : p = r.start ∨ p = r.finish) : x < p ↔ y < p := by
  unfold Run.left Run.right at atX atY
  rcases endpoint with rfl | rfl <;> omega

/-- The ordered bundles remain together relative to every point above
their deleted ceilings. The cap is taken at or above all retained runs. -/
theorem CeilingWires.exists_ceiling_order {t : TurnChain} {inventory : WireInventory t.runs}
    {probeRoofs : List Run} (wires : t.CeilingWires inventory probeRoofs)
    {a b c : Fin inventory.count} (ab : a ≠ b) (bc : b ≠ c)
    {r s : Run} (rErased : r ∈ [t.b, t.c]) (sErased : s ∈ [t.b, t.c]) (levels : r.height < s.height)
    (aTop : inventory.layout.high a = r.height) (bLow : inventory.layout.low b = r.height)
    (bTop : inventory.layout.high b = s.height) (cLow : inventory.layout.low c = s.height)
    (rEnds : (inventory.column a = r.start ∧ inventory.column b = r.finish) ∨
      (inventory.column a = r.finish ∧ inventory.column b = r.start))
    (sEnds : (inventory.column b = s.start ∧ inventory.column c = s.finish) ∨
      (inventory.column b = s.finish ∧ inventory.column c = s.start)) :
    ∃ map : WireInventory.SpliceMap inventory [inventory.column a, inventory.column b, inventory.column c]
        r.height s.height, t.CeilingOrder inventory map.column := by
  classical
  let cap := max (inventory.layout.high c) (t.retained.toFinset.sup Run.height)
  obtain ⟨map, order⟩ := wires.exists_bundle_spliceMap ab bc rErased sErased levels
    aTop bLow bTop cLow cap (le_max_left _ _) rEnds sEnds
  refine ⟨map, ?_⟩
  intro q hq i hi j hj upper hu above p hp
  have isErased (z : Run) (hz : z ∈ [t.b, t.c]) : z = t.b ∨ z = t.c := by simpa using hz
  have sameRemoved : q = r ∨ q = s := by
    have distinct : r ≠ s := fun h => (h ▸ levels).false
    have hr := isErased r rErased
    have hs := isErased s sErased
    have hq' := isErased q hq
    rcases hr with h | h <;> rcases hs with k | k
    · exact (distinct (h.trans k.symm)).elim
    · simpa only [h, k] using hq'
    · simpa only [h, k, or_comm] using hq'
    · exact (distinct (h.trans k.symm)).elim
  let first := insert a (inventory.interiorWires r)
  let arrivals := inventory.interiorWires s
  let group := first ∪ arrivals
  let top k := if k ∈ group then cap else inventory.layout.high k
  let y := upper.height
  obtain ⟨k, colK, liveK⟩ := t.inventory_point (inventory := inventory) (t.retained_old hu) hp
  have yCap : y ≤ cap :=
    (Finset.le_sup (f := Run.height) (List.mem_toFinset.mpr hu)).trans (le_max_right _ _)
  have ac : a ≠ c := by
    intro eq
    have h := inventory.nonempty c
    rw [← eq, aTop, eq, cLow] at h
    omega
  have endpointA : inventory.column a = r.start ∨ inventory.column a = r.finish :=
    rEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have endpointB : inventory.column b = s.start ∨ inventory.column b = s.finish :=
    sEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have limit {l : Fin inventory.count} {z : Run} (erased : z ∈ [t.b, t.c])
      (member : l ∈ inventory.interiorWires z) : inventory.layout.high l = z.height := by
    obtain ⟨active, left, right⟩ := mem_interiorWires.mp member
    exact (wires.stops z erased l active left right).1
  have noAnchor {l} (member : l ∈ inventory.interiorWires q) :
      l ≠ a ∧ l ≠ b ∧ l ≠ c := by
    rcases sameRemoved with eq | eq
    · subst q
      exact ⟨fun h => endpoint_not_interior endpointA (h ▸ member),
        fun h => endpoint_not_interior (rEnds.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)) (h ▸ member),
        fun h => by
          have lo := (mem_interiorWires.mp (h ▸ member : c ∈ inventory.interiorWires r)).1.1
          omega⟩
    · subst q
      exact ⟨fun h => by
          have hi := (mem_interiorWires.mp (h ▸ member : a ∈ inventory.interiorWires s)).1.2
          omega,
        fun h => endpoint_not_interior endpointB (h ▸ member),
        fun h => endpoint_not_interior (sEnds.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)) (h ▸ member)⟩
  have iGroup {l : Fin inventory.count} (mem : l ∈ inventory.interiorWires q) : l ∈ group := by
    rcases sameRemoved with eq | eq
    · subst q
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem mem)
    · subst q
      exact Finset.mem_union_right _ mem
  have ahead : ¬ y ≤ r.height := by
    change q.height < y at above
    rcases sameRemoved with rfl | rfl <;> omega
  have ia := noAnchor hi
  have ja := noAnchor hj
  have unequal {l : Fin inventory.count} (mem : l ∈ inventory.interiorWires q) :
      map.column (inventory.column l) ≠ map.column p := by
    intro eq
    rw [← colK] at eq
    rcases (map.equality l k).mp eq with same | both
    · have lk := inventory.distinct same
      have height := liveK.2
      rw [← lk, limit hq mem] at height
      exact above.not_ge height
    · have away := noAnchor mem
      simpa [inventory.distinct.eq_iff, away.1, away.2.1, away.2.2] using both.1
  suffices less : map.column (inventory.column i) < map.column p ↔ map.column (inventory.column j) < map.column p by
    have ei := unequal hi
    have ej := unequal hj
    exact ⟨less, by omega⟩
  let anchor := k = a ∨ k = b ∨ k = c
  let target := if anchor then a else k
  have targetCol : map.column (inventory.column target) = map.column p := by
    by_cases merged : anchor
    · have eq : target = a := by simp [target, merged]
      rw [eq, ← colK]
      exact (map.equality a k).mpr (Or.inr ⟨by simp, by
        rcases merged with h | h | h <;> simp [h]⟩)
    · simp [target, merged, colK]
  have ordered {l} (member : l ∈ inventory.interiorWires q) :
      map.column (inventory.column l) < map.column p ↔
        if y ≤ s.height then Layout.bundleOrder inventory.column first b l target
        else Layout.twoBundleOrder inventory.column first arrivals b c l target := by
    have away := noAnchor member
    have lowL : inventory.layout.low l ≤ y := (mem_interiorWires.mp member).1.1.trans above.le
    have highL : y ≤ top l := by simpa [top, iGroup member] using yCap
    rw [← targetCol]
    by_cases merged : anchor
    · have eq : target = a := by simp [target, merged]
      have lowA : inventory.layout.low a ≤ y := by
        have nonempty := inventory.nonempty a
        rw [aTop] at nonempty
        exact nonempty.trans (Nat.lt_of_not_ge ahead).le
      have highA : y ≤ top a := by simp [top, group, first, yCap]
      rw [eq, order l a y away.2.1 away.2.2 ab ac lowL highL lowA highA, ite_eq_right ahead]
    · have eq : target = k := by simp [target, merged]
      have kb : k ≠ b := fun h => merged (Or.inr (Or.inl h))
      have kc : k ≠ c := fun h => merged (Or.inr (Or.inr h))
      have highK : y ≤ top k := by
        by_cases h : k ∈ group
        · simpa [top, h] using yCap
        · simpa [top, h, y] using liveK.2
      rw [eq, order l k y away.2.1 away.2.2 kb kc lowL highL liveK.1 highK, ite_eq_right ahead]
  rw [ordered hi, ordered hj]
  have notFirst {l} (alive : inventory.layout.Active l y) (notA : l ≠ a) : l ∉ first := by
    intro mem
    rcases Finset.mem_insert.mp mem with eq | atR
    · exact notA eq
    · exact ahead ((limit rErased atR ▸ alive.2))
  have notArrivals {l} (alive : inventory.layout.Active l y) (higher : s.height < y) : l ∉ arrivals := by
    intro mem
    exact higher.not_ge (limit sErased mem ▸ alive.2)
  by_cases merged : anchor
  · have eq : target = a := by simp [target, merged]
    rw [eq]
    have aFirst : a ∈ first := Finset.mem_insert_self _ _
    have aGroup : a ∈ first ∪ arrivals := Finset.mem_union_left _ aFirst
    rcases sameRemoved with eql | eqh
    · subst q
      have iFirst : i ∈ first := Finset.mem_insert_of_mem hi
      have jFirst : j ∈ first := Finset.mem_insert_of_mem hj
      have gi := iGroup hi
      have gj := iGroup hj
      simpa [Layout.bundleOrder, Layout.twoBundleOrder, iFirst, jFirst, gi, gj, aFirst, aGroup, group] using
        inside_same_side (mem_interiorWires.mp hi).2 (mem_interiorWires.mp hj).2 endpointA
    · subst q
      have notF {l} (h : l ∈ inventory.interiorWires s) : l ∉ first := by
        have active := (mem_interiorWires.mp h).1
        intro m
        rcases Finset.mem_insert.mp m with eq | atR
        · rw [eq] at active
          have bound := active.2
          omega
        · have bound := active.2
          rw [limit rErased atR] at bound
          omega
      have gi := iGroup hi
      have gj := iGroup hj
      have past : ¬ y ≤ s.height := Nat.not_le_of_gt above
      simpa [Layout.bundleOrder, Layout.twoBundleOrder, notF hi, notF hj, gi, gj, aFirst, aGroup, past, group] using
        inside_same_side (mem_interiorWires.mp hi).2 (mem_interiorWires.mp hj).2 endpointB
  · have eq : target = k := by simp [target, merged]
    rw [eq]
    have offFirst := notFirst liveK (fun h => merged (Or.inl h))
    by_cases middle : y ≤ s.height
    · have qr : q = r := sameRemoved.resolve_right (fun h => above.not_ge (h.symm ▸ middle))
      subst q
      have iFirst : i ∈ first := Finset.mem_insert_of_mem hi
      have jFirst : j ∈ first := Finset.mem_insert_of_mem hj
      simp [Layout.bundleOrder, middle, iFirst, jFirst, offFirst]
    · have offGroup : k ∉ first ∪ arrivals := by
        simp [offFirst, notArrivals liveK (Nat.lt_of_not_ge middle)]
      have gi := iGroup hi
      have gj := iGroup hj
      simp [Layout.twoBundleOrder, gi, gj, offGroup, middle, group]

/-- A checked triple admits a splice map that keeps all wires from
each deleted ceiling together above that ceiling. -/
theorem CeilingWires.exists_redraw {t : TurnChain} {inventory : WireInventory t.runs}
    {probeRoofs : List Run} (wires : t.CeilingWires inventory probeRoofs)
    (checked : check t.runs = true) (same : t.SameTurn) :
    ∃ map : WireInventory.SpliceMap inventory t.turnColumns t.b.height t.c.height,
      t.CeilingOrder inventory map.column := by
  have pairAB : (t.a, t.b) ∈ t.runs.zip t.runs.tail := adjacent _ _ _ _
  have pairBC : (t.b, t.c) ∈ t.runs.zip t.runs.tail := by
    simpa only [runs, List.append_assoc, List.singleton_append] using
      (adjacent (t.before ++ [t.a]) _ t.b t.c)
  have pairCD : (t.c, t.d) ∈ t.runs.zip t.runs.tail := by
    simpa only [runs, List.append_assoc, List.cons_append, List.nil_append] using
      (adjacent (t.before ++ [t.a, t.b]) _ t.c t.d)
  obtain ⟨a, ax, aLo, aHi⟩ := inventory.connector _ _ pairAB
  obtain ⟨b, bx, bLo, bHi⟩ := inventory.connector _ _ pairBC
  obtain ⟨c, cx, cLo, cHi⟩ := inventory.connector _ _ pairCD
  have nd := t.turn_columns_nodup checked
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [← ax, ← bx, eq])
  have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    (by simp [← bx, ← cx, eq])
  obtain ⟨left, mid, _, _⟩ := t.links checked
  have bEnds : inventory.column a = t.b.start ∧ inventory.column b = t.b.finish := ⟨ax.trans left, bx⟩
  have cEnds : inventory.column b = t.c.start ∧ inventory.column c = t.c.finish := ⟨bx.trans mid, cx⟩
  rcases same with ⟨dc, cb, ba⟩ | ⟨abUp, bcUp, cdUp⟩
  · obtain ⟨map, groups⟩ := wires.exists_ceiling_order bc.symm ab.symm
      (by simp : t.c ∈ [t.b, t.c]) (by simp : t.b ∈ [t.b, t.c]) cb
      (cHi.trans (max_eq_left dc.le)) (bLo.trans (min_eq_right cb.le))
      (bHi.trans (max_eq_left cb.le)) (aLo.trans (min_eq_right ba.le))
      (Or.inr cEnds.symm) (Or.inr bEnds.symm)
    refine ⟨⟨map.column, ?_, fun nb nc => map.order nc nb⟩, groups⟩
    intro i j
    simpa only [ax, bx, cx, turnColumns, List.mem_cons, List.not_mem_nil, or_false, or_assoc, or_left_comm, or_comm]
      using map.equality i j
  · obtain ⟨map, groups⟩ := wires.exists_ceiling_order ab bc
      (by simp : t.b ∈ [t.b, t.c]) (by simp : t.c ∈ [t.b, t.c]) bcUp
      (aHi.trans (max_eq_right abUp.le)) (bLo.trans (min_eq_left bcUp.le))
      (bHi.trans (max_eq_right bcUp.le)) (cLo.trans (min_eq_left cdUp.le))
      (Or.inl bEnds) (Or.inl cEnds)
    exact ⟨⟨map.column, fun i j => by simpa only [ax, bx, cx, turnColumns] using map.equality i j,
      map.order⟩, groups⟩

end TurnChain

end MapFolding.RayDiagram
