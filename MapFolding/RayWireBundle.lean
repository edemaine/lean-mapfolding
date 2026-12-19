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

end TurnChain

end MapFolding.RayDiagram
