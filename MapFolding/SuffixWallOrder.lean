import MapFolding.TunnelInsertion
import MapFolding.CeilingCutInduction
import MapFolding.WordIntervalOrders

/-! Extend a suffix wall order through an exposed port. Rays place the
new column outside the old order, and east turns enclose it. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

/-- The columns at or after the given index. -/
def suffixColumns (n start : Nat) : Finset (Column n) :=
  Finset.univ.filter (fun p => start ≤ p.val)

@[simp] theorem mem_suffixColumns {start : Nat} {p : Column n} :
    p ∈ suffixColumns n start ↔ start ≤ p.val := by
  simp [suffixColumns]

private theorem prepend_columns (j : Fin n) :
    insert j.castSucc (suffixColumns n (j.val+1)) = suffixColumns n j.val := by
  ext p
  rw [Finset.mem_insert,mem_suffixColumns,mem_suffixColumns,← Fin.val_eq_val]
  change p.val = j.val ∨ j.val+1 ≤ p.val ↔ j.val ≤ p.val
  omega

private theorem retained_suffix_or_boundary {j k : Fin n}
    (keep : RetainedCut (suffixColumns n j.val) k) :
    k = j ∨ RetainedCut (suffixColumns n (j.val+1)) k := by
  have left := mem_suffixColumns.mp keep.1
  change j.val ≤ k.val at left
  rcases eq_or_lt_of_le left with same | later
  · exact Or.inl (Fin.ext same.symm)
  · exact Or.inr ⟨mem_suffixColumns.mpr later,mem_suffixColumns.mpr (later.trans_le (Nat.le_succ _))⟩

set_option maxHeartbeats 600000 in
private theorem disjoint_extension_of_ray (j : Fin n)
    (old : PartialWallOrder first word (suffixColumns n (j.val+1)))
    (ray : (word j).switchWalls = true)
    (free : ∀ a, old.Exposed (j.val % 2) (a,j.succ)) :
    ∃ walls : PartialWallOrder first word (suffixColumns n j.val),
      SameComparisons (suffixColumns n (j.val+1)) walls.coord old.coord ∧
      ∀ a, walls.Exposed ((j.val+1) % 2) (a,j.castSucc) := by
  let phase := tunnelPhase first word j.castSucc
  let below := if word j = .north then !phase else phase
  let bound := (Finset.univ : Finset (Wall n)).sup (fun p => old.coord p + 3)
  let coord (p : Wall n) :=
    if p.2 = j.castSucc then (if below then 0 else bound) + p.1.toNat else old.coord p + 2
  have oldCoord (p : Wall n) (pm : p.2 ∈ suffixColumns n (j.val+1)) :
      coord p = old.coord p + 2 := by
    have late := mem_suffixColumns.mp pm
    have ne : p.2 ≠ j.castSucc := fun eq => by
      rw [eq] at late
      change j.val+1 ≤ j.val at late
      omega
    simp [coord,ne]
  have newCoord (a : Bool) : coord (a,j.castSucc) = (if below then 0 else bound) + a.toNat := by simp [coord]
  have lowerOld (p : Wall n) (pm : p.2 ∈ suffixColumns n (j.val+1)) (dir : below = true) (a : Bool) :
      coord (a,j.castSucc) < coord p := by
    rw [newCoord,oldCoord p pm,dir]
    cases a <;> simp
  have higherOld (p : Wall n) (pm : p.2 ∈ suffixColumns n (j.val+1)) (dir : below = false) (a : Bool) :
      coord p < coord (a,j.castSucc) := by
    have hi : old.coord p+3 ≤ bound := Finset.le_sup (f := fun p => old.coord p+3) (Finset.mem_univ p)
    rw [newCoord,oldCoord p pm,dir]
    simp only [Bool.false_eq_true,ite_false]
    omega
  have member {p : Column n} (pm : p ∈ suffixColumns n j.val) :
      p = j.castSucc ∨ p ∈ suffixColumns n (j.val+1) :=
    Finset.mem_insert.mp ((prepend_columns j).symm ▸ pm)
  have oldBelow {p q : Column n} (pm : p ∈ suffixColumns n (j.val+1)) (qm : q ∈ suffixColumns n (j.val+1)) :
      BelowTunnel (coordinateInterval coord p) (coordinateInterval coord q) ↔
      BelowTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
    simp [BelowTunnel,coordinateInterval,oldCoord (true,p) pm,oldCoord (false,q) qm]
  have oldInside {p q : Column n} (pm : p ∈ suffixColumns n (j.val+1)) (qm : q ∈ suffixColumns n (j.val+1)) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) ↔
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
    simp [InsideTunnel,coordinateInterval,oldCoord (false,p) pm,oldCoord (true,p) pm,
      oldCoord (false,q) qm,oldCoord (true,q) qm]
  have disjoint {p : Column n} (pm : p ∈ suffixColumns n (j.val+1)) :
      if below then BelowTunnel (coordinateInterval coord j.castSucc) (coordinateInterval coord p)
      else BelowTunnel (coordinateInterval coord p) (coordinateInterval coord j.castSucc) := by
    cases dir : below
    · exact higherOld (true,p) pm dir false
    · exact lowerOld (false,p) pm dir true
  have before {k : Fin n} (kept : RetainedCut (suffixColumns n (j.val+1)) k)
      (side : k.val % 2 = j.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word j a) (link word k b) := by
    let port : Wall n := (a ^^ (word j).switchWalls,j.succ)
    let l : Wall n := (b,k.castSucc)
    let r : Wall n := (b ^^ (word k).switchWalls,k.succ)
    have portMem : port.2 ∈ suffixColumns n (j.val+1) := mem_suffixColumns.mpr le_rfl
    have avoid := free port.1 k kept side b
    change ¬ BetweenWalls (old.coord l) (old.coord r) (old.coord port) at avoid
    change ¬ Alternates (coord (a,j.castSucc)) (coord port) (coord l) (coord r)
    have lo := oldCoord l kept.1
    have hi := oldCoord r kept.2
    have jump := oldCoord port portMem
    cases dir : below
    · have left := higherOld l kept.1 dir a
      have right := higherOld r kept.2 dir a
      have near := higherOld port portMem dir a
      unfold Alternates BetweenWalls at *
      omega
    · have left := lowerOld l kept.1 dir a
      have right := lowerOld r kept.2 dir a
      have near := lowerOld port portMem dir a
      unfold Alternates BetweenWalls at *
      omega
  have rankShift (a b c d : Nat) :
      Alternates (a+2) (b+2) (c+2) (d+2) ↔ Alternates a b c d := by
    exact alternates_of_comparisons (f := (·+2)) (g := id) (by intro p q; simp) _ _ _ _
  have retainedNew : j.succ ∈ suffixColumns n (j.val+1) := mem_suffixColumns.mpr le_rfl
  let walls : PartialWallOrder first word (suffixColumns n j.val) := ⟨coord, by
    rintro ⟨a,p⟩ pm ⟨b,q⟩ qm eq
    change p ∈ suffixColumns n j.val at pm
    change q ∈ suffixColumns n j.val at qm
    rcases member pm with hp | hp <;> rcases member qm with hq | hq
    · subst p
      subst q
      rw [newCoord,newCoord] at eq
      cases a <;> cases b <;> simp_all
    · subst p
      cases dir : below
      · exact ((higherOld (b,q) hq dir a).ne eq.symm).elim
      · exact ((lowerOld (b,q) hq dir a).ne eq).elim
    · subst q
      cases dir : below
      · exact ((higherOld (a,p) hp dir b).ne eq).elim
      · exact ((lowerOld (a,p) hp dir b).ne eq.symm).elim
    · apply old.distinct hp hq
      rw [oldCoord (a,p) hp,oldCoord (b,q) hq] at eq
      exact Nat.add_right_cancel eq, by
    intro p pm
    rcases member pm with rfl | oldMem
    · rw [newCoord,newCoord]
      simp
    · rw [oldCoord (false,p) oldMem,oldCoord (true,p) oldMem]
      exact Nat.add_lt_add_right (old.ordered p oldMem) _, by
    intro p q pm qm ne
    rcases member pm with rfl | hp <;> rcases member qm with rfl | hq
    · exact (ne rfl).elim
    · have apart := disjoint hq
      cases dir : below <;> simp only [dir,Bool.false_eq_true,ite_false,ite_true] at apart
      · exact Or.inr (Or.inl apart)
      · exact Or.inl apart
    · have apart := disjoint hp
      cases dir : below <;> simp only [dir,Bool.false_eq_true,ite_false,ite_true] at apart
      · exact Or.inl apart
      · exact Or.inr (Or.inl apart)
    · simpa only [LaminarTunnels,oldBelow hp hq,oldBelow hq hp,oldInside hp hq,oldInside hq hp]
        using old.laminar hp hq ne, by
    intro k kept
    rcases retained_suffix_or_boundary kept with same | prev
    · subst k
      have apart := disjoint retainedNew
      change TunnelStep (word j) phase _ _
      cases label : word j <;> cases ph : phase <;>
        simp only [label,below,ph,Junction.switchWalls,TunnelStep, Bool.false_eq_true,
          Bool.not_false, Bool.not_true, ite_true,ite_false,reduceCtorEq] at ray apart ⊢ <;>
        exact apart
    · have step := old.step k prev
      cases label : word k <;> cases ph : tunnelPhase first word k.castSucc <;>
        simpa only [label,ph,TunnelStep,ite_true,ite_false,Bool.false_eq_true,
          oldBelow prev.1 prev.2,oldBelow prev.2 prev.1,oldInside prev.1 prev.2,oldInside prev.2 prev.1] using step, by
    intro k l keptK keptL ne side a b
    rcases retained_suffix_or_boundary keptK with rfl | prevK <;>
      rcases retained_suffix_or_boundary keptL with rfl | prevL
    · exact (ne rfl).elim
    · exact before prevL side.symm a b
    · have avoids := before prevK side b a
      exact fun cross => avoids (cross.elim Or.inr Or.inl)
    · have avoids := old.links k l prevK prevL ne side a b
      unfold linkCrosses link at avoids ⊢
      rw [oldCoord (a,k.castSucc) prevK.1,oldCoord (a ^^ (word k).switchWalls,k.succ) prevK.2,
        oldCoord (b,l.castSucc) prevL.1,oldCoord (b ^^ (word l).switchWalls,l.succ) prevL.2]
      exact (not_congr (rankShift _ _ _ _)).mpr avoids⟩
  refine ⟨walls, ?_, fun a k kept side b => ?_⟩
  · intro p q pm qm
    change coord p < coord q ↔ _
    rw [oldCoord p pm, oldCoord q qm, Nat.add_lt_add_iff_right]
  · change ¬ BetweenWalls (coord (b,k.castSucc)) (coord (b ^^ (word k).switchWalls,k.succ)) (coord (a,j.castSucc))
    rcases retained_suffix_or_boundary kept with same | prev
    · exact (by rw [same] at side; omega : False).elim
    · cases dir : below
      · have low := higherOld (b,k.castSucc) prev.1 dir a
        have high := higherOld (b ^^ (word k).switchWalls,k.succ) prev.2 dir a
        unfold BetweenWalls
        omega
      · have low := lowerOld (b,k.castSucc) prev.1 dir a
        have high := lowerOld (b ^^ (word k).switchWalls,k.succ) prev.2 dir a
        unfold BetweenWalls
        omega

private theorem enclosing_extension_of_east (j : Fin n)
    (old : PartialWallOrder first word (suffixColumns n (j.val+1)))
    (east : word j = .east)
    (free : ∀ a, old.Exposed (j.val % 2) (a,j.succ)) :
    ∃ walls : PartialWallOrder first word (suffixColumns n j.val),
      SameComparisons (suffixColumns n (j.val+1)) walls.coord old.coord ∧
      ∀ a, walls.Exposed ((j.val+1) % 2) (a,j.castSucc) := by
  have absent : j.castSucc ∉ suffixColumns n (j.val+1) := by
    rw [mem_suffixColumns]
    exact Nat.not_succ_le_self _
  have incoming {k : Fin n} (inc : IncidentCut (suffixColumns n (j.val+1)) j.castSucc k) :
      k = j := by
    rcases inc with ⟨eq,_⟩ | ⟨eq,mem⟩
    · exact Fin.ext (congrArg (fun i : Column n => i.val) eq)
    · have index := congrArg (fun i : Column n => i.val) eq
      have lower := mem_suffixColumns.mp mem
      change k.val+1 = j.val at index
      change j.val+1 ≤ k.val at lower
      omega
  have turn : EnclosingTurns (suffixColumns n (j.val+1)) j.castSucc word := by
    intro k inc
    rw [incoming inc]
    simpa using east
  obtain ⟨walls,preserves,encloses⟩ := (outermost_extension_iff_exposed old absent turn).mpr (by
    intro k l inc kept side a b
    have eq := incoming inc
    subst k
    simpa [portColumn] using free a l kept side.symm b)
  have freeNew (a : Bool) : walls.Exposed ((j.val+1)%2) (a,j.castSucc) := by
    apply walls.exposed_of_enclosing (Finset.mem_insert_self _ _)
    intro p pm ne
    exact encloses p ((Finset.mem_insert.mp pm).resolve_left ne)
  have transfer {cols target : Finset (Column n)} (eq : cols = target)
      (source : PartialWallOrder first word cols) (side : Nat) (wall : Wall n) :
      (eq ▸ source : PartialWallOrder first word target).Exposed side wall ↔ source.Exposed side wall := by
    cases eq
    rfl
  have sameCoord {cols target : Finset (Column n)} (eq : cols = target)
      (source : PartialWallOrder first word cols) :
      (eq ▸ source : PartialWallOrder first word target).coord = source.coord := by
    cases eq
    rfl
  exact ⟨prepend_columns j ▸ walls, by rwa [sameCoord],
    fun a => (transfer (prepend_columns j) walls _ _).mpr (freeNew a)⟩

/-- Extend through rays and east turns while keeping the wall
comparisons on the original suffix. The new initial walls are exposed. -/
theorem PartialWallOrder.complete_preserving_with_initial_page_of_no_west_before {start : Nat}
    (bound : start ≤ n)
    (old : PartialWallOrder first word (suffixColumns n start))
    (free : ∀ a, old.Exposed ((start+1)%2) (a,⟨start,Nat.lt_succ_of_le bound⟩))
    (noWest : ∀ j : Fin n, j.val < start → word j ≠ .west) :
    ∃ layout : TunnelWallOrder first word,
      SameComparisons (suffixColumns n start) (fun p => (layout.wallRank p).val) old.coord ∧
      layout.InitialPageExposed := by
  induction start with
  | zero =>
    have all (p : Column n) : p ∈ suffixColumns n 0 := mem_suffixColumns.mpr (Nat.zero_le _)
    obtain ⟨layout,compare⟩ := old.complete all
    let full := PartialWallOrder.restrict layout (suffixColumns n 0)
    have same : SameComparisons (suffixColumns n 0) full.coord old.coord := compare
    refine ⟨layout, compare, fun k side a b => ?_⟩
    have clear := (same.exposed_iff (p := (a,0)) (all 0) 1).mpr (free a)
    exact clear k ⟨all _,all _⟩ side b
  | succ k ih =>
    let j : Fin n := ⟨k,bound⟩
    have oldFree (a : Bool) : old.Exposed (j.val%2) (a,j.succ) := by
      have parity : (k+1+1)%2 = k%2 := by omega
      simpa [j,parity] using free a
    have ready : ∃ walls : PartialWallOrder first word (suffixColumns n j.val),
        SameComparisons (suffixColumns n (j.val+1)) walls.coord old.coord ∧
        ∀ a, walls.Exposed ((j.val+1)%2) (a,j.castSucc) := by
      cases kind : word j
      · exact disjoint_extension_of_ray j old (by rw [kind]; rfl) oldFree
      · exact disjoint_extension_of_ray j old (by rw [kind]; rfl) oldFree
      · exact enclosing_extension_of_east j old kind oldFree
      · exact (noWest j (Nat.lt_succ_self _) kind).elim
    obtain ⟨walls, compare, newFree⟩ := ready
    obtain ⟨layout, continues, exposed⟩ := ih (Nat.le_of_succ_le bound) walls newFree
      (fun cut early => noWest cut (early.trans (Nat.lt_succ_self _)))
    have subset {p : Column n} (mem : p ∈ suffixColumns n (k+1)) : p ∈ suffixColumns n k :=
      mem_suffixColumns.mpr ((Nat.le_succ k).trans (mem_suffixColumns.mp mem))
    exact ⟨layout, fun pm qm => (continues (subset pm) (subset qm)).trans (compare pm qm), exposed⟩

/-- If a suffix exposes its starting walls, prepending rays or east
turns produces a full wall order with exposed initial walls. -/
theorem PartialWallOrder.complete_with_initial_page_of_no_west_before {start : Nat}
    (bound : start ≤ n)
    (old : PartialWallOrder first word (suffixColumns n start))
    (free : ∀ a, old.Exposed ((start+1)%2) (a,⟨start,Nat.lt_succ_of_le bound⟩))
    (noWest : ∀ j : Fin n, j.val < start → word j ≠ .west) :
    ∃ layout : TunnelWallOrder first word, layout.InitialPageExposed := by
  obtain ⟨layout, _, exposed⟩ := old.complete_preserving_with_initial_page_of_no_west_before bound free noWest
  exact ⟨layout, exposed⟩

/-- Extend an exposed suffix through a prefix of rays and east turns. -/
theorem PartialWallOrder.complete_of_no_west_before {start : Nat}
    (bound : start ≤ n)
    (old : PartialWallOrder first word (suffixColumns n start))
    (free : ∀ a, old.Exposed ((start+1)%2) (a,⟨start,Nat.lt_succ_of_le bound⟩))
    (noWest : ∀ j : Fin n, j.val < start → word j ≠ .west) :
    Nonempty (TunnelWallOrder first word) := by
  obtain ⟨layout,_⟩ := old.complete_with_initial_page_of_no_west_before bound free noWest
  exact ⟨layout⟩

/-- A suffix wall order exposing both walls at the first
column on the side of the junction immediately before the suffix. -/
structure ExposedSuffixOrder (first : Bool) (word : Fin n → Junction) where
  start : Nat
  bound : start ≤ n
  order : PartialWallOrder first word (suffixColumns n start)
  exposed : ∀ a, order.Exposed ((start+1)%2) (a,⟨start,Nat.lt_succ_of_le bound⟩)

/-- Extending an exposed suffix through rays and east turns leaves
both initial walls exposed. -/
theorem ExposedSuffixOrder.complete_with_initial_page (suffix : ExposedSuffixOrder first word)
    (noWest : ∀ j : Fin n, j.val < suffix.start → word j ≠ .west) :
    ∃ layout : TunnelWallOrder first word, layout.InitialPageExposed :=
  suffix.order.complete_with_initial_page_of_no_west_before suffix.bound suffix.exposed noWest

/-- Extend an exposed suffix if its preceding junctions are rays or east turns. -/
theorem ExposedSuffixOrder.complete (suffix : ExposedSuffixOrder first word)
    (noWest : ∀ j : Fin n, j.val < suffix.start → word j ≠ .west) :
    Nonempty (TunnelWallOrder first word) := by
  obtain ⟨layout,_⟩ := suffix.complete_with_initial_page noWest
  exact ⟨layout⟩

open JunctionInterval in
private theorem ExposedSuffixOrder.initially_exposed_preserving_of_prepend_no_west_at_phase
    (first : Bool) (leading core : List Junction) (noWest : .west ∉ leading)
    (suffix : ExposedSuffixOrder
      (tunnelPhase first (leading ++ core).get ⟨leading.length, by simp⟩) core.get)
    (shortBefore : ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west) :
    let interval : JunctionInterval (leading ++ core).length core.length :=
      ⟨leading.length, List.length_append.ge⟩
    ∃ layout : TunnelWallOrder first (leading ++ core).get, layout.InitialPageExposed ∧
      SameComparisons (suffixColumns core.length suffix.start)
        (fun p => (layout.wallRank (interval.wall p)).val) suffix.order.coord := by
  intro interval
  let long := leading ++ core
  let phase := tunnelPhase first long.get (interval.gap 0)
  have reads (j : Fin core.length) : interval.letters long.get j = core.get j := by
    change long.get (interval.junction j) = core.get j
    simp only [List.get_eq_getElem,long,List.getElem_append_right
      (show leading.length ≤ (interval.junction j).val from Nat.le_add_right ..)]
    change core[leading.length+j.val-leading.length] = core[j.val]
    simp
  have read : interval.letters long.get = core.get := funext reads
  let old : PartialWallOrder phase (interval.letters long.get) (suffixColumns core.length suffix.start) :=
    read.symm ▸ suffix.order
  have oldFree (a : Bool) : old.Exposed ((suffix.start+1)%2) (a,⟨suffix.start,Nat.lt_succ_of_le suffix.bound⟩) := by
    generalize interval.letters long.get = labels at read old
    subst labels
    exact suffix.exposed a
  obtain ⟨moved, coords, exposure⟩ := interval.exists_transferred_partial_wall_order_for_side old
  let start := leading.length+suffix.start
  have fits : start ≤ long.length := by
    change leading.length+suffix.start ≤ (leading++core).length
    exact (Nat.add_le_add_left suffix.bound _).trans_eq List.length_append.symm
  have image : (suffixColumns core.length suffix.start).map interval.gapEmbedding =
      suffixColumns long.length start := by
    ext q
    rw [mem_suffixColumns]
    constructor
    · intro mem
      obtain ⟨p,pm,rfl⟩ := Finset.mem_map.mp mem
      change leading.length+suffix.start ≤ leading.length+p.val
      exact Nat.add_le_add_left (mem_suffixColumns.mp pm) _
    · intro after
      have past : leading.length ≤ q.val := (Nat.le_add_right ..).trans after
      have size : q.val < leading.length+core.length+1 := by
        simpa only [long,List.length_append] using q.isLt
      let p : Column core.length := ⟨q.val-leading.length,by omega⟩
      have pm : p ∈ suffixColumns core.length suffix.start := mem_suffixColumns.mpr (by
        change suffix.start ≤ q.val-leading.length
        dsimp [start] at after
        omega)
      exact Finset.mem_map.mpr ⟨p,pm,Fin.ext (Nat.add_sub_of_le past)⟩
  let walls : PartialWallOrder first long.get (suffixColumns long.length start) := image ▸ moved
  have movedFree (a : Bool) : walls.Exposed ((start+1)%2) (a,⟨start,Nat.lt_succ_of_le fits⟩) := by
    let p : Column core.length := ⟨suffix.start,Nat.lt_succ_of_le suffix.bound⟩
    have pm : p ∈ suffixColumns core.length suffix.start := mem_suffixColumns.mpr le_rfl
    have free := exposure (suffix.start+1) (a,p) pm (oldFree a)
    have same : (interval.wall (a,p)) = (a,⟨start,Nat.lt_succ_of_le fits⟩) := rfl
    have side : (interval.start+(suffix.start+1))%2 = (start+1)%2 := by
      change (leading.length+(suffix.start+1))%2 = (leading.length+suffix.start+1)%2
      exact congrArg (· % 2) (Nat.add_assoc _ _ _).symm
    rw [same,side] at free
    generalize suffixColumns long.length start = columns at image walls ⊢
    subst columns
    exact free
  have before (j : Fin long.length) (early : j.val < start) : long.get j ≠ .west := by
    by_cases inLeading : j.val < leading.length
    · intro eq
      have part : long.get j = leading[j.val] := by simp [long,List.get_eq_getElem,List.getElem_append_left inLeading]
      exact noWest ((part.symm.trans eq) ▸ List.getElem_mem inLeading)
    · have size : j.val < leading.length+core.length := by simpa only [long,List.length_append] using j.isLt
      let k : Fin core.length := ⟨j.val-leading.length,by omega⟩
      have atJ : interval.junction k = j := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt inLeading))
      have short : k.val < suffix.start := by dsimp [k,start] at *; omega
      rw [← atJ]
      change interval.letters long.get k ≠ .west
      rw [reads]
      exact shortBefore k short
  obtain ⟨layout, compares, exposed⟩ :=
    walls.complete_preserving_with_initial_page_of_no_west_before fits movedFree before
  have mem (p : Wall core.length) (pm : p.2 ∈ suffixColumns core.length suffix.start) :
      (interval.wall p).2 ∈ suffixColumns long.length start :=
    image ▸ Finset.mem_map.mpr ⟨p.2, pm, rfl⟩
  have oldCoord : old.coord = suffix.order.coord := by
    dsimp only [old]
    generalize interval.letters long.get = labels at read ⊢
    subst labels
    rfl
  have shiftedCoord (p : Wall core.length) (pm : p.2 ∈ suffixColumns core.length suffix.start) :
      walls.coord (interval.wall p) = suffix.order.coord p := by
    have same : walls.coord = moved.coord := by
      dsimp only [walls]
      generalize suffixColumns long.length start = columns at image
      subst columns
      rfl
    rw [same, coords p pm, oldCoord]
  refine ⟨layout, exposed, ?_⟩
  intro p q pm qm
  simpa only [shiftedCoord p pm, shiftedCoord q qm] using compares (mem p pm) (mem q qm)

open JunctionInterval in
private theorem ExposedSuffixOrder.initially_exposed_of_prepend_no_west_at_phase (first : Bool)
    (leading core : List Junction) (noWest : .west ∉ leading)
    (ready : ∃ suffix : ExposedSuffixOrder
        (tunnelPhase first (leading ++ core).get ⟨leading.length, by simp⟩) core.get,
      ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west) :
    ∃ layout : TunnelWallOrder first (leading ++ core).get, layout.InitialPageExposed := by
  obtain ⟨suffix, before⟩ := ready
  obtain ⟨layout, exposed, _⟩ :=
    suffix.initially_exposed_preserving_of_prepend_no_west_at_phase first leading core noWest before
  exact ⟨layout, exposed⟩

open JunctionInterval in
/-- Prepending rays and east turns to walls exposed on the joining page
preserves every comparison in the original stack. -/
theorem _root_.MapFolding.TunnelWallOrder.prepend_no_west_preserving
    (first : Bool) (leading core : List Junction) (noWest : .west ∉ leading)
    (original : TunnelWallOrder
      (tunnelPhase first (leading ++ core).get ⟨leading.length, by simp⟩) core.get)
    (free : original.InitialPageExposed) :
    let interval : JunctionInterval (leading ++ core).length core.length :=
      ⟨leading.length, List.length_append.ge⟩
    ∃ layout : TunnelWallOrder first (leading ++ core).get, layout.InitialPageExposed ∧
      ∀ p q : Wall core.length, (layout.wallRank (interval.wall p)).val <
        (layout.wallRank (interval.wall q)).val ↔ (original.wallRank p).val < (original.wallRank q).val := by
  intro interval
  let retained := PartialWallOrder.restrict original (suffixColumns core.length 0)
  let source : ExposedSuffixOrder _ core.get := ⟨0, Nat.zero_le _, retained, fun a k _ side b =>
    free k side a b⟩
  obtain ⟨layout, exposed, compares⟩ := source.initially_exposed_preserving_of_prepend_no_west_at_phase
    first leading core noWest (fun j early => (Nat.not_lt_zero j.val early).elim)
  exact ⟨layout, exposed, fun p q =>
    compares (mem_suffixColumns.mpr (Nat.zero_le p.2.val)) (mem_suffixColumns.mpr (Nat.zero_le q.2.val))⟩

/-- Prepending rays and east turns to a word represented by an exposed
suffix keeps the initial walls exposed, with the phase transported
from the prefix to the suffix. -/
theorem ExposedSuffixOrder.initially_exposed_of_prepend_no_west (first : Bool)
    (leading core : List Junction) (noWest : .west ∉ leading)
    (ready : ∀ phase, ∃ suffix : ExposedSuffixOrder phase core.get,
      ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west) :
    ∃ layout : TunnelWallOrder first (leading ++ core).get, layout.InitialPageExposed :=
  initially_exposed_of_prepend_no_west_at_phase first leading core noWest (ready _)

/-- Prepending a word shifts the suffix and its folded side. The
constraint on the preceding letters applies to both parts of the word. -/
theorem ExposedSuffixOrder.foldable_of_prepend_no_west (first : Bool)
    (leading core : List Junction) (noWest : .west ∉ leading)
    (ready : ∀ phase, ∃ suffix : ExposedSuffixOrder phase core.get,
      ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ core).get) := by
  obtain ⟨layout,_⟩ := initially_exposed_of_prepend_no_west first leading core noWest ready
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩

private theorem phase_not_start {n : Nat} (labels : Fin n → Junction) (i : Fin (n+1)) :
    tunnelPhase true labels i = !tunnelPhase false labels i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [tunnelPhase_succ,tunnelPhase_succ,ih]
    cases tunnelPhase false labels k.castSucc <;> cases (labels k).switchWalls <;> rfl

open JunctionInterval in
/-- Reverse a terminally exposed stack and prepend the reversed extension.
Every comparison between original walls is preserved in the enlarged stack. -/
theorem _root_.MapFolding.TunnelWallOrder.reverse_extension_preserving
    {w suffix : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (free : layout.TerminalPageExposed) (noEast : .east ∉ suffix) :
    let core := reverseWord w
    let leading := reverseWord suffix
    let interval : JunctionInterval (leading ++ core).length w.length :=
      ⟨leading.length, by simp [core]⟩
    let move := fun p : Wall w.length => interval.wall (p.1, p.2.rev)
    ∃ (phase : Bool) (extended : TunnelWallOrder phase (leading ++ core).get),
      extended.InitialPageExposed ∧
      ∀ p q : Wall w.length, (extended.wallRank (move p)).val < (extended.wallRank (move q)).val ↔
        (layout.wallRank p).val < (layout.wallRank q).val := by
  intro core leading interval move
  let startPhase := tunnelPhase first w.get (Fin.last w.length)
  have len : core.length = w.length := reverseWord_length w
  have read : (fun j : Fin w.length => core.get (j.cast len.symm)) =
      fun j => (w.get j.rev).reverseTurn := by
    funext j
    simp only [core, reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse, Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  have initial : layout.reverse.InitialPageExposed := by
    intro k side a b
    have parity : k.rev.val % 2 = w.length % 2 := by
      simp only [Fin.val_rev]
      have valid := k.isLt
      change k.val % 2 = 1 at side
      omega
    have old := free k.rev parity a (b ^^ (w.get k.rev).switchWalls)
    simpa only [Junction.switchWalls_reverseTurn, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_zero,
      TunnelWallOrder.reverse, link, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
      BetweenWalls, or_comm] using old
  let reverseLayout : TunnelWallOrder startPhase (fun j : Fin w.length => core.get (j.cast len.symm)) :=
    read.symm ▸ layout.reverse
  have reverseRank : reverseLayout.wallRank = layout.reverse.wallRank := by
    dsimp only [reverseLayout]
    generalize (fun j : Fin w.length => core.get (j.cast len.symm)) = labels at read ⊢
    subst labels
    rfl
  have reverseFree : reverseLayout.InitialPageExposed := by
    dsimp only [reverseLayout]
    generalize (fun j : Fin w.length => core.get (j.cast len.symm)) = labels at read ⊢
    subst labels
    exact initial
  have castOrder {m k : Nat} (len : m = k) (labels : Fin m → Junction)
      (source : TunnelWallOrder startPhase (fun j : Fin k => labels (j.cast len.symm)))
      (exposed : source.InitialPageExposed) :
      ∃ order : TunnelWallOrder startPhase labels, order.InitialPageExposed ∧
        ∀ p : Wall k, (order.wallRank (p.1, p.2.cast (congrArg (· + 1) len.symm))).val =
          (source.wallRank p).val := by
    subst k
    exact ⟨source, exposed, fun _ => rfl⟩
  obtain ⟨source, sourceFree, sourceRank⟩ := castOrder len core.get reverseLayout reverseFree
  have noWest : .west ∉ leading := by
    intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
    exact noEast (east ▸ List.mem_reverse.mp hj)
  let cut : Fin ((leading ++ core).length + 1) := ⟨leading.length, by simp⟩
  have choose : ∃ seam, tunnelPhase seam (leading ++ core).get cut = startPhase := by
    by_cases low : tunnelPhase false (leading ++ core).get cut = startPhase
    · exact ⟨false, low⟩
    refine ⟨true, ?_⟩
    rw [phase_not_start]
    have complement (a b : Bool) (ne : a ≠ b) : (!a) = b := by
      cases a <;> cases b <;> simp_all
    exact complement _ _ low
  obtain ⟨seam, matching⟩ := choose
  let original : TunnelWallOrder (tunnelPhase seam (leading ++ core).get cut) core.get :=
    matching.symm ▸ source
  have originalFree : original.InitialPageExposed := by
    generalize tunnelPhase seam (leading ++ core).get cut = phase at matching original
    subst phase
    exact sourceFree
  have originalRank : original.wallRank = source.wallRank := by
    dsimp only [original]
    generalize tunnelPhase seam (leading ++ core).get cut = phase at matching ⊢
    subst phase
    rfl
  obtain ⟨extended, exposed, compares⟩ :=
    original.prepend_no_west_preserving seam leading core noWest originalFree
  refine ⟨seam, extended, exposed, fun p q => ?_⟩
  have agrees (p : Wall w.length) :
      (original.wallRank (p.1, p.2.rev.cast (congrArg (· + 1) len.symm))).val = (layout.wallRank p).val := by
    rw [originalRank, sourceRank (p.1, p.2.rev), reverseRank]
    simp [TunnelWallOrder.reverse]
  let shifted : JunctionInterval (leading ++ core).length core.length :=
    ⟨leading.length, List.length_append.ge⟩
  have sameWall (p : Wall w.length) :
      shifted.wall (p.1, p.2.rev.cast (congrArg (· + 1) len.symm)) = move p :=
    Prod.ext rfl (Fin.ext rfl)
  have compare := compares (p.1, p.2.rev.cast (congrArg (· + 1) len.symm))
    (q.1, q.2.rev.cast (congrArg (· + 1) len.symm))
  change (extended.wallRank (shifted.wall _)).val < (extended.wallRank (shifted.wall _)).val ↔ _ at compare
  rwa [sameWall p, sameWall q, agrees p, agrees q] at compare

/-- Reverse a stack over a list, keeping each wall rank at its reflected index. -/
private theorem reverse_list_order {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) :
    ∃ result : TunnelWallOrder (tunnelPhase first w.get (Fin.last w.length)) (reverseWord w).get,
      ∀ p : Wall w.length,
        (result.wallRank (p.1, p.2.rev.cast (congrArg (· + 1) (reverseWord_length w).symm))).val =
          (layout.wallRank p).val := by
  let rev := reverseWord w
  let phase := tunnelPhase first w.get (Fin.last w.length)
  have len : rev.length = w.length := reverseWord_length w
  have read : (fun j : Fin w.length => rev.get (j.cast len.symm)) =
      fun j => (w.get j.rev).reverseTurn := by
    funext j
    simp only [rev, reverseWord, List.get_eq_getElem, List.getElem_map, List.getElem_reverse, Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  let reversed : TunnelWallOrder phase (fun j : Fin w.length => rev.get (j.cast len.symm)) :=
    read.symm ▸ layout.reverse
  have rank : reversed.wallRank = layout.reverse.wallRank := by
    dsimp only [reversed]
    generalize (fun j : Fin w.length => rev.get (j.cast len.symm)) = labels at read ⊢
    subst labels
    rfl
  have castOrder {m k : Nat} (eq : m = k) (labels : Fin m → Junction)
      (source : TunnelWallOrder phase (fun j : Fin k => labels (j.cast eq.symm))) :
      ∃ result : TunnelWallOrder phase labels, ∀ p : Wall k,
        (result.wallRank (p.1, p.2.cast (congrArg (· + 1) eq.symm))).val = (source.wallRank p).val := by
    subst k
    exact ⟨source, fun _ => rfl⟩
  obtain ⟨result, compares⟩ := castOrder len rev.get reversed
  exact ⟨result, fun p => by
    simpa only [rank, TunnelWallOrder.reverse, Fin.rev_rev] using compares (p.1, p.2.rev)⟩

open JunctionInterval in
/-- Extend a terminally exposed stack through rays and west turns while
retaining the relative order of all its walls. -/
theorem _root_.MapFolding.TunnelWallOrder.extend_preserving
    {w suffix : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (free : layout.TerminalPageExposed) (noEast : .east ∉ suffix) :
    let interval₀ : JunctionInterval (w ++ suffix).length w.length := ⟨0, by simp⟩
    ∃ (phase : Bool) (extended : TunnelWallOrder phase (w ++ suffix).get),
      ∀ p q : Wall w.length, (extended.wallRank (interval₀.wall p)).val <
        (extended.wallRank (interval₀.wall q)).val ↔ (layout.wallRank p).val < (layout.wallRank q).val := by
  intro interval₀
  obtain ⟨seam, extended, _, compares⟩ := layout.reverse_extension_preserving free noEast
  let reversed := reverseWord suffix ++ reverseWord w
  let interval : JunctionInterval reversed.length w.length := ⟨(reverseWord suffix).length, by simp [reversed]⟩
  have reads : reverseWord reversed = w ++ suffix := by
    simp only [reversed, ← reverseWord_append, reverseWord_reverseWord]
  obtain ⟨result, ranks⟩ := reverse_list_order extended
  have transfer {u v : List Junction} {phase : Bool} (read : u = v)
      (source : TunnelWallOrder phase u.get) :
      ∃ target : TunnelWallOrder phase v.get,
        ∀ p : Wall u.length,
          (target.wallRank (p.1, p.2.cast (congrArg (fun w : List Junction => w.length + 1) read))).val =
          (source.wallRank p).val := by
    subst v
    exact ⟨source, fun _ => rfl⟩
  obtain ⟨target, sameRanks⟩ := transfer reads result
  have agrees (p : Wall w.length) :
      (target.wallRank (interval₀.wall p)).val = (extended.wallRank (interval.wall (p.1, p.2.rev))).val := by
    let q := interval.wall (p.1, p.2.rev)
    let a := q.2.rev.cast (congrArg (· + 1) (reverseWord_length reversed).symm)
    let b := a.cast (congrArg (fun w : List Junction => w.length + 1) reads)
    have same : (p.1, b) = interval₀.wall p := by
      refine Prod.ext rfl (Fin.ext ?_)
      have bound := p.2.isLt
      simp only [b, a, Fin.val_cast, Fin.val_rev, q, wall, gap, interval₀, interval, reversed,
        List.length_append, reverseWord_length]
      omega
    exact (congrArg (fun y => (target.wallRank y).val) same.symm).trans
      ((sameRanks (p.1, a)).trans (ranks q))
  exact ⟨_, target, fun p q => by rw [agrees, agrees]; exact compares p q⟩

/-- Exposing the terminal walls on the next page makes every continuation
using only rays and west turns statically foldable. -/
theorem _root_.MapFolding.TunnelWallOrder.flatFoldable_append_no_east_of_terminal_page
    {w suffix : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (free : layout.TerminalPageExposed) (noEast : .east ∉ suffix) :
    FlatFoldable (Assignment.fromJunctions first (w ++ suffix).get) := by
  obtain ⟨seam, extended, _, _⟩ := layout.reverse_extension_preserving free noEast
  have folded := (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨extended⟩
  have normalized : FlatFoldable (Assignment.fromJunctions first (reverseWord suffix ++ reverseWord w).get) :=
    (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first _)).mpr
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode seam _)).mp folded)
  apply (flatFoldable_iff_reverseWord first (w ++ suffix)).mpr
  rwa [reverseWord_append]

end MapFolding.TunnelInsertion
