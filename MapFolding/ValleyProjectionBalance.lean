import MapFolding.ValleyProjectionSteps
import MapFolding.ValleyStackTrace

/-! First crossings of a projected valley run supply the ray labels
and signed prefix balances used by the cached matching check. -/

namespace MapFolding.JunctionInterval.RayProjection

open StackAssembly TunnelInsertion TunnelWallOrder RayFaceAccounting RayMatching

variable {n length middleLength : Nat} {word : Fin n → Junction} {first : Bool}
  {layout : TunnelWallOrder first word} {outer : JunctionInterval n length}
  {middle : JunctionInterval n middleLength} (proj : outer.RayProjection middle layout)

/-- The first middle ray crossing from the near side of an outer ray
to its far side. Every earlier projected gap lies on the near side. -/
structure FirstCrossing (outerCut : Fin length) where
  cut : Fin middleLength
  above : ∀ p : Fin (middleLength+1), p.val ≤ cut.val → outerCut.val < (proj.host p).val
  source : proj.host cut.castSucc = outerCut.succ
  target : proj.host cut.succ = outerCut.castSucc
  side : (outer.junction outerCut).val%2 = (middle.junction cut).val%2

private theorem adjacent_steps_one {p q : Fin (length+1)} {side : Nat}
    (near : outer.AdjacentOnSide side p q) :
    p.val+1=q.val ∨ q.val+1=p.val := by
  obtain ⟨r, _, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := near
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem side_of_descending_step {j : Fin middleLength} {i : Fin length}
    (source : proj.host j.castSucc = i.succ) (target : proj.host j.succ = i.castSucc) :
    (outer.junction i).val%2 = (middle.junction j).val%2 := by
  have moves := proj.follows j
  rw [source, target] at moves
  rcases moves with same | ⟨k, side, ⟨left, right⟩ | ⟨left, right⟩⟩
  · have count : i.val = i.val+1 := congrArg Fin.val same
    omega
  · have lo : i.val+1 = k.val := congrArg Fin.val left
    have hi : i.val = k.val+1 := congrArg Fin.val right
    omega
  · have value : i.val = k.val := congrArg (fun q : Fin (length+1) => q.val) right
    have eq : i = k := Fin.ext value
    exact eq.symm ▸ side

/-- A projection reaching both ends crosses every outer ray, even when
it revisits tunnels before that first crossing. -/
noncomputable def firstCrossing (startAt : proj.host 0 = Fin.last length)
    (endAt : proj.host (Fin.last middleLength) = 0) (i : Fin length) :
    proj.FirstCrossing i := by
  classical
  have some : ∃ t : Nat, ∃ p : Fin (middleLength+1), p.val=t ∧ (proj.host p).val ≤ i.val := by
    exact ⟨middleLength, Fin.last middleLength, rfl, by rw [endAt]; exact Nat.zero_le _⟩
  let t := Nat.find some
  let p := (Nat.find_spec some).choose
  have ⟨atTime, hit⟩ := (Nat.find_spec some).choose_spec
  change p.val = t at atTime
  change (proj.host p).val ≤ i.val at hit
  have positive : 0 < t := by
    by_contra zero
    have firstGap : p = 0 := Fin.ext (by change p.val=0; change p.val=t at atTime; omega)
    have start := i.isLt
    rw [firstGap, startAt] at hit
    change length ≤ i.val at hit
    omega
  let j : Fin middleLength := ⟨t-1, by have := p.isLt; change p.val=t at atTime; omega⟩
  have before (q : Fin (middleLength+1)) (prior : q.val ≤ j.val) :
      i.val < (proj.host q).val := by
    by_contra below
    have earlier : q.val < t := by change q.val ≤ t-1 at prior; omega
    exact (Nat.find_min some earlier) ⟨q, rfl, Nat.le_of_not_gt below⟩
  have after : j.succ = p := Fin.ext (by change t-1+1 = p.val; change p.val=t at atTime; omega)
  have higher := before j.castSucc le_rfl
  have lower : (proj.host j.succ).val ≤ i.val := after ▸ hit
  have moves := proj.follows j
  have one : (proj.host j.succ).val+1 = (proj.host j.castSucc).val := by
    rcases moves with same | near
    · have value := congrArg Fin.val same
      omega
    · rcases adjacent_steps_one near with wrong | correct
      · omega
      · exact correct
  have source : proj.host j.castSucc = i.succ := Fin.ext (by change _ = i.val+1; omega)
  have target : proj.host j.succ = i.castSucc := Fin.ext (by change _ = i.val; omega)
  exact ⟨j, before, source, target, proj.side_of_descending_step source target⟩

theorem FirstCrossing.order {i j : Fin length} (a : proj.FirstCrossing i) (b : proj.FirstCrossing j)
    (before : j < i) : a.cut < b.cut := by
  have order : j.val < i.val := before
  rcases lt_trichotomy a.cut b.cut with early | same | late
  · exact early
  · have count : i.val = j.val := by rw [← Fin.val_castSucc i, ← Fin.val_castSucc j, ← a.target, ← b.target, same]
    omega
  · have atB := a.above b.cut.succ late
    rw [b.target] at atB
    change i.val < j.val at atB
    omega


/-- The exposed side of the starting wall is preserved by placing the
host blocks in index order. -/
private theorem flattened_start_free {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length)
    (j : Fin middleLength) (side : j.val%2 = 1) (a b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord (a,0)) := by
  let cut := middle.junction j
  let e := link (middle.letters word) j b
  have page : east.val%2 = cut.val%2 := by change _ = (middle.start+j.val)%2; omega
  have lastPage : (outer.start+length)%2 = cut.val%2 := by rwa [outerEnd]
  by_cases atLast : proj.host j.castSucc = Fin.last length
  · have atNext := (proj.last_host_iff lastPage).mp atLast
    have before : east < cut := by change east.val < middle.start+j.val; omega
    have firstGap : middle.gap 0 = east.succ := Fin.ext (by simpa [gap] using starts)
    have hostGap : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
    have boundary := layout.same_side_link_between before.ne page a b
    have trueTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
    have x := proj.wall_in_host e.1
    have y := proj.wall_in_host e.2
    change (layout.wallRank (false,outer.gap (proj.host j.castSucc))).val <
        (layout.wallRank (middle.wall e.1)).val ∧
      (layout.wallRank (middle.wall e.1)).val <
        (layout.wallRank (true,outer.gap (proj.host j.castSucc))).val at x
    change (layout.wallRank (false,outer.gap (proj.host j.succ))).val <
        (layout.wallRank (middle.wall e.2)).val ∧
      (layout.wallRank (middle.wall e.2)).val <
        (layout.wallRank (true,outer.gap (proj.host j.succ))).val at y
    rw [atLast, hostGap] at x
    rw [atNext, hostGap] at y
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord (a,0))
    have firstSame : proj.host (a, (0 : Fin (middleLength+1))).2 = proj.host e.1.2 := startAt.trans atLast.symm
    have secondSame : proj.host (a, (0 : Fin (middleLength+1))).2 = proj.host e.2.2 := startAt.trans atNext.symm
    simp only [BetweenWalls, proj.flattenedCoord_lt_iff_of_same_host firstSame,
      proj.flattenedCoord_lt_iff_of_same_host secondSame,
      proj.flattenedCoord_lt_iff_of_same_host firstSame.symm,
      proj.flattenedCoord_lt_iff_of_same_host secondSame.symm, JunctionInterval.wall, firstGap]
    change BetweenWalls (layout.wallRank (a,east.castSucc)).val
        (layout.wallRank (a ^^ (word east).switchWalls,east.succ)).val (layout.wallRank (middle.wall e.1)).val ↔
      BetweenWalls (layout.wallRank (a,east.castSucc)).val
        (layout.wallRank (a ^^ (word east).switchWalls,east.succ)).val (layout.wallRank (middle.wall e.2)).val at boundary
    cases a <;> simp only [BetweenWalls, trueTurn, Bool.xor_false, JunctionInterval.wall] at boundary x y <;> omega
  · have nextEarlier : proj.host j.succ ≠ Fin.last length :=
      fun eq => atLast ((proj.last_host_iff lastPage).mpr eq)
    have left : proj.host j.castSucc < proj.host 0 :=
      startAt.symm ▸ lt_of_le_of_ne (Fin.le_last _) atLast
    have right : proj.host j.succ < proj.host 0 :=
      startAt.symm ▸ lt_of_le_of_ne (Fin.le_last _) nextEarlier
    have low₁ := proj.flattenedCoord_lt_of_host_lt (a := e.1) (b := (a,0)) left
    have low₂ := proj.flattenedCoord_lt_of_host_lt (a := e.2) (b := (a,0)) right
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord (a,0))
    unfold BetweenWalls
    omega

/-- The last wall before a first crossing is exposed to the preceding
links. The crossing's other endpoint lies below every earlier host block. -/
private theorem FirstCrossing.flattened_finish_free {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (j : Fin middleLength) (before : j < c.cut) (side : j.val%2 = c.cut.val%2) (a b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (a,c.cut.castSucc)) := by
  let e := link (middle.letters word) j b
  let f := link (middle.letters word) c.cut a
  have left : proj.host f.2.2 < proj.host e.1.2 := by
    change proj.host c.cut.succ < proj.host j.castSucc
    exact c.target.symm ▸ c.above j.castSucc before.le
  have right : proj.host f.2.2 < proj.host e.2.2 := by
    change proj.host c.cut.succ < proj.host j.succ
    exact c.target.symm ▸ c.above j.succ before
  have lower₁ := proj.flattenedCoord_lt_of_host_lt (a := f.2) (b := e.1) left
  have lower₂ := proj.flattenedCoord_lt_of_host_lt (a := f.2) (b := e.2) right
  have noCross := proj.flattenedCoord_links outerRays j c.cut before.ne side b a
  change ¬ Alternates (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
    (proj.flattenedCoord f.1) (proj.flattenedCoord f.2) at noCross
  have ne (p q : Bool) :
      (if p then j.succ.val else j.castSucc.val) ≠ (if q then c.cut.succ.val else c.cut.castSucc.val) := by
    have h : j.val < c.cut.val := before
    cases p <;> cases q <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] <;> omega
  have different {p q : Wall middleLength} (h : p.2.val ≠ q.2.val) :
      proj.flattenedCoord p ≠ proj.flattenedCoord q :=
    fun eq => h (congrArg (fun p : Wall middleLength => p.2.val) (proj.flattenedCoord_injective eq))
  have transfer := (not_alternates_iff_between_walls (different (ne false false)) (different (ne false true))
    (different (ne true false)) (different (ne true true))).mp noCross
  exact fun between => by
    have h := transfer.mp between
    unfold BetweenWalls at h
    omega


private def flattenedRay (face : Bool) (j : Fin middleLength) : Ray :=
  if proj.flattenedWord face j = .north then .north else .south

private theorem flattenedRay_turn (face : Bool) (j : Fin middleLength) :
    (proj.flattenedRay face j).turn = signedRay (proj.flattenedWord face j) := by
  have switches := proj.flattenedWord_switch face j
  unfold flattenedRay
  generalize proj.flattenedWord face j = label at switches ⊢
  cases label <;> simp only [Junction.switchWalls, Bool.false_eq_true] at switches
  all_goals rfl

private theorem FirstCrossing.prefix_rank_order {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length) (face : Bool) :
    let labels := List.ofFn fun j : Fin c.cut.val => proj.flattenedRay face ⟨j.val, j.isLt.trans c.cut.isLt⟩
    ∃ order : RayChain.Order c.cut.val (RayChain.direction face labels),
      order.rank 0 = proj.flattenedCoord (false,0) ∧
      order.rank c.cut.val = proj.flattenedCoord (decide (c.cut.val%2=1),c.cut.castSucc) := by
  let t := c.cut.val
  let labels := List.ofFn fun j : Fin t => proj.flattenedRay face ⟨j.val, j.isLt.trans c.cut.isLt⟩
  let path (k : Nat) : Wall middleLength :=
    (decide (k%2=1), if within : k ≤ t then ⟨k, by have := c.cut.isLt; omega⟩ else 0)
  let rank (k : Nat) := proj.flattenedCoord (path k)
  have point (k : Nat) (le : k ≤ t) :
      path k = (decide (k%2=1),⟨k, by have := c.cut.isLt; omega⟩) := by simp [path, le]
  have atStart : path 0 = (false,0) := by rw [point 0 (Nat.zero_le _)]; rfl
  have atEnd : path t = (decide (t%2=1),c.cut.castSucc) := point t le_rfl
  have linkPath (k : Nat) (lt : k < t) :
      let j : Fin middleLength := ⟨k, lt.trans c.cut.isLt⟩
      link (middle.letters word) j (decide (k%2=1)) = (path k,path (k+1)) := by
    rw [point k lt.le, point (k+1) lt]
    simp only [link, letters, Function.comp_apply, middleRays, Bool.xor_true]
    have flip : (!(decide (k%2=1))) = decide ((k+1)%2=1) := by
      by_cases odd : k%2=1 <;> simp [odd, show ((k+1)%2=1) ↔ k%2≠1 by omega]
    rw [flip]
    rfl
  let packed := proj.flattenedOrder face outerRays middleRays
  let made : RayChain.Order t (RayChain.direction face labels) := by
    refine ⟨rank, ?_, ?_, ?_, ?_, ?_⟩
    · intro k l hk hl same
      have columns := congrArg (fun p : Wall middleLength => p.2.val) (proj.flattenedCoord_injective same)
      rwa [point k hk, point l hl] at columns
    · intro k lt
      let j : Fin middleLength := ⟨k, lt.trans c.cut.isLt⟩
      let ascending := proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ)
      have direction : RayChain.direction face labels k = decide ascending := by
        unfold RayChain.direction labels
        rw [List.getElem?_ofFn, dite_eq_left lt]
        change (((proj.flattenedRay face j) == .north) ^^ (face ^^ decide (k%2=1))) = decide ascending
        unfold flattenedRay flattenedWord
        change (((if (if (face ^^ decide (k%2=1)) ^^ decide ascending then Junction.north else .south) = .north
          then Ray.north else .south) == .north) ^^ (face ^^ decide (k%2=1))) = decide ascending
        generalize (face ^^ decide (k%2=1)) = phase
        by_cases up : ascending <;> cases phase <;> simp [up]
      have step := packed.step j ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      change TunnelStep (proj.flattenedWord face j) (tunnelPhase face (proj.flattenedWord face) j.castSucc)
        (coordinateInterval proj.flattenedCoord j.castSucc) (coordinateInterval proj.flattenedCoord j.succ) at step
      rw [proj.flattenedWord_phase] at step
      change TunnelStep (if (face ^^ decide (k%2=1)) ^^ decide ascending then .north else .south)
        (face ^^ decide (k%2=1)) (coordinateInterval proj.flattenedCoord j.castSucc)
        (coordinateInterval proj.flattenedCoord j.succ) at step
      rw [direction]
      have before := packed.ordered j.castSucc (Finset.mem_univ _)
      have after := packed.ordered j.succ (Finset.mem_univ _)
      change proj.flattenedCoord (false,j.castSucc) < proj.flattenedCoord (true,j.castSucc) at before
      change proj.flattenedCoord (false,j.succ) < proj.flattenedCoord (true,j.succ) at after
      change (if decide ascending then rank k < rank (k+1) else rank (k+1) < rank k)
      simp only [rank, point k lt.le, point (k+1) lt]
      change (if decide ascending then
        proj.flattenedCoord (decide (k%2=1),j.castSucc) < proj.flattenedCoord (decide ((k+1)%2=1),j.succ)
        else proj.flattenedCoord (decide ((k+1)%2=1),j.succ) < proj.flattenedCoord (decide (k%2=1),j.castSucc))
      generalize (face ^^ decide (k%2=1)) = phase at step
      by_cases up : ascending <;> cases phase <;>
        simp only [up, decide_true, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, TunnelStep, BelowTunnel, coordinateInterval] at step ⊢ <;>
        cases a : decide (k%2=1) <;> cases b : decide ((k+1)%2=1) <;> omega
    · intro j k hj hk diff side
      let a : Fin middleLength := ⟨j, hj.trans c.cut.isLt⟩
      let b : Fin middleLength := ⟨k, hk.trans c.cut.isLt⟩
      have clear := proj.flattenedCoord_links outerRays a b (fun eq => diff (congrArg Fin.val eq)) side
        (decide (j%2=1)) (decide (k%2=1))
      simpa only [linkCrosses, a, b, linkPath j hj, linkPath k hk, rank] using clear
    · intro k hk side
      have exposed := proj.flattened_start_free outerEnd starts eastKind startAt ⟨k,hk.trans c.cut.isLt⟩
        side false (decide (k%2=1))
      simpa only [linkPath k hk, atStart, rank] using exposed
    · intro k hk side
      have exposed := FirstCrossing.flattened_finish_free proj c outerRays ⟨k,hk.trans c.cut.isLt⟩ hk side
        (decide (t%2=1)) (decide (k%2=1))
      simpa only [linkPath k hk, atEnd, rank] using exposed
  exact ⟨made, congrArg proj.flattenedCoord atStart, congrArg proj.flattenedCoord atEnd⟩


private def cutWeight {m : Nat} (letter : Fin m → Junction) (k : Nat) : Int :=
  if hk : k < m then signedRay (letter ⟨k,hk⟩) else 0

private def prefixWeight {m : Nat} (letter : Fin m → Junction) (k : Nat) : Int :=
  ∑ j ∈ Finset.range k, cutWeight letter j

private theorem ray_balance_sum (labels : List Ray) : balance labels = (labels.map Ray.turn).sum := by
  induction labels with
  | nil => rfl
  | cons r tail ih => simp [balance, ih]

private theorem FirstCrossing.packed_prefix {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length) (face : Bool) :
    prefixWeight (proj.flattenedWord face) c.cut.val =
      if c.cut.val%2=1 then if face then 1 else -1 else 0 := by
  let t := c.cut.val
  let labels := List.ofFn fun j : Fin t => proj.flattenedRay face ⟨j.val, j.isLt.trans c.cut.isLt⟩
  have count : balance labels = prefixWeight (proj.flattenedWord face) t := by
    rw [ray_balance_sum, show labels = List.ofFn _ from rfl, List.map_ofFn, List.sum_ofFn, prefixWeight,
      ← Fin.sum_univ_eq_sum_range (cutWeight (proj.flattenedWord face))]
    apply Finset.sum_congr rfl
    intro j _
    have bound : j.val < middleLength := j.isLt.trans c.cut.isLt
    simp only [Function.comp_apply, proj.flattenedRay_turn, cutWeight, dite_eq_left bound]
  obtain ⟨order, begin, arrive⟩ := FirstCrossing.prefix_rank_order proj c outerRays middleRays
    outerEnd starts eastKind startAt face
  change RayChain.Order t (RayChain.direction face labels) at order
  rw [← count]
  by_cases odd : t%2=1
  · have upper : i.val+1 < length := by
      have side := c.side
      change (outer.start+i.val)%2 = (middle.start+t)%2 at side
      have within := i.isLt
      omega
    have comparison : proj.host c.cut.castSucc < proj.host 0 := by
      rw [c.source, startAt]
      exact upper
    have falls := proj.flattenedCoord_lt_of_host_lt (a := (true,c.cut.castSucc)) (b := (false,0)) comparison
    have phaseSign {labels' : List Ray} {m : Nat} (len : labels'.length = m)
        (oddLength : m%2=1) (ranking : RayChain.Order m (RayChain.direction face labels')) :
        balance labels' = if face ^^ decide (ranking.rank 0 < ranking.rank m) then 1 else -1 := by
      subst m
      exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length oddLength ranking
    have result := phaseSign (labels' := labels) List.length_ofFn odd order
    rw [begin, arrive, show c.cut.val%2=1 from odd, show decide (1=1)=true by decide, decide_eq_false (Nat.not_lt_of_ge falls.le),
      Bool.xor_false] at result
    simpa only [show c.cut.val%2=1 from odd, ↓reduceIte] using result
  · have even : labels.length%2=0 := by simp only [labels, List.length_ofFn]; omega
    have result := RayChain.balance_eq_zero_of_order_of_even_length (first := face) even
      (by simpa only [labels, List.length_ofFn] using order)
    simpa only [show c.cut.val%2 ≠ 1 from odd, ↓reduceIte] using result


private theorem phase_along_ray_run {m : Nat} (run : JunctionInterval n m)
    (rays : ∀ j : Fin m, (word (run.junction j)).switchWalls = true) (p : Fin (m+1)) :
    tunnelPhase first word (run.gap p) =
      (tunnelPhase first word (run.gap 0) ^^ decide (p.val%2=1)) := by
  induction p using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [run.gap_succ, tunnelPhase_succ, ← run.gap_castSucc, rays j, ih, Bool.xor_true]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have odd : (j.val+1)%2=1 ↔ j.val%2≠1 := by omega
    generalize tunnelPhase first word (run.gap 0) = face
    by_cases page : j.val%2=1 <;> cases face <;> simp [odd, page]

private theorem opposite_phase_at_crossing {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {i : Fin length} {j : Fin middleLength} (sameSide : (outer.junction i).val%2 = (middle.junction j).val%2) :
    tunnelPhase first word (middle.gap j.castSucc) = !tunnelPhase first word (outer.gap i.castSucc) := by
  have initial : middle.gap 0 = east.succ := Fin.ext (by simpa [gap] using starts)
  have final : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  rw [phase_along_ray_run middle middleRays, phase_along_ray_run outer outerRays,
    initial, tunnelPhase_succ, eastTurn, Bool.xor_false, ← final, phase_along_ray_run outer outerRays]
  let face := tunnelPhase first word (outer.gap 0)
  change ((face ^^ decide (length%2=1)) ^^ decide (j.val%2=1)) =
    !(face ^^ decide (i.val%2=1))
  change (outer.start+i.val)%2=(middle.start+j.val)%2 at sameSide
  cases face <;> by_cases outerOdd : i.val%2=1 <;> by_cases innerOdd : j.val%2=1 <;>
    by_cases lenOdd : length%2=1 <;> simp [outerOdd, innerOdd, lenOdd] <;> omega

private theorem ray_weight {label : Junction} {phase : Bool} {a b : Nat × Nat}
    (ray : label.switchWalls = true) (step : TunnelStep label phase a b)
    (orderedA : a.1 < a.2) (orderedB : b.1 < b.2) :
    signedRay label = if phase ^^ decide (a.2 < b.1) then 1 else -1 := by
  cases label <;> cases phase <;>
    simp only [Junction.switchWalls, Bool.false_eq_true] at ray <;>
    simp only [TunnelStep, BelowTunnel, ↓reduceIte, Bool.false_eq_true] at step
  all_goals
    first
    | simp only [step, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte, Bool.false_eq_true]; rfl
    | have opposite : ¬ a.2 < b.1 := by omega
      simp only [opposite, decide_false, Bool.xor_false, ↓reduceIte, Bool.false_eq_true]
      rfl

private theorem asc_iff_of_hosts {a b s t : Nat × Nat}
    (sInside : InsideTunnel s a) (tInside : InsideTunnel t b)
    (apart : BelowTunnel a b ∨ BelowTunnel b a)
    (sWell : s.1 < s.2) (tWell : t.1 < t.2) :
    s.2 < t.1 ↔ a.2 < b.1 := by
  simp only [BelowTunnel, InsideTunnel] at apart sInside tInside
  rcases apart with low | high <;> omega

private def signedSuffix (outer : JunctionInterval n length) (word : Fin n → Junction)
    (p : Fin (length+1)) : Int :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin length => p.val ≤ i.val), signedRay (word (outer.junction i))

private theorem signedSuffix_step (outer : JunctionInterval n length) (word : Fin n → Junction) (i : Fin length) :
    signedSuffix outer word i.castSucc - signedSuffix outer word i.succ = signedRay (word (outer.junction i)) := by
  have apart : i ∉ Finset.univ.filter (fun j : Fin length => i.succ.val ≤ j.val) := by simp
  have split : Finset.univ.filter (fun j : Fin length => i.castSucc.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin length => i.succ.val ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
    constructor
    · intro le
      by_cases same : j.val=i.val
      · exact Or.inl (Fin.ext same)
      · exact Or.inr (by omega)
    · rintro (rfl | gt) <;> omega
  unfold signedSuffix
  rw [split, Finset.sum_insert apart]
  omega

private theorem signedSuffix_end (outer : JunctionInterval n length) (word : Fin n → Junction) :
    signedSuffix outer word (Fin.last length) = 0 := by
  have empty : Finset.univ.filter (fun j : Fin length => (Fin.last length).val ≤ j.val) = ∅ := by
    exact Finset.filter_false_of_mem (fun j _ => j.isLt.not_ge)
  simp only [signedSuffix, empty, Finset.sum_empty]

private def packedSuffix (length : Nat) (face : Bool) (p : Fin (length+1)) : Int :=
  if (length-p.val)%2=1 then if face then 1 else -1 else 0

private theorem packedSuffix_step {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true) (i : Fin length) :
    let face := tunnelPhase first word (middle.gap 0)
    packedSuffix length face i.castSucc - packedSuffix length face i.succ =
      if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1 := by
  have initial : middle.gap 0 = east.succ := Fin.ext (by simpa [gap] using starts)
  have final : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  dsimp only [packedSuffix]
  rw [initial, tunnelPhase_succ, eastTurn, Bool.xor_false, ← final,
    phase_along_ray_run outer outerRays i.castSucc, phase_along_ray_run outer outerRays (Fin.last length)]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  generalize tunnelPhase first word (outer.gap 0) = face
  have bound := i.isLt
  cases face <;> by_cases outerOdd : i.val%2=1 <;> by_cases lenOdd : length%2=1 <;>
    by_cases full : (length-i.val)%2=1 <;> by_cases short : (length-(i.val+1))%2=1 <;>
    simp [outerOdd, lenOdd, full, short] <;> omega


private theorem word_weight_at (run : JunctionInterval n middleLength)
    (rays : ∀ j : Fin middleLength, (word (run.junction j)).switchWalls = true) (j : Fin middleLength) :
    signedRay (word (run.junction j)) =
      if tunnelPhase first word (run.gap j.castSucc) ^^ decide
        ((layout.wallRank (true,run.gap j.castSucc)).val <
          (layout.wallRank (false,run.gap j.succ)).val) then 1 else -1 := by
  rw [run.gap_castSucc, run.gap_succ]
  exact ray_weight (rays j) (layout.step (run.junction j))
    (layout.ordered (run.junction j).castSucc) (layout.ordered (run.junction j).succ)

private theorem flattened_weight_at (j : Fin middleLength)
    (middleRays : ∀ k : Fin middleLength, (word (middle.junction k)).switchWalls = true) :
    signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) =
      if tunnelPhase first word (middle.gap j.castSucc) ^^ decide
        (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ)) then 1 else -1 := by
  unfold flattenedWord
  rw [phase_along_ray_run middle middleRays j.castSucc]
  simp only [Fin.val_castSucc]
  split <;> rfl

/-- Crossing a pair of host tunnels reads the same compass label on a
leftward move, and its opposite on a rightward move. This relation also
holds after putting the hosts in increasing order. -/
private theorem crossing_weights {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (i : Fin length) (j : Fin middleLength) (sameSide : (outer.junction i).val%2 = (middle.junction j).val%2)
    (decreasing : Bool)
    (source : proj.host j.castSucc = if decreasing then i.succ else i.castSucc)
    (target : proj.host j.succ = if decreasing then i.castSucc else i.succ) :
    signedRay (word (middle.junction j)) =
      (if decreasing then signedRay (word (outer.junction i)) else -signedRay (word (outer.junction i))) ∧
    signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) =
      (if decreasing then (if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1)
       else -(if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1)) := by
  let A := wallInterval layout.wallRank (outer.gap i.castSucc)
  let B := wallInterval layout.wallRank (outer.gap i.succ)
  let S := wallInterval layout.wallRank (middle.gap j.castSucc)
  let T := wallInterval layout.wallRank (middle.gap j.succ)
  have sWell : S.1 < S.2 := layout.ordered _
  have tWell : T.1 < T.2 := layout.ordered _
  have aWell : A.1 < A.2 := layout.ordered _
  have bWell : B.1 < B.2 := layout.ordered _
  have neighbor : outer.AdjacentOnSide ((outer.junction i).val%2) i.castSucc i.succ :=
    ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have apart : BelowTunnel A B ∨ BelowTunnel B A := AdjacentOnSide.disjoint outer layout outerRays neighbor
  have opposite := opposite_phase_at_crossing (first := first) outerEnd starts eastKind outerRays middleRays sameSide
  have originalOuter := word_weight_at (layout := layout) outer outerRays i
  have originalMiddle := word_weight_at (layout := layout) middle middleRays j
  have packed := proj.flattened_weight_at j middleRays
  rw [opposite] at originalMiddle packed
  have inSource := proj.contains j.castSucc
  have inTarget := proj.contains j.succ
  rw [source] at inSource
  rw [target] at inTarget
  let phase := tunnelPhase first word (outer.gap i.castSucc)
  change signedRay (word (outer.junction i)) = (if phase ^^ decide (A.2 < B.1) then 1 else -1) at originalOuter
  change signedRay (word (middle.junction j)) = (if !phase ^^ decide (S.2 < T.1) then 1 else -1) at originalMiddle
  change signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) =
    (if !phase ^^ decide (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ))
      then 1 else -1) at packed
  change _ ∧ signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) =
    (if decreasing then (if phase then -1 else 1) else -(if phase then -1 else 1))
  cases decreasing
  · have byHost : proj.host j.castSucc < proj.host j.succ := by
      simp only [Bool.false_eq_true, ↓reduceIte] at source target
      rw [source,target]
      exact Nat.lt_succ_self _
    have ascends : proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) :=
      proj.flattenedCoord_lt_of_host_lt byHost
    have eq := asc_iff_of_hosts (s := S) (t := T) (a := A) (b := B) inSource inTarget apart sWell tWell
    simp only [eq] at originalMiddle
    rw [originalMiddle, originalOuter, packed]
    by_cases up : A.2 < B.1 <;> cases phase <;> simp [ascends, up]
  · have byHost : proj.host j.succ < proj.host j.castSucc := by
      simp only [↓reduceIte] at source target
      rw [source,target]
      exact Nat.lt_succ_self _
    have descends : proj.flattenedCoord (true,j.succ) < proj.flattenedCoord (false,j.castSucc) :=
      proj.flattenedCoord_lt_of_host_lt byHost
    have aBounds := (proj.flattenedOrder false outerRays middleRays).ordered j.castSucc (Finset.mem_univ _)
    have bBounds := (proj.flattenedOrder false outerRays middleRays).ordered j.succ (Finset.mem_univ _)
    change proj.flattenedCoord (false,j.castSucc) < proj.flattenedCoord (true,j.castSucc) at aBounds
    change proj.flattenedCoord (false,j.succ) < proj.flattenedCoord (true,j.succ) at bBounds
    have down : ¬ proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := by omega
    have order := asc_iff_of_hosts (s := S) (t := T) (a := B) (b := A) inSource inTarget apart.symm sWell tWell
    have eq : (S.2 < T.1) ↔ ¬ A.2 < B.1 := by
      rw [order]
      simp only [BelowTunnel] at apart
      rcases apart with up | down <;> omega
    simp only [eq] at originalMiddle
    rw [originalMiddle, originalOuter, packed]
    by_cases up : A.2 < B.1 <;> cases phase <;> simp [down, up]


private def balanceCorrection (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (first : Bool) (word : Fin n → Junction) (p : Fin (length+1)) : Int :=
  packedSuffix length (tunnelPhase first word (middle.gap 0)) p - signedSuffix outer word p

private theorem correction_step {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (j : Fin middleLength) :
    signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) -
      signedRay (word (middle.junction j)) =
    balanceCorrection outer middle first word (proj.host j.succ) -
      balanceCorrection outer middle first word (proj.host j.castSucc) := by
  rcases proj.follows j with stays | ⟨i, page, ends⟩
  · rw [stays, sub_self, proj.flattened_weight_at j middleRays, word_weight_at (layout := layout) middle middleRays j]
    simp only [proj.flattenedCoord_lt_iff_of_same_host (a := (true,j.castSucc)) (b := (false,j.succ)) stays.symm,
      JunctionInterval.wall, sub_self]
  · have signed := signedSuffix_step outer word i
    have packed := packedSuffix_step (first := first) outerEnd starts eastKind outerRays i
    dsimp only at packed
    have moved (decreasing : Bool)
        (source : proj.host j.castSucc = if decreasing then i.succ else i.castSucc)
        (target : proj.host j.succ = if decreasing then i.castSucc else i.succ) :
        signedRay (proj.flattenedWord (tunnelPhase first word (middle.gap 0)) j) -
          signedRay (word (middle.junction j)) =
        balanceCorrection outer middle first word (proj.host j.succ) -
          balanceCorrection outer middle first word (proj.host j.castSucc) := by
      obtain ⟨weight, changed⟩ := proj.crossing_weights outerEnd starts eastKind outerRays middleRays
        i j page decreasing source target
      rw [weight, changed, source, target]
      cases decreasing <;> simp only [Bool.false_eq_true, ↓reduceIte, balanceCorrection] <;> omega
    rcases ends with ⟨source, target⟩ | ⟨source, target⟩
    · exact moved false source target
    · exact moved true source target

private theorem prefix_correction {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (startAt : proj.host 0 = Fin.last length) (p : Fin (middleLength+1)) :
    prefixWeight (proj.flattenedWord (tunnelPhase first word (middle.gap 0))) p.val -
      prefixWeight (middle.letters word) p.val =
    balanceCorrection outer middle first word (proj.host p) := by
  induction p using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, prefixWeight, Finset.range_zero, Finset.sum_empty, sub_self,
      startAt, balanceCorrection, packedSuffix, Fin.val_last, Nat.sub_self, signedSuffix_end]
    rfl
  | succ j ih =>
    have step := proj.correction_step outerEnd starts eastKind outerRays middleRays j
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, prefixWeight, Finset.sum_range_succ, cutWeight, dite_eq_left j.isLt,
      letters, Function.comp_apply] at ih ⊢
    have eq : (⟨j.val,j.isLt⟩ : Fin middleLength) = j := rfl
    rw [eq]
    omega

/-- The signed middle prefix before a first crossing equals the signed
outer suffix already followed. Backtracking contributes zero net
correction to this comparison. -/
theorem FirstCrossing.prefix_balance {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length) :
    prefixWeight (middle.letters word) c.cut.val = signedSuffix outer word i.succ := by
  have read := FirstCrossing.packed_prefix proj c outerRays middleRays outerEnd starts eastKind startAt
    (tunnelPhase first word (middle.gap 0))
  have telescopes := proj.prefix_correction outerEnd starts eastKind outerRays middleRays startAt c.cut.castSucc
  have side := c.side
  change (outer.start+i.val)%2 = (middle.start+c.cut.val)%2 at side
  have lengthParity : (length-i.succ.val)%2 = c.cut.val%2 := by
    have bound := i.isLt
    simp only [Fin.val_succ]
    omega
  rw [c.source, balanceCorrection, packedSuffix, lengthParity] at telescopes
  change prefixWeight (proj.flattenedWord (tunnelPhase first word (middle.gap 0))) c.cut.val -
    prefixWeight (middle.letters word) c.cut.val =
      (if c.cut.val%2=1 then if tunnelPhase first word (middle.gap 0) then 1 else -1 else 0) -
      signedSuffix outer word i.succ at telescopes
  omega

/-- The compass label read at a first crossing equals the outer ray's label. -/
theorem FirstCrossing.label {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) :
    word (outer.junction i) = word (middle.junction c.cut) := by
  have same := (proj.crossing_weights outerEnd starts eastKind outerRays middleRays
    i c.cut c.side true c.source c.target).1
  have left := outerRays i
  have right := middleRays c.cut
  generalize word (outer.junction i) = a at left same ⊢
  generalize word (middle.junction c.cut) = b at right same ⊢
  cases a <;> cases b <;> simp only [Junction.switchWalls, Bool.false_eq_true] at left right <;>
    first | rfl | (have impossible : (1 : Int) = -1 := same; omega) | (have impossible : (-1 : Int) = 1 := same; omega)


private theorem read_ray_weight (r : Ray) : signedRay r.junction = r.turn := by cases r <;> rfl

private theorem prefixWeight_eq_balance_take {m : Nat} {rays : List Ray} (letters : Fin m → Junction)
    (fits : m ≤ rays.length) (reads : ∀ i, letters i = (rays.get (i.castLE fits)).junction)
    {k : Nat} (bound : k ≤ m) :
    prefixWeight letters k = balance (rays.take k) := by
  have length : (rays.take k).length = k := by simp [List.length_take, Nat.min_eq_left (bound.trans fits)]
  conv_rhs => rw [ray_balance_sum, ← List.ofFn_get (rays.take k), List.map_ofFn, List.sum_ofFn]
  rw [prefixWeight, ← Fin.sum_univ_eq_sum_range (cutWeight letters)]
  have sizes := Finset.sum_bij (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Fin (rays.take k).length)))
    (f := fun j : Fin k => cutWeight letters j.val)
    (g := fun j : Fin (rays.take k).length => ((rays.take k).get j).turn)
    (fun j _ => j.cast length.symm) (fun _ _ => Finset.mem_univ _)
    (fun i _ j _ eq => Fin.ext (congrArg (fun p : Fin (rays.take k).length => p.val) eq))
    (fun j _ => ⟨j.cast length, Finset.mem_univ _, Fin.ext rfl⟩)
    (by
      intro j _
      have within := j.isLt.trans_le bound
      simp only [cutWeight, dite_eq_left within, reads, read_ray_weight, List.get_eq_getElem, List.getElem_take,
        Fin.val_cast, Fin.val_castLE])
  exact sizes

private theorem signedSuffix_eq_balance_drop {rays : List Ray} (run : JunctionInterval n rays.length)
    (reads : ∀ i, word (run.junction i) = (rays.get i).junction) (p : Fin (rays.length+1)) :
    signedSuffix run word p = balance (rays.drop p.val) := by
  conv_rhs => rw [ray_balance_sum, ← List.ofFn_get (rays.drop p.val), List.map_ofFn, List.sum_ofFn]
  unfold signedSuffix
  refine Finset.sum_bij (fun i h => ⟨i.val-p.val, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [List.length_drop]
    have lo := (Finset.mem_filter.mp h).2
    have hi := i.isLt
    omega
  · intro i hi j hj same
    have values : i.val-p.val = j.val-p.val := congrArg (fun k : Fin (rays.drop p.val).length => k.val) same
    have loI := (Finset.mem_filter.mp hi).2
    have loJ := (Finset.mem_filter.mp hj).2
    exact Fin.ext (by omega)
  · intro i _
    have hi : i.val < rays.length-p.val := by simpa only [List.length_drop] using i.isLt
    refine ⟨⟨p.val+i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext ?_⟩
    change p.val+i.val-p.val=i.val
    omega
  · intro i hi
    have lo := (Finset.mem_filter.mp hi).2
    simp only [Function.comp_apply, reads, read_ray_weight, List.get_eq_getElem, List.getElem_drop,
      Nat.add_sub_of_le lo]


private theorem ray_junction_injective : Function.Injective Ray.junction := by
  intro a b same
  cases a <;> cases b <;> simp_all [Ray.junction]

private theorem ray_junction_switch (r : Ray) : r.junction.switchWalls = true := by cases r <;> rfl

/-- A projection reaching the far end supplies the increasing matched
indices, labels, and prefix balances used by the ray matching check. -/
theorem arrangable_of_reaches_far_end {leftLetters middleLetters : List Ray}
    (outer : JunctionInterval n leftLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (leftLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    {east : Fin n} (outerEnd : outer.start+leftLetters.length = east.val)
    (starts : middle.start = east.val+1) (eastKind : word east = .east)
    (reaches : outer.ReachesFarEnd middle layout) :
    Arrangable 0 (balance middleLetters-balance leftLetters.reverse) leftLetters.reverse middleLetters := by
  obtain ⟨k, within, proj, startAt, endAt⟩ := reaches
  let subword := middle.takePrefix k within
  have outerRays (j : Fin leftLetters.length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    exact ray_junction_switch _
  have prefixReads (j : Fin k) : word (subword.junction j) = (middleLetters.get (j.castLE within)).junction :=
    middleReads (j.castLE within)
  have prefixRays (j : Fin k) : (word (subword.junction j)).switchWalls = true := by
    rw [prefixReads]
    exact ray_junction_switch _
  let readOuter (i : Fin leftLetters.reverse.length) : Fin leftLetters.length :=
    (Fin.cast List.length_reverse i).rev
  let firstHit (i : Fin leftLetters.reverse.length) : proj.FirstCrossing (readOuter i) :=
    proj.firstCrossing startAt endAt (readOuter i)
  let matched (i : Fin leftLetters.reverse.length) : Fin middleLetters.length :=
    (firstHit i).cut.castLE within
  have increasing : StrictMono matched := by
    intro i j h
    have order : readOuter j < readOuter i := by
      exact Fin.rev_lt_rev.mpr h
    exact FirstCrossing.order proj (firstHit i) (firstHit j) order
  let matchIndex := OrderEmbedding.ofStrictMono matched increasing
  apply arrangable_of_equal_prefix_balances matchIndex
  · intro i
    have ray := FirstCrossing.label proj (firstHit i) outerRays prefixRays outerEnd starts eastKind
    rw [outerReads, prefixReads] at ray
    have label := ray_junction_injective ray
    change leftLetters.reverse.get i = middleLetters.get (matched i)
    simpa only [List.get_eq_getElem, List.getElem_reverse, readOuter, Fin.val_rev, Fin.val_cast, matched, Nat.sub_sub, Nat.add_comm 1]
      using label
  · intro i
    have levels := FirstCrossing.prefix_balance proj (firstHit i) outerRays prefixRays outerEnd starts eastKind startAt
    have readPrefix := prefixWeight_eq_balance_take (subword.letters word) within prefixReads (firstHit i).cut.isLt.le
    have readSuffix := signedSuffix_eq_balance_drop outer outerReads (readOuter i).succ
    rw [readPrefix, readSuffix] at levels
    change balance (middleLetters.take (firstHit i).cut.val) = balance (leftLetters.drop (readOuter i).succ.val) at levels
    have cutAt : (readOuter i).succ.val = leftLetters.length-i.val := by
      have bound : i.val < leftLetters.length := by simpa only [List.length_reverse] using i.isLt
      simp only [readOuter, Fin.val_succ, Fin.val_rev, Fin.val_cast]
      omega
    change balance (leftLetters.reverse.take i.val) =
      balance (middleLetters.take (firstHit i).cut.val)
    rw [List.take_reverse, balance_reverse]
    simpa only [cutAt] using levels.symm

end MapFolding.JunctionInterval.RayProjection
