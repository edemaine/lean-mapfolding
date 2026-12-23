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

/-- Reaching the far side of a ray determines the first crossing of
that ray, even if the projection stops before the end of the host run. -/
noncomputable def firstCrossingOfReaching (startAt : proj.host 0 = Fin.last length)
    (i : Fin length) (reaches : ∃ p, (proj.host p).val ≤ i.val) :
    proj.FirstCrossing i := by
  classical
  have some : ∃ t : Nat, ∃ p : Fin (middleLength+1), p.val=t ∧ (proj.host p).val ≤ i.val := by
    obtain ⟨p, low⟩ := reaches
    exact ⟨p.val, p, rfl, low⟩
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

/-- A projection reaching both ends crosses every outer ray, even when
it revisits tunnels before that first crossing. -/
noncomputable def firstCrossing (startAt : proj.host 0 = Fin.last length)
    (endAt : proj.host (Fin.last middleLength) = 0) (i : Fin length) :
    proj.FirstCrossing i :=
  proj.firstCrossingOfReaching startAt i ⟨Fin.last middleLength, by simp [endAt]⟩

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


private def pathWall (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    (p : Fin (middleLength+1)) : Wall middleLength :=
  (tunnelPhase false (middle.letters word) p,p)

private theorem pathWall_link (j : Fin middleLength) :
    link (middle.letters word) j (pathWall middle word j.castSucc).1 =
      (pathWall middle word j.castSucc,pathWall middle word j.succ) := by
  simp only [pathWall, link, tunnelPhase_succ]

private def pathRank (p : Fin (middleLength+1)) := proj.flattenedCoord (pathWall middle word p)

private def pathRay (face : Bool) (j : Fin middleLength) : Ray :=
  if (face ^^ decide (j.val%2=1)) ^^ decide (proj.pathRank j.castSucc < proj.pathRank j.succ)
  then .north else .south

private theorem repacked_ray_prefix_order (finish : Fin (middleLength+1))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (face : Bool)
    (startFree : ∀ (j : Fin middleLength), j.val < finish.val → j.val%2 = 1 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
        (proj.flattenedCoord (false,0)))
    (finishFree : ∀ (j : Fin middleLength), j.val < finish.val → j.val%2 = finish.val%2 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
        (proj.pathRank finish)) :
    let labels := List.ofFn fun j : Fin finish.val => proj.pathRay face ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
    ∃ order : RayChain.Order finish.val (RayChain.direction face labels),
      ∀ k (hk : k ≤ finish.val), order.rank k = proj.pathRank ⟨k,by have := finish.isLt; omega⟩ := by
  let t := finish.val
  let labels := List.ofFn fun j : Fin t => proj.pathRay face ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
  let vertex (k : Nat) : Fin (middleLength+1) :=
    if bound : k ≤ t then ⟨k,by have := finish.isLt; omega⟩ else 0
  let rank (k : Nat) := proj.pathRank (vertex k)
  have atPoint (k : Nat) (bound : k ≤ t) : (vertex k).val = k := by simp [vertex,bound]
  have atSource (k : Nat) (lt : k < t) : vertex k = (⟨k, lt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩ : Fin middleLength).castSucc :=
    Fin.ext (atPoint k lt.le)
  have into (k : Nat) (lt : k < t) : vertex (k+1) = (⟨k, lt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩ : Fin middleLength).succ :=
    Fin.ext (atPoint (k+1) lt)
  have linkPath (k : Nat) (lt : k < t) :
      let j : Fin middleLength := ⟨k, lt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
      link (middle.letters word) j (pathWall middle word (vertex k)).1 =
        (pathWall middle word (vertex k),pathWall middle word (vertex (k+1))) := by
    rw [atSource k lt, into k lt]
    exact pathWall_link _
  have atStart : vertex 0 = 0 := Fin.ext (atPoint 0 (Nat.zero_le _))
  have atEnd : vertex t = finish := Fin.ext (atPoint t le_rfl)
  let order : RayChain.Order t (RayChain.direction face labels) := by
    refine ⟨rank, ?_, ?_, ?_, ?_, ?_⟩
    · intro k l hk hl same
      have cols := congrArg (fun p : Wall middleLength => p.2.val)
        (proj.flattenedCoord_injective same)
      exact (atPoint k hk).symm.trans (cols.trans (atPoint l hl))
    · intro k lt
      let j : Fin middleLength := ⟨k, lt.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
      let up := proj.pathRank j.castSucc < proj.pathRank j.succ
      have direction : RayChain.direction face labels k = decide up := by
        unfold RayChain.direction labels
        rw [List.getElem?_ofFn, dite_eq_left lt]
        change (((proj.pathRay face j) == .north) ^^ (face ^^ decide (k%2=1))) = decide up
        unfold pathRay
        change (((if (face ^^ decide (k%2=1)) ^^ decide up then Ray.north else .south) == .north) ^^
          (face ^^ decide (k%2=1))) = decide up
        generalize (face ^^ decide (k%2=1)) = startFace
        by_cases goesUp : up <;> cases startFace <;> simp [goesUp]
      rw [direction]
      change (if decide up then proj.pathRank (vertex k) < proj.pathRank (vertex (k+1))
        else proj.pathRank (vertex (k+1)) < proj.pathRank (vertex k))
      rw [atSource k lt, into k lt]
      change if decide up then up else proj.pathRank j.succ < proj.pathRank j.castSucc
      by_cases goesUp : up
      · simp [goesUp]
      · have ne : proj.pathRank j.castSucc ≠ proj.pathRank j.succ := by
          intro eq
          have cols := congrArg (fun p : Wall middleLength => p.2.val) (proj.flattenedCoord_injective eq)
          change k = k+1 at cols
          omega
        simp only [decide_eq_false goesUp, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (Nat.le_of_not_gt goesUp) ne.symm
    · intro j k hj hk distinct side
      let a : Fin middleLength := ⟨j,hj.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
      let b : Fin middleLength := ⟨k,hk.trans_le (Nat.le_of_lt_succ finish.isLt)⟩
      have clear := proj.flattenedCoord_links outerRays a b (fun eq => distinct (congrArg Fin.val eq))
        side (pathWall middle word (vertex j)).1 (pathWall middle word (vertex k)).1
      simpa only [linkCrosses, a, b, linkPath j hj, linkPath k hk, rank, pathRank] using clear
    · intro k hk side
      have exposed := startFree ⟨k,hk.trans_le (Nat.le_of_lt_succ finish.isLt)⟩ hk side
        (pathWall middle word (vertex k)).1
      dsimp only at exposed
      rw [linkPath k hk] at exposed
      simpa only [atStart, rank, pathRank, pathWall, tunnelPhase_zero] using exposed
    · intro k hk side
      have exposed := finishFree ⟨k,hk.trans_le (Nat.le_of_lt_succ finish.isLt)⟩ hk side
        (pathWall middle word (vertex k)).1
      dsimp only at exposed
      rw [linkPath k hk] at exposed
      simpa only [atEnd, rank, pathRank] using exposed
  refine ⟨order,?_⟩
  intro k hk
  have eq : vertex k = ⟨k,hk.trans_lt finish.isLt⟩ := Fin.ext (atPoint k hk)
  change proj.pathRank (vertex k) = _
  rw [eq]

/-- The rank path of a projected prefix is noncrossing even when it
has turns. Reading each rank comparison as a ray gives the signed
balance of a ray chain with the same exposed ends. -/
private theorem FirstCrossing.path_ray_balance {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (startSide : middle.start%2 = (outer.start+length+1)%2) (startFree : ∀ (j : Fin middleLength), j.val%2 = 1 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
        (proj.flattenedCoord (false,0))) (startAt : proj.host 0 = Fin.last length) (face : Bool) :
    let labels := List.ofFn fun j : Fin c.cut.val => proj.pathRay face ⟨j.val,j.isLt.trans c.cut.isLt⟩
    balance labels = if c.cut.val%2=1 then if face then 1 else -1 else 0 := by
  let t := c.cut.val
  let labels := List.ofFn fun j : Fin t => proj.pathRay face ⟨j.val,j.isLt.trans c.cut.isLt⟩
  obtain ⟨order,reads⟩ := proj.repacked_ray_prefix_order c.cut.castSucc outerRays face
    (fun j _ side b => startFree j side b)
    (fun j before side b => FirstCrossing.flattened_finish_free proj c outerRays j before side
      (pathWall middle word c.cut.castSucc).1 b)
  change balance labels = _
  by_cases odd : t%2=1
  · have upper : i.val+1 < length := by
      have side := c.side
      change (outer.start+i.val)%2 = (middle.start+t)%2 at side
      have within := i.isLt
      omega
    have comparison : proj.host c.cut.castSucc < proj.host 0 := by rw [c.source, startAt]; exact upper
    have falls := proj.flattenedCoord_lt_of_host_lt
      (a := pathWall middle word c.cut.castSucc) (b := pathWall middle word 0) comparison
    have result {labels' : List Ray} {m : Nat} (len : labels'.length = m) (oddLength : m%2=1)
        (given : RayChain.Order m (RayChain.direction face labels')) :
        balance labels' = if face ^^ decide (given.rank 0 < given.rank m) then 1 else -1 := by
      subst m
      exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length oddLength given
    have gives := result List.length_ofFn odd order
    have down : ¬ order.rank 0 < order.rank t := by
      rw [reads 0 (by omega), reads t le_rfl]
      exact Nat.not_lt_of_ge falls.le
    simpa [t, odd, down] using gives
  · have even : labels.length%2=0 := by simp only [labels,List.length_ofFn]; omega
    have result := RayChain.balance_eq_zero_of_order_of_even_length (first := face) even
      (by simpa only [labels,List.length_ofFn,Fin.val_castSucc,t] using order)
    simpa [t, odd] using result

/-- A turn may change the phase relative to an all-ray path for just
one cut. The next cut is then a turn of the same kind. -/
def TurnsInPairs (middle : JunctionInterval n middleLength) (word : Fin n → Junction) : Prop :=
  ∀ j : Fin middleLength,
    tunnelPhase false (middle.letters word) j.castSucc ≠ decide (j.val%2=1) →
    ∃ i : Fin middleLength, i.val+1 = j.val ∧ (word (middle.junction i)).switchWalls = false ∧
      word (middle.junction j) = word (middle.junction i)

theorem phase_xor_false {size : Nat} (first' : Bool) (labels : Fin size → Junction) (p : Fin (size+1)) :
    tunnelPhase first' labels p = (first' ^^ tunnelPhase false labels p) := by
  induction p using Fin.induction with
  | zero => cases first' <;> rfl
  | succ j ih => simp only [tunnelPhase_succ, ih, Bool.xor_assoc]

private theorem aligned_phase_succ (j : Fin middleLength) :
    (tunnelPhase false (middle.letters word) j.succ = decide (j.succ.val%2=1)) ↔
      ((tunnelPhase false (middle.letters word) j.castSucc = decide (j.val%2=1)) ↔
        (word (middle.junction j)).switchWalls = true) := by
  have parity : decide (j.succ.val%2=1) = !decide (j.val%2=1) := by
    by_cases odd : j.val%2=1 <;> simp [odd, show (j.val+1)%2=1 ↔ j.val%2 ≠ 1 by omega]
  rw [tunnelPhase_succ, parity]
  simp only [letters, Function.comp_apply]
  generalize (tunnelPhase false (word ∘ middle.junction) j.castSucc) = phase
  cases phase <;> cases decide (j.val%2=1) <;> cases (word (middle.junction j)).switchWalls <;> decide

private theorem aligned_of_ray (pairs : TurnsInPairs middle word)
    (j : Fin middleLength) (ray : (word (middle.junction j)).switchWalls = true) :
    tunnelPhase false (middle.letters word) j.castSucc = decide (j.val%2=1) := by
  by_contra differs
  obtain ⟨i, _, turn, eq⟩ := pairs j differs
  rw [eq, turn] at ray
  contradiction

private theorem pathRank_rises_at_ray (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (face : Bool) (j : Fin middleLength) (ray : (word (middle.junction j)).switchWalls = true) :
    (proj.pathRank j.castSucc < proj.pathRank j.succ) ↔
      proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ) := by
  have layoutStep := (proj.repackedOrder face outerRays).step j ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  have leftOrdered := (proj.repackedOrder face outerRays).ordered j.castSucc (Finset.mem_univ _)
  have rightOrdered := (proj.repackedOrder face outerRays).ordered j.succ (Finset.mem_univ _)
  change proj.flattenedCoord (false,j.castSucc) < proj.flattenedCoord (true,j.castSucc) at leftOrdered
  change proj.flattenedCoord (false,j.succ) < proj.flattenedCoord (true,j.succ) at rightOrdered
  let ascent := proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ)
  have disjoint : ascent ∨ proj.flattenedCoord (true,j.succ) < proj.flattenedCoord (false,j.castSucc) := by
    have stillRay := (proj.repackedWord_switch face j).trans ray
    generalize proj.repackedWord face j = letter at stillRay layoutStep
    cases letter <;> cases orient : tunnelPhase face (proj.repackedWord face) j.castSucc <;>
      simp only [Junction.switchWalls, Bool.false_eq_true] at stillRay <;>
      simp only [orient, TunnelStep, ↓reduceIte] at layoutStep <;>
      first | exact Or.inl layoutStep | exact Or.inr layoutStep
  change (proj.pathRank j.castSucc < proj.pathRank j.succ) ↔ ascent
  unfold pathRank pathWall ascent
  dsimp only [ascent] at disjoint
  rcases disjoint with up | down <;>
    cases (tunnelPhase false (middle.letters word) j.castSucc) <;>
    cases (tunnelPhase false (middle.letters word) j.succ) <;> omega

private theorem pathRank_rises_at_turn
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (j : Fin middleLength) (turn : (word (middle.junction j)).switchWalls = false) :
    (proj.pathRank j.castSucc < proj.pathRank j.succ) ↔
      ((pathWall middle word j.castSucc).1 = if word (middle.junction j) = .east then false else true) := by
  have step := (proj.repackedOrder false outerRays).step j ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  change TunnelStep (proj.repackedWord false j) (tunnelPhase false (proj.repackedWord false) j.castSucc)
    (coordinateInterval proj.flattenedCoord j.castSucc) (coordinateInterval proj.flattenedCoord j.succ) at step
  have tags : tunnelPhase false (middle.letters word) j.succ =
      tunnelPhase false (middle.letters word) j.castSucc := by
    rw [tunnelPhase_succ]
    simp only [letters, Function.comp_apply, turn, Bool.xor_false]
  unfold pathRank pathWall
  rw [tags]
  generalize read : word (middle.junction j) = kind at turn step ⊢
  cases kind <;> simp only [Junction.switchWalls, Bool.true_eq_false] at turn
  all_goals
    cases face : tunnelPhase false (middle.letters word) j.castSucc <;>
      simp only [repackedWord, read, Junction.switchWalls, Bool.false_eq_true, ↓reduceIte,
        TunnelStep, coordinateInterval, InsideTunnel] at step <;>
      simp <;> omega

private def cutWeight {m : Nat} (letter : Fin m → Junction) (k : Nat) : Int :=
  if hk : k < m then signedRay (letter ⟨k,hk⟩) else 0

private def prefixWeight {m : Nat} (letter : Fin m → Junction) (k : Nat) : Int :=
  ∑ j ∈ Finset.range k, cutWeight letter j

private theorem ray_balance_sum (labels : List Ray) : balance labels = (labels.map Ray.turn).sum := by
  induction labels with
  | nil => rfl
  | cons r tail ih => simp [balance, ih]

private def pathCutWeight (face : Bool) (k : Nat) : Int :=
  if hk : k < middleLength then (proj.pathRay face ⟨k,hk⟩).turn else 0

private def pathPrefixWeight (face : Bool) (k : Nat) : Int :=
  ∑ j ∈ Finset.range k, proj.pathCutWeight face j

private theorem FirstCrossing.is_ray {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true) :
    (word (middle.junction c.cut)).switchWalls = true := by
  apply Bool.eq_true_of_not_eq_false
  intro turn
  have same := proj.host_eq_of_turn outerRays turn
  rw [c.source,c.target] at same
  have value := congrArg Fin.val same
  simp only [Fin.val_castSucc, Fin.val_succ] at value
  omega

private theorem FirstCrossing.path_prefix_balance {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (startSide : middle.start%2 = (outer.start+length+1)%2) (startFree : ∀ (j : Fin middleLength), j.val%2 = 1 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
        (proj.flattenedCoord (false,0))) (startAt : proj.host 0 = Fin.last length) (face : Bool) :
    proj.pathPrefixWeight face c.cut.val =
      if c.cut.val%2=1 then if face then 1 else -1 else 0 := by
  have sum := FirstCrossing.path_ray_balance proj c outerRays startSide startFree startAt face
  have reads : balance (List.ofFn fun j : Fin c.cut.val => proj.pathRay face ⟨j.val,j.isLt.trans c.cut.isLt⟩) =
      proj.pathPrefixWeight face c.cut.val := by
    rw [ray_balance_sum, List.map_ofFn, List.sum_ofFn, pathPrefixWeight,
      ← Fin.sum_univ_eq_sum_range (proj.pathCutWeight face)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply, pathCutWeight, dite_eq_left (j.isLt.trans c.cut.isLt)]
  dsimp only at sum
  rw [reads] at sum
  exact sum

/-- Across a ray run, the seam phase changes by the parity of the gap index. -/
theorem phase_along_ray_run {m : Nat} (run : JunctionInterval n m)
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

theorem turnsInPairs_of_rays
    (rays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true) :
    TurnsInPairs middle word := by
  have aligned (p : Fin (middleLength+1)) :
      tunnelPhase false (middle.letters word) p = decide (p.val%2=1) := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact (aligned_phase_succ (word := word) (middle := middle) j).mpr ⟨fun _ => rays j, fun _ => ih⟩
  exact fun j differs => (differs (aligned j.castSucc)).elim

private theorem phase_after_east {east : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) :
    tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)) := by
  have initial : middle.gap 0 = east.succ := Fin.ext (by simpa [gap] using starts)
  have final : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  rw [initial, final, tunnelPhase_succ, eastTurn, Bool.xor_false]

private theorem opposite_index_phase_at_crossing (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {i : Fin length} {j : Fin middleLength}
    (sameSide : (outer.junction i).val%2 = (middle.junction j).val%2) :
    (tunnelPhase first word (middle.gap 0) ^^ decide (j.val%2=1)) =
      !tunnelPhase first word (outer.gap i.castSucc) := by
  rw [startPhase,phase_along_ray_run outer outerRays i.castSucc,
    phase_along_ray_run outer outerRays (Fin.last length)]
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

/-- Signed ray balance at and after a gap of an outer run. -/
def signedSuffix (outer : JunctionInterval n length) (word : Fin n → Junction)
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

private theorem packedSuffix_step (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true) (i : Fin length) :
    let face := tunnelPhase first word (middle.gap 0)
    packedSuffix length face i.castSucc - packedSuffix length face i.succ =
      if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1 := by
  dsimp only [packedSuffix]
  rw [startPhase,phase_along_ray_run outer outerRays i.castSucc,
    phase_along_ray_run outer outerRays (Fin.last length)]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  generalize tunnelPhase first word (outer.gap 0) = face
  have bound := i.isLt
  cases face <;> by_cases outerOdd : i.val%2=1 <;> by_cases lenOdd : length%2=1 <;>
    by_cases full : (length-i.val)%2=1 <;> by_cases short : (length-(i.val+1))%2=1 <;>
    simp [outerOdd, lenOdd, full, short] <;> omega


private theorem word_weight_at (run : JunctionInterval n middleLength)
    (j : Fin middleLength) (ray : (word (run.junction j)).switchWalls = true) :
    signedRay (word (run.junction j)) =
      if tunnelPhase first word (run.gap j.castSucc) ^^ decide
        ((layout.wallRank (true,run.gap j.castSucc)).val <
          (layout.wallRank (false,run.gap j.succ)).val) then 1 else -1 := by
  rw [run.gap_castSucc, run.gap_succ]
  exact ray_weight ray (layout.step (run.junction j))
    (layout.ordered (run.junction j).castSucc) (layout.ordered (run.junction j).succ)

/-- Read a middle junction as the signed step of its followed wall.
When the turn count is odd the ray signs are reversed. A turn itself
moves the chosen wall in the direction specified by its compass label
and the wall already being followed. -/
def adjustedWeight (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    (face : Bool) (j : Fin middleLength) : Int :=
  let tag := tunnelPhase false (middle.letters word) j.castSucc
  let side := decide (j.val%2=1)
  if (word (middle.junction j)).switchWalls then
    if tag = side then signedRay (word (middle.junction j)) else -signedRay (word (middle.junction j))
  else
    if (face ^^ side) ^^ decide (tag = (if word (middle.junction j) = .east then false else true))
    then 1 else -1

private theorem adjustedWeight_at_ray (j : Fin middleLength)
    (ray : (word (middle.junction j)).switchWalls = true) :
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
      if (tunnelPhase first word (middle.gap 0) ^^ decide (j.val%2=1)) ^^ decide
        ((layout.wallRank (true,middle.gap j.castSucc)).val <
          (layout.wallRank (false,middle.gap j.succ)).val) then 1 else -1 := by
  have old := word_weight_at (layout := layout) middle j ray
  rw [← middle.phase_at, phase_xor_false] at old
  unfold adjustedWeight
  rw [ite_eq_left ray, old]
  generalize tunnelPhase false (middle.letters word) j.castSucc = tag
  generalize tunnelPhase first word (middle.gap 0) = face
  generalize decide (j.val%2=1) = side
  generalize decide ((layout.wallRank (true,middle.gap j.castSucc)).val <
          (layout.wallRank (false,middle.gap j.succ)).val) = rise
  cases tag <;> cases face <;> cases side <;> cases rise <;> decide

private theorem pathWeight_at_ray
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (face : Bool) (j : Fin middleLength) (ray : (word (middle.junction j)).switchWalls = true) :
    (proj.pathRay face j).turn =
      if (face ^^ decide (j.val%2=1)) ^^ decide
        (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ)) then 1 else -1 := by
  unfold pathRay
  simp only [proj.pathRank_rises_at_ray outerRays face j ray]
  split <;> rfl

private theorem pathWeight_at_turn
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (face : Bool) (j : Fin middleLength) (turn : (word (middle.junction j)).switchWalls = false) :
    (proj.pathRay face j).turn = adjustedWeight middle word face j := by
  unfold pathRay adjustedWeight
  simp only [proj.pathRank_rises_at_turn outerRays j turn, pathWall, turn, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> rfl

/-- At a host crossing, the phase-adjusted compass sign reads the
outer sign on the leftward move. The repacked path uses the corresponding
sign for a chain of increasing host ranks. -/
private theorem adjusted_crossing_weights (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (i : Fin length) (j : Fin middleLength) (ray : (word (middle.junction j)).switchWalls = true)
    (sameSide : (outer.junction i).val%2 = (middle.junction j).val%2)
    (decreasing : Bool)
    (source : proj.host j.castSucc = if decreasing then i.succ else i.castSucc)
    (target : proj.host j.succ = if decreasing then i.castSucc else i.succ) :
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
      (if decreasing then signedRay (word (outer.junction i)) else -signedRay (word (outer.junction i))) ∧
    (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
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
  have opposite := opposite_index_phase_at_crossing (first := first) startSide startPhase outerRays sameSide
  have originalOuter := word_weight_at (layout := layout) outer i (outerRays i)
  have originalMiddle := adjustedWeight_at_ray (layout := layout) j ray
  have packed := proj.pathWeight_at_ray outerRays (tunnelPhase first word (middle.gap 0)) j ray
  rw [opposite] at originalMiddle packed
  have inSource := proj.contains j.castSucc
  have inTarget := proj.contains j.succ
  rw [source] at inSource
  rw [target] at inTarget
  let phase := tunnelPhase first word (outer.gap i.castSucc)
  change signedRay (word (outer.junction i)) = (if phase ^^ decide (A.2 < B.1) then 1 else -1) at originalOuter
  change adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j = (if !phase ^^ decide (S.2 < T.1) then 1 else -1) at originalMiddle
  change (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
    (if !phase ^^ decide (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ))
      then 1 else -1) at packed
  change _ ∧ (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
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
    have aBounds := (proj.repackedOrder false outerRays).ordered j.castSucc (Finset.mem_univ _)
    have bBounds := (proj.repackedOrder false outerRays).ordered j.succ (Finset.mem_univ _)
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


private theorem crossing_weights_of_equal_phase
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (i : Fin length) (j : Fin middleLength) (ray : (word (middle.junction j)).switchWalls = true)
    (samePhase : (tunnelPhase first word (middle.gap 0) ^^ decide (j.val%2=1)) =
      tunnelPhase first word (outer.gap i.castSucc))
    (decreasing : Bool)
    (source : proj.host j.castSucc = if decreasing then i.succ else i.castSucc)
    (target : proj.host j.succ = if decreasing then i.castSucc else i.succ) :
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
      (if decreasing then -signedRay (word (outer.junction i)) else signedRay (word (outer.junction i))) ∧
    (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
      (if decreasing then -(if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1)
       else (if tunnelPhase first word (outer.gap i.castSucc) then -1 else 1)) := by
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
  have originalOuter := word_weight_at (layout := layout) outer i (outerRays i)
  have originalMiddle := adjustedWeight_at_ray (layout := layout) j ray
  have packed := proj.pathWeight_at_ray outerRays (tunnelPhase first word (middle.gap 0)) j ray
  rw [samePhase] at originalMiddle packed
  have inSource := proj.contains j.castSucc
  have inTarget := proj.contains j.succ
  rw [source] at inSource
  rw [target] at inTarget
  let phase := tunnelPhase first word (outer.gap i.castSucc)
  change signedRay (word (outer.junction i)) = (if phase ^^ decide (A.2 < B.1) then 1 else -1) at originalOuter
  change adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j = (if phase ^^ decide (S.2 < T.1) then 1 else -1) at originalMiddle
  change (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
    (if phase ^^ decide (proj.flattenedCoord (true,j.castSucc) < proj.flattenedCoord (false,j.succ))
      then 1 else -1) at packed
  change _ ∧ (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
    (if decreasing then -(if phase then -1 else 1) else (if phase then -1 else 1))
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
    have aBounds := (proj.repackedOrder false outerRays).ordered j.castSucc (Finset.mem_univ _)
    have bBounds := (proj.repackedOrder false outerRays).ordered j.succ (Finset.mem_univ _)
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


private def ascendingPrefixWeight (face : Bool) (p : Nat) : Int :=
    if p % 2 = 1 then if face then -1 else 1 else 0

private theorem ascendingPrefixWeight_step (face : Bool) (k : Nat) :
    ascendingPrefixWeight face (k+1) - ascendingPrefixWeight face k =
      if (face ^^ decide (k%2=1)) then -1 else 1 := by
  unfold ascendingPrefixWeight
  by_cases odd : k % 2 = 1
  · have even : (k+1)%2 ≠ 1 := by omega
    cases face <;> simp [odd,even]
  · have next : (k+1)%2 = 1 := by omega
    cases face <;> simp [odd,next]

private theorem forward_phase_at_crossing
    (aRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    (sameStart : outer.start % 2 = middle.start % 2)
    {i : Fin length} {j : Fin middleLength}
    (side : (outer.junction i).val % 2 = (middle.junction j).val % 2) :
    (tunnelPhase first word (middle.gap 0) ^^ decide (j.val%2=1)) =
      tunnelPhase first word (outer.gap i.castSucc) := by
  change (outer.start+i.val)%2 = (middle.start+j.val)%2 at side
  have parity : j.val % 2 = i.val % 2 := by omega
  rw [phase_along_ray_run outer aRays,phase]
  simp only [Fin.val_castSucc,parity]

private def forwardCorrection (outer : JunctionInterval n length) (word : Fin n → Junction)
    (face : Bool) (p : Fin (length+1)) : Int :=
  prefixWeight (outer.letters word) p.val - ascendingPrefixWeight face p.val

private theorem forward_correction_step
    (aRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    (sameStart : outer.start % 2 = middle.start % 2) (j : Fin middleLength) :
    let face := tunnelPhase first word (middle.gap 0)
    signedRay (word (middle.junction j)) - (proj.pathRay face j).turn =
      forwardCorrection outer word face (proj.host j.succ) -
        forwardCorrection outer word face (proj.host j.castSucc) := by
  dsimp only
  rcases proj.follows j with stays | ⟨i,page,ends⟩
  · rw [stays,sub_self,proj.pathWeight_at_ray aRays _ j (bRays j),
      word_weight_at (layout := layout) middle j (bRays j),phase_along_ray_run middle bRays j.castSucc]
    simp only [proj.flattenedCoord_lt_iff_of_same_host (a := (true,j.castSucc)) (b := (false,j.succ)) stays.symm,
      JunctionInterval.wall,Fin.val_castSucc,sub_self]
  · have same := forward_phase_at_crossing (first := first) aRays phase sameStart page
    have added :
        prefixWeight (outer.letters word) i.succ.val - prefixWeight (outer.letters word) i.castSucc.val =
          signedRay (word (outer.junction i)) := by
      simp only [prefixWeight,Fin.val_castSucc,Fin.val_succ,Finset.sum_range_succ,cutWeight,dite_eq_left i.isLt,
        JunctionInterval.letters,Function.comp_apply,add_sub_cancel_left]
    have flat := ascendingPrefixWeight_step (tunnelPhase first word (middle.gap 0)) i.val
    have outerPhase := phase_along_ray_run (first := first) outer aRays i.castSucc
    simp only [Fin.val_castSucc,phase] at outerPhase
    rw [← outerPhase] at flat
    have read := aligned_of_ray (turnsInPairs_of_rays bRays) j (bRays j)
    have actualMiddle : adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
        signedRay (word (middle.junction j)) := by
      simp only [adjustedWeight,bRays j,ite_true,read]
    have moves (reverse : Bool)
        (source : proj.host j.castSucc = if reverse then i.succ else i.castSucc)
        (target : proj.host j.succ = if reverse then i.castSucc else i.succ) :
        signedRay (word (middle.junction j)) - (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
          forwardCorrection outer word (tunnelPhase first word (middle.gap 0)) (proj.host j.succ) -
            forwardCorrection outer word (tunnelPhase first word (middle.gap 0)) (proj.host j.castSucc) := by
      obtain ⟨actual,packed⟩ := proj.crossing_weights_of_equal_phase aRays i j (bRays j) same reverse source target
      rw [actualMiddle] at actual
      rw [actual,packed,source,target]
      cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,forwardCorrection,Fin.val_succ,Fin.val_castSucc] at * <;> omega
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · exact moves false l r
    · exact moves true l r

private theorem forward_prefix_correction
    (aRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    (sameStart : outer.start % 2 = middle.start % 2)
    (start : proj.host 0 = 0) (p : Fin (middleLength+1)) :
    let face := tunnelPhase first word (middle.gap 0)
    prefixWeight (middle.letters word) p.val - proj.pathPrefixWeight face p.val =
      forwardCorrection outer word face (proj.host p) := by
  induction p using Fin.induction with
  | zero => simp [prefixWeight,pathPrefixWeight,forwardCorrection,ascendingPrefixWeight,start]
  | succ j ih =>
    have step := proj.forward_correction_step aRays bRays phase sameStart j
    dsimp only at step ⊢
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ,prefixWeight,pathPrefixWeight,Finset.sum_range_succ,cutWeight,pathCutWeight,
      dite_eq_left j.isLt] at ih ⊢
    have eq : (⟨j.val,j.isLt⟩ : Fin middleLength) = j := rfl
    rw [eq]
    change signedRay (word (middle.junction j)) - (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn =
      _ at step
    simp only [JunctionInterval.letters,Function.comp_apply] at *
    omega

/-- The first crossing of a host boundary in the forward direction. -/
structure ForwardCrossing (outerCut : Fin length) where
  cut : Fin middleLength
  before : ∀ p : Fin (middleLength+1), p.val ≤ cut.val → (proj.host p).val ≤ outerCut.val
  source : proj.host cut.castSucc = outerCut.castSucc
  target : proj.host cut.succ = outerCut.succ
  side : (outer.junction outerCut).val % 2 = (middle.junction cut).val % 2

noncomputable def forwardCrossing (start : proj.host 0 = 0)
    (endAt : proj.host (Fin.last middleLength) = Fin.last length) (i : Fin length) :
    proj.ForwardCrossing i := by
  classical
  have hit : ∃ t : Nat, ∃ p : Fin (middleLength+1), p.val = t ∧ i.val < (proj.host p).val := by
    exact ⟨middleLength,Fin.last middleLength,rfl,by rw [endAt]; exact i.isLt⟩
  let t := Nat.find hit
  let p := (Nat.find_spec hit).choose
  obtain ⟨time,passed⟩ := (Nat.find_spec hit).choose_spec
  change p.val = t at time
  change i.val < (proj.host p).val at passed
  have pos : 0 < t := by
    by_contra! zero
    have atZero : p = 0 := Fin.ext (by change p.val = 0; omega)
    rw [atZero,start] at passed
    exact Nat.not_lt_zero _ passed
  let j : Fin middleLength := ⟨t-1,by have := p.isLt; omega⟩
  have before (q : Fin (middleLength+1)) (early : q.val ≤ j.val) : (proj.host q).val ≤ i.val := by
    by_contra! past
    have small : q.val < t := by change q.val ≤ t-1 at early; omega
    exact Nat.find_min hit small ⟨q,rfl,past⟩
  have after : j.succ = p := Fin.ext (by change t-1+1 = p.val; omega)
  have lo := before j.castSucc le_rfl
  have hi : i.val < (proj.host j.succ).val := after ▸ passed
  have step : (proj.host j.castSucc).val+1 = (proj.host j.succ).val := by
    rcases proj.follows j with no | near
    · have values := congrArg Fin.val no
      omega
    · rcases adjacent_steps_one near with good | wrong
      · exact good
      · omega
  have source : proj.host j.castSucc = i.castSucc := Fin.ext (by change _ = i.val; omega)
  have target : proj.host j.succ = i.succ := Fin.ext (by change _ = i.val+1; omega)
  have sameSide : (outer.junction i).val % 2 = (middle.junction j).val % 2 := by
    have moves := proj.follows j
    rw [source,target] at moves
    rcases moves with same | ⟨a,side,⟨l,r⟩ | ⟨l,r⟩⟩
    · have values := congrArg Fin.val same
      change i.val+1 = i.val at values
      omega
    · have eq : i = a := Fin.ext (congrArg (fun p : Fin (length+1) => p.val) l)
      exact eq.symm ▸ side
    · have lo := congrArg Fin.val l
      have hi := congrArg Fin.val r
      simp only [Fin.val_castSucc,Fin.val_succ] at lo hi
      omega
  exact ⟨j,before,source,target,sameSide⟩

theorem ForwardCrossing.order {i j : Fin length} (a : proj.ForwardCrossing i) (b : proj.ForwardCrossing j)
    (before : i < j) : a.cut < b.cut := by
  have ordered : i.val < j.val := before
  rcases lt_trichotomy a.cut b.cut with early | same | late
  · exact early
  · have eq : i.val+1 = j.val+1 := by
      rw [← Fin.val_succ i,← Fin.val_succ j,← a.target,← b.target,same]
    omega
  · have earlier := a.before b.cut.succ late
    rw [b.target] at earlier
    change j.val+1 ≤ i.val at earlier
    omega

/-- The first wall is outside each link on the folded side of the
junction immediately preceding the projected run. -/
def StartWallExposed (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) : Prop :=
  ∀ (j : Fin middleLength), j.val % 2 = 1 → ∀ b,
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val (layout.wallRank (middle.wall e.2)).val
      (layout.wallRank (middle.wall (false,0))).val

/-- Expose the starting wall against links that stay inside the chosen
endpoint host on the start page. Links outside that host are ordered
away from the starting wall by the projection. -/
def StartWallExposedAt (p : Fin (length+1)) : Prop :=
  ∀ (j : Fin middleLength), j.val % 2 = 1 →
    proj.host j.castSucc = p → proj.host j.succ = p → ∀ b,
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val (layout.wallRank (middle.wall e.2)).val
      (layout.wallRank (middle.wall (false,0))).val

private theorem flattened_forward_start_free
    (sameStart : outer.start % 2 = middle.start % 2) (start : proj.host 0 = 0)
    (exposed : proj.StartWallExposedAt 0) (j : Fin middleLength) (page : j.val%2 = 1)
    (b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (false,0)) := by
  let e := link (middle.letters word) j b
  have together : proj.host j.castSucc = 0 ↔ proj.host j.succ = 0 := by
    rcases proj.follows j with same | ⟨i,side,ends | ends⟩
    · exact same ▸ Iff.rfl
    all_goals
      have noZero : i.castSucc ≠ 0 := by
        intro eq
        have zero := congrArg Fin.val eq
        change i.val = 0 at zero
        change (outer.start+i.val)%2 = (middle.start+j.val)%2 at side
        omega
      have succNotZero : i.succ ≠ 0 := Fin.succ_ne_zero _
      exact iff_of_false (by rwa [ends.1]) (by rwa [ends.2])
  by_cases atZero : proj.host j.castSucc = 0
  · have next := together.mp atZero
    have left : proj.host e.1.2 = proj.host (0 : Fin (middleLength+1)) := atZero.trans start.symm
    have right : proj.host e.2.2 = proj.host (0 : Fin (middleLength+1)) := next.trans start.symm
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (false,0))
    rw [BetweenWalls,proj.flattenedCoord_lt_iff_of_same_host (a := e.1) (b := (false,0)) left,
      proj.flattenedCoord_lt_iff_of_same_host (a := e.2) (b := (false,0)) right,
      proj.flattenedCoord_lt_iff_of_same_host (a := (false,0)) (b := e.1) left.symm,
      proj.flattenedCoord_lt_iff_of_same_host (a := (false,0)) (b := e.2) right.symm]
    exact exposed j page atZero next b
  · have left : proj.host (0 : Fin (middleLength+1)) < proj.host e.1.2 := by
      rw [start]
      exact Fin.pos_iff_ne_zero.mpr atZero
    have right : proj.host (0 : Fin (middleLength+1)) < proj.host e.2.2 := by
      rw [start]
      exact Fin.pos_iff_ne_zero.mpr (fun bad => atZero (together.mpr bad))
    have lo := proj.flattenedCoord_lt_of_host_lt (a := (false,0)) (b := e.1) left
    have hi := proj.flattenedCoord_lt_of_host_lt (a := (false,0)) (b := e.2) right
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord (false,0))
    rintro (⟨cross,_⟩ | ⟨cross,_⟩)
    · exact lo.not_gt cross
    · exact hi.not_gt cross

private theorem ForwardCrossing.flattened_finish_free {i : Fin length} (c : proj.ForwardCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (j : Fin middleLength) (before : j < c.cut) (side : j.val%2 = c.cut.val%2) (a b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (a,c.cut.castSucc)) := by
  let e := link (middle.letters word) j b
  let f := link (middle.letters word) c.cut a
  have left : proj.host e.1.2 < proj.host f.2.2 := by
    change proj.host j.castSucc < proj.host c.cut.succ
    rw [c.target]
    exact Nat.lt_succ_of_le (c.before j.castSucc before.le)
  have right : proj.host e.2.2 < proj.host f.2.2 := by
    change proj.host j.succ < proj.host c.cut.succ
    rw [c.target]
    exact Nat.lt_succ_of_le (c.before j.succ before)
  have higher₁ := proj.flattenedCoord_lt_of_host_lt (a := e.1) (b := f.2) left
  have higher₂ := proj.flattenedCoord_lt_of_host_lt (a := e.2) (b := f.2) right
  have noCross := proj.flattenedCoord_links outerRays j c.cut before.ne side b a
  change ¬ Alternates (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
    (proj.flattenedCoord f.1) (proj.flattenedCoord f.2) at noCross
  have ne (p q : Bool) :
      (if p then j.succ.val else j.castSucc.val) ≠ (if q then c.cut.succ.val else c.cut.castSucc.val) := by
    have h : j.val < c.cut.val := before
    cases p <;> cases q <;> simp only [Bool.false_eq_true,↓reduceIte,Fin.val_succ,Fin.val_castSucc] <;> omega
  have different {p q : Wall middleLength} (h : p.2.val ≠ q.2.val) :
      proj.flattenedCoord p ≠ proj.flattenedCoord q :=
    fun eq => h (congrArg (fun p : Wall middleLength => p.2.val) (proj.flattenedCoord_injective eq))
  have transfer := (not_alternates_iff_between_walls (different (ne false false)) (different (ne false true))
    (different (ne true false)) (different (ne true true))).mp noCross
  exact fun between => by
    rcases transfer.mp between with ⟨_,bad⟩ | ⟨_,bad⟩
    · exact higher₂.not_gt bad
    · exact higher₁.not_gt bad

private theorem packed_forward_prefix_balance (finish : Fin (middleLength+1))
    (aRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (sameStart : outer.start % 2 = middle.start % 2) (start : proj.host 0 = 0)
    (exposed : proj.StartWallExposedAt 0) (face : Bool)
    (parity : finish.val % 2 = (proj.host finish).val % 2)
    (finishFree : ∀ (j : Fin middleLength), j.val < finish.val → j.val%2 = finish.val%2 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.pathRank finish)) :
    proj.pathPrefixWeight face finish.val = ascendingPrefixWeight face (proj.host finish).val := by
  let t := finish.val
  have within : t ≤ middleLength := Nat.le_of_lt_succ finish.isLt
  let labels := List.ofFn fun j : Fin t => proj.pathRay face ⟨j.val,j.isLt.trans_le within⟩
  have read : balance labels = proj.pathPrefixWeight face t := by
    rw [ray_balance_sum,List.map_ofFn,List.sum_ofFn,pathPrefixWeight,
      ← Fin.sum_univ_eq_sum_range (proj.pathCutWeight face)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply,pathCutWeight,dite_eq_left (j.isLt.trans_le within)]
  rw [← read]
  obtain ⟨order,compares⟩ := proj.repacked_ray_prefix_order finish aRays face
    (fun j _ side b => proj.flattened_forward_start_free sameStart start exposed j side b) finishFree
  by_cases odd : t % 2 = 1
  · have rises : order.rank 0 < order.rank t := by
      rw [compares 0 (by omega),compares t le_rfl]
      apply proj.flattenedCoord_lt_of_host_lt
      change proj.host 0 < proj.host finish
      rw [start]
      change 0 < (proj.host finish).val
      omega
    have result {labels' : List Ray} {n : Nat} (len : labels'.length = n) (oddLength : n%2=1)
        (given : RayChain.Order n (RayChain.direction face labels')) :
        balance labels' = if face ^^ decide (given.rank 0 < given.rank n) then 1 else -1 := by
      subst n
      exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length oddLength given
    have given := result List.length_ofFn odd order
    have oddFinish : finish.val % 2 = 1 := odd
    cases face <;> simpa [ascendingPrefixWeight,← parity,oddFinish,rises,labels] using given
  · have even : labels.length % 2 = 0 := by simp only [labels,List.length_ofFn]; omega
    have given := RayChain.balance_eq_zero_of_order_of_even_length (first := face) even
      (by simpa only [labels,List.length_ofFn,t] using order)
    have notOddFinish : finish.val % 2 ≠ 1 := odd
    simpa [ascendingPrefixWeight,← parity,notOddFinish] using given

private theorem ForwardCrossing.packed_prefix_balance {i : Fin length} (c : proj.ForwardCrossing i)
    (aRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (sameStart : outer.start % 2 = middle.start % 2) (start : proj.host 0 = 0)
    (exposed : proj.StartWallExposedAt 0) (face : Bool) :
    proj.pathPrefixWeight face c.cut.val = ascendingPrefixWeight face i.val := by
  have parity : c.cut.castSucc.val % 2 = (proj.host c.cut.castSucc).val % 2 := by
    have side := c.side
    change (outer.start+i.val)%2 = (middle.start+c.cut.val)%2 at side
    rw [c.source]
    simp only [Fin.val_castSucc]
    omega
  have bal := proj.packed_forward_prefix_balance c.cut.castSucc aRays sameStart start exposed face parity
    (fun j before side b => ForwardCrossing.flattened_finish_free proj c aRays j before side
      (pathWall middle word c.cut.castSucc).1 b)
  simpa only [c.source,Fin.val_castSucc] using bal

private def balanceCorrection (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (first : Bool) (word : Fin n → Junction) (p : Fin (length+1)) : Int :=
  packedSuffix length (tunnelPhase first word (middle.gap 0)) p - signedSuffix outer word p

/-- Signed weight of the phase-adjusted junctions before a middle cut. -/
def adjustedPrefixWeight (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    (face : Bool) (p : Nat) : Int :=
  ∑ j ∈ Finset.range p, if bound : j < middleLength then adjustedWeight middle word face ⟨j,bound⟩ else 0

private theorem adjusted_correction_step (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (j : Fin middleLength) :
    (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn -
      adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
    balanceCorrection outer middle first word (proj.host j.succ) -
      balanceCorrection outer middle first word (proj.host j.castSucc) := by
  cases ray : (word (middle.junction j)).switchWalls
  · have stays := proj.host_eq_of_turn outerRays ray
    rw [stays, proj.pathWeight_at_turn outerRays _ j ray, sub_self, sub_self]
  rcases proj.follows j with stays | ⟨i, page, ends⟩
  · rw [stays, sub_self, proj.pathWeight_at_ray outerRays _ j ray, adjustedWeight_at_ray (layout := layout) j ray]
    simp only [proj.flattenedCoord_lt_iff_of_same_host (a := (true,j.castSucc)) (b := (false,j.succ)) stays.symm,
      JunctionInterval.wall, sub_self]
  · have signed := signedSuffix_step outer word i
    have packed := packedSuffix_step (first := first) startPhase outerRays i
    dsimp only at packed
    have moved (decreasing : Bool)
        (source : proj.host j.castSucc = if decreasing then i.succ else i.castSucc)
        (target : proj.host j.succ = if decreasing then i.castSucc else i.succ) :
        (proj.pathRay (tunnelPhase first word (middle.gap 0)) j).turn -
          adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) j =
        balanceCorrection outer middle first word (proj.host j.succ) -
          balanceCorrection outer middle first word (proj.host j.castSucc) := by
      obtain ⟨weight, changed⟩ := proj.adjusted_crossing_weights startSide startPhase outerRays
        i j ray page decreasing source target
      rw [weight, changed, source, target]
      cases decreasing <;> simp only [Bool.false_eq_true, ↓reduceIte, balanceCorrection] <;> omega
    rcases ends with ⟨source, target⟩ | ⟨source, target⟩
    · exact moved false source target
    · exact moved true source target

private theorem adjusted_prefix_correction (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (startAt : proj.host 0 = Fin.last length) (p : Fin (middleLength+1)) :
    proj.pathPrefixWeight (tunnelPhase first word (middle.gap 0)) p.val -
      adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) p.val =
    balanceCorrection outer middle first word (proj.host p) := by
  induction p using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, pathPrefixWeight, adjustedPrefixWeight, Finset.range_zero, Finset.sum_empty, sub_self,
      startAt, balanceCorrection, packedSuffix, Fin.val_last, Nat.sub_self, signedSuffix_end]
    rfl
  | succ j ih =>
    have step := proj.adjusted_correction_step startSide startPhase outerRays j
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, pathPrefixWeight, adjustedPrefixWeight, Finset.sum_range_succ, pathCutWeight,
      dite_eq_left j.isLt] at ih ⊢
    have eq : (⟨j.val,j.isLt⟩ : Fin middleLength) = j := rfl
    rw [eq]
    omega

/-- Before a first crossing, the phase-adjusted signed prefix of any
middle path equals the signed outer suffix already followed. -/
private theorem FirstCrossing.adjusted_prefix_balance_from {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length))) (startFree : ∀ (j : Fin middleLength), j.val%2 = 1 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
        (proj.flattenedCoord (false,0)))
    (startAt : proj.host 0 = Fin.last length) :
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) c.cut.val =
      signedSuffix outer word i.succ := by
  have read := FirstCrossing.path_prefix_balance proj c outerRays startSide startFree startAt
    (tunnelPhase first word (middle.gap 0))
  have telescopes := proj.adjusted_prefix_correction startSide startPhase outerRays startAt c.cut.castSucc
  have side := c.side
  change (outer.start+i.val)%2 = (middle.start+c.cut.val)%2 at side
  have lengthParity : (length-i.succ.val)%2 = c.cut.val%2 := by
    have bound := i.isLt
    simp only [Fin.val_succ]
    omega
  rw [c.source, balanceCorrection, packedSuffix, lengthParity] at telescopes
  change proj.pathPrefixWeight (tunnelPhase first word (middle.gap 0)) c.cut.val -
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) c.cut.val =
      (if c.cut.val%2=1 then if tunnelPhase first word (middle.gap 0) then 1 else -1 else 0) -
      signedSuffix outer word i.succ at telescopes
  omega

/-- Before a first crossing, the phase-adjusted signed prefix of any
middle path equals the signed outer suffix already followed. -/
theorem FirstCrossing.adjusted_prefix_balance {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length) :
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) c.cut.val =
      signedSuffix outer word i.succ := by
  exact FirstCrossing.adjusted_prefix_balance_from proj c outerRays (by omega)
    (phase_after_east outerEnd starts eastKind)
    (fun j side b => proj.flattened_start_free outerEnd starts eastKind startAt j side false b) startAt

private def adjustedCutWeight (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    (face : Bool) (j : Nat) : Int :=
  if bound : j < middleLength then adjustedWeight middle word face ⟨j,bound⟩ else 0

private theorem turn_weight_zero (j : Fin middleLength)
    (turn : (word (middle.junction j)).switchWalls = false) :
    signedRay (word (middle.junction j)) = 0 := by
  cases kind : word (middle.junction j) <;> simp [kind,Junction.switchWalls] at turn <;> rfl

private theorem adjusted_of_ray (face : Bool) (j : Fin middleLength)
    (ray : (word (middle.junction j)).switchWalls = true)
    (aligned : tunnelPhase false (middle.letters word) j.castSucc = decide (j.val%2=1)) :
    adjustedWeight middle word face j = signedRay (word (middle.junction j)) := by
  simp only [adjustedWeight, ray, aligned, ite_true]

private theorem adjusted_turn_pair_cancel
    (face : Bool) {i j : Fin middleLength} (next : i.val+1 = j.val)
    (turn : (word (middle.junction i)).switchWalls = false)
    (same : word (middle.junction j) = word (middle.junction i)) :
    adjustedWeight middle word face i + adjustedWeight middle word face j = 0 := by
  have tags : tunnelPhase false (middle.letters word) j.castSucc =
      tunnelPhase false (middle.letters word) i.castSucc := by
    rw [show j.castSucc = i.succ from Fin.ext next.symm]
    simp [tunnelPhase_succ, letters, turn]
  have parity : decide (j.val%2=1) = !decide (i.val%2=1) := by
    by_cases odd : i.val%2=1 <;> simp [odd, show j.val%2=1 ↔ i.val%2≠1 by omega]
  simp only [adjustedWeight, same, turn, Bool.false_eq_true, ite_false, tags, parity]
  generalize decide (tunnelPhase false (middle.letters word) i.castSucc =
    (if word (middle.junction i) = .east then false else true)) = rise
  cases face <;> cases decide (i.val%2=1) <;> cases rise <;> decide

private theorem adjustedPrefixWeight_difference (pairs : TurnsInPairs middle word) (face : Bool) (p : Fin (middleLength+1)) :
    adjustedPrefixWeight middle word face p.val - prefixWeight (middle.letters word) p.val =
      if tunnelPhase false (middle.letters word) p = decide (p.val%2=1) then 0
      else adjustedCutWeight middle word face (p.val-1) := by
  induction p using Fin.induction with
  | zero => simp [adjustedPrefixWeight, prefixWeight]
  | succ j ih =>
    have alignStep := aligned_phase_succ (word := word) (middle := middle) j
    have readPath : adjustedPrefixWeight middle word face j.succ.val =
        adjustedPrefixWeight middle word face j.castSucc.val + adjustedWeight middle word face j := by
      simp only [Fin.val_succ, Fin.val_castSucc, adjustedPrefixWeight, Finset.sum_range_succ,
        dite_eq_left j.isLt]
    have readRepacked : prefixWeight (middle.letters word) j.succ.val =
        prefixWeight (middle.letters word) j.castSucc.val + signedRay (word (middle.junction j)) := by
      simp only [Fin.val_succ, Fin.val_castSucc, prefixWeight, Finset.sum_range_succ,
        cutWeight, dite_eq_left j.isLt, letters, Function.comp_apply]
    rw [readPath, readRepacked]
    by_cases aligned : tunnelPhase false (middle.letters word) j.castSucc = decide (j.val%2=1)
    · rw [Fin.val_castSucc, ite_eq_left aligned] at ih
      cases ray : (word (middle.junction j)).switchWalls
      · have next : tunnelPhase false (middle.letters word) j.succ ≠ decide (j.succ.val%2=1) := by
          simpa [aligned, ray] using alignStep
        rw [ite_eq_right next, turn_weight_zero j ray]
        simp only [Fin.val_succ, Nat.add_sub_cancel, adjustedCutWeight, dite_eq_left j.isLt]
        change adjustedPrefixWeight middle word face j.val + adjustedWeight middle word face j -
          (prefixWeight (middle.letters word) j.val + 0) = adjustedWeight middle word face j
        omega
      · have next : tunnelPhase false (middle.letters word) j.succ = decide (j.succ.val%2=1) := by
          simpa [aligned, ray] using alignStep.symm
        rw [ite_eq_left next, adjusted_of_ray face j ray aligned, Fin.val_castSucc]
        omega
    · obtain ⟨i, previous, turn, same⟩ := pairs j aligned
      have ray : (word (middle.junction j)).switchWalls = false := same.symm ▸ turn
      have next : tunnelPhase false (middle.letters word) j.succ = decide (j.succ.val%2=1) := by
        simpa [aligned, ray] using alignStep.symm

      have cancel := adjusted_turn_pair_cancel face previous turn same
      simp only [Fin.val_castSucc] at ih
      rw [ite_eq_right aligned, show j.val-1 = i.val by omega, adjustedCutWeight, dite_eq_left i.isLt] at ih
      change adjustedPrefixWeight middle word face j.val - prefixWeight (middle.letters word) j.val =
        adjustedWeight middle word face i at ih
      rw [ite_eq_left next, turn_weight_zero j ray, Fin.val_castSucc]
      omega

/-- Equal turn pairs cancel in the adjusted prefix before every first
crossing, leaving the signed contribution of the original rays. -/
theorem FirstCrossing.prefix_balance_of_turn_pairs {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (pairs : TurnsInPairs middle word)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) (startAt : proj.host 0 = Fin.last length) :
    prefixWeight (middle.letters word) c.cut.val = signedSuffix outer word i.succ := by
  have adjusted := FirstCrossing.adjusted_prefix_balance proj c outerRays outerEnd starts eastKind startAt
  have aligned := aligned_of_ray pairs c.cut (FirstCrossing.is_ray proj c outerRays)
  have difference := adjustedPrefixWeight_difference pairs
    (tunnelPhase first word (middle.gap 0)) c.cut.castSucc
  simp only [Fin.val_castSucc, aligned, ite_true] at difference
  omega

/-- At a first crossing the adjusted compass sign is the sign of the
outer ray. The crossing itself always occurs at a middle ray. -/
theorem FirstCrossing.adjusted_label {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) :
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) c.cut =
      signedRay (word (outer.junction i)) := by
  exact (proj.adjusted_crossing_weights (by omega) (phase_after_east outerEnd starts eastKind) outerRays
    i c.cut (FirstCrossing.is_ray proj c outerRays) c.side true c.source c.target).1

/-- The compass label read at a first crossing equals the outer ray's label. -/
theorem FirstCrossing.label_of_turn_pairs {i : Fin length} (c : proj.FirstCrossing i)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (pairs : TurnsInPairs middle word)
    {east : Fin n} (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (eastKind : word east = .east) :
    word (outer.junction i) = word (middle.junction c.cut) := by
  have right := FirstCrossing.is_ray proj c outerRays
  have same := (FirstCrossing.adjusted_label proj c outerRays outerEnd starts eastKind).symm
  simp only [adjustedWeight, right, ite_true, aligned_of_ray pairs c.cut right] at same
  have left := outerRays i
  generalize word (outer.junction i) = a at left same ⊢
  generalize word (middle.junction c.cut) = b at right same ⊢
  cases a <;> cases b <;> simp only [Junction.switchWalls, Bool.false_eq_true] at left right <;>
    first | rfl | (have impossible : (1 : Int) = -1 := same; omega) | (have impossible : (-1 : Int) = 1 := same; omega)


/-- An outer run matches actual middle rays, in reverse run order, with
the phase-adjusted label and prefix balance at each matched cut. -/
def AdjustedRayMatch (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (first : Bool) (word : Fin n → Junction) : Prop :=
  ∃ cuts : Fin length ↪o Fin middleLength, ∀ i,
    (word (middle.junction (cuts i))).switchWalls = true ∧
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) (cuts i) =
      signedRay (word (outer.junction i.rev)) ∧
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) (cuts i).val =
      signedSuffix outer word i.rev.succ

/-- Any adjusted match uses a distinct actual ray for every outer cut. -/
theorem AdjustedRayMatch.outer_length_le_ray_count
    (hit : AdjustedRayMatch outer middle first word) :
    length ≤ (Finset.univ.filter fun j : Fin middleLength => (word (middle.junction j)).switchWalls).card := by
  obtain ⟨cuts, readCuts⟩ := hit
  let allowed := Finset.univ.filter fun j : Fin middleLength => (word (middle.junction j)).switchWalls
  have embed : Fin length ↪ allowed := ⟨fun i => ⟨cuts i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(readCuts i).1⟩⟩,
    fun _ _ eq => cuts.injective (congrArg Subtype.val eq)⟩
  simpa only [Fintype.card_fin, Fintype.card_coe, allowed] using Fintype.card_le_of_injective _ embed.injective

private theorem phase_takePrefix (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    {k : Nat} (within : k ≤ middleLength) (p : Fin (k+1)) :
      tunnelPhase false ((middle.takePrefix k within).letters word) p =
        tunnelPhase false (middle.letters word) (p.castLE (Nat.succ_le_succ within)) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [show i.succ.castLE (Nat.succ_le_succ within) = (i.castLE within).succ from rfl,
      tunnelPhase_succ, tunnelPhase_succ, ih]
    rfl

private theorem adjustedWeights_takePrefix (middle : JunctionInterval n middleLength) (word : Fin n → Junction)
    {k : Nat} (within : k ≤ middleLength) (face : Bool) (j : Fin k) :
    adjustedWeight (middle.takePrefix k within) word face j =
      adjustedWeight middle word face (j.castLE within) := by
  unfold adjustedWeight
  rw [phase_takePrefix middle word within]
  rfl

/-- Without restricting the middle turns, reaching the far end of the
host run supplies a whole-run match against the adjusted weights. -/
theorem adjusted_match_of_reaches_far_end
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    {east : Fin n} (outerEnd : outer.start+length = east.val)
    (starts : middle.start = east.val+1) (eastKind : word east = .east)
    (reaches : outer.ReachesFarEnd middle layout) :
    AdjustedRayMatch outer middle first word := by
  obtain ⟨k, within, proj, startAt, endAt⟩ := reaches
  let hit (i : Fin length) : proj.FirstCrossing i.rev :=
    proj.firstCrossing startAt endAt i.rev
  let cut (i : Fin length) := (hit i).cut.castLE within
  have increasing : StrictMono cut :=
    fun _ _ h => FirstCrossing.order proj (hit _) (hit _) (Fin.rev_lt_rev.mpr h)
  refine ⟨OrderEmbedding.ofStrictMono cut increasing, fun i => ?_⟩
  change (word (middle.junction (cut i))).switchWalls = true ∧
    adjustedWeight middle word (tunnelPhase first word (middle.gap 0)) (cut i) =
      signedRay (word (outer.junction i.rev)) ∧
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) (cut i).val =
      signedSuffix outer word i.rev.succ
  refine ⟨FirstCrossing.is_ray proj (hit i) outerRays, ?_, ?_⟩
  · rw [← adjustedWeights_takePrefix middle word within]
    exact FirstCrossing.adjusted_label proj (hit i) outerRays outerEnd starts eastKind
  · have levels := FirstCrossing.adjusted_prefix_balance proj (hit i) outerRays outerEnd starts eastKind startAt
    rw [← levels]
    unfold adjustedPrefixWeight
    apply Finset.sum_congr rfl
    intro j hj
    have lt := (Finset.mem_range.mp hj).trans (hit i).cut.isLt
    simp only [dite_eq_left lt, dite_eq_left (lt.trans_le within), adjustedWeights_takePrefix]
    rfl

private theorem read_ray_weight (r : Ray) : signedRay r.junction = r.turn := by cases r <;> rfl

/-- On a ray run, the signed weight of a suffix is its ray balance. -/
theorem signedSuffix_eq_balance_drop {rays : List Ray} (run : JunctionInterval n rays.length)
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

private theorem prefixWeight_eq_balance_at_ray {m : Nat} {rays : List Ray} {letters : Fin m → Junction}
    (cuts : Fin rays.length ↪o Fin m)
    (reads : ∀ i, letters (cuts i) = (rays.get i).junction)
    (onto : ∀ j, (letters j).switchWalls = true → ∃ i, cuts i = j)
    (i : Fin rays.length) :
    prefixWeight letters (cuts i).val = balance (rays.take i.val) := by
  have bound : (rays.take i.val).length = i.val := by simp [List.length_take]
  conv_rhs => rw [ray_balance_sum, ← List.ofFn_get (rays.take i.val), List.map_ofFn, List.sum_ofFn]
  rw [prefixWeight, ← Fin.sum_univ_eq_sum_range (cutWeight letters)]
  let kept : Finset (Fin (cuts i).val) :=
    Finset.univ.filter fun j => (letters (j.castLE (cuts i).isLt.le)).switchWalls
  have removeTurns : ∑ j : Fin (cuts i).val, cutWeight letters j.val =
      ∑ j ∈ kept, cutWeight letters j.val := by
    symm
    apply Finset.sum_filter_of_ne
    intro j _ nonzero
    have eq : cutWeight letters j.val = signedRay (letters (j.castLE (cuts i).isLt.le)) := by
      simp only [cutWeight, dite_eq_left (j.isLt.trans (cuts i).isLt)]
      rfl
    rw [eq] at nonzero
    generalize letters (j.castLE (cuts i).isLt.le) = l at nonzero ⊢
    cases l <;> simp_all [Junction.switchWalls, signedRay, GluingCandidate.toRay]
  rw [removeTurns]
  let lift (j : Fin (rays.take i.val).length) := j.castLE (by omega : (rays.take i.val).length ≤ rays.length)
  let embed (j : Fin (rays.take i.val).length) : Fin (cuts i).val :=
    ⟨(cuts (lift j)).val, by
      apply cuts.strictMono
      change j.val < i.val
      exact j.isLt.trans_le bound.le⟩
  symm
  refine Finset.sum_bij (fun j _ => embed j) ?_ ?_ ?_ ?_
  · intro j _
    have read := reads (j.castLE (by omega : (rays.take i.val).length ≤ rays.length))
    simp only [kept, embed, lift, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castLE_mk, read,
      ray_junction_switch]
  · intro j _ k _ same
    apply Fin.ext
    have eq : cuts (j.castLE (by omega : (rays.take i.val).length ≤ rays.length)) =
        cuts (k.castLE (by omega : (rays.take i.val).length ≤ rays.length)) :=
      Fin.ext (congrArg (fun z : Fin (cuts i).val => z.val) same)
    exact congrArg (fun z : Fin rays.length => z.val) (cuts.injective eq)
  · intro j h
    obtain ⟨k, eq⟩ := onto (j.castLE (cuts i).isLt.le) (Finset.mem_filter.mp h).2
    have low : k < i := cuts.lt_iff_lt.mp (eq.symm ▸ j.isLt)
    refine ⟨⟨k.val, by rw [bound]; exact low⟩, Finset.mem_univ _, Fin.ext ?_⟩
    exact congrArg (fun z : Fin m => z.val) eq
  · intro j _
    have read := reads (j.castLE (by omega : (rays.take i.val).length ≤ rays.length))
    simp only [Function.comp_apply, embed, lift, cutWeight, dite_eq_left (cuts _).isLt, read, read_ray_weight,
      List.get_eq_getElem, List.getElem_take, Fin.val_castLE]

private theorem turnsInPairs_takePrefix (pairs : TurnsInPairs middle word) {k : Nat} (within : k ≤ middleLength) :
    TurnsInPairs (middle.takePrefix k within) word := by
  intro j mismatch
  have phase := phase_takePrefix middle word within j.castSucc
  have bigMismatch : tunnelPhase false (middle.letters word) (j.castLE within).castSucc ≠ decide (j.val%2=1) :=
    phase ▸ mismatch
  obtain ⟨i, previous, turn, same⟩ := pairs (j.castLE within) bigMismatch
  refine ⟨⟨i.val, by have := j.isLt; simp only [Fin.val_castLE] at previous; omega⟩, previous, turn, same⟩

/-- A projection to the far end matches the outer rays, in reverse order,
against the rays of the middle path with its paired turns omitted. -/
theorem arrangable_of_reaches_far_end_of_turn_pairs {leftLetters middleRays : List Ray}
    (outer : JunctionInterval n leftLetters.length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (leftLetters.get j).junction)
    (cuts : Fin middleRays.length ↪o Fin middleLength)
    (reads : ∀ i, word (middle.junction (cuts i)) = (middleRays.get i).junction)
    (onto : ∀ j, (word (middle.junction j)).switchWalls = true → ∃ i, cuts i = j)
    (pairs : TurnsInPairs middle word)
    {east : Fin n} (outerEnd : outer.start+leftLetters.length = east.val)
    (starts : middle.start = east.val+1) (eastKind : word east = .east)
    (reaches : outer.ReachesFarEnd middle layout) :
    Arrangable 0 (balance middleRays-balance leftLetters.reverse) leftLetters.reverse middleRays := by
  obtain ⟨k, within, proj, startAt, endAt⟩ := reaches
  have outerRays (j : Fin leftLetters.length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    exact ray_junction_switch _
  have prefixPairs := turnsInPairs_takePrefix pairs within
  let readOuter (i : Fin leftLetters.reverse.length) : Fin leftLetters.length :=
    (Fin.cast List.length_reverse i).rev
  let firstHit (i : Fin leftLetters.reverse.length) : proj.FirstCrossing (readOuter i) :=
    proj.firstCrossing startAt endAt (readOuter i)
  have includes (i : Fin leftLetters.reverse.length) :
      ∃ j, cuts j = (firstHit i).cut.castLE within :=
    onto _ (FirstCrossing.is_ray proj (firstHit i) outerRays)
  choose matched atCut using includes
  have increasing : StrictMono matched := by
    intro i j h
    apply cuts.lt_iff_lt.mp
    rw [atCut, atCut]
    have order : readOuter j < readOuter i := Fin.rev_lt_rev.mpr h
    exact FirstCrossing.order proj (firstHit i) (firstHit j) order
  let matchIndex := OrderEmbedding.ofStrictMono matched increasing
  apply arrangable_of_equal_prefix_balances matchIndex
  · intro i
    have ray := FirstCrossing.label_of_turn_pairs proj (firstHit i) outerRays prefixPairs outerEnd starts eastKind
    change word (outer.junction (readOuter i)) = word (middle.junction ((firstHit i).cut.castLE within)) at ray
    rw [outerReads, ← atCut i, reads] at ray
    change leftLetters.reverse.get i = middleRays.get (matched i)
    simpa only [List.get_eq_getElem, List.getElem_reverse, readOuter, Fin.val_rev, Fin.val_cast, Nat.sub_sub, Nat.add_comm 1]
      using ray_junction_injective ray
  · intro i
    have levels := FirstCrossing.prefix_balance_of_turn_pairs proj (firstHit i) outerRays prefixPairs
      outerEnd starts eastKind startAt
    have samePrefix :
        prefixWeight ((middle.takePrefix k within).letters word) (firstHit i).cut.val =
          prefixWeight (middle.letters word) (cuts (matched i)).val := by
      rw [atCut]
      apply Finset.sum_congr rfl
      intro j hj
      have h := (Finset.mem_range.mp hj).trans (firstHit i).cut.isLt
      simp only [cutWeight, dite_eq_left h, dite_eq_left (h.trans_le within)]
      rfl
    rw [samePrefix, prefixWeight_eq_balance_at_ray (letters := middle.letters word) cuts reads onto,
      signedSuffix_eq_balance_drop outer outerReads] at levels
    have cutAt : (readOuter i).succ.val = leftLetters.length-i.val := by
      have bound : i.val < leftLetters.length := by simpa only [List.length_reverse] using i.isLt
      simp only [readOuter, Fin.val_succ, Fin.val_rev, Fin.val_cast]
      omega
    change balance (leftLetters.reverse.take i.val) = balance (middleRays.take (matched i).val)
    rw [List.take_reverse, balance_reverse]
    simpa only [cutAt] using levels.symm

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
  apply arrangable_of_reaches_far_end_of_turn_pairs outer middle layout outerReads
    ((OrderIso.refl _).toOrderEmbedding) middleReads (fun j _ => ⟨j,rfl⟩) _ outerEnd starts eastKind reaches
  apply turnsInPairs_of_rays
  intro j
  rw [middleReads]
  exact ray_junction_switch _


/-- A projection through a ray run in the same traversal direction
reads the anchored labels and prefix balances of its first crossings. -/
theorem forward_projection_match {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (readOuter : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (readMiddle : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (sameStart : outer.start % 2 = middle.start % 2)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    {k : Nat} {within : k ≤ middleRays.length} (proj : outer.RayProjection (middle.takePrefix k within) layout)
    (start : proj.host 0 = 0) (finish : proj.host (Fin.last k) = Fin.last outerRays.length)
    (exposed : proj.StartWallExposedAt 0) :
    ∃ matching : Fin outerRays.length ↪o Fin middleRays.length,
      (∀ i, matching i = (proj.forwardCrossing start finish i).cut.castLE within) ∧
      (∀ i, outerRays.get i = middleRays.get (matching i)) ∧
      (∀ i, balance (outerRays.take i.val) = balance (middleRays.take (matching i).val)) := by
  let run := middle.takePrefix k within
  have aRays (j : Fin outerRays.length) : (word (outer.junction j)).switchWalls = true :=
    (readOuter j).symm ▸ ray_junction_switch (outerRays.get j)
  have bRays (j : Fin k) : (word (run.junction j)).switchWalls = true :=
    (readMiddle (j.castLE within)).symm ▸ ray_junction_switch (middleRays.get (j.castLE within))
  let hit (i : Fin outerRays.length) := proj.forwardCrossing start finish i
  let matching : Fin outerRays.length ↪o Fin middleRays.length :=
    OrderEmbedding.ofStrictMono (fun i => (hit i).cut.castLE within)
      (fun _ _ before => ForwardCrossing.order proj _ _ before)
  refine ⟨matching,fun _ => rfl,?_,?_⟩
  · intro i
    let c := hit i
    have same := forward_phase_at_crossing (first := first) (middle := run) aRays phase sameStart c.side
    have ⟨weight,_⟩ := proj.crossing_weights_of_equal_phase aRays i c.cut (bRays c.cut)
      same false c.source c.target
    have picks := aligned_of_ray (turnsInPairs_of_rays (middle := run) bRays) c.cut (bRays c.cut)
    have read : adjustedWeight run word (tunnelPhase first word (run.gap 0)) c.cut =
        signedRay (word (run.junction c.cut)) := by
      unfold adjustedWeight
      rw [ite_eq_left (bRays c.cut),ite_eq_left picks]
    change adjustedWeight run word (tunnelPhase first word (run.gap 0)) c.cut =
      signedRay (word (outer.junction i)) at weight
    rw [read] at weight
    change signedRay (word (middle.junction (matching i))) = signedRay (word (outer.junction i)) at weight
    rw [readOuter,readMiddle] at weight
    generalize outerRays.get i = p at weight ⊢
    generalize middleRays.get (matching i) = q at weight ⊢
    cases p <;> cases q <;> simp [Ray.junction,signedRay,GluingCandidate.toRay,Ray.turn] at weight ⊢
  · intro i
    let c := hit i
    have packed := ForwardCrossing.packed_prefix_balance proj c aRays sameStart start exposed
      (tunnelPhase first word (run.gap 0))
    have actual := proj.forward_prefix_correction aRays bRays phase sameStart start c.cut.castSucc
    change prefixWeight (run.letters word) c.cut.castSucc.val -
      proj.pathPrefixWeight (tunnelPhase first word (run.gap 0)) c.cut.castSucc.val =
      forwardCorrection outer word (tunnelPhase first word (run.gap 0)) (proj.host c.cut.castSucc) at actual
    rw [c.source,Fin.val_castSucc,packed] at actual
    unfold forwardCorrection at actual
    have weight :
        prefixWeight (run.letters word) c.cut.val = prefixWeight (outer.letters word) i.val := by
      simp only [Fin.val_castSucc] at actual
      omega
    have through : prefixWeight (run.letters word) c.cut.val =
        prefixWeight (middle.letters word) (matching i).val := by
      change prefixWeight (run.letters word) c.cut.val = prefixWeight (middle.letters word) c.cut.val
      apply Finset.sum_congr rfl
      intro j hj
      have valid := (Finset.mem_range.mp hj).trans c.cut.isLt
      simp only [cutWeight,dite_eq_left valid,dite_eq_left (valid.trans_le within)]
      rfl
    rw [through] at weight
    have balance_at {letters : List Ray} (chunk : JunctionInterval n letters.length)
        (reads : ∀ j, word (chunk.junction j) = (letters.get j).junction) (j : Fin letters.length) :
        prefixWeight (chunk.letters word) j.val = balance (letters.take j.val) := by
      exact prefixWeight_eq_balance_at_ray ((OrderIso.refl _).toOrderEmbedding)
        reads (fun i _ => ⟨i,rfl⟩) j
    rw [balance_at outer readOuter, balance_at middle readMiddle] at weight
    exact weight.symm

/-- A projection through a ray run in the same traversal direction
reads the anchored labels and prefix balances of its first crossings. -/
theorem arrangable_of_forward_projection {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (readOuter : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (readMiddle : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (sameStart : outer.start % 2 = middle.start % 2)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    {k : Nat} {within : k ≤ middleRays.length} (proj : outer.RayProjection (middle.takePrefix k within) layout)
    (start : proj.host 0 = 0) (finish : proj.host (Fin.last k) = Fin.last outerRays.length)
    (exposed : StartWallExposed (middle.takePrefix k within) layout) :
    Arrangable 0 (balance middleRays - balance outerRays) outerRays middleRays := by
  obtain ⟨matching,_,labels,levels⟩ := forward_projection_match outer middle layout readOuter readMiddle
    sameStart phase proj start finish (fun j side _ _ b => exposed j side b)
  exact arrangable_of_equal_prefix_balances matching labels levels

/-- Both walls are exterior to a tunnel when their column is disjoint
from it or encloses it. -/
theorem _root_.MapFolding.TunnelWallOrder.wall_outside_of_disjoint_or_enclosing
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {column host : Fin (n+1)}
    (apart : let t := wallInterval layout.wallRank
      BelowTunnel (t column) (t host) ∨ BelowTunnel (t host) (t column) ∨
      InsideTunnel (t host) (t column)) (a : Bool) :
    (layout.wallRank (a,column)).val < (layout.wallRank (false,host)).val ∨
      (layout.wallRank (true,host)).val < (layout.wallRank (a,column)).val := by
  have ordered := layout.ordered column
  simp only [BelowTunnel,InsideTunnel,wallInterval] at apart
  rcases apart with below | above | enclosed <;> cases a <;> omega

private theorem flattened_finish_free_at_exterior_end {exit : Fin n}
    (middleEnd : middle.start+middleLength = exit.val)
    (exitPage : (outer.start+length)%2 = exit.val%2)
    (finish : proj.host (Fin.last middleLength) = Fin.last length)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last length))).val < (layout.wallRank (a,exit.succ)).val)
    (j : Fin middleLength) (page : j.val%2 = middleLength%2) (b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.pathRank (Fin.last middleLength)) := by
  let e := link (middle.letters word) j b
  let p := pathWall middle word (Fin.last middleLength)
  let cut := middle.junction j
  have onPage : cut.val%2 = exit.val%2 := by
    change (middle.start+j.val)%2 = _
    omega
  have together := proj.last_host_iff (exitPage.trans onPage.symm)
  by_cases atLast : proj.host j.castSucc = Fin.last length
  · have next := together.mp atLast
    have left : proj.host e.1.2 = proj.host p.2 := atLast.trans finish.symm
    have right : proj.host e.2.2 = proj.host p.2 := next.trans finish.symm
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord p)
    rw [BetweenWalls,proj.flattenedCoord_lt_iff_of_same_host (a := e.1) (b := p) left,
      proj.flattenedCoord_lt_iff_of_same_host (a := e.2) (b := p) right,
      proj.flattenedCoord_lt_iff_of_same_host (a := p) (b := e.1) left.symm,
      proj.flattenedCoord_lt_iff_of_same_host (a := p) (b := e.2) right.symm]
    change ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
      (layout.wallRank (middle.wall e.2)).val (layout.wallRank (middle.wall p)).val
    have differs : cut ≠ exit := by
      intro eq
      have same := congrArg Fin.val eq
      change middle.start+j.val = exit.val at same
      have := j.isLt
      omega
    have equiv := layout.same_side_link_between differs onPage b p.1
    have pathGap : middle.gap (Fin.last middleLength) = exit.castSucc := Fin.ext middleEnd
    have wallLeft : middle.wall e.1 = (b,cut.castSucc) := by simp [e,link,wall,cut,middle.gap_castSucc]
    have wallRight : middle.wall e.2 = (b ^^ (word cut).switchWalls,cut.succ) := by
      simp [e,link,wall,cut,middle.gap_succ,letters]
    have pathEnd : middle.wall p = (p.1,exit.castSucc) := congrArg (Prod.mk p.1) pathGap
    have lo := proj.wall_in_host e.1
    have hi := proj.wall_in_host e.2
    change (layout.wallRank (false,outer.gap (proj.host j.castSucc))).val <
        (layout.wallRank (middle.wall e.1)).val ∧
      (layout.wallRank (middle.wall e.1)).val < (layout.wallRank (true,outer.gap (proj.host j.castSucc))).val at lo
    change (layout.wallRank (false,outer.gap (proj.host j.succ))).val <
        (layout.wallRank (middle.wall e.2)).val ∧
      (layout.wallRank (middle.wall e.2)).val < (layout.wallRank (true,outer.gap (proj.host j.succ))).val at hi
    rw [atLast,wallLeft] at lo
    rw [next,wallRight] at hi
    rw [wallLeft,wallRight,pathEnd]
    simp only [link] at equiv
    rw [equiv]
    have exterior := outside (p.1 ^^ (word exit).switchWalls)
    unfold BetweenWalls
    rcases exterior with below | above <;> omega
  · have next : proj.host j.succ ≠ Fin.last length := fun eq => atLast (together.mpr eq)
    have left : proj.host e.1.2 < proj.host p.2 := finish.symm ▸ lt_of_le_of_ne (Fin.le_last _) atLast
    have right : proj.host e.2.2 < proj.host p.2 := finish.symm ▸ lt_of_le_of_ne (Fin.le_last _) next
    have lo := proj.flattenedCoord_lt_of_host_lt (a := e.1) (b := p) left
    have hi := proj.flattenedCoord_lt_of_host_lt (a := e.2) (b := p) right
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord p)
    unfold BetweenWalls
    omega

private theorem prefixWeight_eq_balance_take_of_ray_run {rays : List Ray}
    (run : JunctionInterval n rays.length)
    (reads : ∀ i, word (run.junction i) = (rays.get i).junction) {k : Nat} (within : k ≤ rays.length) :
    prefixWeight (run.letters word) k = balance (rays.take k) := by
  have size : (rays.take k).length = k := by simp [within]
  conv_rhs => rw [ray_balance_sum, ← List.ofFn_get (rays.take k), List.map_ofFn, List.sum_ofFn]
  calc
    _ = ∑ j : Fin (rays.take k).length, cutWeight (run.letters word) j.val := by
      rw [prefixWeight,← Fin.sum_univ_eq_sum_range,size]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have valid : j.val < rays.length := j.isLt.trans_le (List.length_take_le' k rays)
      simp only [Function.comp_apply,cutWeight,dite_eq_left valid,letters,reads,read_ray_weight,
        List.get_eq_getElem,List.getElem_take]

/-- A first crossing through a ray prefix preserves its compass label
and the preceding signed balance. -/
theorem FirstCrossing.read_ray_prefix {leftLetters middleLetters : List Ray}
    {outer : JunctionInterval n leftLetters.length} {middle : JunctionInterval n middleLetters.length}
    (layout : TunnelWallOrder first word) {k : Nat} {within : k ≤ middleLetters.length}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    {i : Fin leftLetters.length} (hit : route.FirstCrossing i)
    (outerReads : ∀ j, word (outer.junction j) = (leftLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    {east : Fin n} (outerEnd : outer.start+leftLetters.length = east.val)
    (starts : middle.start = east.val+1) (eastKind : word east = .east)
    (start : route.host 0 = Fin.last leftLetters.length) :
    middleLetters.get (hit.cut.castLE within) = leftLetters.get i ∧
      balance (middleLetters.take hit.cut.val) = balance (leftLetters.drop i.succ.val) := by
  have outerRays (j : Fin leftLetters.length) : (word (outer.junction j)).switchWalls = true :=
    (outerReads j).symm ▸ ray_junction_switch _
  have rays (j : Fin k) : (word ((middle.takePrefix k within).junction j)).switchWalls = true :=
    (middleReads (j.castLE within)).symm ▸ ray_junction_switch _
  have pairs := turnsInPairs_of_rays rays
  have label := hit.label_of_turn_pairs route outerRays pairs outerEnd starts eastKind
  change word (outer.junction i) = word (middle.junction (hit.cut.castLE within)) at label
  rw [outerReads,middleReads] at label
  have levels := hit.prefix_balance_of_turn_pairs route outerRays pairs outerEnd starts eastKind start
  have sum : prefixWeight ((middle.takePrefix k within).letters word) hit.cut.val =
      prefixWeight (middle.letters word) hit.cut.val := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := (Finset.mem_range.mp hj).trans hit.cut.isLt
    simp only [cutWeight,dite_eq_left bound,dite_eq_left (bound.trans_le within)]
    rfl
  rw [sum,prefixWeight_eq_balance_take_of_ray_run middle middleReads (hit.cut.isLt.le.trans within),
    signedSuffix_eq_balance_drop outer outerReads] at levels
  exact ⟨ray_junction_injective label.symm,levels⟩

/-- A forward projection preserves the balance through its far end when
the next junction connects to exterior walls on the opposite page from the
last host boundary. -/
theorem balance_take_of_forward_projection_at_exterior_end {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (readOuter : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (readMiddle : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (sameStart : outer.start % 2 = middle.start % 2)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    {k : Nat} {within : k ≤ middleRays.length} (route : outer.RayProjection (middle.takePrefix k within) layout)
    (start : route.host 0 = 0) (finish : route.host (Fin.last k) = Fin.last outerRays.length)
    (exposed : route.StartWallExposedAt 0) {exit : Fin n}
    (middleEnd : middle.start+k = exit.val) (exitPage : (outer.start+outerRays.length)%2 = exit.val%2)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last outerRays.length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last outerRays.length))).val <
        (layout.wallRank (a,exit.succ)).val) :
    balance (middleRays.take k) = balance outerRays := by
  let run := middle.takePrefix k within
  let face := tunnelPhase first word (middle.gap 0)
  have aRays (j : Fin outerRays.length) : (word (outer.junction j)).switchWalls = true :=
    (readOuter j).symm ▸ ray_junction_switch (outerRays.get j)
  have bRays (j : Fin k) : (word (run.junction j)).switchWalls = true :=
    (readMiddle (j.castLE within)).symm ▸ ray_junction_switch (middleRays.get (j.castLE within))
  have parity : (Fin.last k).val % 2 = (route.host (Fin.last k)).val % 2 := by
    simp only [finish,Fin.val_last]
    omega
  have packed := route.packed_forward_prefix_balance (Fin.last k) aRays sameStart start exposed face parity
    (fun j _ => route.flattened_finish_free_at_exterior_end middleEnd exitPage finish outside j)
  have actual := route.forward_prefix_correction aRays bRays phase sameStart start (Fin.last k)
  change prefixWeight (run.letters word) k - route.pathPrefixWeight face k =
    forwardCorrection outer word face (route.host (Fin.last k)) at actual
  simp only [Fin.val_last] at packed
  rw [packed,finish,forwardCorrection,Fin.val_last] at actual
  have samePrefix : prefixWeight (run.letters word) k = prefixWeight (middle.letters word) k := by
    apply Finset.sum_congr rfl
    intro j mem
    have lt := Finset.mem_range.mp mem
    simp only [cutWeight,dite_eq_left lt,dite_eq_left (lt.trans_le within)]
    rfl
  rw [samePrefix,prefixWeight_eq_balance_take_of_ray_run middle readMiddle within,
    prefixWeight_eq_balance_take_of_ray_run outer readOuter le_rfl,List.take_length] at actual
  omega

/-- A forward projection preserves the balance through a ray exit whose
successor tunnel is disjoint from the last host. -/
theorem balance_take_of_forward_projection_at_exit {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (readOuter : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (readMiddle : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (sameStart : outer.start % 2 = middle.start % 2)
    (phase : tunnelPhase first word (outer.gap 0) = tunnelPhase first word (middle.gap 0))
    {k : Nat} {within : k ≤ middleRays.length} (route : outer.RayProjection (middle.takePrefix k within) layout)
    (start : route.host 0 = 0) (finish : route.host (Fin.last k) = Fin.last outerRays.length)
    (exposed : route.StartWallExposedAt 0) {exit : Fin n}
    (middleEnd : middle.start+k = exit.val) (exitPage : (outer.start+outerRays.length)%2 = exit.val%2)
    (apart : BelowTunnel (wallInterval layout.wallRank exit.succ)
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))) ∨
      BelowTunnel (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length)))
        (wallInterval layout.wallRank exit.succ)) :
    balance (middleRays.take k) = balance outerRays :=
  balance_take_of_forward_projection_at_exterior_end outer middle layout readOuter readMiddle sameStart phase
    route start finish exposed middleEnd exitPage
    (layout.wall_outside_of_disjoint_or_enclosing (apart.imp id Or.inl))

/-- The exposed start of a backward projection stays exposed after
sorting the host tunnels by their indices. -/
private theorem flattened_backward_start_free
    (startSide : middle.start%2 = (outer.start+length+1)%2) (start : proj.host 0 = Fin.last length)
    (exposed : proj.StartWallExposedAt (Fin.last length)) (j : Fin middleLength) (page : j.val%2=1)
    (b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (false,0)) := by
  let e := link (middle.letters word) j b
  have side : (outer.start+length)%2 = (middle.junction j).val%2 := by
    change (outer.start+length)%2 = (middle.start+j.val)%2
    omega
  have together := proj.last_host_iff side
  by_cases atLast : proj.host j.castSucc = Fin.last length
  · have next := together.mp atLast
    have left : proj.host e.1.2 = proj.host (0 : Fin (middleLength+1)) := atLast.trans start.symm
    have right : proj.host e.2.2 = proj.host (0 : Fin (middleLength+1)) := next.trans start.symm
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (false,0))
    rw [BetweenWalls,proj.flattenedCoord_lt_iff_of_same_host (a := e.1) (b := (false,0)) left,
      proj.flattenedCoord_lt_iff_of_same_host (a := e.2) (b := (false,0)) right,
      proj.flattenedCoord_lt_iff_of_same_host (a := (false,0)) (b := e.1) left.symm,
      proj.flattenedCoord_lt_iff_of_same_host (a := (false,0)) (b := e.2) right.symm]
    exact exposed j page atLast next b
  · have left : proj.host e.1.2 < proj.host (0 : Fin (middleLength+1)) := by
      rw [start]
      exact Fin.lt_last_iff_ne_last.mpr atLast
    have right : proj.host e.2.2 < proj.host (0 : Fin (middleLength+1)) := by
      rw [start]
      exact Fin.lt_last_iff_ne_last.mpr (fun h => atLast (together.mpr h))
    have lo := proj.flattenedCoord_lt_of_host_lt (a := e.1) (b := (false,0)) left
    have hi := proj.flattenedCoord_lt_of_host_lt (a := e.2) (b := (false,0)) right
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.flattenedCoord (false,0))
    rintro (⟨_,cross⟩ | ⟨_,cross⟩)
    · exact hi.not_gt cross
    · exact lo.not_gt cross

/-- A whole backward projection with its entry wall exposed matches
the outer rays against the adjusted weights of a path that can contain turns. -/
theorem adjusted_match_of_exposed_start
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (start : proj.host 0 = Fin.last length) (finish : proj.host (Fin.last middleLength) = 0)
    (exposed : proj.StartWallExposedAt (Fin.last length)) :
    AdjustedRayMatch outer middle first word := by
  let hit (i : Fin length) := proj.firstCrossing start finish i.rev
  let selected : Fin length ↪o Fin middleLength :=
    OrderEmbedding.ofStrictMono (fun i => (hit i).cut) (fun _ _ h =>
      FirstCrossing.order proj _ _ (Fin.rev_lt_rev.mpr h))
  refine ⟨selected,fun i => ?_⟩
  let c := hit i
  have ray := FirstCrossing.is_ray proj c outerRays
  exact ⟨ray,
    (proj.adjusted_crossing_weights startSide startPhase outerRays
      i.rev c.cut ray c.side true c.source c.target).1,
    FirstCrossing.adjusted_prefix_balance_from proj c outerRays startSide startPhase
      (proj.flattened_backward_start_free startSide start exposed) start⟩

/-- Reading a backward projection with an exposed entry matches the
reversed outer rays at the first passages through their boundaries. -/
theorem backward_projection_match {outerLetters middleLetters : List Ray}
    (outer : JunctionInterval n outerLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    (startSide : middle.start%2 = (outer.start+outerLetters.length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerLetters.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerLetters.length) (finish : route.host (Fin.last middleLetters.length) = 0)
    (exposed : route.StartWallExposedAt (Fin.last outerLetters.length)) :
    ∃ matching : Fin outerLetters.reverse.length ↪o Fin middleLetters.length,
      (∀ i, matching i = (route.firstCrossing start finish (i.cast List.length_reverse).rev).cut) ∧
      (∀ i, outerLetters.reverse.get i = middleLetters.get (matching i)) ∧
      (∀ i, balance (outerLetters.reverse.take i.val) = balance (middleLetters.take (matching i).val)) := by
  have outerRays (j : Fin outerLetters.length) : (word (outer.junction j)).switchWalls = true :=
    (outerReads j).symm ▸ ray_junction_switch _
  have middleRays (j : Fin middleLetters.length) : (word (middle.junction j)).switchWalls = true :=
    (middleReads j).symm ▸ ray_junction_switch _
  let read (i : Fin outerLetters.reverse.length) := (i.cast List.length_reverse).rev
  let hit (i : Fin outerLetters.reverse.length) := route.firstCrossing start finish (read i)
  let matching : Fin outerLetters.reverse.length ↪o Fin middleLetters.length :=
    OrderEmbedding.ofStrictMono (fun i => (hit i).cut) (fun _ _ before =>
      FirstCrossing.order route _ _ (Fin.rev_lt_rev.mpr before))
  refine ⟨matching,fun _ => rfl,?_,?_⟩
  · intro i
    let c := hit i
    have weight := (route.adjusted_crossing_weights startSide startPhase outerRays
      (read i) c.cut (middleRays c.cut) c.side true c.source c.target).1
    simp only [adjustedWeight,middleRays,ite_true,aligned_of_ray (turnsInPairs_of_rays middleRays) c.cut
      (middleRays c.cut)] at weight
    change signedRay (word (middle.junction (matching i))) = signedRay (word (outer.junction (read i))) at weight
    rw [outerReads,middleReads] at weight
    have same : outerLetters.get (read i) = middleLetters.get (matching i) := by
      rw [read_ray_weight,read_ray_weight] at weight
      generalize outerLetters.get (read i) = x at weight ⊢
      generalize middleLetters.get (matching i) = y at weight ⊢
      cases x <;> cases y <;> simp_all [Ray.turn]
    simpa only [List.get_eq_getElem,List.getElem_reverse,read,Fin.val_rev,Fin.val_cast,Nat.sub_sub,
      Nat.add_comm 1] using same
  · intro i
    let c := hit i
    have adjusted := FirstCrossing.adjusted_prefix_balance_from route c outerRays startSide startPhase
      (route.flattened_backward_start_free startSide start exposed) start
    have aligned := aligned_of_ray (turnsInPairs_of_rays middleRays) c.cut (middleRays c.cut)
    have difference := adjustedPrefixWeight_difference (turnsInPairs_of_rays middleRays)
      (tunnelPhase first word (middle.gap 0)) c.cut.castSucc
    simp only [Fin.val_castSucc,aligned,ite_true] at difference
    have actual : prefixWeight (middle.letters word) (matching i).val = signedSuffix outer word (read i).succ := by
      change prefixWeight (middle.letters word) c.cut.val = _
      omega
    have middlePrefix : prefixWeight (middle.letters word) (matching i).val =
        balance (middleLetters.take (matching i).val) :=
      prefixWeight_eq_balance_at_ray ((OrderIso.refl _).toOrderEmbedding)
        middleReads (fun j _ => ⟨j,rfl⟩) (matching i)
    rw [middlePrefix,signedSuffix_eq_balance_drop outer outerReads] at actual
    have cutAt : (read i).succ.val = outerLetters.length-i.val := by
      have bound : i.val < outerLetters.length := by simpa only [List.length_reverse] using i.isLt
      simp only [read,Fin.val_succ,Fin.val_rev,Fin.val_cast]
      omega
    rw [List.take_reverse,balance_reverse]
    simpa only [cutAt] using actual.symm

private theorem balance_of_backward_projection_of_flattened_exposure {outerLetters middleLetters : List Ray}
    (outer : JunctionInterval n outerLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    (marked : 0 < outerLetters.length)
    (startSide : middle.start%2 = (outer.start+outerLetters.length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerLetters.length)))
    (sameLengthParity : middleLetters.length%2 = outerLetters.length%2)
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerLetters.length) (finish : route.host (Fin.last middleLetters.length) = 0)
    (startFree : ∀ (j : Fin middleLetters.length), j.val%2 = 1 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (route.flattenedCoord e.1) (route.flattenedCoord e.2)
        (route.flattenedCoord (false,0)))
    (endFree : ∀ (j : Fin middleLetters.length), j.val%2 = middleLetters.length%2 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (route.flattenedCoord e.1) (route.flattenedCoord e.2)
        (route.pathRank (Fin.last middleLetters.length))) :
    balance middleLetters = balance outerLetters := by
  have outerRays (j : Fin outerLetters.length) : (word (outer.junction j)).switchWalls = true :=
    (outerReads j).symm ▸ ray_junction_switch _
  have middleRays (j : Fin middleLetters.length) : (word (middle.junction j)).switchWalls = true :=
    (middleReads j).symm ▸ ray_junction_switch _
  let face := tunnelPhase first word (middle.gap 0)
  let labels := List.ofFn fun j : Fin middleLetters.length => route.pathRay face j
  obtain ⟨order,compares⟩ := route.repacked_ray_prefix_order (Fin.last middleLetters.length) outerRays face
    (fun j _ page b => startFree j page b)
    (fun j _ page b => endFree j page b)
  change RayChain.Order middleLetters.length (RayChain.direction face labels) at order
  have flatBalance : balance labels = packedSuffix outerLetters.length face 0 := by
    have down : ¬ order.rank 0 < order.rank middleLetters.length := by
      rw [compares 0 (Nat.zero_le _),compares middleLetters.length le_rfl]
      apply Nat.not_lt_of_ge
      apply (route.flattenedCoord_lt_of_host_lt (a := pathWall middle word (Fin.last middleLetters.length))
        (b := pathWall middle word 0) ?_).le
      change route.host (Fin.last middleLetters.length) < route.host 0
      rw [start,finish]
      exact marked
    by_cases odd : middleLetters.length%2=1
    · have result {rs : List Ray} {m : Nat} (len : rs.length = m) (h : m%2=1)
          (o : RayChain.Order m (RayChain.direction face rs)) :
          balance rs = if face ^^ decide (o.rank 0 < o.rank m) then 1 else -1 := by
        subst m
        exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length h o
      have got := result List.length_ofFn odd order
      simpa [packedSuffix,← sameLengthParity,odd,down] using got
    · have even : labels.length%2=0 := by simp only [labels,List.length_ofFn]; omega
      have got := RayChain.balance_eq_zero_of_order_of_even_length (first := face) even
        (by simpa only [labels,List.length_ofFn] using order)
      simpa [packedSuffix,← sameLengthParity,odd] using got
  have flatRead : balance labels = route.pathPrefixWeight face middleLetters.length := by
    rw [ray_balance_sum,List.map_ofFn,List.sum_ofFn,pathPrefixWeight,
      ← Fin.sum_univ_eq_sum_range (route.pathCutWeight face)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply,pathCutWeight,dite_eq_left j.isLt]
  have actual : balance middleLetters = adjustedPrefixWeight middle word face middleLetters.length := by
    have equal : List.ofFn (fun j : Fin middleLetters.length => (middleLetters.get j).turn) =
        middleLetters.map Ray.turn := by
      change (List.ofFn (Ray.turn ∘ middleLetters.get)) = _
      rw [← List.map_ofFn,List.ofFn_get]
    rw [ray_balance_sum,← equal,List.sum_ofFn,adjustedPrefixWeight,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [dite_eq_left j.isLt,adjustedWeight,ite_true,
      aligned_of_ray (turnsInPairs_of_rays middleRays) j (middleRays j),middleReads j, read_ray_weight,ray_junction_switch]
  have correction := route.adjusted_prefix_correction startSide startPhase outerRays start
    (Fin.last middleLetters.length)
  have total : packedSuffix outerLetters.length face 0 - balance middleLetters =
      packedSuffix outerLetters.length face 0 - balance outerLetters := calc
    _ = route.pathPrefixWeight face middleLetters.length -
        adjustedPrefixWeight middle word face middleLetters.length := by
      rw [← flatBalance,flatRead,actual]
    _ = _ := by
      rw [Fin.val_last,finish,balanceCorrection,signedSuffix_eq_balance_drop outer outerReads,
        Fin.val_zero,List.drop_zero] at correction
      exact correction
  omega

/-- A complete backward projection with exposed ends preserves the
total signed balance of the ray run. -/
theorem balance_of_backward_projection {outerLetters middleLetters : List Ray}
    (outer : JunctionInterval n outerLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    (marked : 0 < outerLetters.length)
    (startSide : middle.start%2 = (outer.start+outerLetters.length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerLetters.length)))
    (sameLengthParity : middleLetters.length%2 = outerLetters.length%2)
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerLetters.length) (finish : route.host (Fin.last middleLetters.length) = 0)
    (exposed : route.StartWallExposedAt (Fin.last outerLetters.length))
    (endFree : ∀ (j : Fin middleLetters.length), j.val%2 = middleLetters.length%2 → ∀ b,
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (route.flattenedCoord e.1) (route.flattenedCoord e.2)
        (route.pathRank (Fin.last middleLetters.length))) :
    balance middleLetters = balance outerLetters :=
  balance_of_backward_projection_of_flattened_exposure outer middle layout outerReads middleReads
    marked startSide startPhase sameLengthParity route start finish
    (fun j page b => route.flattened_backward_start_free startSide start exposed j page b) endFree

/-- An exterior exit on the open page leaves the final packed wall
outside every earlier same-page link. -/
theorem flattened_finish_free_at_backward_exit
    {exit : Fin n} (middleEnd : middle.start+middleLength = exit.val)
    (exitPage : outer.start%2 ≠ exit.val%2)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val ≤
        (wallInterval layout.wallRank (outer.gap 0)).1 ∨
      (wallInterval layout.wallRank (outer.gap 0)).2 ≤ (layout.wallRank (a,exit.succ)).val)
    (finish : proj.host (Fin.last middleLength) = 0)
    (j : Fin middleLength) (page : j.val%2 = middleLength%2) (b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.pathRank (Fin.last middleLength)) := by
  let p := pathWall middle word (Fin.last middleLength)
  let e := link (middle.letters word) j b
  let cut := middle.junction j
  have sameSide : cut.val%2 = exit.val%2 := by change (middle.start+j.val)%2 = _; omega
  have together : proj.host j.castSucc = 0 ↔ proj.host j.succ = 0 := by
    rcases proj.follows j with same | ⟨i,side,ends | ends⟩
    · exact same ▸ Iff.rfl
    all_goals
      have noZero : i.castSucc ≠ 0 := by
        intro eq
        have zero := congrArg Fin.val eq
        change i.val = 0 at zero
        change (outer.start+i.val)%2 = cut.val%2 at side
        omega
      exact iff_of_false (by rw [ends.1]; first | exact noZero | exact Fin.succ_ne_zero _)
        (by rw [ends.2]; first | exact noZero | exact Fin.succ_ne_zero _)
  by_cases atZero : proj.host j.castSucc = 0
  · have next := together.mp atZero
    have left : proj.host e.1.2 = proj.host p.2 := atZero.trans finish.symm
    have right : proj.host e.2.2 = proj.host p.2 := next.trans finish.symm
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord p)
    rw [BetweenWalls,proj.flattenedCoord_lt_iff_of_same_host (a := e.1) (b := p) left,
      proj.flattenedCoord_lt_iff_of_same_host (a := e.2) (b := p) right,
      proj.flattenedCoord_lt_iff_of_same_host (a := p) (b := e.1) left.symm,
      proj.flattenedCoord_lt_iff_of_same_host (a := p) (b := e.2) right.symm]
    change ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
      (layout.wallRank (middle.wall e.2)).val (layout.wallRank (middle.wall p)).val
    have differs : cut ≠ exit := by
      intro eq
      have same := congrArg Fin.val eq
      change middle.start+j.val = exit.val at same
      have := j.isLt
      omega
    have clear := layout.same_side_link_between differs sameSide b p.1
    have pathGap : middle.gap (Fin.last middleLength) = exit.castSucc := Fin.ext middleEnd
    have wallLeft : middle.wall e.1 = (b,cut.castSucc) := by simp [e,link,wall,cut,middle.gap_castSucc]
    have wallRight : middle.wall e.2 = (b ^^ (word cut).switchWalls,cut.succ) := by
      simp [e,link,wall,cut,middle.gap_succ,letters]
    have pathEnd : middle.wall p = (p.1,exit.castSucc) := congrArg (Prod.mk p.1) pathGap
    have lo := proj.wall_in_host e.1
    have hi := proj.wall_in_host e.2
    change (layout.wallRank (false,outer.gap (proj.host j.castSucc))).val <
        (layout.wallRank (middle.wall e.1)).val ∧
      (layout.wallRank (middle.wall e.1)).val < (layout.wallRank (true,outer.gap (proj.host j.castSucc))).val at lo
    change (layout.wallRank (false,outer.gap (proj.host j.succ))).val <
        (layout.wallRank (middle.wall e.2)).val ∧
      (layout.wallRank (middle.wall e.2)).val < (layout.wallRank (true,outer.gap (proj.host j.succ))).val at hi
    rw [atZero,wallLeft] at lo
    rw [next,wallRight] at hi
    rw [wallLeft,wallRight,pathEnd]
    simp only [link] at clear
    apply mt clear.mp
    simp only [wallInterval] at outside
    rcases outside (p.1 ^^ (word exit).switchWalls) with below | above <;>
      unfold BetweenWalls <;> omega
  · have left : proj.host p.2 < proj.host e.1.2 := by
      change proj.host (Fin.last middleLength) < proj.host j.castSucc
      rw [finish]
      exact Fin.pos_iff_ne_zero.mpr atZero
    have right : proj.host p.2 < proj.host e.2.2 := by
      change proj.host (Fin.last middleLength) < proj.host j.succ
      rw [finish]
      exact Fin.pos_iff_ne_zero.mpr (fun h => atZero (together.mpr h))
    have lo := proj.flattenedCoord_lt_of_host_lt (a := p) (b := e.1) left
    have hi := proj.flattenedCoord_lt_of_host_lt (a := p) (b := e.2) right
    change ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2) (proj.flattenedCoord p)
    rintro (⟨bad,_⟩ | ⟨bad,_⟩)
    · exact lo.not_gt bad
    · exact hi.not_gt bad

/-- The west turn exposes the finish of a backward projection onto the
first tunnel of the rising arm. -/
theorem flattened_finish_free_at_west
    {west : Fin n} (_kind : word west = .west)
    (middleEnd : middle.start+middleLength = west.val) (outerStart : outer.start = west.val+1)
    (finish : proj.host (Fin.last middleLength) = 0)
    (j : Fin middleLength) (page : j.val%2 = middleLength%2) (b : Bool) :
    let e := link (middle.letters word) j b
    ¬ BetweenWalls (proj.flattenedCoord e.1) (proj.flattenedCoord e.2)
      (proj.pathRank (Fin.last middleLength)) := by
  apply proj.flattened_finish_free_at_backward_exit middleEnd (by omega) ?_ finish j page b
  intro a
  have port : outer.gap 0 = west.succ := Fin.ext (by simpa [gap] using outerStart)
  rw [port]
  cases a
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

/-- The rays traversed between an east turn and the first exterior exit
have the same signed balance as the full host run. -/
theorem balance_of_backward_projection_from_east_at_exit {outerLetters middleLetters : List Ray}
    (outer : JunctionInterval n outerLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    (marked : 0 < outerLetters.length)
    {east exit : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start+outerLetters.length = east.val) (starts : middle.start = east.val+1)
    (middleEnd : middle.start+middleLetters.length = exit.val)
    (exitPage : outer.start%2 ≠ exit.val%2)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val ≤
        (wallInterval layout.wallRank (outer.gap 0)).1 ∨
      (wallInterval layout.wallRank (outer.gap 0)).2 ≤ (layout.wallRank (a,exit.succ)).val)
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerLetters.length) (finish : route.host (Fin.last middleLetters.length) = 0) :
    balance middleLetters = balance outerLetters :=
  balance_of_backward_projection_of_flattened_exposure outer middle layout outerReads middleReads
    marked (by omega) (phase_after_east outerEnd starts eastKind) (by omega) route start finish
    (fun j page b => route.flattened_start_free outerEnd starts eastKind start j page false b)
    (route.flattened_finish_free_at_backward_exit middleEnd exitPage outside finish)

/-- For a projected path returning to its starting host with exposed
boundaries, repacking leaves the adjusted balance unchanged. -/
theorem adjusted_balance_of_backward_projection_returning_at_exit
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (odd : middleLength%2 = 1)
    (startSide : middle.start%2 = (outer.start+length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last length)
    (finish : route.host (Fin.last middleLength) = Fin.last length)
    (exposed : route.StartWallExposedAt (Fin.last length))
    {exit : Fin n} (middleEnd : middle.start+middleLength = exit.val)
    (exitPage : (outer.start+length)%2 = exit.val%2)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last length))).val <
        (layout.wallRank (a,exit.succ)).val) :
    adjustedPrefixWeight middle word (tunnelPhase first word (middle.gap 0)) middleLength =
      if tunnelPhase first word (middle.gap 0) ^^
        decide ((layout.wallRank (false,middle.gap 0)).val <
          (layout.wallRank (tunnelPhase false (middle.letters word) (Fin.last middleLength),
            middle.gap (Fin.last middleLength))).val) then 1 else -1 := by
  let face := tunnelPhase first word (middle.gap 0)
  let labels := List.ofFn fun j : Fin middleLength => route.pathRay face j
  obtain ⟨order,compares⟩ := route.repacked_ray_prefix_order (Fin.last middleLength) outerRays face
    (fun j _ page b => route.flattened_backward_start_free startSide start exposed j page b)
    (fun j _ page b => route.flattened_finish_free_at_exterior_end middleEnd exitPage finish outside j page b)
  change RayChain.Order middleLength (RayChain.direction face labels) at order
  have flatRead : balance labels = route.pathPrefixWeight face middleLength := by
    rw [ray_balance_sum,List.map_ofFn,List.sum_ofFn,pathPrefixWeight,
      ← Fin.sum_univ_eq_sum_range (route.pathCutWeight face)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply,pathCutWeight,dite_eq_left j.isLt]
  have correction := route.adjusted_prefix_correction startSide startPhase outerRays start
    (Fin.last middleLength)
  simp only [Fin.val_last,finish,balanceCorrection,packedSuffix,Nat.sub_self,signedSuffix_end,
    Nat.zero_mod,Nat.zero_ne_one,ite_false,sub_zero] at correction
  change route.pathPrefixWeight face middleLength - adjustedPrefixWeight middle word face middleLength = 0 at correction
  have sameBalance : adjustedPrefixWeight middle word face middleLength = balance labels := by omega
  have pathFirst : pathWall middle word (0 : Fin (middleLength+1)) = (false,0) := rfl
  have comparesEnds : order.rank 0 < order.rank middleLength ↔
      (layout.wallRank (false,middle.gap 0)).val <
        (layout.wallRank (tunnelPhase false (middle.letters word) (Fin.last middleLength),
          middle.gap (Fin.last middleLength))).val := by
    rw [compares 0 (Nat.zero_le _),compares middleLength le_rfl]
    change route.flattenedCoord (pathWall middle word 0) <
      route.flattenedCoord (pathWall middle word (Fin.last middleLength)) ↔ _
    rw [pathFirst]
    exact route.flattenedCoord_lt_iff_of_same_host (start.trans finish.symm)
  have sign {rs : List Ray} {m : Nat} (len : rs.length = m) (isOdd : m%2=1)
      (o : RayChain.Order m (RayChain.direction face rs)) :
      balance rs = if face ^^ decide (o.rank 0 < o.rank m) then 1 else -1 := by
    subst m
    exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length isOdd o
  rw [sameBalance,sign List.length_ofFn odd order]
  simp only [face,comparesEnds]

/-- Return to the last host along an odd ray prefix with exposed boundary
walls. Since the host at both ends is the same, the correction from
repacking vanishes and the endpoint order determines the signed balance. -/
theorem balance_of_backward_projection_returning_at_exit {outerLetters middleLetters : List Ray}
    (outer : JunctionInterval n outerLetters.length) (middle : JunctionInterval n middleLetters.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleLetters.get j).junction)
    (odd : middleLetters.length%2 = 1)
    (startSide : middle.start%2 = (outer.start+outerLetters.length+1)%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerLetters.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerLetters.length)
    (finish : route.host (Fin.last middleLetters.length) = Fin.last outerLetters.length)
    (exposed : route.StartWallExposedAt (Fin.last outerLetters.length))
    {exit : Fin n} (middleEnd : middle.start+middleLetters.length = exit.val)
    (exitPage : (outer.start+outerLetters.length)%2 = exit.val%2)
    (outside : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last outerLetters.length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last outerLetters.length))).val <
        (layout.wallRank (a,exit.succ)).val) :
    balance middleLetters = if tunnelPhase first word (middle.gap 0) ^^
      decide ((layout.wallRank (false,middle.gap 0)).val <
        (layout.wallRank (true,middle.gap (Fin.last middleLetters.length))).val) then 1 else -1 := by
  have outerRays (j : Fin outerLetters.length) : (word (outer.junction j)).switchWalls = true :=
    (outerReads j).symm ▸ ray_junction_switch _
  have middleRays (j : Fin middleLetters.length) : (word (middle.junction j)).switchWalls = true :=
    (middleReads j).symm ▸ ray_junction_switch _
  have adjusted := adjusted_balance_of_backward_projection_returning_at_exit outer middle layout
    outerRays odd startSide startPhase route start finish exposed middleEnd exitPage outside
  have phaseParity (p : Fin (middleLetters.length+1)) :
      tunnelPhase false (middle.letters word) p = decide (p.val%2=1) := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact (aligned_phase_succ (word := word) (middle := middle) j).mpr ⟨fun _ => middleRays j, fun _ => ih⟩
  have original := adjustedPrefixWeight_difference (turnsInPairs_of_rays middleRays)
    (tunnelPhase first word (middle.gap 0)) (Fin.last middleLetters.length)
  simp only [phaseParity,ite_true,Fin.val_last,prefixWeight_eq_balance_take_of_ray_run middle middleReads le_rfl,
    List.take_length] at original
  have same : balance middleLetters = adjustedPrefixWeight middle word
      (tunnelPhase first word (middle.gap 0)) middleLetters.length := by omega
  rw [same]
  simpa only [phaseParity,Fin.val_last,odd,decide_true] using adjusted

end MapFolding.JunctionInterval.RayProjection
