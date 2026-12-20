import MapFolding.ValleyProjectionOrder
import MapFolding.WordReversal

/-! Following a middle ray run from an east turn can stop only at
the far end of the outer run or at the end of the middle run. -/

namespace MapFolding.JunctionInterval

open StackAssembly TunnelInsertion TunnelWallOrder

variable {n length middleLength : Nat} {word : Fin n → Junction} {first : Bool}
  {layout : TunnelWallOrder first word} {outer : JunctionInterval n length}
  {middle : JunctionInterval n middleLength}

namespace RayProjection

variable (proj : outer.RayProjection middle layout)
  (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
  (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)

include outerRays middleRays
theorem at_east_stays_on_turn_side {east k : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (ends : middle.start+middleLength = k.val)
    (eastKind : word east = .east) (exitRay : (word k).switchWalls = true)
    (sameSide : east.val%2 = k.val%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length) :
    outer.ContainsGap layout (Fin.last length) k.succ := by
  by_contra leaves
  have before : east < k := by change east.val < k.val; omega
  have firstGap : middle.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using starts)
  have lastGap : middle.gap (Fin.last middleLength) = k.castSucc := Fin.ext ends
  have hostGap : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have held := proj.contains (Fin.last middleLength)
  rw [endAt] at held
  change InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last middleLength)))
    (wallInterval layout.wallRank (outer.gap (Fin.last length))) at held
  rw [lastGap, hostGap] at held
  have exits : ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank east.castSucc) := by
    simpa only [ContainsGap, hostGap] using leaves
  obtain ⟨nested, clear⟩ := layout.east_turn_exit_links_clear before sameSide eastKind exitRay held exits
  refine proj.no_nested_end_closure_at_last_host outerRays middleRays (by omega) (by omega)
    startAt endAt (by rwa [firstGap, lastGap]) ?_
  intro j side atLeft atRight a b
  let cut := middle.junction j
  have cutAfter : east < cut := by change east.val < middle.start+j.val; omega
  have cutBefore : cut < k := by change middle.start+j.val < k.val; have := j.isLt; omega
  have page : east.val%2 = cut.val%2 := by change _ = (middle.start+j.val)%2; omega
  have left := proj.contains j.castSucc
  have right := proj.contains j.succ
  simp only [ContainsGap, atLeft, atRight, hostGap, middle.gap_castSucc, middle.gap_succ] at left right
  have valid := clear cut cutAfter cutBefore page left right a b
  simpa only [firstGap, lastGap, link, cut, middleRays j, Bool.xor_true, middle.gap_castSucc, middle.gap_succ]
    using valid

theorem cannot_finish_inside_west_outer {east west : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (ends : middle.start+middleLength = west.val)
    (eastKind : word east = .east) (westKind : word west = .west)
    (startAt : proj.host 0 = Fin.last length) (short : proj.host (Fin.last middleLength) ≠ 0)
    (nestedAtEnd : InsideTunnel
      (wallInterval layout.wallRank (outer.gap (proj.host (Fin.last middleLength))))
      (wallInterval layout.wallRank west.succ)) : False := by
  let p := proj.host (Fin.last middleLength)
  have endIn := proj.contains (Fin.last middleLength)
  have lastGap : middle.gap (Fin.last middleLength) = west.castSucc := Fin.ext ends
  change outer.ContainsGap layout p (middle.gap (Fin.last middleLength)) at endIn
  rw [lastGap] at endIn
  have westTurn : (word west).switchWalls = false := by rw [westKind]; rfl
  have westNotEast : Junction.west ≠ .east := by decide
  by_cases neighbor : ∃ q, outer.AdjacentOnSide (west.val%2) p q
  · obtain ⟨q, j, page, slots⟩ := neighbor
    have earlier : outer.junction j ≠ west := by
      intro equal
      have values := congrArg Fin.val equal
      change outer.start+j.val = west.val at values
      have bound := j.isLt
      omega
    have branch : outer.gap p = (outer.junction j).castSucc ∨ outer.gap p = (outer.junction j).succ := by
      rcases slots with ⟨atHost, _⟩ | ⟨atHost, _⟩
      · exact Or.inl (atHost ▸ outer.gap_castSucc j)
      · exact Or.inr (atHost ▸ outer.gap_succ j)
    have forced := layout.same_side_ray_turn_force_inside earlier page (outerRays j) westTurn branch
    simp only [turnInner, turnOuter, westKind, westNotEast, ↓reduceIte] at forced
    exact Nat.lt_asymm (forced endIn).1 nestedAtEnd.1
  have endAt : p = Fin.last length := by
    by_contra earlier
    have below : p.val < length := by
      have within := p.isLt
      have diff : p.val ≠ length := fun eq => earlier (Fin.ext eq)
      omega
    have above : 0 < p.val := Nat.pos_of_ne_zero (fun eq => short (Fin.ext eq))
    exact neighbor (outer.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide : 0<2)) above below)
  have parity : east.val%2 = west.val%2 := by
    by_contra side
    have positive : 0 < length := by
      have diff : (Fin.last length) ≠ 0 := endAt ▸ short
      have ne : length ≠ 0 := fun eq => diff (Fin.ext eq)
      omega
    let lastRay : Fin length := ⟨length-1, by omega⟩
    have page : (outer.junction lastRay).val%2 = west.val%2 := by
      change (outer.start+(length-1))%2 = _
      omega
    have atHost : p = lastRay.succ := endAt.trans (Fin.ext (by change length = length-1+1; omega))
    exact neighbor ⟨lastRay.castSucc, lastRay, page, Or.inr ⟨atHost,rfl⟩⟩
  have hostGap : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have rises : InsideTunnel (wallInterval layout.wallRank east.castSucc) (wallInterval layout.wallRank west.succ) := by
    rwa [← hostGap, ← endAt]
  have firstGap : middle.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using starts)
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have startIn : InsideTunnel (wallInterval layout.wallRank east.succ) (wallInterval layout.wallRank east.castSucc) := by
    simpa only [turnInner, turnOuter, eastKind, ↓reduceIte] using layout.turn_inner_inside east eastTurn
  have before : east < west := by change east.val < west.val; omega
  have nested : InsideTunnel (wallInterval layout.wallRank west.castSucc) (wallInterval layout.wallRank east.succ) := by
    have force := layout.same_side_turns_force_inside before.ne.symm parity.symm westTurn eastTurn
    simp only [turnInner, turnOuter, eastKind, westKind, westNotEast, ↓reduceIte] at force
    exact force rises (by simpa only [ContainsGap, endAt, hostGap] using endIn)
  refine proj.no_nested_end_closure_at_last_host outerRays middleRays (by omega) (by omega)
    startAt endAt (by rwa [firstGap,lastGap]) ?_
  intro j side atLeft atRight a b
  let cut := middle.junction j
  have cutAfter : east < cut := by change east.val < middle.start+j.val; omega
  have cutBefore : cut < west := by change middle.start+j.val < west.val; have := j.isLt; omega
  have page : east.val%2 = cut.val%2 := by change _ = (middle.start+j.val)%2; omega
  have left := proj.contains j.castSucc
  have right := proj.contains j.succ
  simp only [ContainsGap, atLeft, atRight, hostGap, middle.gap_castSucc, middle.gap_succ] at left right
  have valid := layout.valley_end_links_clear eastKind westKind cutAfter cutBefore page
    (parity.symm.trans page) rises startIn nested ⟨fun _ => right, fun _ => left⟩ a b
  simpa only [firstGap, lastGap, link, cut, middleRays j, Bool.xor_true, middle.gap_castSucc, middle.gap_succ]
    using valid

end RayProjection


/-- Keep the first cuts of a subword with their original offset. -/
def takePrefix (middle : JunctionInterval n middleLength) (k : Nat) (within : k ≤ middleLength) :
    JunctionInterval n k :=
  ⟨middle.start, (Nat.add_le_add_left within _).trans middle.fits⟩

private theorem append_host {k : Nat} (strict : k < middleLength)
    (proj : outer.RayProjection (middle.takePrefix k strict.le) layout)
    (next : Fin (length+1))
    (through : let cut : Fin n := ⟨middle.start+k, by have := middle.fits; omega⟩
      next = proj.host (Fin.last k) ∨ outer.AdjacentOnSide (cut.val%2) (proj.host (Fin.last k)) next)
    (held : outer.ContainsGap layout next ⟨middle.start+k+1, by have := middle.fits; omega⟩) :
    ∃ route : outer.RayProjection (middle.takePrefix (k+1) strict) layout,
      route.host 0 = proj.host 0 ∧ route.host (Fin.last (k+1)) = next := by
  let host : Fin (k+2) → Fin (length+1) := Fin.lastCases next proj.host
  have earlier (p : Fin (k+1)) : host p.castSucc = proj.host p := Fin.lastCases_castSucc _
  have last : host (Fin.last (k+1)) = next := Fin.lastCases_last
  refine ⟨⟨host, ?_, ?_⟩, earlier 0, last⟩
  · intro p
    refine Fin.lastCases ?_ (fun q => ?_) p
    · rw [last]
      exact held
    · rw [earlier]
      exact proj.contains q
  · intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · rw [show (Fin.last k).succ = Fin.last (k+1) from Fin.ext rfl, last, earlier]
      exact through
    · rw [show q.castSucc.succ = q.succ.castSucc from Fin.ext rfl, earlier, earlier]
      exact proj.follows q

/-- Starting inside the east turn, follow the middle run until its
projection reaches the far end, or follow it through its last gap. -/
theorem exists_prefix_projection_from_east
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last length ∧ (route.host (Fin.last k) = 0 ∨ k = middleLength) := by
  have step (u : Nat) (within : u ≤ middleLength) :
      ∃ k, ∃ hk : k ≤ u, ∃ route : outer.RayProjection (middle.takePrefix k (hk.trans within)) layout,
        route.host 0 = Fin.last length ∧ (route.host (Fin.last k) = 0 ∨ k = u) := by
    induction u with
    | zero =>
      have turn : (word east).switchWalls = false := by rw [eastKind]; rfl
      have firstGap : (middle.takePrefix 0 within).gap 0 = east.succ := Fin.ext (by simpa [takePrefix, gap] using starts)
      have hostGap : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
      have inFirst : outer.ContainsGap layout (Fin.last length) ((middle.takePrefix 0 within).gap 0) := by
        simp only [ContainsGap, firstGap, hostGap]
        simpa only [turnInner, turnOuter, eastKind, ↓reduceIte] using layout.turn_inner_inside east turn
      refine ⟨0, le_rfl, ⟨fun _ => Fin.last length, ?_, fun _ => Or.inl rfl⟩, rfl, Or.inr rfl⟩
      intro p
      have eq : p = 0 := Fin.ext (by have := p.isLt; change p.val < 1 at this; change p.val = 0; omega)
      rw [eq]
      exact inFirst
    | succ u ih =>
      have strict : u < middleLength := within
      obtain ⟨k, hk, route, startAt, finish⟩ := ih strict.le
      rcases finish with far | same
      · exact ⟨k, hk.trans (Nat.le_succ _), route, startAt, Or.inl far⟩
      subst k
      let cut : Fin n := ⟨middle.start+u, by have := middle.fits; omega⟩
      let host := route.host (Fin.last u)
      by_cases far : host = 0
      · exact ⟨u, Nat.le_succ _, route, startAt, Or.inl far⟩
      have ray : (word cut).switchWalls = true := middleRays ⟨u,strict⟩
      have held : outer.ContainsGap layout host cut.castSucc := route.contains (Fin.last u)
      have different (j : Fin length) : outer.junction j ≠ cut := by
        intro eq
        have values := congrArg Fin.val eq
        change outer.start+j.val = middle.start+u at values
        have bound := j.isLt
        omega
      have successor : ∃ next, (next = host ∨ outer.AdjacentOnSide (cut.val%2) host next) ∧
          outer.ContainsGap layout next cut.succ := by
        by_cases atEnd : host = Fin.last length
        · by_cases page : east.val%2 = cut.val%2
          · have reads (j : Fin u) : (word ((middle.takePrefix u strict.le).junction j)).switchWalls = true :=
              middleRays ⟨j.val, j.isLt.trans strict⟩
            have stays := route.at_east_stays_on_turn_side outerRays reads outerEnd starts rfl eastKind ray
              page startAt atEnd
            exact ⟨host, Or.inl rfl, atEnd.symm ▸ stays⟩
          · have nonempty : 0 < length := by
              have hn : Fin.last length ≠ 0 := atEnd ▸ far
              omega
            let j : Fin length := ⟨length-1, by omega⟩
            have page' : (outer.junction j).val%2 = cut.val%2 := by
              change (outer.start+(length-1))%2 = _
              omega
            have near : outer.AdjacentOnSide (cut.val%2) host j.castSucc :=
              ⟨j, page', Or.inr ⟨atEnd.trans (Fin.ext (by change length=length-1+1; omega)), rfl⟩⟩
            rcases outer.follows_ray_on_side layout outerRays cut different host j.castSucc near false held with stays | moves
            · exact ⟨host, Or.inl rfl, stays⟩
            · exact ⟨j.castSucc, Or.inr near, moves⟩
        · have interior : host.val < length := Fin.lt_last_iff_ne_last.mpr atEnd
          have pos : 0 < host.val := Nat.pos_of_ne_zero (fun eq => far (Fin.ext eq))
          exact outer.follows_ray_of_interior layout outerRays cut different pos interior false held
      obtain ⟨next, through, inNext⟩ := successor
      obtain ⟨extended, begin, _⟩ := append_host strict route next through inNext
      exact ⟨u+1, le_rfl, extended, begin.trans startAt, Or.inr rfl⟩
  exact step middleLength le_rfl


/-- The corresponding subword in a word read from its other end. -/
def reversed {size : Nat} (interval : JunctionInterval n size) : JunctionInterval n size :=
  ⟨n-(interval.start+size), by have := interval.fits; omega⟩

@[simp] theorem reversed_gap {size : Nat} (interval : JunctionInterval n size) (p : Fin (size+1)) :
    interval.reversed.gap p = (interval.gap p.rev).rev := by
  apply Fin.ext
  have fit := interval.fits
  have bound := p.isLt
  simp only [reversed, gap, Fin.val_rev]
  omega

@[simp] theorem reversed_junction {size : Nat} (interval : JunctionInterval n size) (j : Fin size) :
    interval.reversed.junction j = (interval.junction j.rev).rev := by
  apply Fin.ext
  have fit := interval.fits
  have bound := j.isLt
  simp only [reversed, junction, Fin.val_rev]
  omega

@[simp] theorem takePrefix_all (interval : JunctionInterval n middleLength) :
    interval.takePrefix middleLength le_rfl = interval := by cases interval; rfl

/-- Restore the original indices of a projection found in the reflected word. -/
def RayProjection.unreverse (proj : outer.reversed.RayProjection middle.reversed layout.reverse) :
    outer.RayProjection middle layout where
  host p := (proj.host p.rev).rev
  contains p := by
    have keep := proj.contains p.rev
    simpa only [ContainsGap, wallInterval, TunnelWallOrder.reverse, reversed_gap, Fin.rev_rev] using keep
  follows j := by
    have moved := proj.follows j.rev
    rw [← Fin.rev_castSucc, ← Fin.rev_succ] at moved
    rcases moved with stay | ⟨k, page, slots⟩
    · exact Or.inl (congrArg Fin.rev stay.symm)
    · refine Or.inr ⟨k.rev, ?_, ?_⟩
      · rw [reversed_junction, reversed_junction, Fin.rev_rev] at page
        have left := (outer.junction k.rev).isLt
        have right := (middle.junction j).isLt
        simp only [Fin.val_rev] at page
        omega
      · rcases slots with ⟨a,b⟩ | ⟨a,b⟩
        · exact Or.inl ⟨by simpa only [Fin.rev_succ] using congrArg Fin.rev b,
            by simpa only [Fin.rev_castSucc] using congrArg Fin.rev a⟩
        · exact Or.inr ⟨by simpa only [Fin.rev_castSucc] using congrArg Fin.rev b,
            by simpa only [Fin.rev_succ] using congrArg Fin.rev a⟩


/-- A prefix of the middle run reaches the far end of the outer run. -/
def ReachesFarEnd (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) : Prop :=
  ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
    route.host 0 = Fin.last length ∧ route.host (Fin.last k) = 0

/-- In a static valley, following the middle run from one of its two
turns reaches the far end of that side's outer run. -/
theorem valley_reaches_far_end {rightLength : Nat}
    (left : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (right : JunctionInterval n rightLength) (layout : TunnelWallOrder first word)
    (leftRays : ∀ j : Fin length, (word (left.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    (rightRays : ∀ j : Fin rightLength, (word (right.junction j)).switchWalls = true)
    {east west : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (leftEnd : left.start+length = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start+middleLength = west.val) (rightStart : right.start = west.val+1) :
    left.ReachesFarEnd middle layout ∨ right.reversed.ReachesFarEnd middle.reversed layout.reverse := by
  classical
  let reversedWord := fun j : Fin n => (word j.rev).reverseTurn
  have reverseEast : reversedWord west.rev = .east := by simp [reversedWord, westKind, Junction.reverseTurn]
  have reverseWest : reversedWord east.rev = .west := by simp [reversedWord, eastKind, Junction.reverseTurn]
  have rightEndRev : right.reversed.start+rightLength = west.rev.val := by
    have fit := right.fits
    simp only [reversed, Fin.val_rev]
    omega
  have middleStartRev : middle.reversed.start = west.rev.val+1 := by
    have bound := west.isLt
    simp only [reversed, Fin.val_rev]
    omega
  have middleEndRev : middle.reversed.start+middleLength = east.rev.val := by
    have bound := west.isLt
    simp only [reversed, Fin.val_rev]
    omega
  have rightRaysRev (j : Fin rightLength) : (reversedWord (right.reversed.junction j)).switchWalls = true := by
    simpa only [reversedWord, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using rightRays j.rev
  have middleRaysRev (j : Fin middleLength) : (reversedWord (middle.reversed.junction j)).switchWalls = true := by
    simpa only [reversedWord, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using middleRays j.rev
  obtain ⟨k, hk, a, aStart, aEnd⟩ := left.exists_prefix_projection_from_east middle layout leftRays
    middleRays eastKind leftEnd middleStart
  by_cases aFar : a.host (Fin.last k) = 0
  · exact Or.inl ⟨k, hk, a, aStart, aFar⟩
  have aFull := aEnd.resolve_left aFar
  subst k
  change left.RayProjection middle layout at a
  obtain ⟨k, hk, reverse, reverseStart, reverseEnd⟩ := right.reversed.exists_prefix_projection_from_east
    middle.reversed layout.reverse rightRaysRev middleRaysRev reverseEast rightEndRev middleStartRev
  by_cases reverseFar : reverse.host (Fin.last k) = 0
  · exact Or.inr ⟨k, hk, reverse, reverseStart, reverseFar⟩
  have reverseFull := reverseEnd.resolve_left reverseFar
  subst k
  change right.reversed.RayProjection middle.reversed layout.reverse at reverse
  let b := reverse.unreverse
  have gapNe (p : Fin (length+1)) (q : Fin (rightLength+1)) : left.gap p ≠ right.gap q := by
    intro same
    have counts := congrArg Fin.val same
    change left.start+p.val = right.start+q.val at counts
    have limit := p.isLt
    omega
  have cutNe (p : Fin length) (q : Fin rightLength) : left.junction p ≠ right.junction q := by
    intro same
    exact gapNe p.castSucc q.castSucc (by simp only [gap_castSucc, same])
  have well : (wallInterval layout.wallRank (middle.gap 0)).1 < (wallInterval layout.wallRank (middle.gap 0)).2 :=
    layout.ordered _
  have order := LaminarTunnels.containers_comparable (layout.laminar (gapNe (a.host 0) (b.host 0)))
    well.le (a.contains 0) (b.contains 0)
  rcases order with leftInner | rightInner
  · have eastIn := a.nesting_of_start b leftRays rightRays cutNe gapNe leftInner (Fin.last middleLength)
    have atWest : b.host (Fin.last middleLength) = 0 := by
      change (reverse.host (Fin.last middleLength).rev).rev = 0
      rw [Fin.rev_last, reverseStart, Fin.rev_last]
    have westGap : right.gap 0 = west.succ := Fin.ext (by simpa only [gap, Fin.val_zero, Fin.val_succ, Nat.add_zero] using rightStart)
    exact False.elim (a.cannot_finish_inside_west_outer leftRays middleRays leftEnd middleStart middleEnd
      eastKind westKind aStart aFar (by simpa only [ContainsGap, atWest, westGap] using eastIn))
  · have eastGap : left.gap (Fin.last length) = east.castSucc := Fin.ext leftEnd
    have startHost : b.host 0 = (reverse.host (Fin.last middleLength)).rev := by
      change (reverse.host (0 : Fin (middleLength+1)).rev).rev = _
      rw [Fin.rev_zero]
    have nestedRev : InsideTunnel
        (wallInterval layout.reverse.wallRank (right.reversed.gap (reverse.host (Fin.last middleLength))))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
      simpa only [wallInterval, TunnelWallOrder.reverse, reversed_gap, Fin.rev_rev, Fin.rev_succ,
        aStart, eastGap, startHost] using rightInner
    exact False.elim (reverse.cannot_finish_inside_west_outer rightRaysRev middleRaysRev rightEndRev
      middleStartRev middleEndRev reverseEast reverseWest reverseStart reverseFar nestedRev)

end MapFolding.JunctionInterval
