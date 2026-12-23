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

include outerRays
theorem at_east_stays_on_turn_side_of_even_turns {east k : Fin n}
    (evenTurns : Even (Finset.univ.filter fun j : Fin middleLength =>
      !(word (middle.junction j)).switchWalls).card)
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
  apply Nat.not_odd_iff_even.mpr evenTurns
  refine proj.odd_turn_count_of_nested_end_closure_at_last_host outerRays (by omega) (by omega)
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
  simpa only [firstGap, lastGap, link, cut, middle.gap_castSucc, middle.gap_succ]
    using valid

include middleRays in
theorem at_east_stays_on_turn_side {east k : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (ends : middle.start+middleLength = k.val)
    (eastKind : word east = .east) (exitRay : (word k).switchWalls = true)
    (sameSide : east.val%2 = k.val%2)
    (startAt : proj.host 0 = Fin.last length) (endAt : proj.host (Fin.last middleLength) = Fin.last length) :
    outer.ContainsGap layout (Fin.last length) k.succ := by
  exact proj.at_east_stays_on_turn_side_of_even_turns outerRays (by simp [middleRays])
    outerEnd starts ends eastKind exitRay sameSide startAt endAt

theorem cannot_finish_inside_west_outer_of_even_turns {east west : Fin n}
    (evenTurns : Even (Finset.univ.filter fun j : Fin middleLength =>
      !(word (middle.junction j)).switchWalls).card)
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
  apply Nat.not_odd_iff_even.mpr evenTurns
  refine proj.odd_turn_count_of_nested_end_closure_at_last_host outerRays (by omega) (by omega)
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
  simpa only [firstGap, lastGap, link, cut, middle.gap_castSucc, middle.gap_succ]
    using valid

include middleRays in
theorem cannot_finish_inside_west_outer {east west : Fin n}
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (ends : middle.start+middleLength = west.val)
    (eastKind : word east = .east) (westKind : word west = .west)
    (startAt : proj.host 0 = Fin.last length) (short : proj.host (Fin.last middleLength) ≠ 0)
    (nestedAtEnd : InsideTunnel
      (wallInterval layout.wallRank (outer.gap (proj.host (Fin.last middleLength))))
      (wallInterval layout.wallRank west.succ)) : False := by
  exact proj.cannot_finish_inside_west_outer_of_even_turns outerRays (by simp [middleRays])
    outerEnd starts ends eastKind westKind startAt short nestedAtEnd

end RayProjection


/-- Keep the first cuts of a subword with their original offset. -/
def takePrefix (middle : JunctionInterval n middleLength) (k : Nat) (within : k ≤ middleLength) :
    JunctionInterval n k :=
  ⟨middle.start, (Nat.add_le_add_left within _).trans middle.fits⟩

/-- Restrict a projection to the initial part of its middle run. -/
def RayProjection.takePrefix {outer : JunctionInterval n length} {middle : JunctionInterval n middleLength}
    {layout : TunnelWallOrder first word} (proj : outer.RayProjection middle layout)
    (k : Nat) (within : k ≤ middleLength) : outer.RayProjection (middle.takePrefix k within) layout where
  host p := proj.host (p.castLE (Nat.succ_le_succ within))
  contains p := proj.contains (p.castLE (Nat.succ_le_succ within))
  follows j := by
    have next := proj.follows (j.castLE within)
    exact next

/-- Different prefix lengths do not change the chosen hosts before the
end of their common prefix. -/
theorem RayProjection.host_eq_on_common_prefix
    {outer : JunctionInterval n length}
    {middle : JunctionInterval n middleLength} {layout : TunnelWallOrder first word}
    {k l : Nat} {kWithin : k ≤ middleLength} {lWithin : l ≤ middleLength}
    (a : outer.RayProjection (middle.takePrefix k kWithin) layout)
    (b : outer.RayProjection (middle.takePrefix l lWithin) layout)
    (rays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (start : a.host 0 = b.host 0) (i : Nat) (ki : i ≤ k) (li : i ≤ l) :
    a.host ⟨i,Nat.lt_succ_of_le ki⟩ = b.host ⟨i,Nat.lt_succ_of_le li⟩ := by
  have same := (a.takePrefix i ki).host_eq_of_start (b.takePrefix i li) rays start (Fin.last i)
  exact same

/-- Append one step of a projection, preserving its initial host and
assigning the specified host to its new last gap. -/
theorem append_host {k : Nat} (strict : k < middleLength)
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

/-- Before any cut on the specified side other than an east turn, the
preceding part of the path has an even number of turns. -/
def EvenPrefixesOnSide (middle : JunctionInterval n middleLength) (word : Fin n → Junction) (side : Nat) : Prop :=
  ∀ k (within : k < middleLength),
    let cut := middle.junction ⟨k, within⟩
    word cut ≠ .east → side = cut.val%2 →
    Even (Finset.univ.filter fun j : Fin k => !(word ((middle.takePrefix k within.le).junction j)).switchWalls).card

/-- Follow a path from an east turn to the far end of the host run or
the end of the path. A potential exit on the east turn's folded side
stays inside when the path so far has an even number of turns. -/
theorem exists_prefix_projection_from_east_of_even_prefixes
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1)
    (evenBefore : middle.EvenPrefixesOnSide word (east.val%2)) :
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
          · have stays : outer.ContainsGap layout host cut.succ := by
              by_cases descends : word cut = .east
              · have inner := layout.turn_inner_inside cut (by rw [descends]; rfl)
                simp only [turnInner, turnOuter, descends, ↓reduceIte] at inner
                exact ⟨held.1.trans inner.1, inner.2.trans held.2⟩
              have evenTurns := evenBefore u strict descends page
              by_cases ascends : word cut = .west
              · by_contra exits
                have oldInside := layout.turn_inner_inside cut (by rw [ascends]; rfl)
                have notEast : Junction.west ≠ .east := by decide
                simp only [turnInner, turnOuter, ascends, notEast, ↓reduceIte] at oldInside
                have different : outer.gap host ≠ cut.succ := by
                  intro eq
                  have value := congrArg Fin.val eq
                  change outer.start+host.val = middle.start+u+1 at value
                  have := host.isLt
                  omega
                have fits := LaminarTunnels.containers_comparable (layout.laminar different)
                  (layout.ordered cut.castSucc).le held oldInside
                exact route.cannot_finish_inside_west_outer_of_even_turns outerRays evenTurns outerEnd
                  starts rfl eastKind ascends startAt far (fits.resolve_right exits)
              have ray : (word cut).switchWalls = true := by
                cases letter : word cut with
                | north => rfl
                | south => rfl
                | east => exact (descends letter).elim
                | west => exact (ascends letter).elim
              exact atEnd.symm ▸ route.at_east_stays_on_turn_side_of_even_turns outerRays evenTurns
                outerEnd starts rfl eastKind ray page startAt atEnd
            exact ⟨host, Or.inl rfl, stays⟩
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


/-- Follow a ray run inside the outer tunnel of an east turn, starting
in the inner tunnel. The first exit can only leave the far host, on the
page opposite its incident ray. -/
theorem exists_maximal_forward_projection_inside_east
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < aLength)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east) (aStart : outer.start = east.val+1)
    (bBefore : middle.start+bLength ≤ east.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ (k = bLength ∨
        ∃ j : Fin bLength, j.val = k ∧ route.host (Fin.last k) = Fin.last aLength ∧
          (middle.junction j).val % 2 ≠ (outer.junction ⟨aLength-1, by omega⟩).val % 2 ∧
          ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction j).succ) := by
  let t := wallInterval layout.wallRank
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have aFirst : outer.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using aStart)
  have disjointCuts (a : Fin aLength) (b : Fin bLength) : outer.junction a ≠ middle.junction b := by
    intro eq
    have val := congrArg Fin.val eq
    change outer.start+a.val = middle.start+b.val at val
    have := b.isLt
    omega
  have routes (k : Nat) (within : k ≤ bLength) :
      ∃ l, ∃ le : l ≤ k, ∃ route : outer.RayProjection (middle.takePrefix l (le.trans within)) layout,
        route.host 0 = 0 ∧ (l = k ∨
          ∃ j : Fin bLength, j.val = l ∧ route.host (Fin.last l) = Fin.last aLength ∧
            (middle.junction j).val % 2 ≠ (outer.junction ⟨aLength-1, by omega⟩).val % 2 ∧
            ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction j).succ) := by
    induction k with
    | zero =>
      refine ⟨0,le_rfl,⟨fun _ => 0,?_ ,fun _ => Or.inl rfl⟩,rfl,Or.inl rfl⟩
      intro p
      have eq : p = 0 := Fin.ext (by have := p.isLt; omega)
      subst p
      exact begins
    | succ k ih =>
      obtain ⟨l,le,route,start,atEnd⟩ := ih (Nat.le_of_succ_le within)
      rcases atEnd with same | exit
      · subst l
        let j : Fin bLength := ⟨k,within⟩
        let cut := middle.junction j
        let host := route.host (Fin.last k)
        let lastRay : Fin aLength := ⟨aLength-1, by omega⟩
        have held : outer.ContainsGap layout host cut.castSucc := route.contains (Fin.last k)
        have next :
            (∃ q, (q = host ∨ outer.AdjacentOnSide (cut.val%2) host q) ∧
              outer.ContainsGap layout q cut.succ) ∨
            (host = Fin.last aLength ∧ cut.val % 2 ≠ (outer.junction lastRay).val % 2 ∧
              ¬ outer.ContainsGap layout (Fin.last aLength) cut.succ) := by
          by_cases far : host = Fin.last aLength
          · by_cases sameSide : cut.val % 2 = (outer.junction lastRay).val % 2
            · have adjacent : outer.AdjacentOnSide (cut.val%2) host lastRay.castSucc :=
                ⟨lastRay, sameSide.symm,
                  Or.inr ⟨far.trans (Fin.ext (by change aLength = aLength-1+1; omega)),rfl⟩⟩
              rcases outer.follows_ray_on_side layout aRays cut (fun i => disjointCuts i _) host
                lastRay.castSucc adjacent false held with stays | moves
              · exact Or.inl ⟨host, Or.inl rfl, stays⟩
              · exact Or.inl ⟨lastRay.castSucc, Or.inr adjacent, moves⟩
            · by_cases still : outer.ContainsGap layout (Fin.last aLength) cut.succ
              · exact Or.inl ⟨host, Or.inl rfl, far.symm ▸ still⟩
              · exact Or.inr ⟨far, sameSide, still⟩
          · apply Or.inl
            by_cases init : host = 0
            · by_cases sameSide : east.val % 2 = cut.val % 2
              · have different : east ≠ cut := by
                  intro eq
                  have val := congrArg Fin.val eq
                  change east.val = middle.start+j.val at val
                  have := j.isLt
                  omega
                have ray : (word cut).switchWalls = true := bRays j
                have bands := TunnelForest.turn_ray_regions layout different sameSide eastTurn ray
                simp only [turnInner,turnOuter,eastKind,ite_true] at bands
                have inLeft : InsideTunnel (t cut.castSucc) (t east.succ) := by
                  change InsideTunnel (t cut.castSucc) (t (outer.gap host)) at held
                  rwa [init,aFirst] at held
                have inRight : InsideTunnel (t cut.succ) (t east.castSucc) := by
                  simpa only [middle.gap_succ] using inside j.succ
                have nextInside : InsideTunnel (t cut.succ) (t east.succ) := by
                  rcases bands with direct | between
                  · exact direct.2.resolve_left (fun h => h inRight)
                  · have good := layout.ordered cut.castSucc
                    change (t cut.castSucc).1 < (t cut.castSucc).2 at good
                    rcases between.2.2 with low | high
                    · exact False.elim ((inLeft.1.trans good).not_gt low.1)
                    · exact False.elim ((good.trans inLeft.2).not_gt high.1)
                refine ⟨0,Or.inl init.symm,?_⟩
                change InsideTunnel (t cut.succ) (t (outer.gap 0))
                rwa [aFirst]
              · have positive : 0 < aLength := by
                  have notLast : (0 : Fin (aLength+1)) ≠ Fin.last aLength := init ▸ far
                  by_contra! no
                  exact notLast (Fin.ext (by simp; omega))
                let f : Fin aLength := ⟨0,positive⟩
                have page : (outer.junction f).val % 2 = cut.val % 2 := by
                  change (outer.start+0)%2 = _
                  omega
                have neighbor : outer.AdjacentOnSide (cut.val%2) host f.succ :=
                  ⟨f,page,Or.inl ⟨init,rfl⟩⟩
                rcases outer.follows_ray_on_side layout aRays cut (fun j => disjointCuts j _) host f.succ neighbor false held
                  with stays | moves
                · exact ⟨host,Or.inl rfl,stays⟩
                · exact ⟨f.succ,Or.inr neighbor,moves⟩
            · have behind : 0 < host.val := Nat.pos_of_ne_zero fun z => init (Fin.ext z)
              have before : host.val < aLength := Fin.lt_last_iff_ne_last.mpr far
              exact outer.follows_ray_of_interior layout aRays cut (fun q => disjointCuts q _) behind before false held
        rcases next with ⟨q, step, inQ⟩ | ⟨atFar, offSide, leaves⟩
        · obtain ⟨extended, firstHost, _⟩ := append_host within route q step inQ
          exact ⟨k+1, le_rfl, extended, firstHost.trans start, Or.inl rfl⟩
        · exact ⟨k, Nat.le_succ _, route, start, Or.inr ⟨j, rfl, atFar, offSide, leaves⟩⟩
      · exact ⟨l, le.trans (Nat.le_succ _), route, start, Or.inr exit⟩
  exact routes bLength le_rfl

/-- Follow an enclosed ray run inside the first tunnel of an east turn.
The projection reaches the far end of the outer run or tracks every
gap of the enclosed run. -/
theorem exists_forward_prefix_projection_inside_east
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east) (aStart : outer.start = east.val+1)
    (bBefore : middle.start+bLength ≤ east.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ (route.host (Fin.last k) = Fin.last aLength ∨ k = bLength) := by
  by_cases marked : 0 < aLength
  · obtain ⟨k, within, route, anchor, finish⟩ :=
      exists_maximal_forward_projection_inside_east outer middle layout marked aRays bRays
        eastKind aStart bBefore inside begins
    refine ⟨k, within, route, anchor, ?_⟩
    rcases finish with done | ⟨_, _, far, _, _⟩
    · exact Or.inr done
    · exact Or.inl far
  · have empty : aLength = 0 := by omega
    subst aLength
    refine ⟨0, Nat.zero_le _, ⟨fun _ => 0, ?_, fun _ => Or.inl rfl⟩, rfl, Or.inl rfl⟩
    intro p
    have only : p = 0 := Fin.ext (by have := p.isLt; omega)
    subst p
    exact begins

/-- Follow a projection from a specified host until it finishes the moving run or
leaves a host at one of the two exposed ends. -/
theorem exists_maximal_ray_projection_of_distinct_cuts
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (distinct : ∀ i j, outer.junction i ≠ middle.junction j)
    (initial : Fin (length+1))
    (begins : outer.ContainsGap layout initial (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = initial ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧
          ((route.host (Fin.last k) = 0 ∧
            (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
            ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) ∨
          (route.host (Fin.last k) = Fin.last length ∧
            (outer.start+length)%2 = (middle.junction edge).val%2 ∧
            ¬ outer.ContainsGap layout (Fin.last length) (middle.junction edge).succ))) := by
  have walk (count : Nat) (bound : count ≤ middleLength) :
      ∃ k, ∃ within : k ≤ count, ∃ route : outer.RayProjection (middle.takePrefix k (within.trans bound)) layout,
        route.host 0 = initial ∧
        (k = count ∨
          ∃ edge : Fin middleLength, edge.val = k ∧
            ((route.host (Fin.last k) = 0 ∧
              (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
              ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) ∨
            (route.host (Fin.last k) = Fin.last length ∧
              (outer.start+length)%2 = (middle.junction edge).val%2 ∧
              ¬ outer.ContainsGap layout (Fin.last length) (middle.junction edge).succ))) := by
    induction count with
    | zero =>
      refine ⟨0,le_rfl,⟨fun _ => initial,?_,fun _ => Or.inl rfl⟩,rfl,Or.inl rfl⟩
      intro p
      rw [show p = 0 from Fin.ext (by have := p.isLt; omega)]
      exact begins
    | succ k ih =>
      have strict : k < middleLength := bound
      obtain ⟨j,inside,route,start,reached⟩ := ih strict.le
      rcases reached with sameCount | exits
      · subst j
        let next : Fin middleLength := ⟨k,strict⟩
        let cut := middle.junction next
        let host := route.host (Fin.last k)
        have staysHere : outer.ContainsGap layout host cut.castSucc := route.contains (Fin.last k)
        have different (i : Fin length) : outer.junction i ≠ cut := distinct i next
        by_cases far : host = 0
        · let firstRay : Fin length := ⟨0,marked⟩
          by_cases same : cut.val % 2 = (outer.junction firstRay).val % 2
          · have adjacent : outer.AdjacentOnSide (cut.val % 2) host firstRay.succ :=
              ⟨firstRay,same.symm,Or.inl ⟨far,rfl⟩⟩
            rcases outer.follows_ray_on_side layout outerRays cut different host firstRay.succ
              adjacent false staysHere with still | cross
            · obtain ⟨extended,begin,_⟩ := append_host strict route host (Or.inl rfl) still
              exact ⟨k+1,le_rfl,extended,begin.trans start,Or.inl rfl⟩
            · obtain ⟨extended,begin,_⟩ := append_host strict route firstRay.succ (Or.inr adjacent) cross
              exact ⟨k+1,le_rfl,extended,begin.trans start,Or.inl rfl⟩
          · by_cases stays : outer.ContainsGap layout 0 cut.succ
            · obtain ⟨extended,begin,_⟩ := append_host strict route 0 (Or.inl far.symm) stays
              exact ⟨k+1,le_rfl,extended,begin.trans start,Or.inl rfl⟩
            · exact ⟨k,Nat.le_succ _,route,start,Or.inr ⟨next,rfl,Or.inl ⟨far,same,stays⟩⟩⟩
        · by_cases blocked : host = Fin.last length ∧ (outer.start+length)%2 = cut.val%2 ∧
              ¬ outer.ContainsGap layout (Fin.last length) cut.succ
          · exact ⟨k,Nat.le_succ _,route,start,Or.inr ⟨next,rfl,Or.inr blocked⟩⟩
          have successor : ∃ q, (q = host ∨ outer.AdjacentOnSide (cut.val%2) host q) ∧
              outer.ContainsGap layout q cut.succ := by
            by_cases atEnd : host = Fin.last length
            · by_cases page : (outer.start+length)%2 = cut.val%2
              · have stays : outer.ContainsGap layout (Fin.last length) cut.succ := by
                  by_contra leaves
                  exact blocked ⟨atEnd,page,leaves⟩
                exact ⟨host,Or.inl rfl,atEnd.symm ▸ stays⟩
              · let r : Fin length := ⟨length-1,by omega⟩
                have page' : (outer.junction r).val%2 = cut.val%2 := by
                  change (outer.start+(length-1))%2 = _
                  omega
                have near : outer.AdjacentOnSide (cut.val%2) host r.castSucc :=
                  ⟨r,page',Or.inr ⟨atEnd.trans (Fin.ext (by change length = length-1+1; omega)),rfl⟩⟩
                rcases outer.follows_ray_on_side layout outerRays cut different host r.castSucc near false staysHere
                  with stays | crosses
                · exact ⟨host,Or.inl rfl,stays⟩
                · exact ⟨r.castSucc,Or.inr near,crosses⟩
            · have ahead := Nat.pos_of_ne_zero (fun zero => far (Fin.ext zero))
              have behind := Fin.lt_last_iff_ne_last.mpr atEnd
              exact outer.follows_ray_of_interior layout outerRays cut different ahead behind false staysHere
          obtain ⟨q,step,held⟩ := successor
          obtain ⟨extended,begin,_⟩ := append_host strict route q step held
          exact ⟨k+1,le_rfl,extended,begin.trans start,Or.inl rfl⟩
      · exact ⟨j,inside.trans (Nat.le_succ _),route,start,Or.inr exits⟩
  exact walk middleLength le_rfl

/-- Follow a projection into a disjoint earlier ray run. -/
theorem exists_maximal_ray_projection_with_end_stops
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (separated : outer.start+length ≤ middle.start)
    (initial : Fin (length+1))
    (begins : outer.ContainsGap layout initial (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = initial ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧
          ((route.host (Fin.last k) = 0 ∧
            (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
            ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) ∨
          (route.host (Fin.last k) = Fin.last length ∧
            (outer.start+length)%2 = (middle.junction edge).val%2 ∧
            ¬ outer.ContainsGap layout (Fin.last length) (middle.junction edge).succ))) := by
  apply exists_maximal_ray_projection_of_distinct_cuts outer middle layout marked outerRays _ initial begins
  intro i j eq
  have vals := congrArg Fin.val eq
  change outer.start+i.val = middle.start+j.val at vals
  have := i.isLt
  omega

/-- Follow a backward projection until it finishes the moving run or
leaves a host at one of the two exposed ends. -/
theorem exists_maximal_backward_ray_projection_with_near_stop
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (separated : outer.start+length ≤ middle.start)
    (begins : outer.ContainsGap layout (Fin.last length) (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last length ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧
          ((route.host (Fin.last k) = 0 ∧
            (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
            ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) ∨
          (route.host (Fin.last k) = Fin.last length ∧
            (outer.start+length)%2 = (middle.junction edge).val%2 ∧
            ¬ outer.ContainsGap layout (Fin.last length) (middle.junction edge).succ))) :=
  exists_maximal_ray_projection_with_end_stops outer middle layout marked outerRays separated (Fin.last length) begins

/-- Start in the last host of a ray run. If steps on the final boundary's
unpaired side stay inside, the first exit leaves the first host. -/
theorem exists_maximal_backward_ray_projection
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (separated : outer.start+length ≤ middle.start)
    (begins : outer.ContainsGap layout (Fin.last length) (middle.gap 0))
    (staysAtTurn : ∀ (k : Nat) (strict : k < middleLength)
      (route : outer.RayProjection (middle.takePrefix k strict.le) layout),
      route.host 0 = Fin.last length → route.host (Fin.last k) = Fin.last length →
      (outer.start+length)%2 = (middle.junction ⟨k,strict⟩).val%2 →
      outer.ContainsGap layout (Fin.last length) (middle.junction ⟨k,strict⟩).succ) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last length ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧ route.host (Fin.last k) = 0 ∧
          (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
          ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) := by
  obtain ⟨k,within,route,start,full | ⟨edge,atEdge,far | ⟨near,page,exits⟩⟩⟩ :=
    exists_maximal_backward_ray_projection_with_near_stop outer middle layout marked outerRays separated begins
  · exact ⟨k,within,route,start,Or.inl full⟩
  · exact ⟨k,within,route,start,Or.inr ⟨edge,atEdge,far⟩⟩
  · subst k
    exact (exits (staysAtTurn edge.val edge.isLt route start near page)).elim

/-- A ray path starting at an east turn can be projected all the way
through a marked host run, up to a possible exit on the free side of
the host's first tunnel. -/
theorem exists_maximal_projection_from_east
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start+length = east.val) (starts : middle.start = east.val+1) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last length ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧ route.host (Fin.last k) = 0 ∧
          (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
          ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) := by
  have turn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have firstGap : middle.gap 0 = east.succ := Fin.ext (by simpa [gap] using starts)
  have hostGap : outer.gap (Fin.last length) = east.castSucc := Fin.ext outerEnd
  have begins : outer.ContainsGap layout (Fin.last length) (middle.gap 0) := by
    simp only [ContainsGap,firstGap,hostGap]
    simpa only [turnInner,turnOuter,eastKind,ite_true] using layout.turn_inner_inside east turn
  apply exists_maximal_backward_ray_projection outer middle layout marked outerRays (by omega) begins
  intro k strict route start finish page
  exact route.at_east_stays_on_turn_side outerRays
    (fun i => middleRays (i.castLE strict.le)) outerEnd starts rfl eastKind
    (middleRays ⟨k,strict⟩) (outerEnd ▸ page) start finish

private theorem forward_projection_end_at_west
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (adjacent : west.val+1 = east.val) (aStart : outer.start = east.val+1)
    (bEnd : middle.start+bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (route : outer.RayProjection middle layout) (start : route.host 0 = 0) :
    InsideTunnel (wallInterval layout.wallRank (outer.gap (route.host (Fin.last bLength))))
      (wallInterval layout.wallRank west.succ) ∧
    ¬ ∃ q, outer.AdjacentOnSide (west.val%2) (route.host (Fin.last bLength)) q := by
  let t := wallInterval layout.wallRank
  have westTurn : (word west).switchWalls = false := by rw [westKind]; rfl
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have overlaps : west.succ = east.castSucc := Fin.ext adjacent
  have aFirst : outer.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using aStart)
  have aNested : InsideTunnel (t (outer.gap 0)) (t east.castSucc) := by
    rw [aFirst]
    simpa only [turnInner,turnOuter,eastKind,ite_true] using layout.turn_inner_inside east eastTurn
  let ceiling : JunctionInterval n 0 := ⟨east.val,east.isLt.le⟩
  let host := route.host (Fin.last bLength)
  have ceilingGap : ceiling.gap 0 = east.castSucc := rfl
  let constant : ceiling.RayProjection middle layout :=
    ⟨fun _ => 0, fun p => by
      change InsideTunnel (t (middle.gap p)) (t (ceiling.gap 0))
      rw [ceilingGap]
      exact inside p,fun _ => Or.inl rfl⟩
  have noShared (p : Fin (aLength+1)) (q : Fin 1) : outer.gap p ≠ ceiling.gap q := by
    intro eq
    have val := congrArg Fin.val eq
    change outer.start+p.val = east.val+q.val at val
    have qzero : q.val = 0 := by have := q.isLt; omega
    omega
  have startInside : ceiling.ContainsGap layout (constant.host 0) (outer.gap (route.host 0)) := by
    change InsideTunnel (t (outer.gap (route.host 0))) (t (ceiling.gap 0))
    rw [start,ceilingGap]
    exact aNested
  have hostInside := route.nesting_of_start constant aRays (fun j => j.elim0) (fun _ j => j.elim0)
    noShared startInside (Fin.last bLength)
  change InsideTunnel (t (outer.gap host)) (t east.castSucc) at hostInside
  refine ⟨overlaps ▸ hostInside, ?_⟩
  intro face
  have atWest : middle.gap (Fin.last bLength) = west.castSucc := Fin.ext bEnd
  have lastHeld : InsideTunnel (t west.castSucc) (t (outer.gap host)) := by
    have last := route.contains (Fin.last bLength)
    rwa [ContainsGap,atWest] at last
  change ∃ q, outer.AdjacentOnSide (west.val % 2) host q at face
  obtain ⟨q,j,side,near | near⟩ := face
  all_goals
    have distinct : outer.junction j ≠ west := by
      intro eq
      have val := congrArg Fin.val eq
      change outer.start+j.val = west.val at val
      omega
    have incident : outer.gap host = (outer.junction j).castSucc ∨
        outer.gap host = (outer.junction j).succ := by
      first | exact Or.inl (near.1 ▸ outer.gap_castSucc j) | exact Or.inr (near.1 ▸ outer.gap_succ j)
    have westNotEast : Junction.west ≠ .east := by decide
    have forces := layout.same_side_ray_turn_force_inside distinct side (aRays j) westTurn incident
    simp only [turnInner,turnOuter,westKind,westNotEast,ite_false,overlaps] at forces
    exact Nat.lt_asymm (forces lastHeld).1 hostInside.1

private theorem forward_projection_finishes_at_far_host
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < aLength)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (adjacent : west.val+1 = east.val) (aStart : outer.start = east.val+1)
    (bEnd : middle.start+bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (route : outer.RayProjection middle layout) (start : route.host 0 = 0) :
    route.host (Fin.last bLength) = Fin.last aLength ∧ west.val%2 = (outer.start+aLength)%2 ∧
    InsideTunnel (wallInterval layout.wallRank (outer.gap (Fin.last aLength)))
      (wallInterval layout.wallRank west.succ) := by
  obtain ⟨nested,noNeighbor⟩ := forward_projection_end_at_west outer middle layout aRays
    westKind eastKind adjacent aStart bEnd inside route start
  let host := route.host (Fin.last bLength)
  have atFar : host = Fin.last aLength := by
    by_contra earlier
    apply noNeighbor
    by_cases init : host = 0
    · let f : Fin aLength := ⟨0,marked⟩
      have page : (outer.junction f).val % 2 = west.val % 2 := by
        change (outer.start+0)%2 = _
        omega
      exact ⟨f.succ,f,page,Or.inl ⟨init,rfl⟩⟩
    · exact outer.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide))
        (Nat.pos_of_ne_zero (fun zero => init (Fin.ext zero))) (Fin.lt_last_iff_ne_last.mpr earlier)
  have page : west.val%2 = (outer.start+aLength)%2 := by
    by_contra different
    let lastRay : Fin aLength := ⟨aLength-1,by omega⟩
    have incident : (outer.junction lastRay).val % 2 = west.val % 2 := by
      change (outer.start+(aLength-1))%2 = west.val%2
      omega
    apply noNeighbor
    exact ⟨lastRay.castSucc,lastRay,incident,Or.inr
      ⟨atFar.trans (Fin.ext (by change aLength = aLength-1+1; omega)),rfl⟩⟩
  exact ⟨atFar,page,atFar ▸ nested⟩


/-- Two adjacent turns can enclose the start of both ray runs. If
the second run starts inside the first, projection along the second
run reaches the first run's far end. -/
theorem exists_forward_projection_under_adjacent_turns
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (adjacent : west.val+1 = east.val) (aStart : outer.start = east.val+1)
    (bEnd : middle.start+bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ route.host (Fin.last k) = Fin.last aLength := by
  obtain ⟨k,within,route,start,last⟩ := exists_forward_prefix_projection_inside_east outer middle
    layout aRays bRays eastKind aStart (by omega) inside begins
  rcases last with reached | same
  · exact ⟨k,within,route,start,reached⟩
  · subst k
    change outer.RayProjection middle layout at route
    by_cases marked : 0 < aLength
    · exact ⟨bLength,le_rfl,route,start,(forward_projection_finishes_at_far_host outer middle layout
        marked aRays westKind eastKind adjacent aStart bEnd inside route start).1⟩
    · have empty : aLength = 0 := by omega
      exact ⟨bLength,le_rfl,route,start,Fin.ext (by have h := (route.host (Fin.last bLength)).isLt; omega)⟩

/-- The maximal floor projection reaches the far host. It either leaves
that host across a ray, or reaches the enclosing west turn on the page
opposite the last host boundary. -/
theorem exists_forward_projection_to_ray_or_west
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < aLength)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (adjacent : west.val+1 = east.val) (aStart : outer.start = east.val+1)
    (bEnd : middle.start+bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ route.host (Fin.last k) = Fin.last aLength ∧
      ((∃ exit : Fin bLength, exit.val = k ∧ (middle.junction exit).val % 2 = (outer.start+aLength)%2 ∧
        ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ) ∨
        k = bLength ∧ west.val%2 = (outer.start+aLength)%2 ∧
          InsideTunnel (wallInterval layout.wallRank (outer.gap (Fin.last aLength)))
            (wallInterval layout.wallRank west.succ)) := by
  obtain ⟨k,within,route,start,complete⟩ := exists_maximal_forward_projection_inside_east outer middle
    layout marked aRays bRays eastKind aStart (by omega) inside begins
  rcases complete with full | ⟨exit,whereExit,atFar,side,leaves⟩
  · subst k
    change outer.RayProjection middle layout at route
    obtain ⟨atFar,page,hostInside⟩ := forward_projection_finishes_at_far_host outer middle layout
      marked aRays westKind eastKind adjacent aStart bEnd inside route start
    exact ⟨bLength,le_rfl,route,start,atFar,Or.inr ⟨rfl,page,hostInside⟩⟩
  · refine ⟨k,within,route,start,atFar,Or.inl ⟨exit,whereExit,?_,leaves⟩⟩
    change (middle.junction exit).val % 2 ≠ (outer.start+(aLength-1)) % 2 at side
    omega

/-- When the marked inner run has an odd number of rays, the floor
leaves its final host on the page of the entry east turn. -/
theorem exists_forward_projection_with_far_exit_under_adjacent_turns
    {n aLength bLength : Nat} (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (odd : aLength % 2 = 1)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (adjacent : west.val+1 = east.val) (aStart : outer.start = east.val+1)
    (bEnd : middle.start+bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ route.host (Fin.last k) = Fin.last aLength ∧
        ∃ exit : Fin bLength, exit.val = k ∧ (middle.junction exit).val % 2 = east.val % 2 ∧
          ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ := by
  obtain ⟨k,within,route,start,atFar,ray | westEnd⟩ :=
    exists_forward_projection_to_ray_or_west outer middle layout (by omega) aRays bRays
      westKind eastKind adjacent aStart bEnd inside begins
  · obtain ⟨exit,whereExit,side,leaves⟩ := ray
    exact ⟨k,within,route,start,atFar,exit,whereExit,by omega,leaves⟩
  · exact (by have page := westEnd.2.1; omega : False).elim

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
  apply outer.exists_prefix_projection_from_east_of_even_prefixes middle layout outerRays eastKind outerEnd starts
  intro k within _ _
  have reads (j : Fin k) : (word ((middle.takePrefix k within.le).junction j)).switchWalls = true :=
    middleRays ⟨j.val, j.isLt.trans within⟩
  simp [reads]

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

/-- Traverse both runs of a projection backwards. -/
def RayProjection.reverse_traversal (proj : outer.RayProjection middle layout) :
    outer.reversed.RayProjection middle.reversed layout.reverse where
  host p := (proj.host p.rev).rev
  contains p := by
    simpa only [ContainsGap, wallInterval, TunnelWallOrder.reverse, reversed_gap, Fin.rev_rev] using
      proj.contains p.rev
  follows j := by
    have moved := proj.follows j.rev
    rw [← Fin.rev_castSucc, ← Fin.rev_succ] at moved
    rcases moved with stay | ⟨k, page, slots⟩
    · exact Or.inl (congrArg Fin.rev stay.symm)
    · refine Or.inr ⟨k.rev, ?_, ?_⟩
      · have left := (outer.junction k).isLt
        have right := (middle.junction j.rev).isLt
        rw [reversed_junction, reversed_junction, Fin.rev_rev]
        simp only [Fin.val_rev]
        omega
      · rcases slots with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by simpa only [Fin.rev_succ] using congrArg Fin.rev b,
            by simpa only [Fin.rev_castSucc] using congrArg Fin.rev a⟩
        · exact Or.inr ⟨by simpa only [Fin.rev_castSucc] using congrArg Fin.rev b,
            by simpa only [Fin.rev_succ] using congrArg Fin.rev a⟩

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

/-- A maximal projection from the east turn includes every host reached
by an anchored prefix projection. -/
theorem reaches_far_end_in_maximal_projection
    {outer : JunctionInterval n length} {middle : JunctionInterval n middleLength}
    {layout : TunnelWallOrder first word}
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (reachable : outer.ReachesFarEnd middle layout)
    {k : Nat} {within : k ≤ middleLength} (route : outer.RayProjection (middle.takePrefix k within) layout)
    (start : route.host 0 = Fin.last length)
    (ending : k = middleLength ∨
      ∃ edge : Fin middleLength, edge.val = k ∧ route.host (Fin.last k) = 0 ∧
        ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) :
    ∃ p : Fin (k+1), route.host p = 0 := by
  rcases ending with full | ⟨edge,idx,host,_⟩
  · obtain ⟨j,inside,part,prefixStart,prefixFinish⟩ := reachable
    have le : j ≤ k := full.symm ▸ inside
    have same := route.host_eq_on_common_prefix part outerRays (start.trans prefixStart.symm) j le le_rfl
    exact ⟨⟨j,Nat.lt_succ_of_le le⟩,same.trans prefixFinish⟩
  · exact ⟨Fin.last k,host⟩

/-- Every change of host uses a ray, and that ray moves by one host.
A projection reaching the far end therefore uses at least as many
rays as the outer run. -/
theorem ReachesFarEnd.outer_length_le_ray_count {outer : JunctionInterval n length}
    {middle : JunctionInterval n middleLength} {layout : TunnelWallOrder first word}
    (reaches : outer.ReachesFarEnd middle layout)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true) :
    length ≤ (Finset.univ.filter fun j : Fin middleLength => (word (middle.junction j)).switchWalls).card := by
  obtain ⟨k, within, proj, starts, finish⟩ := reaches
  let part := middle.takePrefix k within
  let count (p : Fin (k+1)) :=
    (Finset.univ.filter fun j : Fin k => j.val < p.val ∧ (word (part.junction j)).switchWalls).card
  have counts (j : Fin k) : count j.succ = count j.castSucc + (if (word (part.junction j)).switchWalls then 1 else 0) := by
    let before := Finset.univ.filter fun i : Fin k => i.val < j.castSucc.val ∧ (word (part.junction i)).switchWalls
    have pieces : (Finset.univ.filter fun i : Fin k => i.val < j.succ.val ∧ (word (part.junction i)).switchWalls) =
        if (word (part.junction j)).switchWalls then insert j before else before := by
      ext i
      simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      by_cases same : i = j
      · subst i
        cases ray : (word (part.junction j)).switchWalls <;> simp [ray]
      · have different : i.val ≠ j.val := fun eq => same (Fin.ext eq)
        have lt : i.val < j.val + 1 ↔ i.val < j.val := by omega
        cases (word (part.junction j)).switchWalls <;> simp [same, lt]
    change _ = before.card + _
    dsimp only [count]
    rw [pieces]
    by_cases ray : (word (part.junction j)).switchWalls = true
    · rw [ite_eq_left ray, ite_eq_left ray, Finset.card_insert_of_notMem]
      simp [before]
    · simp only [ite_eq_right ray, Nat.add_zero]
  have moves (j : Fin k) : (proj.host j.castSucc).val ≤ (proj.host j.succ).val +
      (if (word (part.junction j)).switchWalls then 1 else 0) := by
    cases ray : (word (part.junction j)).switchWalls
    · rw [proj.host_eq_of_turn outerRays ray]
      simp
    · simp only [↓reduceIte]
      rcases proj.follows j with same | ⟨i, _, ⟨left, right⟩ | ⟨left, right⟩⟩
      · simp [same]
      · simp [left, right]
        omega
      · simp [left, right]
  have traverses (p : Fin (k+1)) : length ≤ (proj.host p).val + count p := by
    induction p using Fin.induction with
    | zero => simp [starts, count]
    | succ j ih =>
      have changeHost := moves j
      rw [counts]
      omega
  have enough := traverses (Fin.last k)
  let rays := Finset.univ.filter fun j : Fin k => (word (part.junction j)).switchWalls
  have total : count (Fin.last k) = rays.card := by simp [count, rays]
  rw [finish, Fin.val_zero, Nat.zero_add, total] at enough
  have sub : rays.image (Fin.castLE within) ⊆ Finset.univ.filter (fun j : Fin middleLength =>
      (word (middle.junction j)).switchWalls) := by
    intro j mem
    obtain ⟨i, counted, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp counted).2⟩
  exact enough.trans ((Finset.card_image_of_injective rays (Fin.castLE_injective within)).symm.trans_le
    (Finset.card_le_card sub))

private theorem marker_count_reverse (middle : JunctionInterval n middleLength)
    (word : Fin n → Junction) (marker : Junction → Bool)
    (invariant : ∀ j, marker j.reverseTurn = marker j) :
    (Finset.univ.filter fun j : Fin middleLength => marker ((word (middle.reversed.junction j).rev).reverseTurn)).card =
    (Finset.univ.filter fun j : Fin middleLength => marker (word (middle.junction j))).card := by
  classical
  have image : ((Finset.univ.filter fun j : Fin middleLength => marker (word (middle.junction j))).image Fin.rev) =
      Finset.univ.filter fun j : Fin middleLength => marker ((word (middle.reversed.junction j).rev).reverseTurn) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, reversed_junction,
      Fin.rev_rev, invariant]
    constructor
    · rintro ⟨k, ray, rfl⟩
      simpa only [Fin.rev_rev] using ray
    · intro ray
      exact ⟨j.rev, ray, Fin.rev_rev j⟩
  rw [← image, Finset.card_image_of_injective _ Fin.rev_injective]

/-- Once both anchored projections span an even-turn valley, one of them
reaches its far host. The choice is determined by their nesting order. -/
theorem one_anchored_projection_reaches_of_even_turns {n a m b : Nat}
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {left : JunctionInterval n a} {middle : JunctionInterval n m} {right : JunctionInterval n b}
    (opening : left.RayProjection middle layout)
    (closing : right.reversed.RayProjection middle.reversed layout.reverse)
    (leftRays : ∀ i, (word (left.junction i)).switchWalls = true)
    (rightRays : ∀ i, (word (right.junction i)).switchWalls = true)
    {east west : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (leftEnd : left.start + a = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start + m = west.val) (rightStart : right.start = west.val+1)
    (openingStart : opening.host 0 = Fin.last a) (closingStart : closing.host 0 = Fin.last b)
    (even : Even (Finset.univ.filter fun i : Fin m => !(word (middle.junction i)).switchWalls).card) :
    opening.host (Fin.last m) = 0 ∨ closing.host (Fin.last m) = 0 := by
  classical
  by_cases openingFar : opening.host (Fin.last m) = 0
  · exact Or.inl openingFar
  by_cases closingFar : closing.host (Fin.last m) = 0
  · exact Or.inr closingFar
  let backward := closing.unreverse
  have gaps (p : Fin (a+1)) (q : Fin (b+1)) : left.gap p ≠ right.gap q := by
    intro eq
    have vals := congrArg Fin.val eq
    change left.start+p.val = right.start+q.val at vals
    have bound := p.isLt
    omega
  have cuts (p : Fin a) (q : Fin b) : left.junction p ≠ right.junction q := by
    intro eq
    exact gaps p.castSucc q.castSucc (by simp only [gap_castSucc, eq])
  have order := LaminarTunnels.containers_comparable (layout.laminar (gaps (opening.host 0) (backward.host 0)))
    (layout.ordered (middle.gap 0)).le (opening.contains 0) (backward.contains 0)
  rcases order with under | above
  · have nested := opening.nesting_of_start backward leftRays rightRays cuts gaps under (Fin.last m)
    have atWest : backward.host (Fin.last m) = 0 := by
      change (closing.host (Fin.last m).rev).rev = 0
      rw [Fin.rev_last, closingStart, Fin.rev_last]
    have westGap : right.gap 0 = west.succ := Fin.ext (by simpa [gap] using rightStart)
    exact (opening.cannot_finish_inside_west_outer_of_even_turns leftRays even leftEnd middleStart middleEnd
      eastKind westKind openingStart openingFar (by simpa only [ContainsGap, atWest, westGap] using nested)).elim
  · have eastGap : left.gap (Fin.last a) = east.castSucc := Fin.ext leftEnd
    have atEast : backward.host 0 = (closing.host (Fin.last m)).rev := by
      change (closing.host (0 : Fin (m+1)).rev).rev = _
      rw [Fin.rev_zero]
    have nested : InsideTunnel
        (wallInterval layout.reverse.wallRank (right.reversed.gap (closing.host (Fin.last m))))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
      simpa only [wallInterval, TunnelWallOrder.reverse, reversed_gap, Fin.rev_rev, Fin.rev_succ,
        openingStart, eastGap, atEast] using above
    let backWord := fun j : Fin n => (word j.rev).reverseTurn
    have reverseEast : backWord west.rev = .east := by simp [backWord, westKind, Junction.reverseTurn]
    have reverseWest : backWord east.rev = .west := by simp [backWord, eastKind, Junction.reverseTurn]
    have endRight : right.reversed.start+b = west.rev.val := by
      have fit := right.fits
      simp only [reversed, Fin.val_rev]
      omega
    have startMiddle : middle.reversed.start = west.rev.val + 1 := by
      have bound := west.isLt
      simp only [reversed, Fin.val_rev]
      omega
    have endMiddle : middle.reversed.start+m = east.rev.val := by
      have fit := middle.fits
      simp only [reversed, Fin.val_rev]
      omega
    have reverseRays (i : Fin b) : (backWord (right.reversed.junction i)).switchWalls = true := by
      simpa only [backWord, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using rightRays i.rev
    have reversedCount := marker_count_reverse middle word (fun j => !j.switchWalls)
      (by simp only [Junction.switchWalls_reverseTurn, implies_true])
    exact (closing.cannot_finish_inside_west_outer_of_even_turns reverseRays (reversedCount ▸ even) endRight
      startMiddle endMiddle reverseEast reverseWest closingStart closingFar nested).elim

/-- The two projections in a static valley cannot both stop short of
their far ends. The path between the valley turns may itself turn if
its prefix and total turn counts satisfy the parity conditions. -/
theorem valley_reaches_far_end_of_even_prefixes {rightLength : Nat}
    (left : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (right : JunctionInterval n rightLength) (layout : TunnelWallOrder first word)
    (leftRays : ∀ j : Fin length, (word (left.junction j)).switchWalls = true)
    (rightRays : ∀ j : Fin rightLength, (word (right.junction j)).switchWalls = true)
    {east west : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (leftEnd : left.start+length = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start+middleLength = west.val) (rightStart : right.start = west.val+1)
    (evenBefore : middle.EvenPrefixesOnSide word (east.val%2))
    (evenBeforeRev : middle.reversed.EvenPrefixesOnSide (fun j => (word j.rev).reverseTurn) (west.rev.val%2))
    (evenMiddle : Even (Finset.univ.filter fun j : Fin middleLength => !(word (middle.junction j)).switchWalls).card) :
    left.ReachesFarEnd middle layout ∨ right.reversed.ReachesFarEnd middle.reversed layout.reverse := by
  classical
  let reversedWord := fun j : Fin n => (word j.rev).reverseTurn
  have reverseEast : reversedWord west.rev = .east := by simp [reversedWord, westKind, Junction.reverseTurn]
  have rightEndRev : right.reversed.start+rightLength = west.rev.val := by
    have fit := right.fits
    simp only [reversed, Fin.val_rev]
    omega
  have middleStartRev : middle.reversed.start = west.rev.val+1 := by
    have bound := west.isLt
    simp only [reversed, Fin.val_rev]
    omega
  have rightRaysRev (j : Fin rightLength) : (reversedWord (right.reversed.junction j)).switchWalls = true := by
    simpa only [reversedWord, reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using rightRays j.rev
  obtain ⟨k, hk, a, aStart, aEnd⟩ := left.exists_prefix_projection_from_east_of_even_prefixes middle layout
    leftRays eastKind leftEnd middleStart evenBefore
  by_cases aFar : a.host (Fin.last k) = 0
  · exact Or.inl ⟨k, hk, a, aStart, aFar⟩
  have aFull := aEnd.resolve_left aFar
  subst k
  change left.RayProjection middle layout at a
  obtain ⟨k, hk, reverse, reverseStart, reverseEnd⟩ := right.reversed.exists_prefix_projection_from_east_of_even_prefixes
    middle.reversed layout.reverse rightRaysRev reverseEast rightEndRev middleStartRev evenBeforeRev
  by_cases reverseFar : reverse.host (Fin.last k) = 0
  · exact Or.inr ⟨k, hk, reverse, reverseStart, reverseFar⟩
  have reverseFull := reverseEnd.resolve_left reverseFar
  subst k
  change right.reversed.RayProjection middle.reversed layout.reverse at reverse
  rcases one_anchored_projection_reaches_of_even_turns layout a reverse leftRays rightRays
    eastKind westKind leftEnd middleStart middleEnd rightStart aStart reverseStart evenMiddle with far | far
  · exact (aFar far).elim
  · exact (reverseFar far).elim

/-- With the parity conditions for both projections, a static valley
has at least as many middle rays as one of its outer runs. -/
theorem valley_outer_length_le_ray_count_of_even_prefixes {rightLength : Nat}
    (left : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (right : JunctionInterval n rightLength) (layout : TunnelWallOrder first word)
    (leftRays : ∀ j : Fin length, (word (left.junction j)).switchWalls = true)
    (rightRays : ∀ j : Fin rightLength, (word (right.junction j)).switchWalls = true)
    {east west : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (leftEnd : left.start+length = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start+middleLength = west.val) (rightStart : right.start = west.val+1)
    (evenBefore : middle.EvenPrefixesOnSide word (east.val%2))
    (evenBeforeRev : middle.reversed.EvenPrefixesOnSide (fun j => (word j.rev).reverseTurn) (west.rev.val%2))
    (evenMiddle : Even (Finset.univ.filter fun j : Fin middleLength => !(word (middle.junction j)).switchWalls).card) :
    let rays := (Finset.univ.filter fun j : Fin middleLength => (word (middle.junction j)).switchWalls).card
    length ≤ rays ∨ rightLength ≤ rays := by
  rcases valley_reaches_far_end_of_even_prefixes left middle right layout leftRays rightRays eastKind westKind
    leftEnd middleStart middleEnd rightStart evenBefore evenBeforeRev evenMiddle with reaches | reaches
  · exact Or.inl (reaches.outer_length_le_ray_count leftRays)
  · have reverseRays (j : Fin rightLength) :
        ((word ((right.reversed.junction j).rev)).reverseTurn).switchWalls = true := by
      simpa only [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using rightRays j.rev
    have bound := reaches.outer_length_le_ray_count reverseRays
    rw [marker_count_reverse middle word Junction.switchWalls Junction.switchWalls_reverseTurn] at bound
    exact Or.inr bound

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
  apply valley_reaches_far_end_of_even_prefixes left middle right layout leftRays rightRays eastKind westKind
    leftEnd middleStart middleEnd rightStart
  · intro k within _ _
    have reads (j : Fin k) : (word ((middle.takePrefix k within.le).junction j)).switchWalls = true :=
      middleRays ⟨j.val, j.isLt.trans within⟩
    simp [reads]
  · intro k within _ _
    have reads (j : Fin k) :
        ((word (((middle.reversed.takePrefix k within.le).junction j).rev)).reverseTurn).switchWalls = true := by
      let j' : Fin middleLength := ⟨j.val, j.isLt.trans within⟩
      change ((word ((middle.reversed.junction j').rev)).reverseTurn).switchWalls = true
      simpa only [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn] using middleRays j'.rev
    simp [reads]
  · simp [middleRays]

end MapFolding.JunctionInterval
