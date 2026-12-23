import MapFolding.TerminalTailMatching
import MapFolding.TerminalDescentProjection

/-! Match the part of the terminal run visited by an exterior floor projection. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayMatching RayProjection

/-- Restrict to the hosts from the smallest visited host through the
original last host. The restricted projection reaches its far end. -/
theorem RayProjection.reaches_far_end_on_visited_suffix
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays : List Ray} {size : Nat}
    {outer : JunctionInterval n outerRays.length} {middle : JunctionInterval n size}
    {layout : TunnelWallOrder first word}
    (route : outer.RayProjection middle layout)
    (starts : route.host 0 = Fin.last outerRays.length)
    (reads : ∀ j, word (outer.junction j) = (outerRays.get j).junction) :
    ∃ p : Fin (size+1), let cut := (route.host p).val
      ∃ within : (outerRays.drop cut).length ≤ outerRays.length,
        let suffix := outer.takeSuffix (outerRays.drop cut).length within
        (∀ j, word (suffix.junction j) = ((outerRays.drop cut).get j).junction) ∧
        suffix.ReachesFarEnd middle layout ∧ ∀ q, cut ≤ (route.host q).val := by
  classical
  obtain ⟨p,_,lowest⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (size+1)))
    (fun p => (route.host p).val) ⟨0,Finset.mem_univ _⟩
  let cut := (route.host p).val
  have bound : cut ≤ outerRays.length := Nat.le_of_lt_succ (route.host p).isLt
  let rays := outerRays.drop cut
  have len : rays.length = outerRays.length-cut := List.length_drop
  have within : rays.length ≤ outerRays.length := by omega
  have offset : outerRays.length-rays.length = cut := by omega
  let suffix := outer.takeSuffix rays.length within
  have stays (q : Fin (size+1)) : cut ≤ (route.host q).val := lowest q (Finset.mem_univ _)
  let restricted := route.restrictHostSuffix rays.length within (by simpa only [offset] using stays)
  have start : restricted.host 0 = Fin.last rays.length := Fin.ext (by
    change (route.host 0).val - (outerRays.length-rays.length) = rays.length
    rw [starts,Fin.val_last,offset,len])
  have finish : restricted.host p = 0 := Fin.ext (by
    change cut - (outerRays.length-rays.length) = 0
    rw [offset,Nat.sub_self])
  refine ⟨p,within,?_,?_,stays⟩
  · change ∀ j : Fin rays.length, word (suffix.junction j) = (rays.get j).junction
    intro j
    let i : Fin outerRays.length := ⟨cut+j.val,by have := j.isLt; omega⟩
    have same : suffix.junction j = outer.junction i := Fin.ext (by
      change outer.start+(outerRays.length-rays.length)+j.val = outer.start+(cut+j.val)
      rw [offset,Nat.add_assoc])
    rw [same,reads]
    simp only [rays,i,List.get_eq_getElem,List.getElem_drop]
  · let clipped := restricted.takePrefix p.val (Nat.le_of_lt_succ p.isLt)
    refine ⟨p.val,Nat.le_of_lt_succ p.isLt,clipped,start,?_⟩
    change restricted.host ((Fin.last p.val).castLE _) = 0
    have point : (Fin.last p.val).castLE (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) = p := Fin.ext rfl
    rw [point,finish]

/-- A projection using all of the floor and stopping short of the terminal
end matches a proper prefix of the terminal tail to that floor. -/
theorem arrangable_of_terminal_tail_prefix_at_rays
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    {border entry : Fin n}
    (outerEnd : outer.start+outerRays.length = border.val) (borderRay : (word border).switchWalls = true)
    (middleBeg : middle.start = entry.val+1) (page : border.val%2 = entry.val%2)
    (entryInside : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length) (short : ∀ p, route.host p ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ outerRays.length ∧
      Arrangable 0 (balance middleRays - balance (outerRays.drop k))
        (outerRays.drop k).reverse middleRays := by
  obtain ⟨p,within,reads,reaches,_⟩ := route.reaches_far_end_on_visited_suffix start outerReads
  let k := (route.host p).val
  have positive : 0 < k := Nat.pos_of_ne_zero fun eq => short p (Fin.ext eq)
  have fits : k ≤ outerRays.length := Nat.le_of_lt_succ (route.host p).isLt
  let suffix := outer.takeSuffix (outerRays.drop k).length within
  have len : (outerRays.drop k).length = outerRays.length-k := List.length_drop
  have atEnd : suffix.start + (outerRays.drop k).length = border.val := by
    change outer.start + (outerRays.length-(outerRays.drop k).length) + (outerRays.drop k).length = border.val
    omega
  have sameGap : suffix.gap (Fin.last (outerRays.drop k).length) = outer.gap (Fin.last outerRays.length) :=
    Fin.ext (by
      change outer.start + (outerRays.length-(outerRays.drop k).length) + (outerRays.drop k).length =
        outer.start + outerRays.length
      omega)
  exact ⟨k,positive,fits,arrangable_of_tail_projection_at_rays suffix middle layout reads middleReads
    atEnd borderRay middleBeg page entryInside (sameGap ▸ phase) reaches⟩

/-- Read the visited hosts as a matched terminal prefix followed by
a nonempty remainder. -/
theorem arrangable_of_reversed_tail_prefix
    {n : Nat} {first : Bool} {word : Fin n → Junction} {tailRays priorRays : List Ray}
    (tail : JunctionInterval n tailRays.length) (prior : JunctionInterval n priorRays.length)
    (layout : TunnelWallOrder first word)
    (tailReads : ∀ j, word (tail.junction j) = (tailRays.get j).junction)
    (priorReads : ∀ j, word (prior.junction j) = (priorRays.get j).junction)
    {entry departure : Fin n}
    (tailAt : tail.start = departure.val+1) (priorAt : prior.start+priorRays.length = entry.val)
    (entryRay : (word entry).switchWalls = true) (departureRay : (word departure).switchWalls = true)
    (page : departure.val%2 = entry.val%2)
    (inner : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank departure.castSucc))
    (phase : tunnelPhase first word entry.succ = tunnelPhase first word departure.castSucc)
    (route : (reverseRayRun tailRays tail).RayProjection (reverseRayRun priorRays prior) layout.reverse)
    (start : route.host 0 = Fin.last tailRays.reverse.length) (short : ∀ p, route.host p ≠ 0) :
    ∃ matched rest : List Ray, tailRays = matched ++ rest ∧ rest ≠ [] ∧
      Arrangable 0 (balance priorRays - balance matched) matched priorRays.reverse := by
  obtain ⟨facet,begins,reversePage,insideReversed,reversalPhase⟩ :=
    reversed_tail_boundary tail prior layout tailAt priorAt entryRay departureRay page inner phase
  have reversedRay : ((word departure.rev.rev).reverseTurn).switchWalls = true := by
    simpa only [Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  obtain ⟨k,positive,fits,fit⟩ := arrangable_of_terminal_tail_prefix_at_rays _ _ layout.reverse
    (reverseRayRun_read tailRays tail tailReads) (reverseRayRun_read priorRays prior priorReads)
    facet reversedRay begins reversePage insideReversed reversalPhase route start short
  let matched := (tailRays.reverse.drop k).reverse
  let rest := (tailRays.reverse.take k).reverse
  have split : tailRays = matched ++ rest := by
    have h := congrArg List.reverse (List.take_append_drop k tailRays.reverse)
    simpa only [matched,rest,List.reverse_append,List.reverse_reverse] using h.symm
  have nonempty : rest ≠ [] := by
    have within : k ≤ tailRays.length := by simpa only [List.length_reverse] using fits
    intro empty
    have len := congrArg List.length empty
    simp only [rest,List.length_reverse,List.length_take,List.length_nil,min_eq_left within] at len
    exact positive.ne' len
  exact ⟨matched,rest,split,nonempty,by simpa only [matched,balance_reverse] using fit⟩

end MapFolding.JunctionInterval
