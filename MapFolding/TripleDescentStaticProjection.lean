import MapFolding.TripleDescentCombinedFloor
import MapFolding.ProjectionBalancedExcursion

/-! Compose the two static projections of a combined floor. -/

namespace MapFolding.GluingCandidate

open RayMatching JunctionInterval

private theorem reverse_interval_letters {n m : Nat} (middle : JunctionInterval n m)
    (word : Fin n → Junction) :
    List.ofFn (middle.reversed.letters (fun j => (word j.rev).reverseTurn)) =
      reverseWord (List.ofFn (middle.letters word)) := by
  apply List.ext_getElem
  · simp
  · intro i lo hi
    simp only [reverseWord, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
      letters, Function.comp_apply, reversed_junction, Fin.rev_rev]
    congr 3
    apply Fin.ext
    simp [Fin.val_rev, List.length_ofFn]
    omega

private theorem reverse_ray_letters (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro r _
  cases r <;> rfl

private theorem count_turns_in_rays (rays : List Ray) :
    (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    change (r.junction :: valleyLabels rays).countP (fun j => !j.switchWalls) = 0
    rw [List.countP_cons, ih]
    cases r <;> rfl

/-- An opening and a closing projection through a triple descent yield
one of the combined-floor matches if neither passes its entering host
while crossing the matched middle descent and its lower prefix. Each
projection may stop as soon as it reaches its far end. -/
theorem CombinedTripleDescentFloor.of_two_anchored_projections
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    {left earlier middle lower tail final : List Ray}
    (shape : w = valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
      valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final)
    (center : Arrangable 0 0 middle.reverse lower)
    {m : Nat} {a : JunctionInterval w.length left.length} {host : JunctionInterval w.length m}
    {f : JunctionInterval w.length final.length}
    {p q : Nat} {openingFits : p ≤ m} {closingFits : q ≤ m}
    (opening : a.RayProjection (host.takePrefix p openingFits) layout)
    (closing : f.reversed.RayProjection (host.reversed.takePrefix q closingFits) layout.reverse)
    (leftRays : ∀ i, w.get (a.junction i) = (left.get i).junction)
    (finalRays : ∀ i, w.get (f.junction i) = (final.get i).junction)
    (floorRead : List.ofFn (host.letters w.get) = valleyLabels earlier ++
      ([Junction.east] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels lower) ++ valleyLabels tail)
    {east west : Fin w.length} (eastKind : w.get east = Junction.east) (westKind : w.get west = Junction.west)
    (leftEnd : a.start + left.length = east.val) (floorStart : host.start = east.val+1)
    (floorEnd : host.start + m = west.val) (finalStart : f.start = west.val+1)
    (openingStart : opening.host 0 = Fin.last left.length) (closingStart : closing.host 0 = Fin.last final.length)
    (openingStops : opening.host (Fin.last p) = 0 ∨ p = m)
    (closingStops : closing.host (Fin.last q) = 0 ∨ q = m)
    (openingStays : ∀ entry p : Fin (p+1), entry.val = earlier.length → entry.val ≤ p.val →
      p.val ≤ earlier.length + middle.length + lower.length + 2 →
      (opening.host entry).val ≤ (opening.host p).val)
    (closingStays : ∀ entry p : Fin (q+1), entry.val = tail.length → entry.val ≤ p.val →
      p.val ≤ tail.length + lower.length + middle.length + 2 →
      (closing.host entry).val ≤ (closing.host p).val) :
    CombinedTripleDescentFloor w := by
  let backwardWord := fun j : Fin w.length => (w.get j.rev).reverseTurn
  have reverseRead : List.ofFn (host.reversed.letters backwardWord) = valleyLabels tail.reverse ++
      (valleyLabels lower.reverse ++ [Junction.west] ++ valleyLabels middle.reverse ++ [Junction.west]) ++
      valleyLabels earlier.reverse := by
    rw [show List.ofFn (host.reversed.letters backwardWord) = _ from reverse_interval_letters host w.get, floorRead]
    simp only [reverseWord_append, reverse_ray_letters,
      show reverseWord [Junction.east] = [Junction.west] from rfl, List.append_assoc]
  have even : Even (Finset.univ.filter (fun i : Fin m => !(w.get (host.junction i)).switchWalls)).card := by
    change Even (Finset.univ.filter (fun i : Fin m => !(host.letters w.get i).switchWalls)).card
    rw [← List.countP_ofFn (host.letters w.get) (fun j => !j.switchWalls), floorRead]
    simp only [List.countP_append, count_turns_in_rays]
    decide
  have readsLeft (i : Fin left.length) : (w.get (a.junction i)).switchWalls = true := by
    rw [leftRays]
    cases left.get i <;> rfl
  have readsFinal (i : Fin final.length) : (w.get (f.junction i)).switchWalls = true := by
    rw [finalRays]
    cases final.get i <;> rfl
  have balanceCenter : balance middle = balance lower := by
    simpa only [Int.zero_add, Int.add_zero, balance_reverse] using center.total_balance.symm
  refine ⟨left, earlier, middle, lower, tail, final, shape, center, ?_⟩
  have reachable : opening.host (Fin.last p) = 0 ∨ closing.host (Fin.last q) = 0 := by
    rcases openingStops with far | full
    · exact Or.inl far
    rcases closingStops with far | backFull
    · exact Or.inr far
    subst p q
    exact one_anchored_projection_reaches_of_even_turns layout opening closing readsLeft readsFinal
      eastKind westKind leftEnd floorStart floorEnd finalStart openingStart closingStart even
  rcases reachable with reaches | reaches
  · apply Or.inl
    refine ⟨_, RayProjection.arrangable_after_balanced_excursion (within := openingFits) opening leftRays
      [] middle lower Junction.east (Or.inl rfl) (by simpa [balance] using balanceCenter)
      (by simpa only [valleyLabels, List.map_nil, List.nil_append] using floorRead)
      leftEnd floorStart eastKind openingStart reaches ?_⟩
    simpa using openingStays
  · apply Or.inr
    have outerRead (i : Fin final.reverse.length) :
        backwardWord (f.reversed.junction (i.cast List.length_reverse)) = (final.reverse.get i).junction := by
      simp only [backwardWord, reversed_junction, Fin.rev_rev, finalRays]
      have rayRead : final.get (i.cast List.length_reverse).rev = final.reverse.get i := by
        simp only [List.get_eq_getElem, List.getElem_reverse, Fin.val_rev, Fin.val_cast]
        exact congrArg final.get (Fin.ext (by
          change final.length - (i.val+1) = final.length - 1 - i.val
          omega))
      rw [rayRead]
      cases final.reverse.get i <;> rfl
    let reverseFinal : JunctionInterval w.length final.reverse.length :=
      List.length_reverse.symm ▸ f.reversed
    have direction : backwardWord west.rev = Junction.east := by
      change (w.get west.rev.rev).reverseTurn = Junction.east
      rw [Fin.rev_rev, westKind]
      rfl
    have revEnd : f.reversed.start + final.length = west.rev.val := by
      have fit := f.fits
      simp only [reversed, Fin.val_rev]
      omega
    have revStart : host.reversed.start = west.rev.val+1 := by
      have bound := west.isLt
      simp only [reversed, Fin.val_rev]
      omega
    have castJunction {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y) (i : Fin x) :
        (eq ▸ s).junction i = s.junction (i.cast eq) := by
      subst x
      rfl
    have readCast (i : Fin final.reverse.length) :
        backwardWord (reverseFinal.junction i) = (final.reverse.get i).junction := by
      rw [castJunction List.length_reverse f.reversed i]
      exact outerRead i
    have reindexed {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y)
        (route : s.RayProjection (host.reversed.takePrefix q closingFits) layout.reverse) :
        ∃ moved : (eq ▸ s).RayProjection (host.reversed.takePrefix q closingFits) layout.reverse,
          ∀ p, (moved.host p).val = (route.host p).val := by
      subst x
      exact ⟨route, fun _ => rfl⟩
    obtain ⟨moved, same⟩ := reindexed List.length_reverse f.reversed closing
    have start : moved.host 0 = Fin.last final.reverse.length := by
      apply Fin.ext
      rw [same, closingStart, Fin.val_last, Fin.val_last, List.length_reverse]
    have finish : moved.host (Fin.last q) = 0 := by
      apply Fin.ext
      rw [same, reaches]
      rfl
    have startCast {x y : Nat} (eq : x = y) (s : JunctionInterval w.length y) :
        (eq ▸ s).start = s.start := by
      subst x
      rfl
    have endAt : reverseFinal.start + final.reverse.length = west.rev.val := by
      rw [startCast List.length_reverse f.reversed, List.length_reverse]
      exact revEnd
    have arrange := RayProjection.arrangable_after_balanced_excursion (within := closingFits) moved readCast
      lower.reverse middle.reverse [] Junction.west (Or.inr rfl)
      (by simpa [balance_reverse, balance] using balanceCenter)
      (by simpa only [valleyLabels, List.map_nil, List.append_nil] using reverseRead)
      endAt revStart direction start finish (by
        intro entry p eq le bound
        rw [same entry, same p]
        exact closingStays entry p (by simpa using eq) le (by simpa using bound))
    exact ⟨_, by simpa only [List.reverse_reverse] using arrange⟩

end MapFolding.GluingCandidate
