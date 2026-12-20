import MapFolding.ValleyArrangement
import MapFolding.OneTurnBalance
import Mathlib.Data.List.NodupEquivFin

/-! Read an anchored valley match from compatible ray passages in
a static wall order. -/

namespace MapFolding.RayMatching

/-- Read a north or south ray as a compass junction. -/
def Ray.junction (r : Ray) : Junction :=
  if r = .north then .north else .south

private theorem annotate_length' (start : Int) (rays : List Ray) :
    (annotate start rays).length = rays.length := by
  induction rays generalizing start with
  | nil => rfl
  | cons r rest ih => simp [annotate, ih]

private theorem annotate_at (start : Int) (rays : List Ray) (i : Nat) (bound : i < rays.length) :
    (annotate start rays)[i]'(annotate_length' start rays ▸ bound) =
      (start + balance (rays.take i), rays[i]) := by
  induction rays generalizing start i with
  | nil => simp at bound
  | cons r rest ih =>
    cases i with
    | zero => simp [annotate, balance]
    | succ i =>
      simpa [annotate, balance, Int.add_assoc] using ih (start + r.turn) i (by simpa using bound)

/-- An increasing match of rays at equal prefix balances gives an
anchored arrangement, with the unused balance at the end. -/
theorem arrangable_of_equal_prefix_balances {top bottom : List Ray}
    (matchIndex : Fin top.length ↪o Fin bottom.length)
    (labels : ∀ i, top.get i = bottom.get (matchIndex i))
    (levels : ∀ i, balance (top.take i.val) = balance (bottom.take (matchIndex i).val)) :
    Arrangable 0 (balance bottom - balance top) top bottom := by
  have sub : (annotate 0 top).Sublist (annotate 0 bottom) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e₁ := Fin.castOrderIso (annotate_length' 0 top)
    let e₂ := Fin.castOrderIso (annotate_length' 0 bottom)
    refine ⟨e₁.toOrderEmbedding.trans (matchIndex.trans e₂.symm.toOrderEmbedding), ?_⟩
    intro i
    have first : (annotate 0 top).get i = (0 + balance (top.take (e₁ i).val), top.get (e₁ i)) :=
      annotate_at 0 top i.val (e₁ i).isLt
    have second :
        (annotate 0 bottom).get (e₂.symm (matchIndex (e₁ i))) =
          (0 + balance (bottom.take (matchIndex (e₁ i)).val), bottom.get (matchIndex (e₁ i))) :=
      annotate_at 0 bottom _ (matchIndex (e₁ i)).isLt
    exact first.trans ((Prod.ext (congrArg (0 + ·) (levels (e₁ i))) (labels (e₁ i))).trans second.symm)
  apply (check_iff _ _ _ _).mp
  rw [check, Bool.and_eq_true, List.isSublist_iff_sublist, decide_eq_true_eq]
  exact ⟨sub, by omega⟩

end MapFolding.RayMatching

namespace MapFolding.GluingCandidate

open RayMatching RayFaceAccounting StackAssembly TunnelInsertion TunnelWallOrder

private theorem rayLetter_injective : Function.Injective Ray.junction := by
  intro a b h
  cases a <;> cases b <;> simp_all [Ray.junction]

private theorem rayLetter_switches (r : Ray) : (Ray.junction r).switchWalls = true := by cases r <;> rfl

private theorem signed_rayLetter (r : Ray) : signedRay (Ray.junction r) = r.turn := by cases r <;> rfl

private theorem balance_as_sum (rays : List Ray) : balance rays = ∑ j : Fin rays.length, (rays.get j).turn := by
  induction rays with
  | nil => simp [balance]
  | cons r tail ih =>
    change balance (r :: tail) = ∑ j : Fin (tail.length+1), ((r :: tail).get j).turn
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, balance, ih]
    rfl

private theorem rays_around_east {n : Nat} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    (j : Fin (left.length + (right.length+1)))
    (ne : j ≠ Fin.natAdd left.length (0 : Fin (right.length+1))) :
    (word (interval.junction j)).switchWalls = true := by
  refine Fin.addCases (m := left.length) (n := right.length+1) ?_ ?_ j ne
  · intro i _
    rw [leftAt]
    exact rayLetter_switches _
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact fun neq => (neq rfl).elim
    · intro k _
      rw [rightAt]
      exact rayLetter_switches _

/-- If an east turn lies between two ray sequences, its enclosing end
tunnels have the same signed ray count on an exposed wall path. -/
private theorem balance_of_ray_lists_across_east {n : Nat} {first : Bool} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (old : PartialWallOrder first word interval.columns)
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east)
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    (odd : (left.length + (right.length+1)) % 2 = 1)
    (startExposed : old.Exposed ((interval.start+1)%2) (false, interval.gap 0))
    (finishExposed : old.Exposed ((interval.start+1)%2) (false, interval.gap (Fin.last _)))
    (nested : InsideTunnel (coordinateInterval old.coord (interval.gap (Fin.last _)))
      (coordinateInterval old.coord (interval.gap 0))) :
    balance left = balance right := by
  let turn := Fin.natAdd left.length (0 : Fin (right.length+1))
  have rest := rays_around_east interval leftAt rightAt
  have count := interval.balance_across_one_turn old turn (by rw [eastAt]; rfl)
    rest odd startExposed finishExposed (by rw [ite_eq_left eastAt]; exact nested)
  rw [Fin.sum_univ_add, Fin.sum_univ_succ] at count
  have l : (∑ i : Fin left.length,
      if i.castAdd (right.length+1) < turn then signedRay (word (interval.junction (i.castAdd _)))
      else -signedRay (word (interval.junction (i.castAdd _)))) = balance left := by
    rw [balance_as_sum]
    apply Finset.sum_congr rfl
    intro i _
    have before : i.castAdd (right.length+1) < turn := i.isLt
    rw [ite_eq_left before, leftAt, signed_rayLetter]
  have r : (∑ i : Fin right.length,
      if Fin.natAdd left.length i.succ < turn then signedRay (word (interval.junction (Fin.natAdd _ i.succ)))
      else -signedRay (word (interval.junction (Fin.natAdd _ i.succ)))) = -balance right := by
    rw [balance_as_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have after : ¬ Fin.natAdd left.length i.succ < turn := by
      change ¬ left.length+(i.val+1) < left.length+0
      omega
    rw [ite_eq_right after, rightAt, signed_rayLetter]
  rw [l, r, ite_eq_right (lt_irrefl turn), eastAt] at count
  change balance left + (-0 + -balance right) = 0 at count
  omega

/-- A matched pair of static ray cuts bounds a one-turn interval.
Reversed nesting identifies the compass labels, and exposure of the
two intervening end walls equates the preceding ray balances. -/
private theorem balance_and_label_of_exposed_east_contact {n : Nat} {first : Bool} {word : Fin n → Junction}
    {left right : List Ray} (interval : JunctionInterval n (left.length + (right.length + 1)))
    (layout : TunnelWallOrder first word)
    (leftAt : ∀ i : Fin left.length,
      word (interval.junction (i.castAdd (right.length+1))) = Ray.junction (left.get i))
    (eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east)
    (rightAt : ∀ i : Fin right.length,
      word (interval.junction (Fin.natAdd left.length i.succ)) = Ray.junction (right.get i))
    {a b : Fin n}
    (aAt : interval.gap 0 = a.succ) (bAt : interval.gap (Fin.last _) = b.castSucc)
    (rayA : (word a).switchWalls = true) (rayB : (word b).switchWalls = true)
    (sameSide : a.val % 2 = b.val % 2)
    (nestedBefore : InsideTunnel (wallInterval layout.wallRank b.castSucc) (wallInterval layout.wallRank a.succ))
    (nestedAfter : InsideTunnel (wallInterval layout.wallRank b.succ) (wallInterval layout.wallRank a.castSucc))
    (startExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (a.val%2) (false, a.succ))
    (finishExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (b.val%2) (false, b.castSucc)) :
    balance left = balance right ∧ word a = word b := by
  have start : interval.start = a.val+1 := by
    have values := congrArg Fin.val aAt
    simpa [JunctionInterval.gap] using values
  have finish : interval.start + (left.length+(right.length+1)) = b.val := congrArg Fin.val bAt
  have odd : (left.length+(right.length+1)) % 2 = 1 := by omega
  have side : (interval.start+1)%2 = a.val%2 := by omega
  refine ⟨balance_of_ray_lists_across_east interval (PartialWallOrder.restrict layout interval.columns)
    leftAt eastAt rightAt odd ?_ ?_ ?_, ?_⟩
  · rwa [side, aAt]
  · rwa [side, sameSide, bAt]
  · rw [aAt, bAt]
    exact nestedBefore
  let turn := Fin.natAdd left.length (0 : Fin (right.length + 1))
  have noSwitch : ((interval.letters word) turn).switchWalls = false := by
    change (word (interval.junction turn)).switchWalls = false
    rw [eastAt]
    rfl
  have switches := rays_around_east interval leftAt rightAt
  have samePhase := phase_at_end_of_one_turn (tunnelPhase first word (interval.gap 0))
    noSwitch switches odd
  rw [interval.phase_at, aAt, bAt, tunnelPhase_succ, rayA, Bool.xor_true] at samePhase
  have stepA := layout.step a
  have stepB := layout.step b
  have orderedBefore := layout.ordered b.castSucc
  have orderedAfter := layout.ordered b.succ
  rw [samePhase] at stepB
  cases readA : word a <;> cases readB : word b <;>
    simp only [readA, readB, Junction.switchWalls, Bool.false_eq_true] at rayA rayB ⊢
  all_goals
    cases phase : tunnelPhase first word a.castSucc <;>
      simp only [phase, readA, readB, TunnelStep, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, BelowTunnel] at stepA stepB
  all_goals simp only [InsideTunnel, wallInterval] at nestedBefore nestedAfter
  all_goals simp only [wallInterval] at stepA stepB
  all_goals omega

/-- Two reversely nested ray cuts with an exposed single east turn
between them. The interval reads the two ray prefixes being compared. -/
structure ExposedEastRayContact {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (left right : List Ray) (outer inner : Ray) where
  interval : JunctionInterval n (left.length + (right.length + 1))
  a : Fin n
  b : Fin n
  aAt : interval.gap 0 = a.succ
  bAt : interval.gap (Fin.last _) = b.castSucc
  aLabel : word a = outer.junction
  bLabel : word b = inner.junction
  leftAt : ∀ i : Fin left.length,
    word (interval.junction (i.castAdd (right.length+1))) = (left.get i).junction
  eastAt : word (interval.junction (Fin.natAdd left.length (0 : Fin (right.length+1)))) = .east
  rightAt : ∀ i : Fin right.length,
    word (interval.junction (Fin.natAdd left.length i.succ)) = (right.get i).junction
  sameSide : a.val % 2 = b.val % 2
  nestedBefore : InsideTunnel (wallInterval layout.wallRank b.castSucc) (wallInterval layout.wallRank a.succ)
  nestedAfter : InsideTunnel (wallInterval layout.wallRank b.succ) (wallInterval layout.wallRank a.castSucc)
  startExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (a.val%2) (false, a.succ)
  finishExposed : (PartialWallOrder.restrict layout interval.columns).Exposed (b.val%2) (false, b.castSucc)

/-- The contact supplies the two comparisons of an annotated ray. -/
theorem ExposedEastRayContact.balance_and_label {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {left right : List Ray} {outer inner : Ray}
    (contact : ExposedEastRayContact layout left right outer inner) :
    balance left = balance right ∧ outer = inner := by
  obtain ⟨balances, label⟩ := balance_and_label_of_exposed_east_contact contact.interval layout
    contact.leftAt contact.eastAt contact.rightAt contact.aAt contact.bAt
    (contact.aLabel.symm ▸ rayLetter_switches outer) (contact.bLabel.symm ▸ rayLetter_switches inner)
    contact.sameSide contact.nestedBefore contact.nestedAfter contact.startExposed contact.finishExposed
  exact ⟨balances, rayLetter_injective (contact.aLabel.symm.trans (label.trans contact.bLabel))⟩

/-- Increasing exposed contacts for the entire outer run give the
anchored match used by the cached gluing search. -/
theorem arrangable_of_exposed_east_contacts {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {left middle : List Ray}
    (matchIndex : Fin left.reverse.length ↪o Fin middle.length)
    (contacts : ∀ i, ExposedEastRayContact layout ((left.reverse.take i.val).reverse)
      (middle.take (matchIndex i).val) (left.reverse.get i) (middle.get (matchIndex i))) :
    Arrangable 0 (balance middle - balance left) left.reverse middle := by
  rw [← balance_reverse left]
  exact arrangable_of_equal_prefix_balances matchIndex (fun i => (contacts i).balance_and_label.2)
    (fun i => (balance_reverse _).symm.trans (contacts i).balance_and_label.1)

/-- A static valley with an increasing exposed contact for every ray
of its left run passes the cached search. -/
theorem solveWordCached_of_exposed_east_contacts {left middle right : List Ray}
    (nonempty : left ≠ []) {first : Bool}
    (layout : TunnelWallOrder first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right).get)
    (matchIndex : Fin left.reverse.length ↪o Fin middle.length)
    (contacts : ∀ i, ExposedEastRayContact layout ((left.reverse.take i.val).reverse)
      (middle.take (matchIndex i).val) (left.reverse.get i) (middle.get (matchIndex i))) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) = true :=
  solveWordCached_of_valley_arrangable right nonempty (arrangable_of_exposed_east_contacts matchIndex contacts)

end MapFolding.GluingCandidate
