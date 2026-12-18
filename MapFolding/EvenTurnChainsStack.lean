import MapFolding.StackAssembly

/-! Static stacks for an even descent chain followed by ascents. -/

namespace MapFolding

namespace EvenTurnChains

open StackAssembly

private def letters (k m : Nat) (left right : Junction) (j : Fin (k + m + 2)) : Junction :=
  if j.val = 0 then left
  else if j.val ≤ k then .east
  else if j.val ≤ k + m then .west
  else right

private def initialPair (k m : Nat) (north : Bool) : Nat × Nat :=
  if north then (m + 3, m + 4) else (m + 2 * k + 8, m + 2 * k + 9)

private def chainPair (k m i : Nat) : Nat × Nat := (m + 4 + i, m + 2 * k + 7 - i)

private def ascentPair (k m i : Nat) : Nat × Nat :=
  (m + 3 - (i - (k + 1)), m + 2 * k + 9 + (i - (k + 1)))

private def finalPair (k m : Nat) (north : Bool) : Nat × Nat :=
  if north then (0, 1) else (2 * m + 2 * k + 10, 2 * m + 2 * k + 11)

private def wallPair (k m : Nat) (northLeft northRight : Bool) (i : Nat) : Nat × Nat :=
  if i = 0 then initialPair k m northLeft
  else if i ≤ k + 1 then chainPair k m i
  else if i ≤ k + m + 1 then ascentPair k m i
  else finalPair k m northRight

private def coordinate (k m : Nat) (northLeft northRight : Bool) (p : Wall (k + m + 2)) : Nat :=
  if p.1 then (wallPair k m northLeft northRight p.2.val).2 else
    (wallPair k m northLeft northRight p.2.val).1

private def rayLabel (north : Bool) : Junction := if north then .north else .south

private theorem phase (k m : Nat) (a b : Bool) (i : Fin (k + m + 3)) (notEnd : i.val ≤ k + m + 1) :
    tunnelPhase false (letters k m (rayLabel a) (rayLabel b)) i = decide (i.val ≠ 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [tunnelPhase_succ, ih (by simp at notEnd ⊢; omega)]
    have less : j.val ≤ k + m := by exact Nat.le_of_succ_le_succ notEnd
    change (decide (j.val ≠ 0) ^^ (letters k m (rayLabel a) (rayLabel b) j).switchWalls) = true
    cases a <;> simp only [letters, rayLabel] <;> split_ifs <;> simp_all [Junction.switchWalls]

private theorem interval (k m : Nat) (a b : Bool) (i : Fin (k + m + 3)) :
    coordinateInterval (coordinate k m a b) i = wallPair k m a b i.val := rfl

private theorem coordinates_ordered (k m : Nat) (a b : Bool) (i : Fin (k + m + 3)) :
    coordinate k m a b (false, i) < coordinate k m a b (true, i) := by
  have bound := i.isLt
  cases a <;> cases b <;> simp only [coordinate, wallPair, initialPair, chainPair, ascentPair, finalPair, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

private theorem coordinates_laminar (k m : Nat) (a b : Bool) (i j : Fin (k + m + 3)) (ne : i ≠ j) :
    LaminarTunnels (wallPair k m a b i.val) (wallPair k m a b j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  have unequal := Fin.val_ne_of_ne ne
  cases a <;> cases b <;>
    simp only [wallPair, initialPair, chainPair, ascentPair, finalPair, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> simp only [LaminarTunnels, BelowTunnel, InsideTunnel] <;> omega

private theorem coordinates_injective (k m : Nat) (a b : Bool) : Function.Injective (coordinate k m a b) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ eq
  by_cases same : i = j
  · subst j
    have h := coordinates_ordered k m a b i
    cases s <;> cases t <;> try rfl
    · exact (h.ne eq).elim
    · exact (h.ne eq.symm).elim
  · have lam := coordinates_laminar k m a b i j same
    have hi := coordinates_ordered k m a b i
    have hj := coordinates_ordered k m a b j
    rw [← interval k m a b i, ← interval k m a b j] at lam
    exact ((lam.wall_ne hi hj s t) eq).elim

private theorem step (k m : Nat) (a b : Bool) (j : Fin (k + m + 2)) :
    TunnelStep (letters k m (rayLabel a) (rayLabel b) j)
      (tunnelPhase false (letters k m (rayLabel a) (rayLabel b)) j.castSucc)
      (coordinateInterval (coordinate k m a b) j.castSucc) (coordinateInterval (coordinate k m a b) j.succ) := by
  have h := j.isLt
  rw [interval, interval, phase _ _ _ _ _ (by exact Nat.le_of_lt_succ h)]
  simp only [Fin.val_castSucc, Fin.val_succ, letters]
  cases a <;> cases b <;> simp only [rayLabel, ite_true, ite_false, Bool.false_eq_true, wallPair, initialPair, chainPair, ascentPair, finalPair] <;>
    split_ifs <;> simp_all [TunnelStep, BelowTunnel, InsideTunnel] <;> omega

private def pick (a : Bool) (p : Nat × Nat) : Nat := if a then p.2 else p.1

private def edgeRanks (k m : Nat) (a b : Bool) (j : Fin (k + m + 2)) (s : Bool) : Nat × Nat :=
  let edge := link (letters k m (rayLabel a) (rayLabel b)) j s
  (coordinate k m a b edge.1, coordinate k m a b edge.2)

private theorem firstEdge (k m : Nat) (a b s : Bool) {j : Fin (k + m + 2)} (first : j.val = 0) :
    edgeRanks k m a b j s = (pick s (initialPair k m a), pick (!s) (chainPair k m 1)) := by
  have fits : 1 ≤ k + 1 := by omega
  cases a <;> cases s <;>
    simp [edgeRanks, link, coordinate, letters, wallPair, rayLabel, pick,
      first, fits, Junction.switchWalls]

private theorem descentEdge (k m : Nat) (a b s : Bool) {j : Fin (k + m + 2)}
    (positive : 0 < j.val) (inside : j.val ≤ k) :
    edgeRanks k m a b j s = (pick s (chainPair k m j.val), pick s (chainPair k m (j.val + 1))) := by
  have a₁ : j.val ≤ k + 1 := by omega
  have a₂ : j.val + 1 ≤ k + 1 := by omega
  simp [edgeRanks, link, coordinate, letters, wallPair, pick,
    positive.ne', inside, a₁, a₂, Junction.switchWalls]

private theorem ascentEdge (k m : Nat) (a b s : Bool) {j : Fin (k + m + 2)}
    (after : k < j.val) (before : j.val ≤ k + m) :
    edgeRanks k m a b j s =
      (pick s (if j.val ≤ k + 1 then chainPair k m j.val else ascentPair k m j.val),
       pick s (ascentPair k m (j.val + 1))) := by
  have n0 : j.val ≠ 0 := by omega
  have a₁ : j.val ≤ k + m + 1 := by omega
  have a₂ : j.val + 1 ≤ k + m + 1 := by omega
  have later : ¬ j.val + 1 ≤ k + 1 := by omega
  simp [edgeRanks, link, coordinate, letters, wallPair, pick,
    n0, after.not_ge, before, a₁, a₂, later, Junction.switchWalls]

private theorem lastEdge (k m : Nat) (a b s : Bool) {j : Fin (k + m + 2)}
    (last : j.val = k + m + 1) (positive : 0 < m) :
    edgeRanks k m a b j s =
      (pick s (ascentPair k m (k + m + 1)), pick (!s) (finalPair k m b)) := by
  have notChain : ¬ k + m + 1 ≤ k + 1 := by omega
  have nextNotChain : ¬ k + m + 1 + 1 ≤ k + 1 := by omega
  have n0 : ¬ k + m + 1 ≤ k := by omega
  cases b <;> simp [edgeRanks, link, coordinate, letters, wallPair, pick, rayLabel,
    last, notChain, nextNotChain, n0, Junction.switchWalls]

set_option maxHeartbeats 1600000 in
private theorem links_ordered (k m : Nat) (a b : Bool) (positive : 0 < m) (even : k % 2 = 0)
    {j l : Fin (k + m + 2)} (lt : j.val < l.val) (side : j.val % 2 = l.val % 2) (s t : Bool) :
    ¬ Alternates (edgeRanks k m a b j s).1 (edgeRanks k m a b j s).2
      (edgeRanks k m a b l t).1 (edgeRanks k m a b l t).2 := by
  have hj := j.isLt
  have hl := l.isLt
  have lpos : 0 < l.val := by omega
  by_cases first : j.val = 0
  · rw [firstEdge k m a b s first]
    by_cases inside : l.val ≤ k
    · rw [descentEdge k m a b t lpos inside]
      cases a <;> cases s <;> cases t <;> simp [pick, initialPair, chainPair, Alternates] <;> omega
    by_cases after : l.val ≤ k + m
    · rw [ascentEdge k m a b t (by omega) after]
      have later : ¬ l.val ≤ k + 1 := by omega
      cases a <;> cases s <;> cases t <;> simp [later, pick, initialPair, ascentPair, Alternates] <;> omega
    · have final : l.val = k + m + 1 := by omega
      rw [lastEdge k m a b t final positive]
      cases a <;> cases b <;> cases s <;> cases t <;>
        simp [pick, initialPair, chainPair, finalPair, ascentPair, Alternates] <;> omega
  · have jpos : 0 < j.val := by omega
    by_cases jinner : j.val ≤ k
    · rw [descentEdge k m a b s jpos jinner]
      by_cases linner : l.val ≤ k
      · rw [descentEdge k m a b t lpos linner]
        cases s <;> cases t <;> simp [pick, chainPair, Alternates] <;> omega
      by_cases ascent : l.val ≤ k + m
      · rw [ascentEdge k m a b t (by omega) ascent]
        by_cases early : l.val ≤ k + 1 <;> cases s <;> cases t <;>
          simp [early, pick, chainPair, ascentPair, Alternates] <;> omega
      · have final : l.val = k + m + 1 := by omega
        rw [lastEdge k m a b t final positive]
        cases b <;> cases s <;> cases t <;> simp [pick, chainPair, ascentPair, finalPair, Alternates] <;> omega
    · rw [ascentEdge k m a b s (by omega) (by omega)]
      by_cases outer : l.val ≤ k + m
      · rw [ascentEdge k m a b t (by omega) outer]
        have later : ¬ l.val ≤ k + 1 := by omega
        by_cases early : j.val ≤ k + 1 <;> cases s <;> cases t <;>
          simp [early, later, pick, chainPair, ascentPair, Alternates] <;> omega
      · have final : l.val = k + m + 1 := by omega
        rw [lastEdge k m a b t final positive]
        by_cases early : j.val ≤ k + 1 <;> cases b <;> cases s <;> cases t <;>
          simp [early, pick, chainPair, ascentPair, finalPair, Alternates] <;> omega

private theorem links (k m : Nat) (a b : Bool) (positive : 0 < m) (even : k % 2 = 0)
    (j l : Fin (k + m + 2)) (ne : j ≠ l) (side : j.val % 2 = l.val % 2) (s t : Bool) :
    ¬ linkCrosses (coordinate k m a b) (link (letters k m (rayLabel a) (rayLabel b)) j s)
      (link (letters k m (rayLabel a) (rayLabel b)) l t) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | gt
  · exact links_ordered k m a b positive even lt side s t
  · change ¬ Alternates (edgeRanks k m a b j s).1 (edgeRanks k m a b j s).2
      (edgeRanks k m a b l t).1 (edgeRanks k m a b l t).2
    rw [show ∀ x y u v, Alternates x y u v ↔ Alternates u v x y from fun _ _ _ _ => or_comm]
    exact links_ordered k m a b positive even gt side.symm t s

private theorem exists_layout (k m : Nat) (a b : Bool) (positive : 0 < m) (even : k % 2 = 0) :
    Nonempty (TunnelWallOrder false (letters k m (rayLabel a) (rayLabel b))) := by
  obtain ⟨layout, _⟩ := exists_wall_order_of_coordinates (coordinate k m a b) (coordinates_injective k m a b) (coordinates_ordered k m a b)
    (fun {i j} ne => by rw [interval, interval]; exact coordinates_laminar k m a b i j ne)
    (step k m a b) (links k m a b positive even)
  exact ⟨layout⟩

private def valleyWord (k m : Nat) (left right : Junction) : List Junction :=
  left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))

private theorem valleyWord_length (k m : Nat) (left right : Junction) :
    (valleyWord k m left right).length = k + m + 2 := by simp [valleyWord]; omega

private theorem letters_eq_get (k m : Nat) (left right : Junction) (j : Fin (k + m + 2)) :
    letters k m left right j =
      (valleyWord k m left right).get (j.cast (valleyWord_length k m left right).symm) := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have inside : i.val + 1 < (left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))).length := by
      simp
      have := i.isLt
      omega
    change letters k m left right i.succ =
      (left :: (List.replicate k .east ++ (List.replicate m .west ++ [right])))[i.val + 1]'inside
    simp only [letters, Fin.val_succ, Nat.add_one_ne_zero, ite_false, List.getElem_cons_succ]
    by_cases inner : i.val < k
    · rw [List.getElem_append_left (by simpa using inner), List.getElem_replicate, ite_eq_left (by omega)]
    · have beyond : (List.replicate k Junction.east).length ≤ i.val := by simpa using Nat.le_of_not_gt inner
      simp only [List.getElem_append_right beyond, List.length_replicate, ite_eq_right (by omega : ¬ i.val + 1 ≤ k)]
      by_cases middle : i.val - k < m
      · rw [ite_eq_left (by omega), List.getElem_append_left (by simpa using middle), List.getElem_replicate]
      · have index : i.val - k = m := by have := i.isLt; omega
        simp [index, show ¬ i.val + 1 ≤ k + m by omega]

private theorem exists_rayLabel {j : Junction} (r : j.switchWalls = true) : ∃ b, rayLabel b = j := by
  cases j
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · contradiction
  · contradiction

end EvenTurnChains

open EvenTurnChains in
/-- An even descent chain followed by a nonempty ascent chain between
two rays admits a static folded stack. -/
theorem flatFoldable_of_even_turn_chains (first : Bool) (k m : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (positive : 0 < m) (even : k % 2 = 0) :
    FlatFoldable
      (Assignment.fromJunctions first (left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))).get) := by
  obtain ⟨a, rfl⟩ := exists_rayLabel rayL
  obtain ⟨b, rfl⟩ := exists_rayLabel rayR
  have fold := (flatFoldable_iff_tunnelWallOrder false _).mpr (exists_layout k m a b positive even)
  have reads : letters k m (rayLabel a) (rayLabel b) = fun j =>
      (valleyWord k m (rayLabel a) (rayLabel b)).get
        (j.cast (valleyWord_length k m (rayLabel a) (rayLabel b)).symm) :=
    funext (letters_eq_get k m (rayLabel a) (rayLabel b))
  rw [reads] at fold
  have casts {m n : Nat} (eq : m = n) (word : Fin n → Junction) :
      FlatFoldable (Assignment.fromJunctions false (fun j => word (j.cast eq))) →
        FlatFoldable (Assignment.fromJunctions first word) := by
    subst n
    exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first word)).mpr
  exact casts _ _ fold

end MapFolding
