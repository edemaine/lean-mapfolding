import MapFolding.CeilingCutChains
import MapFolding.VerticalCrossingParity

/-! Clean cuts adjacent to isolated separator rays and the traversal
between repeated visits to a separator. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat}

/-- A separator carrying a single ray has a clean cut in each
incident gap, immediately to either side of the ray. -/
theorem _root_.MapFolding.DiagramSeparator.cuts_of_single_ray {j : Fin w.length}
    (separator : DiagramSeparator x (x (markerPoint j)))
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (ray : (w.get j).switchWalls = true)
    (alone : ∀ k ∈ raysAt x (x (markerPoint j)), k = j) :
    Nonempty (CeilingCut x j.castSucc) ∧ Nonempty (CeilingCut x j.succ) := by
  let t := x (markerPoint j)
  let left := leftTunnelColumn w j
  let right := rightTunnelColumn w j
  obtain ⟨l, r⟩ := adjacent_ray_gaps j ray
  have leftEnd : x (gapRight w left) = t := congrArg x l
  have rightEnd : x (gapLeft w right) = t := congrArg x r
  have atRay {p : WordPoint w} (atP : x p = t) : p = markerPoint j := by
    have notStation : ¬ IsStation w p := fun station =>
      markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray) (stations station atP ▸ station)
    obtain ⟨k, point, kRay⟩ := RayParity.exists_ray_of_not_station notStation
    have eq : k = j := alone k (mem_raysAt.mpr ⟨kRay, point.symm ▸ atP⟩)
    exact point.symm.trans (congrArg markerPoint eq)
  have incident {p : Gap w} (endAt : p.castSucc = markerPoint j ∨ p.succ = markerPoint j) :
      p = left ∨ p = right := by
    have pair : p = j.castSucc ∨ p = j.succ := by
      rcases endAt with start | finish
      · exact Or.inr (Fin.ext (congrArg (fun p : WordPoint w => p.val) start))
      · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val finish)))
    cases heading : goingRight w j.val <;> simpa [left, right, leftTunnelColumn, rightTunnelColumn, heading, or_comm] using pair
  have endsLeft (p : Gap w) (edge : x (gapRight w p) = t) : p = left := by
    have eq := atRay edge
    have on : p.castSucc = markerPoint j ∨ p.succ = markerPoint j := by
      cases heading : goingRight w p.val <;> simp [gapRight, heading] at eq <;> tauto
    rcases incident on with h | r
    · exact h
    · subst p
      exact False.elim ((separator.ordered right).ne (rightEnd.trans edge.symm))
  have startsRight (p : Gap w) (edge : x (gapLeft w p) = t) : p = right := by
    have eq := atRay edge
    have on : p.castSucc = markerPoint j ∨ p.succ = markerPoint j := by
      cases heading : goingRight w p.val <;> simp [gapLeft, heading] at eq <;> tauto
    rcases incident on with l | h
    · subst p
      exact False.elim ((separator.ordered left).ne (edge.trans leftEnd.symm))
    · exact h
  have leftCut : Nonempty (CeilingCut x left) := by
    have width := separator.ordered left
    refine ⟨⟨t - 1, ⟨by omega, by omega⟩, ?_⟩⟩
    intro p ne
    rcases separator.separated p with lo | hi
    · have strict := lt_of_le_of_ne lo (fun eq => ne (endsLeft p eq))
      exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have rightCut : Nonempty (CeilingCut x right) := by
    have width := separator.ordered right
    refine ⟨⟨t, ⟨rightEnd.le, by omega⟩, ?_⟩⟩
    intro p ne
    rcases separator.separated p with lo | hi
    · exact Or.inl lo
    · exact Or.inr (lt_of_le_of_ne hi (fun eq => ne (startsRight p eq.symm)))
  cases heading : goingRight w j.val <;>
    simp [left, right, leftTunnelColumn, rightTunnelColumn, heading] at leftCut rightCut ⊢
  all_goals exact ⟨by assumption, by assumption⟩

/-- Without a clean interior cut, each separator carries at least
two rays when the word has at least two junctions. -/
theorem _root_.MapFolding.DiagramSeparator.two_le_rays_of_no_interior_cut {j : Fin w.length}
    (separator : DiagramSeparator x (x (markerPoint j)))
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (ray : (w.get j).switchWalls = true) (length : 1 < w.length)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) :
    2 ≤ (raysAt x (x (markerPoint j))).card := by
  have witness : j ∈ raysAt x (x (markerPoint j)) := mem_raysAt.mpr ⟨ray, rfl⟩
  by_contra! small
  have alone (k) (mem : k ∈ raysAt x (x (markerPoint j))) : k = j :=
    (Finset.card_le_one.mp (by omega : (raysAt x (x (markerPoint j))).card ≤ 1)) k mem j witness
  obtain ⟨before, after⟩ := separator.cuts_of_single_ray (fun {_ _} => stations) ray alone
  by_cases start : j.val = 0
  · exact noCut j.succ (by simp) (by change j.val + 1 < w.length; omega) after
  · exact noCut j.castSucc (Nat.pos_of_ne_zero start) j.isLt before

/-- A cut-free separator between the word endpoints has at least
three aligned rays, since the traversal crosses it an odd number
of times. -/
theorem _root_.MapFolding.DiagramSeparator.three_le_rays_of_separated_endpoints
    {j : Fin w.length} (separator : DiagramSeparator x (x (markerPoint j)))
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (ray : (w.get j).switchWalls = true) (length : 1 < w.length)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    (opposite : ¬ (x 0 < x (markerPoint j) ↔ x (Fin.last (w.length + 1)) < x (markerPoint j))) :
    3 ≤ (raysAt x (x (markerPoint j))).card := by
  let t := x (markerPoint j)
  have many := separator.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray length noCut
  have witness : (raysAt x t).Nonempty := ⟨j, mem_raysAt.mpr ⟨ray, rfl⟩⟩
  have empty : throughAt x t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p mem
    obtain ⟨left, right⟩ := mem_throughAt.mp mem
    exact (separator.separated p).elim right.not_ge left.not_ge
  have parity := crossingsToLeft_parity (atX := t) separator.ordered
  rw [card_crossingsToLeft_eq_card_through_add_rays separator.ordered
    (fun {_ _} => stations) witness, empty, Finset.card_empty, Nat.zero_add] at parity
  have odd : Odd (raysAt x t).card := by
    apply ZMod.natCast_eq_one_iff_odd.mp
    rw [parity]
    by_cases start : x 0 < t
    · have finish : ¬ x (Fin.last (w.length + 1)) < t :=
        fun ending => opposite (iff_of_true start ending)
      simpa only [leftBit, start, finish, ↓reduceIte] using (show (0 : ZMod 2) - 1 = 1 by decide)
    · have finish : x (Fin.last (w.length + 1)) < t := by
        by_contra ended
        exact opposite (iff_of_false start ended)
      simp [leftBit, start, finish]
  change 2 ≤ (raysAt x t).card at many
  obtain ⟨n, hn⟩ := odd
  change 3 ≤ (raysAt x t).card
  omega

/-- Every interface of a cut-free drawing with at least two junctions
has a second aligned ray connecting the same two maximal blocks. -/
theorem Blocks.exists_aligned_interface_of_no_interior_cut {first : Bool}
    (blocks : Blocks first x) {j : Fin w.length} (crosses : blocks.index j.castSucc ≠ blocks.index j.succ)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (length : 1 < w.length)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) :
    ∃ k : Fin w.length, k ≠ j ∧ (w.get k).switchWalls = true ∧ x (markerPoint k) = x (markerPoint j) ∧
      blocks.index (leftTunnelColumn w k) = blocks.index (leftTunnelColumn w j) ∧
      blocks.index (rightTunnelColumn w k) = blocks.index (rightTunnelColumn w j) := by
  obtain ⟨ray, separator, _⟩ := blocks.atBoundary j crosses
  have many := separator.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray length noCut
  obtain ⟨k, mem, ne⟩ : ∃ k ∈ raysAt x (x (markerPoint j)), k ≠ j := by
    by_contra! none
    have small : (raysAt x (x (markerPoint j))).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => (none a ha).trans (none b hb).symm
    omega
  obtain ⟨kRay, atX⟩ := mem_raysAt.mp mem
  obtain ⟨lj, rj⟩ := adjacent_ray_gaps j ray
  obtain ⟨lk, rk⟩ := adjacent_ray_gaps k kRay
  refine ⟨k, ne, kRay, atX, blocks.overlaps ?_, blocks.overlaps ?_⟩
  · have ends := (congrArg x lk).trans (atX.trans (congrArg x lj).symm)
    have kw := separator.ordered (leftTunnelColumn w k)
    have jw := separator.ordered (leftTunnelColumn w j)
    exact ⟨kw.trans_eq ends, jw.trans_eq ends.symm⟩
  · have starts := (congrArg x rk).trans (atX.trans (congrArg x rj).symm)
    have kw := separator.ordered (rightTunnelColumn w k)
    have jw := separator.ordered (rightTunnelColumn w j)
    exact ⟨starts.trans_lt jw, starts.symm.trans_lt kw⟩

private theorem rightBlock_eq_of_no_rays {t : Nat} (separator : DiagramSeparator x t)
    {a b : Gap w} (ordered : a ≤ b)
    (none : ∀ j : Fin w.length, a.val ≤ j.val → j.val < b.val → j ∉ raysAt x t) :
    DiagramSeparator.rightBlock x t a = DiagramSeparator.rightBlock x t b := by
  induction b using Fin.induction with
  | zero =>
    have : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ordered)
    rw [this]
  | succ j ih =>
    by_cases atEnd : a = j.succ
    · rw [atEnd]
    · have le : a ≤ j.castSucc := by
        have val : a.val ≤ j.val + 1 := ordered
        have ne : a.val ≠ j.val + 1 := fun h => atEnd (Fin.ext h)
        exact show a.val ≤ j.val by omega
      have before : DiagramSeparator.rightBlock x t j.castSucc = DiagramSeparator.rightBlock x t j.succ := by
        by_contra joins
        exact none j le (Nat.lt_succ_self _) (mem_raysAt.mpr (separator.joinsBlocks_iff.mp joins))
      exact (ih le (fun k lo hi => none k lo (hi.trans (Nat.lt_succ_self _)))).trans before

/-- Between consecutive visits to a separator the entire traversal
stays on its entry side and returns facing the opposite direction. -/
theorem _root_.MapFolding.DiagramSeparator.return_between_consecutive_rays
    {t : Nat} (separator : DiagramSeparator x t) {j k : Fin w.length}
    (before : j < k) (enters : j ∈ raysAt x t) (leaves : k ∈ raysAt x t)
    (consecutive : ∀ l : Fin w.length, j < l → l < k → l ∉ raysAt x t) :
    (∀ p : Gap w, j.val < p.val → p.val ≤ k.val →
      DiagramSeparator.rightBlock x t p = goingRight w j.val) ∧
    goingRight w k.val = !goingRight w j.val := by
  let side := DiagramSeparator.rightBlock x t
  have enter := separator.geometric_blocks (separator.joinsBlocks_iff.mpr (mem_raysAt.mp enters))
  have leave := separator.geometric_blocks (separator.joinsBlocks_iff.mpr (mem_raysAt.mp leaves))
  have start : side j.succ = goingRight w j.val := by
    cases dir : goingRight w j.val
    · exact (by simpa [side, leftTunnelColumn, dir] using enter.1)
    · exact (by simpa [side, rightTunnelColumn, dir] using enter.2)
  have finish : side k.castSucc = !goingRight w k.val := by
    cases dir : goingRight w k.val
    · exact (by simpa [side, rightTunnelColumn, dir] using leave.2)
    · exact (by simpa [side, leftTunnelColumn, dir] using leave.1)
  have constant (p : Gap w) (after : j.val < p.val) (earlier : p.val ≤ k.val) :
      side p = goingRight w j.val := by
    have eq := rightBlock_eq_of_no_rays separator (show j.succ ≤ p from after)
      (fun l jl lp => consecutive l jl (lp.trans_le earlier))
    exact eq.symm.trans start
  have eq : (!goingRight w k.val) = goingRight w j.val := finish.symm.trans (constant k.castSucc before le_rfl)
  refine ⟨constant, ?_⟩
  simpa only [Bool.not_not] using congrArg Bool.not eq

/-- If a separator has exactly two rays, the intermediate excursion
uses one side and the initial and final pieces stay on the other. -/
theorem _root_.MapFolding.DiagramSeparator.excursion_of_two_rays
    {t : Nat} (separator : DiagramSeparator x t) {j k : Fin w.length} (ordered : j < k)
    (rays : raysAt x t = {j, k}) :
    ∀ p : Gap w, DiagramSeparator.rightBlock x t p =
      (if j.val < p.val ∧ p.val ≤ k.val then goingRight w j.val else !goingRight w j.val) := by
  have jRay : j ∈ raysAt x t := by rw [rays]; simp
  have kRay : k ∈ raysAt x t := by rw [rays]; simp
  have consecutive (l : Fin w.length) (jl : j < l) (lk : l < k) : l ∉ raysAt x t := by
    rw [rays, Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim (fun eq => jl.ne eq.symm) lk.ne
  obtain ⟨between, returns⟩ := separator.return_between_consecutive_rays ordered jRay kRay consecutive
  obtain ⟨left, right⟩ := separator.geometric_blocks (separator.joinsBlocks_iff.mpr (mem_raysAt.mp jRay))
  have enters : DiagramSeparator.rightBlock x t j.castSucc = !goingRight w j.val := by
    cases dir : goingRight w j.val
    · simpa [rightTunnelColumn, dir] using right
    · simpa [leftTunnelColumn, dir] using left
  obtain ⟨left, right⟩ := separator.geometric_blocks (separator.joinsBlocks_iff.mpr (mem_raysAt.mp kRay))
  have leaves : DiagramSeparator.rightBlock x t k.succ = !goingRight w j.val := by
    rw [← returns]
    cases dir : goingRight w k.val
    · simpa [leftTunnelColumn, dir] using left
    · simpa [rightTunnelColumn, dir] using right
  intro p
  by_cases inside : j.val < p.val ∧ p.val ≤ k.val
  · simpa [inside] using between p inside.1 inside.2
  simp only [inside, ite_false]
  rcases le_or_gt p.val j.val with before | after
  · have eq := rightBlock_eq_of_no_rays separator (show p ≤ j.castSucc from before) (fun l _ lj => by
      rw [rays, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim (fun same => lj.ne (congrArg Fin.val same))
        (fun same => (lj.trans (show j.val < k.val from ordered)).ne (congrArg Fin.val same)))
    exact eq.trans enters
  · have beyond : k.val < p.val := Nat.lt_of_not_ge (fun le => inside ⟨after, le⟩)
    have eq := rightBlock_eq_of_no_rays separator (show k.succ ≤ p from beyond) (fun l kl _ => by
      rw [rays, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim
        (fun same => (Nat.lt_of_succ_le (show k.val + 1 ≤ l.val from kl)).not_ge
          ((congrArg Fin.val same).le.trans (show j.val ≤ k.val from ordered.le)))
        (fun same => (Nat.lt_of_succ_le (show k.val + 1 ≤ l.val from kl)).ne (congrArg Fin.val same).symm))
    exact eq.symm.trans leaves

end MapFolding.ComponentAssembly
