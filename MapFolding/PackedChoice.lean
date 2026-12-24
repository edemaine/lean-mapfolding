import MapFolding.PackedLeaves

/-! An extremal formulation of the remaining stack choice.
The second count distinguishes stacks with equal nesting. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {p q : WordPoint w} {a b g : Column w} {j : Fin w.length} {d : Bool}
    {y : WordPoint w → Nat}

local instance (s : TunnelWallOrder first w.get) (i j : Column w) : Decidable (Inner s i j) := by
  unfold Inner InsideTunnel
  infer_instance

def nesting (s : TunnelWallOrder first w.get) : Nat :=
  (Finset.univ.filter fun p : Column w × Column w => Inner s p.1 p.2).card

/-- Both incident tunnels of i lie inside those of j, one in each. -/
def Split (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Prop :=
  (w.get i).switchWalls = true ∧ (w.get j).switchWalls = true ∧ i.val % 2 = j.val % 2 ∧
  ((Inner s i.castSucc j.castSucc ∧ Inner s i.succ j.succ) ∨
   (Inner s i.castSucc j.succ ∧ Inner s i.succ j.castSucc))

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split
  infer_instance

def splits (s : TunnelWallOrder first w.get) : Nat :=
  (Finset.univ.filter fun p : Fin w.length × Fin w.length => Split s p.1 p.2).card

theorem Split.pos {i j : Fin w.length} (ij : Split s i j) : 1 ≤ splits s :=
  Finset.card_pos.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩⟩

structure Best (s : TunnelWallOrder first w.get) : Prop where
  primary : ∀ t : TunnelWallOrder first w.get, nesting s ≤ nesting t
  secondary : ∀ t : TunnelWallOrder first w.get, nesting t = nesting s → splits s ≤ splits t

theorem best_exists (old : TunnelWallOrder first w.get) :
    ∃ s : TunnelWallOrder first w.get, Best s := by
  classical
  have primary : ∃ n, ∃ s : TunnelWallOrder first w.get, nesting s = n :=
    ⟨_,old,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec primary
  have secondary : ∃ n, ∃ s : TunnelWallOrder first w.get,
      nesting s = Nat.find primary ∧ splits s = n := ⟨_,u,hu,rfl⟩
  obtain ⟨s,hs,eq⟩ := Nat.find_spec secondary
  exact ⟨s,⟨fun t => hs.trans_le (Nat.find_min' primary ⟨t,rfl⟩),
    fun t tie => eq.trans_le (Nat.find_min' secondary ⟨t,tie.trans hs,rfl⟩)⟩⟩

/-- The unproved extremal claim is sufficient for completeness.
Only failures at a minimum of both counts need be excluded. -/
theorem solveAssignment_complete_of_best
    (optimal : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, Best s → Spans s (walk s))
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_walks ?_ mv folded
  intro w start finish east west old
  obtain ⟨s,best⟩ := best_exists old
  exact ⟨s,optimal w start finish east west s best⟩

/-- In a ray–east–ray–west–ray factor, the middle ray must split
across the incident tunnels of at least one flanking ray. -/
theorem valley_split (s : TunnelWallOrder first w.get)
    {a l i r b : Fin w.length}
    (al : a.succ = l.castSucc) (li : l.succ = i.castSucc)
    (ir : i.succ = r.castSucc) (rb : r.succ = b.castSucc)
    (ra : (w.get a).switchWalls = true) (rl : w.get l = .east)
    (ri : (w.get i).switchWalls = true) (rr : w.get r = .west)
    (br : (w.get b).switchWalls = true) :
    Split s i a ∨ Split s i b := by
  have ha := congrArg Fin.val al
  have hl := congrArg Fin.val li
  have hi := congrArg Fin.val ir
  have hr := congrArg Fin.val rb
  simp only [Fin.val_succ,Fin.val_castSucc] at ha hl hi hr
  have ai : a ≠ i := by omega
  have bi : b ≠ i := by omega
  have pa : a.val % 2 = i.val % 2 := by omega
  have pb : b.val % 2 = i.val % 2 := by omega
  have lturn : (w.get l).switchWalls = false := rl ▸ rfl
  have rturn : (w.get r).switchWalls = false := rr ▸ rfl
  have left : Inner s i.castSucc a.succ := by
    rw [← li,al]
    have step := s.step l
    rw [rl] at step
    exact step
  have right : Inner s i.succ b.castSucc := by
    rw [ir,← rb]
    have step := s.step r
    rw [rr] at step
    exact step
  have e : Inner s i.succ a.castSucc ∨ Inner s i.succ a.succ :=
    (ray_interiors_iff_of_noncrossing ai pa ra s.ordered s.laminar
      (s.step a) (s.links _ _ ai pa)).mp (.inr left)
  have f : Inner s i.castSucc b.castSucc ∨ Inner s i.castSucc b.succ :=
    (ray_interiors_iff_of_noncrossing bi pb br s.ordered s.laminar
      (s.step b) (s.links _ _ bi pb)).mpr (.inl right)
  rcases e with far | near
  · exact .inl ⟨ri,ra,pa.symm,.inr ⟨left,far⟩⟩
  rcases f with also | far
  · have comp : Inner s a.succ b.castSucc ∨ Inner s b.castSucc a.succ :=
      LaminarTunnels.containers_comparable (s.laminar (i := a.succ) (j := b.castSucc)
        (by simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega))
        (show (wallInterval s.wallRank i.castSucc).1 ≤ (wallInterval s.wallRank i.castSucc).2
          from Nat.le_of_lt (s.ordered _)) left also
    have lo : turnOuter w.get l = a.succ := by unfold turnOuter; rw [ite_eq_left rl,al]
    have ro : turnOuter w.get r = b.castSucc := by
      unfold turnOuter; rw [ite_eq_right (by rw [rr]; decide),rb]
    have ll : turnInner w.get l = i.castSucc := by unfold turnInner; rw [ite_eq_left rl,li]
    have ri' : turnInner w.get r = i.succ := by
      unfold turnInner; rw [ite_eq_right (by rw [rr]; decide),ir]
    have nested : Inner s i.succ i.castSucc ∨ Inner s i.castSucc i.succ := by
      rcases comp with c | c
      · left
        have move := s.same_side_turns_force_inside (j := r) (k := l) (by omega) (by omega) rturn lturn
        rw [lo,ro,ll,ri'] at move
        exact move c near
      · right
        have move := s.same_side_turns_force_inside (j := l) (k := r) (by omega) (by omega) lturn rturn
        rw [lo,ro,ll,ri'] at move
        exact move c also
    have sep := s.disjoint_ray_columns i ri
    have h1 : (wallInterval s.wallRank i.castSucc).1 < (wallInterval s.wallRank i.castSucc).2 := s.ordered _
    have h2 : (wallInterval s.wallRank i.succ).1 < (wallInterval s.wallRank i.succ).2 := s.ordered _
    cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,↓reduceIte,
        BelowTunnel,Inner,InsideTunnel] at sep nested <;> omega
  · exact .inr ⟨ri,br,pb.symm,.inr ⟨far,right⟩⟩

end MapFolding.RayDiagram.Sweep.Packed
