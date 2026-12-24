import MapFolding.SweepRunOrder

/-! A fixed word with two static stacks of equal nesting count.
Only the second admits a sweep. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate TunnelWallOrder

namespace Zigzag

def w : List Junction := [.north,.west,.north,.east,.north,.west,.north]

local instance : NeZero w.length := ⟨by decide⟩

private def badRank : Ranking 8 := fun (row, col) =>
  if row = 0 then ([2,13,8,7,5,10,9,6] : List (Fin 16)).get col
  else ([1,14,15,0,4,11,12,3] : List (Fin 16)).get col

private def goodRank : Ranking 8 := fun (row, col) =>
  if row = 0 then ([12,13,10,9,3,6,5,4] : List (Fin 16)).get col
  else ([11,14,15,0,2,7,8,1] : List (Fin 16)).get col

def bad : TunnelWallOrder false w.get :=
  ofStack ((checkStack_iff (Assignment.fromJunctions false w.get) badRank).mp (by decide))

def good : TunnelWallOrder false w.get :=
  ofStack ((checkStack_iff (Assignment.fromJunctions false w.get) goodRank).mp (by decide))

private instance (s : TunnelWallOrder false w.get) (i j : Column w) : Decidable (Inner s i j) := by
  unfold Inner InsideTunnel
  infer_instance

def pairs (s : TunnelWallOrder false w.get) : Finset (Column w × Column w) :=
  Finset.univ.filter fun p => Inner s p.1 p.2

def count (s : TunnelWallOrder false w.get) := (pairs s).card

theorem counts : count bad = 8 ∧ count good = 8 := by decide

/-- Group the possible containers in pairs at the four north rays.
The turns force three containments of pairs. Two of the containers
share a descendant, forcing a fourth containment. -/
theorem minimum (s : TunnelWallOrder false w.get) : 8 ≤ count s := by
  let slot (p : Column w × Column w) := (p.1.val, p.2.val / 2)
  let slots := (pairs s).image slot
  have mem {i j : Column w} (h : Inner s i j) : (i.val,j.val / 2) ∈ slots :=
    Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have across (j k : Fin w.length) (ne : j ≠ k) (page : j.val % 2 = k.val % 2)
      (ray : (w.get j).switchWalls = true) :
      (Inner s k.castSucc j.castSucc ∨ Inner s k.castSucc j.succ) ↔
      (Inner s k.succ j.castSucc ∨ Inner s k.succ j.succ) :=
    ray_interiors_iff_of_noncrossing ne page ray s.ordered s.laminar (s.step j) (s.links _ _ ne page)
  have h12 : Inner s 1 2 := s.step 1
  have h43 : Inner s 4 3 := s.step 3
  have h56 : Inner s 5 6 := s.step 5
  have a : Inner s 0 2 ∨ Inner s 0 3 := (across 2 0 (by decide) rfl rfl).mpr (.inl h12)
  have b : Inner s 5 2 ∨ Inner s 5 3 := (across 2 4 (by decide) rfl rfl).mp (.inr h43)
  have c : Inner s 4 6 ∨ Inner s 4 7 := (across 6 4 (by decide) rfl rfl).mpr (.inl h56)
  have shared {i : Column w} (ne : i ≠ 6) (hi : Inner s 5 i) : Inner s i 6 ∨ Inner s 6 i :=
    LaminarTunnels.containers_comparable (s.laminar ne)
      (show (wallInterval s.wallRank 5).1 ≤ (wallInterval s.wallRank 5).2 from
        Nat.le_of_lt (s.ordered 5)) hi h56
  have extra : ((2,3) ∈ slots ∧ (3,3) ∈ slots) ∨ ((6,1) ∈ slots ∧ (7,1) ∈ slots) := by
    have fwd : (Inner s 2 6 ∨ Inner s 2 7) ↔ (Inner s 3 6 ∨ Inner s 3 7) :=
      across 6 2 (by decide) rfl rfl
    have rev : (Inner s 6 2 ∨ Inner s 6 3) ↔ (Inner s 7 2 ∨ Inner s 7 3) :=
      across 2 6 (by decide) rfl rfl
    have key : (Inner s 2 6 ∨ Inner s 2 7) ∨ (Inner s 6 2 ∨ Inner s 6 3) := by
      rcases b with l | r
      · exact (shared (by decide) l).imp Or.inl Or.inl
      · exact (shared (by decide) r).imp (fun e => fwd.mpr (.inl e)) Or.inr
    rcases key with u | v
    · exact .inl ⟨u.elim mem mem, (fwd.mp u).elim mem mem⟩
    · exact .inr ⟨v.elim mem mem, (rev.mp v).elim mem mem⟩
  have m0 : (0,1) ∈ slots := a.elim mem mem
  have m1 : (1,1) ∈ slots := mem h12
  have m4 : (4,1) ∈ slots := mem h43
  have m5 : (5,1) ∈ slots := b.elim mem mem
  have n4 : (4,3) ∈ slots := c.elim mem mem
  have n5 : (5,3) ∈ slots := mem h56
  suffices bound : 8 ≤ slots.card from bound.trans Finset.card_image_le
  rcases extra with ⟨l,r⟩ | ⟨l,r⟩
  · let witness : Finset (Nat × Nat) := {(0,1),(1,1),(4,1),(5,1),(4,3),(5,3),(2,3),(3,3)}
    have sub : witness ⊆ slots := by
      simp [witness, Finset.insert_subset_iff, m0,m1,m4,m5,n4,n5,l,r]
    exact (show 8 ≤ witness.card by decide).trans (Finset.card_le_card sub)
  · let witness : Finset (Nat × Nat) := {(0,1),(1,1),(4,1),(5,1),(4,3),(5,3),(6,1),(7,1)}
    have sub : witness ⊆ slots := by
      simp [witness, Finset.insert_subset_iff, m0,m1,m4,m5,n4,n5,l,r]
    exact (show 8 ≤ witness.card by decide).trans (Finset.card_le_card sub)

/-- Only strict gap lengths and five disjoint pairs are needed. -/
theorem impossible (x : WordPoint w → Nat) (p : Placement bad x) : False := by
  have apart (i j : Column w) (ne : i ≠ j) (disj : ¬ (Inner bad i j ∨ Inner bad j i)) :
      ¬ GapOverlap x i j := fun ov => disj (p.chain ne ov)
  have a : x 0 < x 1 := p.gaps 0
  have b : x 1 < x 2 := p.gaps 1
  have c : x 3 < x 2 := p.gaps 2
  have d : x 4 < x 3 := p.gaps 3
  have e : x 4 < x 5 := p.gaps 4
  have f : x 5 < x 6 := p.gaps 5
  have g : x 7 < x 6 := p.gaps 6
  have h : x 8 < x 7 := p.gaps 7
  have ac : ¬ (x 0 < x 2 ∧ x 3 < x 1) :=
    apart 0 2 (by decide) (by unfold Inner InsideTunnel; decide)
  have fh : ¬ (x 5 < x 7 ∧ x 8 < x 6) :=
    apart 5 7 (by decide) (by unfold Inner InsideTunnel; decide)
  have bg : ¬ (x 1 < x 6 ∧ x 7 < x 2) :=
    apart 1 6 (by decide) (by unfold Inner InsideTunnel; decide)
  have be : ¬ (x 1 < x 5 ∧ x 4 < x 2) :=
    apart 1 4 (by decide) (by unfold Inner InsideTunnel; decide)
  have df : ¬ (x 4 < x 6 ∧ x 5 < x 3) :=
    apart 3 5 (by decide) (by unfold Inner InsideTunnel; decide)
  omega

def coords (i : WordPoint w) := ([5,6,7,4,0,2,3,2,1] : List Nat).get i

theorem possible : Placement good coords := by
  apply placement_of_end_tests
  · decide
  · unfold IsStation; decide
  · unfold GapOverlap Inner InsideTunnel; decide
  · unfold AvoidsIntermediateTunnels BetweenTunnels InsideTunnel InGap; decide
  · unfold Live Inner InsideTunnel; decide

theorem accepted : solveWordCached w = true := possible.solve

end Zigzag

end MapFolding.RayDiagram.Sweep
