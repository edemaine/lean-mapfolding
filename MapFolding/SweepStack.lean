import MapFolding.SweepLevels
import MapFolding.EndpointReduction

/-! A sufficient condition for completeness stated on one static stack
and an order of word points. The caller supplies no run heights or
visible-marker sums. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool}

def Inner (s : TunnelWallOrder first w.get) (a b : Column w) : Prop :=
  InsideTunnel (wallInterval s.wallRank a) (wallInterval s.wallRank b)

def RunOrder (s : TunnelWallOrder first w.get) (x : WordPoint w → Nat)
    (i j : RunIndex w) : Prop :=
  ∃ a b, gapRun w a = i ∧ gapRun w b = j ∧ GapOverlap x a b ∧ Inner s a b

structure Placement (s : TunnelWallOrder first w.get) (x : WordPoint w → Nat) : Prop where
  gaps : ∀ g, x (gapLeft w g) < x (gapRight w g)
  stations : ∀ {p q}, IsStation w p → x p = x q → p = q
  chain : ∀ {a b}, a ≠ b → GapOverlap x a b → Inner s a b ∨ Inner s b a
  clear : AvoidsIntermediateTunnels s x
  contact : ∀ {g t a}, Live x t g → Live x t a → Inner s a g →
    (∀ b, Live x t b → Inner s a b → Inner s b g → False) →
    (x (gapLeft w g) = t ∨ x (gapRight w g) = t+1) → level w a = level w g

/-- The local test needs only two samples per gap, even when the
abscissas are unbounded. -/
theorem placement_of_end_tests {w : List Junction} {first : Bool}
    {s : TunnelWallOrder first w.get} {x : WordPoint w → Nat}
    (gaps : ∀ g, x (gapLeft w g) < x (gapRight w g))
    (stations : ∀ p q, IsStation w p → x p = x q → p = q)
    (chain : ∀ a b, a ≠ b → GapOverlap x a b → Inner s a b ∨ Inner s b a)
    (clear : AvoidsIntermediateTunnels s x)
    (test : ∀ (g : Column w) (right : Bool) (a : Column w),
      let t := if right then x (gapRight w g) - 1 else x (gapLeft w g)
      Live x t a → Inner s a g →
      (∀ b, Live x t b → Inner s a b → Inner s b g → False) →
      level w a = level w g) : Placement s x := by
  refine ⟨gaps,fun {p q} => stations p q,fun {a b} => chain a b,clear,?_⟩
  intro g t a _ active inside nearest ends
  rcases ends with rfl | eq
  · exact test g false a active inside nearest
  · have e : t = x (gapRight w g) - 1 := by omega
    rw [e] at active nearest
    exact test g true a active inside nearest

variable {s : TunnelWallOrder first w.get} {x : WordPoint w → Nat}

/-- Any turn's two intervals overlap regardless of the run heights. -/
theorem Placement.turn_overlap (p : Placement s x) {j : Fin w.length}
    (turn : (w.get j).switchWalls = false) : GapOverlap x j.castSucc j.succ := by
  have step := directions_step j
  rw [show (toRay w[j.val]).isSome = false from (switchWalls_eq_isRay j).symm.trans turn] at step
  have a := p.gaps j.castSucc
  have b := p.gaps j.succ
  have dir : goingRight w j.succ.val = !goingRight w j.castSucc.val := by simpa using step
  cases d : goingRight w j.castSucc.val <;>
    simp only [GapOverlap, gapLeft, gapRight, dir, d, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at a b ⊢ <;> exact ⟨by assumption, by assumption⟩

theorem Inner.trans {a b c : Column w} (ab : Inner s a b) (bc : Inner s b c) : Inner s a c :=
  ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩

theorem Inner.asymm {a b : Column w} (ab : Inner s a b) : ¬ Inner s b a :=
  fun ba => Nat.lt_asymm ab.1 ba.1

theorem Live.overlap {t : Nat} {a b : Column w} (ha : Live x t a) (hb : Live x t b) :
    GapOverlap x a b := ⟨ha.1.trans_lt hb.2, hb.1.trans_lt ha.2⟩

/-- No gap inside a moving tunnel can continue past the turn of the page. -/
theorem Placement.ends_together (p : Placement s x) {a : Column w} {j : Fin w.length}
    (ray : (w.get j).switchWalls = true) {t : Nat} (atJ : x (markerPoint j) = t+1)
    (ha : Live x t a) (ab : Inner s a (leftTunnelColumn w j)) :
    x (gapRight w a) = t+1 := by
  let b := leftTunnelColumn w j
  let c := rightTunnelColumn w j
  have pos : (wallInterval s.wallRank a).1 < (wallInterval s.wallRank a).2 := s.ordered a
  have sep := s.disjoint_ray_columns j ray
  change BelowTunnel (wallInterval s.wallRank b) (wallInterval s.wallRank c) ∨
    BelowTunnel (wallInterval s.wallRank c) (wallInterval s.wallRank b) at sep
  change Inner s a b at ab
  by_contra diff
  have active : Live x (t+1) a := by unfold Live at ha ⊢; omega
  have left : x (gapLeft w c) = t+1 := (congrArg x (adjacent_ray_gaps j ray).2).trans atJ
  have live : Live x (t+1) c := ⟨left.le, left.symm.trans_lt (p.gaps c)⟩
  have ne : a ≠ c := fun eq => (by have := ha.1; rw [eq,left] at this; omega)
  have rel := p.chain ne (active.overlap live)
  have pc : (wallInterval s.wallRank c).1 < (wallInterval s.wallRank c).2 := s.ordered c
  simp only [Inner, InsideTunnel, BelowTunnel] at ab sep rel
  omega

/-- Propagate the endpoint test down the chain inside a moving gap. -/
theorem Placement.moving_level (p : Placement s x) {a : Column w} {j : Fin w.length}
    (ray : (w.get j).switchWalls = true) {t : Nat} (atJ : x (markerPoint j) = t+1)
    (ha : Live x t a) (ab : Inner s a (leftTunnelColumn w j)) :
    level w a = level w (leftTunnelColumn w j) := by
  classical
  let b := leftTunnelColumn w j
  have endB : x (gapRight w b) = t+1 := (congrArg x (adjacent_ray_gaps j ray).1).trans atJ
  have hb : Live x t b := by have := p.gaps b; unfold Live; omega
  have descend (g : Column w) (hg : Live x t g) (ag : Inner s a g) (gb : g = b ∨ Inner s g b) :
      level w a = level w g := by
    induction g using (measure fun i => (wallInterval s.wallRank a).1 -
        (wallInterval s.wallRank i).1).wf.induction with
    | h g ih =>
      have ends : x (gapRight w g) = t+1 := gb.elim (fun e => e.symm ▸ endB)
        (p.ends_together ray atJ hg)
      let lower := Finset.univ.filter fun i => Live x t i ∧ Inner s i g ∧ (i = a ∨ Inner s a i)
      obtain ⟨i,mem,best⟩ := Finset.exists_min_image lower (fun i => (wallInterval s.wallRank i).1)
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha,ag,.inl rfl⟩⟩
      obtain ⟨hi,ig,ai⟩ := (Finset.mem_filter.mp mem).2
      have next := p.contact hg hi ig (fun k hk ik kg =>
        ik.1.not_ge (best k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,kg,
          .inr (ai.elim (fun e => e ▸ ik) (fun h => h.trans ik))⟩))) (.inr ends)
      rcases ai with rfl | inside
      · exact next
      · have smaller : (wallInterval s.wallRank a).1 - (wallInterval s.wallRank i).1 <
            (wallInterval s.wallRank a).1 - (wallInterval s.wallRank g).1 := by
          have := ig.1
          have := inside.1
          omega
        exact (ih i smaller hi inside (.inr (gb.elim (fun e => e ▸ ig)
          (fun h => ig.trans h)))).trans next
  exact descend b hb ab (.inl rfl)

theorem Placement.page (p : Placement s x) (j k : Fin w.length)
    (rj : (w.get j).switchWalls = true) (rk : (w.get k).switchWalls = true)
    (same : x (markerPoint j) = x (markerPoint k)) : j.val % 2 = k.val % 2 := by
  let t := x (markerPoint j) - 1
  have ej := (congrArg x (adjacent_ray_gaps j rj).1)
  have ek := (congrArg x (adjacent_ray_gaps k rk).1)
  have hj := p.gaps (leftTunnelColumn w j)
  have hk := p.gaps (leftTunnelColumn w k)
  have lj : Live x t (leftTunnelColumn w j) := by unfold Live t; omega
  have lk : Live x t (leftTunnelColumn w k) := by unfold Live t; omega
  have eq : level w (leftTunnelColumn w j) = level w (leftTunnelColumn w k) := by
    by_cases e : leftTunnelColumn w j = leftTunnelColumn w k
    · rw [e]
    rcases p.chain e (lj.overlap lk) with h | h
    · exact p.moving_level rk (by unfold t; omega) lj h
    · exact (p.moving_level rj (by unfold t; omega) lk h).symm
  have := left_level_mod_two rj
  have := left_level_mod_two rk
  omega

theorem Placement.realize (p : Placement s x) (acyclic : Relation.Acyclic (RunOrder s x)) :
    ∃ h : RunIndex w → Nat, WordDrawingOrder x h ∧ Function.Injective h ∧
      RespectsTunnelNesting s x h ∧ check (drawWord x h) = true := by
  obtain ⟨h, inj, _, lt⟩ := (exists_injective_rank_iff _).mp acyclic
  have lower {a b : Column w} (ov : GapOverlap x a b) (inside : Inner s a b) :
      altitude h a < altitude h b := lt _ _ ⟨a,b,rfl,rfl,ov,inside⟩
  have order : WordDrawingOrder x h := by
    refine ⟨p.gaps, ?_, ?_⟩
    · intro j east
      have read : w.get j = .east := east
      have turn : (w.get j).switchWalls = false := by rw [read]; rfl
      apply lower (p.turn_overlap turn).symm
      simpa [Inner, turnInner, turnOuter, east] using s.turn_inner_inside j turn
    · intro j west
      have read : w.get j = .west := west
      have turn : (w.get j).switchWalls = false := by rw [read]; rfl
      apply lower (p.turn_overlap turn)
      simpa [Inner, turnInner, turnOuter, west] using s.turn_inner_inside j turn
  have nested : RespectsTunnelNesting s x h := by
    intro a b below ov
    have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ below
    exact (p.chain ne ov).resolve_right fun opp => below.not_ge (lower ov.symm opp).le
  have geo : GeometryValid (drawWord x h) :=
    ⟨(simpleCenterline_drawWord_iff_of_order order inj p.stations).mpr
        (connectorsClear_drawWord_of_stack order nested p.stations p.clear),
      matchingRays_drawWord_of_stack order inj nested p.stations p.page⟩
  refine ⟨h, order, inj, nested, check_of_local_levels order inj p.stations geo ⟨?_⟩⟩
  intro g t a live near ends
  refine p.contact live near.live (nested a g near.below (near.live.overlap live)) ?_ ends
  intro b active ab bg
  exact (lower (near.live.overlap active) ab).not_ge
    (near.closest b active (lower (active.overlap live) bg))

theorem Placement.accepted (p : Placement s x) (acyclic : Relation.Acyclic (RunOrder s x)) :
    solveWordCached w = true := by
  obtain ⟨h, order, inj, _, checked⟩ := p.realize acyclic
  exact (AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
    ⟨x, h, order, inj, p.stations, checked⟩

end MapFolding.RayDiagram.Sweep
