import MapFolding.PackedZones
import MapFolding.PackedFanImprove

/-! Rezone the compacted stack of a `FanCut` by absorbing the moving block `A`
into the stationary anchor's zone. The resulting zone partition keeps all
other crossings intact while removing `j` and every ray splitting across `j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k : Fin w.length} {d f l : Bool}
    {A : Column w → Prop} {r : Column w → Column w}

namespace FanCut

/-- Absorbing the moving block `A` of a `FanCut` into `x`'s zone produces a
valid `Zones` partition of the compacted stack `z` whose crossings are exactly
the old crossings other than `j` and the rays splitting across `j`. -/
theorem rezone (h : FanCut s j x y A) (F : Zones s r) (ne : r x ≠ r y)
    (same : ∀ ⦃a⦄, A a → r a = r y) {z : TunnelWallOrder first w.get}
    (ins : BlockInsertion s A (slot s y x) z.wallRank) :
    ∃ t : Column w → Column w, Zones z t ∧
      ∀ k, RootCrossing t k ↔ RootCrossing r k ∧ k ≠ j ∧ ¬ Split s k j := by
  classical
  let t : Column w → Column w := fun a => if A a then r x else r a
  have mixed {a b c : Column w} (ma : A a) (nb : ¬ A b) (nc : ¬ A c)
      (hbx : r b = r x) (hxc : r x ≠ r c) (d f l : Bool) :
      ¬ BetweenWalls (wallAt z d a) (wallAt z f b) (wallAt z l c) := by
    have h0 := F.outside hbx (hbx.symm ▸ hxc) f false l
    have h1 := F.outside hbx (hbx.symm ▸ hxc) f true l
    have cx : c ≠ x := fun eq => hxc (congrArg r eq.symm)
    have c0 := wall_diff s cx l false
    have c1 := wall_diff s cx l true
    change ¬ BetweenWalls (atRank z.wallRank d a) (atRank z.wallRank f b) (atRank z.wallRank l c)
    rw [BetweenWalls, ins.reverse ma nc, ins.cross nc ma, ins.same nc nb, ins.same nb nc]
    unfold slot
    unfold BetweenWalls at h0 h1
    split <;> omega
  have zones : Zones z t := by
    refine ⟨?_⟩
    intro a b c hab hac d f l
    by_cases ma : A a <;> by_cases mb : A b <;> by_cases mc : A c
    · simp only [t, ma, mc, ↓reduceIte] at hac
      exact (hac rfl).elim
    · exact ins.beyond ma mb mc d f l
    · simp only [t, ma, mc, ↓reduceIte] at hac
      exact (hac rfl).elim
    · simp only [t, ma, mb, mc, ↓reduceIte] at hab hac
      exact mixed ma mb mc hab.symm hac d f l
    · simp only [t, ma, mb, mc, ↓reduceIte] at hab hac
      exact (hac hab).elim
    · simp only [t, ma, mb, mc, ↓reduceIte] at hab hac
      intro bw
      exact mixed mb ma mc hab (hab ▸ hac) f d l (by unfold BetweenWalls at bw ⊢; exact bw.symm)
    · simp only [t, ma, mb, mc, ↓reduceIte] at hab hac
      have h0 := F.outside hab hac d f false
      have h1 := F.outside hab hac d f true
      have ax : a ≠ x := fun eq => hac (congrArg r eq)
      have bx : b ≠ x := fun eq => hac (hab.trans (congrArg r eq))
      have a0 := wall_diff s ax d false
      have a1 := wall_diff s ax d true
      have b0 := wall_diff s bx f false
      have b1 := wall_diff s bx f true
      change ¬ BetweenWalls (atRank z.wallRank d a) (atRank z.wallRank f b) (atRank z.wallRank l c)
      rw [ins.uniform ma mb mc]
      unfold slot
      unfold BetweenWalls at h0 h1
      split <;> omega
    · simp only [t, ma, mb, mc, ↓reduceIte] at hab hac
      change ¬ BetweenWalls (atRank z.wallRank d a) (atRank z.wallRank f b) (atRank z.wallRank l c)
      rw [ins.fixed ma mb mc]
      exact F.outside hab hac d f l
  have cross_step {k : Fin w.length} {u v : Column w} (ek : Ends k u v) (nu : ¬ A u) (mv : A v) :
      ¬ RootCrossing t k ∧ (k = j ∨ Split s k j) := by
    obtain ⟨page, rayK, ux, vy⟩ := h.bridge ek nu mv
    have ru : r u = r x := F.same ux
    have notRC : ¬ RootCrossing t k := by
      unfold RootCrossing
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [t, nu, mv, ru]
    refine ⟨notRC, ?_⟩
    by_cases kj : k = j
    · exact .inl kj
    right
    obtain ⟨n1, n2, n3, n4⟩ := separated_cuts kj page
    have ux' : Inner s u x := ux.resolve_left fun eq => by
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n1 eq
      · exact n2 eq
      · exact n3 eq
      · exact n4 eq
    have vy' : Inner s v y := vy.resolve_left fun eq => by
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n4 eq
      · exact n3 eq
      · exact n2 eq
      · exact n1 eq
    refine ⟨rayK, h.ray, page, ?_⟩
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨ux', vy'⟩
    · exact .inr ⟨ux', vy'⟩
    · exact .inr ⟨vy', ux'⟩
    · exact .inl ⟨vy', ux'⟩
  refine ⟨t, zones, fun k => ?_⟩
  by_cases mk1 : A k.castSucc <;> by_cases mk2 : A k.succ
  · have nt : ¬ RootCrossing t k := by unfold RootCrossing; simp [t, mk1, mk2]
    have nr : ¬ RootCrossing r k := by
      unfold RootCrossing
      rw [same mk1, same mk2]
      exact not_not.mpr rfl
    exact iff_of_false nt fun p => nr p.1
  · obtain ⟨nt, disj⟩ := cross_step (.inr ⟨rfl, rfl⟩) mk2 mk1
    exact iff_of_false nt fun p => disj.elim p.2.1 p.2.2
  · obtain ⟨nt, disj⟩ := cross_step (.inl ⟨rfl, rfl⟩) mk1 mk2
    exact iff_of_false nt fun p => disj.elim p.2.1 p.2.2
  · have kj : k ≠ j := by
      rintro rfl
      rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mk2 h.moving
      · exact mk1 h.moving
    have nsp : ¬ Split s k j := fun sp => mk1 ((h.split_cross sp).mpr mk2)
    have eqRC : RootCrossing t k ↔ RootCrossing r k := by
      unfold RootCrossing
      simp [t, mk1, mk2]
    exact ⟨fun ht => ⟨eqRC.mp ht, kj, nsp⟩, fun hr => eqRC.mpr hr.1⟩

end FanCut

end MapFolding.RayDiagram.Sweep.Packed
