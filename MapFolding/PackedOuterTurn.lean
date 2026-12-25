import MapFolding.PackedChildren

/-! Geometry at an outward turn `Ends m v u` with `Inner s v u`.

1. Any other same-page step `Ends k a b` exiting `v` (`Inner s a v`,
   `¬ Inner s b v`) cannot land under `u` (`¬ Under s b u`). Equivalently,
   `b` is either strictly separated from `u` or strictly encloses `u`:
   - if `k` is a ray (`switchWalls = true`), then `Separate s b u`;
   - if `k` is a turn (`switchWalls = false`), then `Inner s u b`.
   (The enclosing case genuinely occurs when an outward turn `k` from inside `v`
   nests around the outward turn `m` on the same page, even without consecutive
   turns.)
2. Consequently, every same-page outlet of `v` is also an outlet of `u`, and
   combining with `Outlet.under_turn` and `Outlet.descend` gives the exact
   classification `Outlet s u p a ↔ a = v ∨ Outlet s v p a` at `p = m.val % 2`.
3. In particular, `ChainAt s u p ↔ ChainAt s v p` and pairs of separated
   outlets coincide at `u` and `v`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b u v : Column w} {k m : Fin w.length} {p : Nat}

/-- An edge connecting nested tunnels must be a turn. -/
theorem outer_turn_switchWalls (em : Ends m v u) (vu : Inner s v u) :
    (w.get m).switchWalls = false := by
  cases h : (w.get m).switchWalls
  · rfl
  · exact ((em.ray_apart h s).1 (.inr vu)).elim

/-- At an outward turn `Ends m v u` with `Inner s v u`, no other same-page step
exiting `v` (`Inner s a v`, `¬ Inner s b v`) can land under `u`. -/
theorem outer_turn_exit_not_under (em : Ends m v u) (vu : Inner s v u)
    (ek : Ends k a b) (ne : k ≠ m) (page : k.val % 2 = m.val % 2)
    (av : Inner s a v) (nbv : ¬ Inner s b v) :
    ¬ Under s b u := by
  have turn := outer_turn_switchWalls em vu
  obtain ⟨h1, h2, h3, h4⟩ := separated_cuts ne page
  have hbu_ne : b ≠ u := by
    rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals assumption
  have hbv_ne : b ≠ v := by
    rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals assumption
  intro bu
  have ibu : Inner s b u := bu.resolve_left hbu_ne
  have off (d : Bool) : ¬ BetweenWalls (wallAt s d v) (wallAt s d u) (wallAt s d b) := by
    have link := em.between (s := s) ek ne.symm page.symm d (d ^^ (w.get k).switchWalls)
    simp only [turn, Bool.xor_false, Bool.xor_assoc, Bool.xor_self] at link
    intro hbt
    have ha := link.mpr hbt
    have oa := s.ordered a
    generalize (d ^^ (w.get k).switchWalls) = f at ha
    cases d <;> cases f <;>
      simp only [BetweenWalls, wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ha av vu oa <;>
      omega
  have l := off false
  have r := off true
  have dis := s.laminar hbv_ne
  have ob := s.ordered b
  have ov := s.ordered v
  simp only [BetweenWalls, wallAt, Inner, InsideTunnel, BelowTunnel, wallInterval,
    Fin.lt_def] at l r dis ob ov vu ibu nbv
  omega

/-- Sharp classification of the exterior endpoint `b` of any other same-page
step exiting `v` at an outward turn `Ends m v u` (`Inner s v u`): `b` is either
strictly separated from `u` or strictly encloses `u`. -/
theorem outer_turn_exit_separate_or_outer (em : Ends m v u) (vu : Inner s v u)
    (ek : Ends k a b) (ne : k ≠ m) (page : k.val % 2 = m.val % 2)
    (av : Inner s a v) (nbv : ¬ Inner s b v) :
    Separate s b u ∨ Inner s u b := by
  have nbu := outer_turn_exit_not_under em vu ek ne page av nbv
  by_cases hub : Under s u b
  · exact .inr (hub.resolve_left fun eq => nbu (.inl eq.symm))
  · exact .inl ⟨nbu, hub⟩

/-- If the same-page step exiting `v` is a ray (`switchWalls = true`), then its
exterior endpoint `b` is strictly separated from `u`. -/
theorem outer_turn_ray_exit_separate (em : Ends m v u) (vu : Inner s v u)
    (ek : Ends k a b) (ne : k ≠ m) (page : k.val % 2 = m.val % 2)
    (ray : (w.get k).switchWalls = true)
    (av : Inner s a v) (nbv : ¬ Inner s b v) :
    Separate s b u :=
  (outer_turn_exit_separate_or_outer em vu ek ne page av nbv).resolve_right fun ub =>
    (ek.ray_apart ray s).1 (.inr ((av.trans vu).trans ub))

/-- If the same-page step exiting `v` is a turn (`switchWalls = false`), then
its exterior endpoint `b` strictly encloses `u`. -/
theorem outer_turn_turn_exit_outer (em : Ends m v u) (vu : Inner s v u)
    (ek : Ends k a b) (ne : k ≠ m) (page : k.val % 2 = m.val % 2)
    (turn : (w.get k).switchWalls = false)
    (av : Inner s a v) (nbv : ¬ Inner s b v) :
    Inner s u b := by
  have ab : Inner s a b := (ek.turn_inner turn s).resolve_right fun ba => nbv (ba.trans av)
  exact (outer_turn_exit_separate_or_outer em vu ek ne page av nbv).resolve_left fun sep =>
    sep.out (.inr ab) (.inr (av.trans vu))

/-- At an outward turn `Ends m v u` with `Inner s v u`, `v` itself is an outlet
of `u` on `m`'s page. -/
theorem Outlet.of_outer_turn (em : Ends m v u) (page : m.val % 2 = p) (vu : Inner s v u) :
    Outlet s u p v :=
  ⟨vu, m, u, page, em, fun h => Nat.lt_irrefl _ h.1⟩

/-- Every same-page outlet of `v` ascends across an outward turn `Ends m v u`
(`Inner s v u`) to an outlet of `u`. -/
theorem Outlet.ascend_turn (o : Outlet s v p a) (em : Ends m v u)
    (page : m.val % 2 = p) (vu : Inner s v u) :
    Outlet s u p a := by
  obtain ⟨k, b, hk, ek, nbv⟩ := o.link
  have ne : k ≠ m := by
    rintro rfl
    rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact Nat.lt_irrefl _ o.inner.1 | exact Nat.lt_irrefl _ (o.inner.trans vu).1
  have nbu := outer_turn_exit_not_under em vu ek ne (hk.trans page.symm) o.inner nbv
  exact ⟨o.inner.trans vu, k, b, hk, ek, fun ibu => nbu (.inr ibu)⟩

/-- Exact characterization of same-page outlets at the outer tunnel `u` of an
outward turn `Ends m v u` (`Inner s v u`): they are precisely `v` together with
the same-page outlets of `v`. -/
theorem outlet_outer_turn_iff (em : Ends m v u) (page : m.val % 2 = p) (vu : Inner s v u) :
    Outlet s u p a ↔ a = v ∨ Outlet s v p a := by
  constructor
  · intro o
    rcases o.under_turn em.reverse page vu with rfl | av
    · exact .inl rfl
    · exact .inr (o.descend av vu)
  · rintro (rfl | o)
    · exact Outlet.of_outer_turn em page vu
    · exact o.ascend_turn em page vu

/-- Pairs of separated same-page outlets coincide at the inner and outer
tunnels of an outward turn. -/
theorem separate_outlets_outer_turn_iff (em : Ends m v u) (page : m.val % 2 = p)
    (vu : Inner s v u) (sep : Separate s a b) :
    (Outlet s u p a ∧ Outlet s u p b) ↔ (Outlet s v p a ∧ Outlet s v p b) := by
  constructor
  · rintro ⟨oa, ob⟩
    refine ⟨?_, ?_⟩
    · rcases (outlet_outer_turn_iff em page vu).mp oa with rfl | oa'
      · exact (sep.2 (ob.under_turn em.reverse page vu)).elim
      · exact oa'
    · rcases (outlet_outer_turn_iff em page vu).mp ob with rfl | ob'
      · exact (sep.1 (oa.under_turn em.reverse page vu)).elim
      · exact ob'
  · rintro ⟨oa, ob⟩
    exact ⟨oa.ascend_turn em page vu, ob.ascend_turn em page vu⟩

/-- Downward transfer of `ChainAt` across an outward turn on the turn's page. -/
theorem ChainAt.descend_turn (ch : ChainAt s u p) (em : Ends m v u)
    (page : m.val % 2 = p) (vu : Inner s v u) :
    ChainAt s v p :=
  fun _ _ oa ob => ch (oa.ascend_turn em page vu) (ob.ascend_turn em page vu)

/-- Upward transfer of `ChainAt` across an outward turn on the turn's page. -/
theorem ChainAt.ascend_turn (ch : ChainAt s v p) (em : Ends m v u)
    (page : m.val % 2 = p) (vu : Inner s v u) :
    ChainAt s u p :=
  ch.lift vu fun _ o => o.under_turn em.reverse page vu

/-- On the page of an outward turn `Ends m v u` (`Inner s v u`), linearity of
outlets at `u` is equivalent to linearity of outlets at `v`. -/
theorem chainAt_outer_turn_iff (em : Ends m v u) (page : m.val % 2 = p) (vu : Inner s v u) :
    ChainAt s u p ↔ ChainAt s v p :=
  ⟨fun ch => ch.descend_turn em page vu, fun ch => ch.ascend_turn em page vu⟩

end MapFolding.RayDiagram.Sweep.Packed
