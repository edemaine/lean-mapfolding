import MapFolding.SweepBook

/-! Monotonicity of `Ready`, `Child`, `Reserve`, and `Credit` under
local page extensions `Within B C f`, together with basic structural
lemmas (`Credit.ready`, `Credit.zero`, `Credit.lift`, `Credit.pop`). -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B C D : Pages} {f g z : Frame} {n : Int} {r : Ray}

private theorem not_has_tip (f : Frame) (d : Bool) : ¬ f.Has (f.tip d) := by
  cases d <;> intro h
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

private theorem not_between_of_has {a b x : ℚ}
    (ha : f.Has a) (hb : f.Has b) (hx : ¬ f.Has x) : ¬ Between a b x := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hx ⟨ha.1.trans h1, h2.trans hb.2⟩
  · exact hx ⟨hb.1.trans h1, h2.trans ha.2⟩

private theorem Within.face_of_not_has (h : Within B C f) {p : Bool} {x y : ℚ}
    (hx : ¬ f.Has x) (hy : ¬ f.Has y) (hf : Face (B.link p) x y) : Face (C.link p) x y := by
  intro a b cab
  by_cases bab : B.link p a b
  · exact hf bab
  · obtain ⟨ha, hb⟩ := h.link_in p cab bab
    exact iff_of_false (not_between_of_has ha hb hx) (not_between_of_has ha hb hy)

private theorem Within.free_of_not_has (h : Within B C f) {p : Bool} {x : ℚ}
    (hx : ¬ f.Has x) (hf : Free (B.link p) x) : Free (C.link p) x := by
  intro a b cab
  by_cases bab : B.link p a b
  · exact hf bab
  · obtain ⟨ha, hb⟩ := h.link_in p cab bab
    exact ⟨fun eq => hx (eq ▸ ha), fun eq => hx (eq ▸ hb)⟩

theorem Within.refl (B : Pages) (f : Frame) : Within B B f where
  pins := Finset.Subset.refl _
  seam _ _ h := h
  link _ _ _ h := h
  pins_in _ m n := (n m).elim
  seam_in _ _ m n := (n m).elim
  link_in _ _ _ m n := (n m).elim

theorem Within.trans (h : Within B C f) (k : Within C D f) : Within B D f where
  pins := h.pins.trans k.pins
  seam _ _ e := k.seam (h.seam e)
  link p _ _ e := k.link p (h.link p e)
  pins_in a ma nb := by
    by_cases mc : a ∈ C.pins
    · exact h.pins_in mc nb
    · exact k.pins_in ma mc
  seam_in a b mab nb := by
    by_cases mc : C.seam a b
    · exact h.seam_in mc nb
    · exact k.seam_in mab mc
  link_in p a b mab nb := by
    by_cases mc : C.link p a b
    · exact h.link_in p mc nb
    · exact k.link_in p mab mc

theorem Within.ready (h : Within B C f) (r : Ready B f) : Ready C f where
  seam a b cab := by
    by_cases bab : B.seam a b
    · exact r.seam bab
    · obtain ⟨ha, hb⟩ := h.seam_in cab bab
      exact iff_of_true ha hb
  free d := h.free_of_not_has (not_has_tip f d) (r.free d)
  face := h.face_of_not_has (not_has_tip f false) (not_has_tip f true) r.face

theorem Within.child (h : Within B C g) (c : Child B f g) : Child C f g where
  inner := c.inner
  page := c.page
  access := h.face_of_not_has
    (fun hf => lt_irrefl _ (c.inner.1.trans hf.1))
    (not_has_tip g false)
    c.access

theorem Within.reserve (h : Within B C g) (c : Reserve B f r g) : Reserve C f r g where
  inner := c.inner
  page := c.page
  unused d mem := not_has_tip g d (h.pins_in mem (c.unused d))
  ready := h.ready c.ready
  access := h.face_of_not_has
    (fun hf => lt_irrefl _ (c.inner.1.trans hf.1))
    (not_has_tip g _)
    c.access

theorem Credit.ready (c : Credit B f n z) (r : Ready B f) : Ready B z := by
  cases c with
  | nil => exact r
  | push _ _ res => exact res.ready

theorem Credit.zero (c : Credit B f 0 z) : z = f := by
  generalize hm : (0 : Int) = m at c
  cases c with
  | nil => rfl
  | @push _ _ r _ _ sign _ =>
    cases r <;> simp [Ray.turn] at sign hm <;> omega

theorem Credit.lift (c : Credit B f n z) (h : Within B C z) :
    Within B C f ∧ Credit C f n z := by
  induction c with
  | nil => exact ⟨h, .nil⟩
  | push _ sign res ih =>
    obtain ⟨hf, hprev⟩ := ih (h.outer res.inner)
    exact ⟨hf, .push hprev sign (h.reserve res)⟩

theorem Credit.pop (c : Credit B f n z) (r : Ray) (neg : n * r.turn < 0) :
    ∃ g s, Credit B f (n + r.turn) g ∧ Reserve B g s z ∧ s ≠ r := by
  cases c with
  | nil => simp at neg
  | push prev sign res =>
    rename_i m g s
    have hne : s ≠ r := by
      rintro rfl
      cases s <;> simp [Ray.turn] at sign neg <;> omega
    have heq : m + s.turn + r.turn = m := by
      cases s <;> cases r <;> simp [Ray.turn] at hne ⊢
    exact ⟨g, s, heq.symm ▸ prev, res, hne⟩

end MapFolding.RayDiagram.Sweep.Book
