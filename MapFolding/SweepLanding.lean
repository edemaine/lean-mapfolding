import MapFolding.SweepSlots
import MapFolding.SweepWithin

/-! Reserving and releasing a slot for a moving suffix. Only the
outermost moving frame matters for choosing the slot. The number
of inner frames can differ between the two uses of a reservation. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

def Frame.Covers (a : Frame) (x : ℚ) := a.lo ≤ x ∧ x ≤ a.hi

def Past (a : Frame) (side : Bool) (x : ℚ) := if side then a.hi < x else x < a.lo

/-- The region occupied by new points and chords of a ray column. -/
structure Added (B C : Pages) (a : Frame) (p : Bool) (l u : ℚ) : Prop extends Grows B C where
  pins_new : ∀ ⦃x⦄, x ∈ C.pins → x ∉ B.pins → l < x ∧ x < u
  seam_new : ∀ ⦃x y⦄, C.seam x y → ¬ B.seam x y → (l < x ∧ x < u) ∧ (l < y ∧ y < u)
  link_new : ∀ q, ∀ ⦃x y⦄, C.link q x y → ¬ B.link q x y →
    q = p ∧ a.Covers x ∧ l < y ∧ y < u

/-- Old moving walls are in the outgoing face of `z`. The new
walls go into a common slot in that face. They acquire a parent
on the other page after the update. -/
structure Landing (B : Pages) (f : Frame) (n : Int) (z a : Frame) (r : Ray)
    (l u : ℚ) : Prop where
  slot : Slot B l u
  past : ∀ ⦃x⦄, l < x → x < u → Past a (highSide z.page r) x
  reach : ∀ ⦃x⦄, l < x → x < u → Face (B.link z.page) z.lo x
  finish : ∀ ⦃C⦄, Added B C a z.page l u →
    Within B C f ∧ ∃ g, Credit C f (n + r.turn) g ∧ g.page = !z.page ∧
      ∀ ⦃x⦄, l < x → x < u → g.Has x ∧ Face (C.link g.page) g.lo x

variable {B C : Pages} {a f g z : Frame} {n : Int} {l u x y : ℚ} {p : Bool} {r : Ray}

theorem Frame.covers_tip (a : Frame) (d : Bool) : a.Covers (a.tip d) := by
  cases d
  · exact ⟨le_rfl, a.ord.le⟩
  · exact ⟨a.ord.le, le_rfl⟩

theorem Inset.covers (h : Inset a f) (ax : a.Covers x) : f.Has x :=
  ⟨h.1.trans_le ax.1, ax.2.trans_lt h.2⟩

theorem Added.within (e : Added B C a p l u) (af : Inset a f)
    (fit : ∀ ⦃x⦄, l < x → x < u → f.Has x) : Within B C f where
  toGrows := e.toGrows
  pins_in _ m b := (e.pins_new m b).elim (fun xl xu => fit xl xu)
  seam_in _ _ m b := by
    obtain ⟨⟨lx, xu⟩, ⟨ly, yu⟩⟩ := e.seam_new m b
    exact ⟨fit lx xu, fit ly yu⟩
  link_in q _ _ m b := by
    obtain ⟨_, ax, ly, yu⟩ := e.link_new q m b
    exact ⟨af.covers ax, fit ly yu⟩

theorem Added.other (e : Added B C a p l u) {q : Bool} (ne : q ≠ p) :
    C.link q = B.link q := by
  funext x y
  apply propext
  exact ⟨fun h => Classical.byContradiction fun k => ne (e.link_new q h k).1, fun h => e.link q h⟩

/-- On a pop the reservation's protected end gives access on both pages. -/
private theorem pop_landing (h : Ready B f) (c : Credit B f n z)
    (az : Inset a z) (r : Ray) (neg : n * r.turn < 0) :
    ∃ l u, Landing B f n z a r l u := by
  obtain ⟨g, s, prev, res, diff⟩ := c.pop r neg
  have pg : g.page = !z.page := by rw [res.page, Bool.not_not]
  have side : highSide g.page s = highSide z.page r := by
    rw [res.page, pop_side diff]
  have access := res.access
  rw [side] at access
  have rz := c.ready h
  have ne : g.page ≠ z.page := by rw [res.page]; cases g.page <;> decide
  have fit := az.trans res.inner
  cases eq : highSide z.page r
  · obtain ⟨l, gl, sl⟩ := Slot.right B res.inner.1
    refine ⟨l, z.lo, sl, ?_, ?_, ?_⟩
    · intro x _ xz
      rw [eq]
      exact xz.trans az.1
    · intro x lx xz
      exact sl.from_right (B.link_mem _) (rz.free false) lx xz
    · intro C e
      have loc : ∀ ⦃x⦄, l < x → x < z.lo → g.Has x := fun _ lx xz =>
        ⟨gl.trans_lt lx, xz.trans (z.ord.trans res.inner.2)⟩
      obtain ⟨w, kept⟩ := prev.lift (e.within fit loc)
      refine ⟨w, g, kept, pg, ?_⟩
      intro x lx xz
      refine ⟨loc lx xz, ?_⟩
      rw [e.other ne]
      rw [eq] at access
      exact access.trans (sl.from_right (B.link_mem _) (bounded_free (B.link_mem _) (res.unused false)) lx xz)
  · obtain ⟨u, ug, sl⟩ := Slot.left B res.inner.2
    refine ⟨z.hi, u, sl, ?_, ?_, ?_⟩
    · intro x zx _
      rw [eq]
      exact az.2.trans zx
    · intro x zx xu
      exact rz.face.trans (sl.from_left (B.link_mem _) (rz.free true) zx xu)
    · intro C e
      have loc : ∀ ⦃x⦄, z.hi < x → x < u → g.Has x := fun _ zx xu =>
        ⟨res.inner.1.trans (z.ord.trans zx), xu.trans_le ug⟩
      obtain ⟨w, kept⟩ := prev.lift (e.within fit loc)
      refine ⟨w, g, kept, pg, ?_⟩
      intro x zx xu
      refine ⟨loc zx xu, ?_⟩
      rw [e.other ne]
      rw [eq] at access
      exact access.trans (sl.from_left (B.link_mem _) (bounded_free (B.link_mem _) (res.unused true)) zx xu)

/-- On a push, choose both walls of a new reservation in the same
empty slot, beyond every moving wall. -/
private structure Pocket (B : Pages) (z a : Frame) (r : Ray) (g : Frame) : Prop where
  inner : Inset g z
  page : g.page = !z.page
  empty : Slot B g.lo g.hi
  tips : ∀ d, g.tip d ∉ B.pins
  access : ∀ d, Face (B.link z.page) z.lo (g.tip d)
  beyond : if highSide z.page r then a.hi < g.lo else g.hi < a.lo

private theorem pocket_exists (hz : Ready B z) (az : Inset a z) (r : Ray) :
    ∃ g, Pocket B z a r g := by
  cases eq : highSide z.page r
  · obtain ⟨u, ua, s⟩ := Slot.left B az.1
    obtain ⟨x, y, zx, xy, yu⟩ := s.pair
    have ya := yu.trans_le ua
    have yz := ya.trans (a.ord.trans az.2)
    let g : Frame := ⟨fun d => if d then y else x, !z.page, xy⟩
    have fit (d : Bool) : z.lo < g.tip d ∧ g.tip d < u := by
      cases d
      · exact ⟨zx, xy.trans yu⟩
      · exact ⟨zx.trans xy, yu⟩
    exact ⟨g, ⟨zx, yz⟩, rfl, s.sub zx.le xy yu.le,
      fun d => s.unused (fit d).1 (fit d).2,
      fun d => s.from_left (B.link_mem _) (hz.free false) (fit d).1 (fit d).2,
      by rw [eq]; exact ya⟩
  · obtain ⟨l, al, s⟩ := Slot.right B az.2
    obtain ⟨x, y, lx, xy, yz⟩ := s.pair
    have ax := al.trans_lt lx
    have zx := az.1.trans (a.ord.trans ax)
    let g : Frame := ⟨fun d => if d then y else x, !z.page, xy⟩
    have fit (d : Bool) : l < g.tip d ∧ g.tip d < z.hi := by
      cases d
      · exact ⟨lx, xy.trans yz⟩
      · exact ⟨lx.trans xy, yz⟩
    exact ⟨g, ⟨zx, yz⟩, rfl, s.sub lx.le xy yz.le,
      fun d => s.unused (fit d).1 (fit d).2,
      fun d => hz.face.trans (s.from_right (B.link_mem _) (hz.free true) (fit d).1 (fit d).2),
      by rw [eq]; exact ax⟩

private theorem Pocket.reserve (b : Pocket B z a r g) (az : Inset a z)
    (e : Added B C a z.page g.lo g.hi) : Reserve C z r g := by
  have ne : g.page ≠ z.page := by rw [b.page]; cases z.page <;> decide
  have unused (d : Bool) : g.tip d ∉ C.pins := by
    intro m
    have h := e.pins_new m (b.tips d)
    cases d
    · exact (lt_irrefl _ h.1)
    · exact (lt_irrefl _ h.2)
  refine ⟨b.inner, b.page, unused, ⟨?_, fun d => bounded_free (C.link_mem _) (unused d), ?_⟩, ?_⟩
  · intro x y m
    by_cases old : B.seam x y
    · have out (w : ℚ) (hw : w ∈ B.pins) : ¬ g.Has w :=
        fun inside => b.empty.unused inside.1 inside.2 hw
      exact iff_of_false (out x (B.seam_mem old).1) (out y (B.seam_mem old).2)
    · exact iff_of_true (e.seam_new m old).1 (e.seam_new m old).2
  · rw [e.other ne]
    exact b.empty.face (B.link_mem _) le_rfl g.ord.le (bounded_free (B.link_mem _) (b.tips false))
      g.ord.le le_rfl (bounded_free (B.link_mem _) (b.tips true))
  · intro x y m
    by_cases old : B.link z.page x y
    · exact b.access _ old
    obtain ⟨_, hx, ly, yu⟩ := e.link_new _ m old
    have zx := (az.covers hx).1
    have zy := b.inner.1.trans ly
    have far := b.beyond
    rcases hx with ⟨ax, xa⟩
    cases side : highSide z.page r
    · simp only [side, Bool.false_eq_true, ↓reduceIte] at far
      have gx : g.lo < x := g.ord.trans (far.trans_le ax)
      change Between x y z.lo ↔ Between x y g.lo
      unfold Between
      grind
    · simp only [side, ↓reduceIte] at far
      have xg : x < g.hi := (xa.trans_lt far).trans g.ord
      change Between x y z.lo ↔ Between x y g.hi
      unfold Between
      grind

/-- Both signs have a legal landing, regardless of the previous counter. -/
theorem Credit.landing (c : Credit B f n z) (h : Ready B f)
    (az : Inset a z) (r : Ray) : ∃ l u, Landing B f n z a r l u := by
  rcases lt_or_ge (n * r.turn) 0 with neg | sign
  · exact pop_landing h c az r neg
  obtain ⟨g, pocket⟩ := pocket_exists (c.ready h) az r
  refine ⟨g.lo, g.hi, pocket.empty, ?_, ?_, ?_⟩
  · intro x lx xu
    have far := pocket.beyond
    unfold Past
    split at far <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    · exact far.trans lx
    · exact xu.trans far
  · intro x lx xu
    exact (pocket.access false).trans (pocket.empty.from_left (B.link_mem _)
      (bounded_free (B.link_mem _) (pocket.tips false)) lx xu)
  · intro C e
    have loc : Within B C z := e.within az fun _ lx xu => pocket.inner.has ⟨lx, xu⟩
    obtain ⟨w, kept⟩ := c.lift loc
    refine ⟨w, g, .push kept sign (pocket.reserve az e), pocket.page, ?_⟩
    intro x lx xu
    refine ⟨⟨lx, xu⟩, ?_⟩
    rw [e.other (q := g.page) (by rw [pocket.page]; cases z.page <;> decide)]
    exact pocket.empty.from_left (B.link_mem _) (bounded_free (B.link_mem _) (pocket.tips false)) lx xu

end MapFolding.RayDiagram.Sweep.Book
