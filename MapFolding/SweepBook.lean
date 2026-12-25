import MapFolding.SweepReservations
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max

/-! A finite three-page book on a dense spine. The two positions of
a live frame bound the space available to its descendants. The same
type represents a real tunnel and a temporary reservation. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

abbrev Sheet := ℚ → ℚ → Prop

def Between (a b x : ℚ) := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def Face (H : Sheet) (x y : ℚ) := ∀ ⦃a b⦄, H a b → (Between a b x ↔ Between a b y)

def Free (H : Sheet) (x : ℚ) := ∀ ⦃a b⦄, H a b → x ≠ a ∧ x ≠ b

def Flat (H : Sheet) := ∀ ⦃a b⦄, H a b → Face H a b

def Drawn (H : Sheet) (x y : ℚ) := H x y ∨ H y x

def Bounded (H : Sheet) (pins : Finset ℚ) :=
  ∀ ⦃a b⦄, H a b → a ∈ pins ∧ b ∈ pins

structure Pages where
  pins : Finset ℚ
  seam : Sheet
  link : Bool → Sheet
  seams : Flat seam
  links : ∀ p, Flat (link p)
  seam_mem : Bounded seam pins
  link_mem : ∀ p, Bounded (link p) pins

structure Frame where
  tip : Bool → ℚ
  page : Bool
  ord : tip false < tip true

abbrev Frame.lo (f : Frame) := f.tip false
abbrev Frame.hi (f : Frame) := f.tip true

def Frame.Has (f : Frame) (x : ℚ) := f.lo < x ∧ x < f.hi

/-- Both tips lie strictly inside the parent. -/
def Inset (u v : Frame) := v.lo < u.lo ∧ u.hi < v.hi

/-- A frame is usable from its outgoing page. Shrinking it slightly
at both ends does not separate any seam's endpoints. -/
structure Ready (B : Pages) (f : Frame) : Prop where
  seam : ∀ ⦃a b⦄, B.seam a b → (f.Has a ↔ f.Has b)
  free : ∀ d, Free (B.link f.page) (f.tip d)
  face : Face (B.link f.page) f.lo f.hi

structure Child (B : Pages) (f g : Frame) : Prop where
  inner : Inset g f
  page : g.page = f.page
  access : Face (B.link f.page) f.lo g.lo

structure Reserve (B : Pages) (f : Frame) (r : Ray) (g : Frame) : Prop where
  inner : Inset g f
  page : g.page = !f.page
  unused : ∀ d, g.tip d ∉ B.pins
  ready : Ready B g
  access : Face (B.link f.page) f.lo (g.tip (highSide f.page r))

/-- Reservation frames after a live gap. They all carry the same sign.
The integer index is their signed count. -/
inductive Credit (B : Pages) (f : Frame) : Int → Frame → Prop where
  | nil : Credit B f 0 f
  | push {n g r z} (prev : Credit B f n g) (sign : 0 ≤ n * r.turn)
      (res : Reserve B g r z) : Credit B f (n + r.turn) z

/-- The live frames below `f`, paired with their counters. At the
bottom the counter is unrestricted because a reset is always possible. -/
inductive Chain (B : Pages) : Frame → Int → List (Frame × Int) → Prop where
  | nil {f n} : Chain B f n []
  | cons {f n z g k L} (credit : Credit B f n z) (child : Child B z g)
      (ready : Ready B g) (tail : Chain B g k L) : Chain B f n ((g,k) :: L)

structure Grows (B C : Pages) : Prop where
  pins : B.pins ⊆ C.pins
  seam : ∀ ⦃a b⦄, B.seam a b → C.seam a b
  link : ∀ p, ∀ ⦃a b⦄, B.link p a b → C.link p a b

/-- All new pins and chords lie strictly inside `f`. -/
structure Within (B C : Pages) (f : Frame) : Prop extends Grows B C where
  pins_in : ∀ ⦃a⦄, a ∈ C.pins → a ∉ B.pins → f.Has a
  seam_in : ∀ ⦃a b⦄, C.seam a b → ¬ B.seam a b → f.Has a ∧ f.Has b
  link_in : ∀ p, ∀ ⦃a b⦄, C.link p a b → ¬ B.link p a b → f.Has a ∧ f.Has b

variable {x y z : ℚ} {B C : Pages} {f g u : Frame} {H : Sheet}

theorem Face.refl (H : Sheet) (x : ℚ) : Face H x x := fun _ _ _ => Iff.rfl

theorem Face.symm (h : Face H x y) : Face H y x := fun _ _ e => (h e).symm

theorem Face.trans (h : Face H x y) (k : Face H y z) : Face H x z :=
  fun _ _ e => (h e).trans (k e)

theorem Ready.tips (h : Ready B f) (d e : Bool) : Face (B.link f.page) (f.tip d) (f.tip e) := by
  cases d <;> cases e <;> first | exact Face.refl _ _ | exact h.face | exact h.face.symm

theorem Inset.trans (h : Inset u g) (k : Inset g f) : Inset u f :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

theorem Inset.has (h : Inset g f) (k : g.Has x) : f.Has x :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem Inset.tip (h : Inset g f) (d : Bool) : f.Has (g.tip d) := by
  cases d
  · exact ⟨h.1, g.ord.trans h.2⟩
  · exact ⟨h.1.trans g.ord, h.2⟩

theorem Within.outer (h : Within B C g) (k : Inset g f) : Within B C f where
  toGrows := h.toGrows
  pins_in _ p n := k.has (h.pins_in p n)
  seam_in _ _ p n := (h.seam_in p n).imp (fun e => k.has e) (fun e => k.has e)
  link_in d _ _ p n := (h.link_in d p n).imp (fun e => k.has e) (fun e => k.has e)

end MapFolding.RayDiagram.Sweep.Book
