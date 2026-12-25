import MapFolding.SweepLanding
import MapFolding.SweepCredit
import MapFolding.SweepDraw

/-! Put a reflected copy of a whole moving suffix into a single
empty slot. Reversing the order exchanges the two tips of each frame
and keeps the frames nested in the same order. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B : Pages} {a b f g z : Frame} {l u x y : ℚ} {L : List Frame}

/-- The counters in the moving suffix have all reached zero. -/
def plain (L : List Frame) : List (Frame × Int) := L.map (fun f => (f, 0))

@[simp] theorem plain_cons (f : Frame) (L : List Frame) :
    plain (f :: L) = (f, 0) :: plain L := rfl

structure Moving (B : Pages) (z a : Frame) (L : List Frame) : Prop where
  seam : ∀ f ∈ L, B.seam f.lo f.hi
  page : ∀ f ∈ L, f.page = z.page
  cover : ∀ f ∈ L, ∀ d, a.Covers (f.tip d)
  free : ∀ f ∈ L, ∀ d, Free (B.link z.page) (f.tip d)
  reach : ∀ f ∈ L, ∀ d, Face (B.link z.page) z.lo (f.tip d)

private theorem to_root (ch : Chain B z 0 (plain L)) (mem : f ∈ L) :
    f.page = z.page ∧ Ready B f ∧ Face (B.link z.page) z.lo f.lo := by
  induction L generalizing z with
  | nil => cases mem
  | cons g L ih =>
    rw [plain_cons] at ch
    cases ch with
    | cons c kid ready tail =>
      obtain rfl := c.zero
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨kid.page, ready, kid.access⟩
      obtain ⟨p, r, acc⟩ := ih tail m
      rw [kid.page] at acc
      exact ⟨p.trans kid.page, r, kid.access.trans acc⟩

theorem moving_of_chain (ch : Chain B z 0 (plain (a :: L)))
    (seam : ∀ f ∈ a :: L, B.seam f.lo f.hi) : Moving B z a (a :: L) where
  seam := seam
  page f m := (to_root ch m).1
  cover f m d := by
    rcases List.mem_cons.mp m with rfl | h
    · exact f.covers_tip d
    have inner := ch.first.2.2.all_inside (g := f) (k := 0)
      (List.mem_map.mpr ⟨f, h, rfl⟩)
    exact ⟨(inner.tip d).1.le, (inner.tip d).2.le⟩
  free f m d := by
    obtain ⟨p, r, _⟩ := to_root ch m
    rw [← p]
    exact r.free d
  reach f m d := by
    obtain ⟨p, r, acc⟩ := to_root ch m
    exact acc.trans (by rw [← p]; exact r.tips false d)

structure Mirror (a : Frame) (l u : ℚ) where
  pos : ℚ → ℚ
  anti : StrictAnti pos
  place : ∀ ⦃x⦄, a.Covers x → l < pos x ∧ pos x < u

/-- Reflect and compress by an affine map, leaving space at each end. -/
theorem Slot.mirror (s : Slot B l u) (a : Frame) : Nonempty (Mirror a l u) := by
  obtain ⟨i, j, li, ij, ju⟩ := s.pair
  let scale := (j-i)/(a.hi-a.lo)
  have width : 0 < a.hi-a.lo := sub_pos.mpr a.ord
  have pos : 0 < scale := div_pos (sub_pos.mpr ij) width
  let φ := fun x => i + scale * (a.hi - x)
  have rev : StrictAnti φ := fun _ _ h =>
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_left h _) pos) _
  have first : φ a.lo = j := by
    dsimp [φ, scale]
    rw [div_mul_cancel₀ _ width.ne', add_sub_cancel]
  have last : φ a.hi = i := by simp [φ]
  refine ⟨φ, rev, ?_⟩
  intro x cx
  have r := rev.antitone cx.1
  have t := rev.antitone cx.2
  rw [first] at r
  rw [last] at t
  exact ⟨li.trans_le t, r.trans_lt ju⟩

namespace Mirror

variable (m : Mirror a l u)

def copy (f : Frame) : Frame where
  tip d := m.pos (f.tip (!d))
  page := !f.page
  ord := m.anti f.ord

theorem inner (h : Inset f g) : Inset (m.copy f) (m.copy g) :=
  ⟨m.anti h.2, m.anti h.1⟩

theorem reverse (x y : ℚ) : m.pos x < m.pos y ↔ y < x :=
  ⟨fun h => lt_of_not_ge fun k => h.not_ge (m.anti.antitone k), fun h => m.anti h⟩

theorem between (x y b : ℚ) :
    Between (m.pos x) (m.pos y) (m.pos b) ↔ Between x y b := by
  simp only [Between, m.reverse]
  exact (or_congr and_comm and_comm).trans or_comm

theorem loc (mv : Moving B z a L) (mem : f ∈ L) (d : Bool) :
    l < (m.copy f).tip d ∧ (m.copy f).tip d < u :=
  m.place (mv.cover f mem (!d))

end Mirror

end MapFolding.RayDiagram.Sweep.Book
