import MapFolding.SweepBook
import Mathlib.Algebra.Order.Field.Basic

/-! Empty intervals for fresh walls. The finite set of occupied pins
leaves an open interval immediately to either side of any position. -/

namespace MapFolding.RayDiagram.Sweep.Book

variable {B : Pages} {l r x y a b : ℚ} {H : Sheet}

structure Slot (B : Pages) (l r : ℚ) : Prop where
  lt : l < r
  empty : ∀ ⦃a⦄, a ∈ B.pins → a ≤ l ∨ r ≤ a

namespace Slot

theorem left (B : Pages) (lr : l < r) : ∃ u, u ≤ r ∧ Slot B l u := by
  let S := insert r (B.pins.filter (fun a => l < a))
  have ne : S.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  have mem := S.min'_mem ne
  refine ⟨S.min' ne, S.min'_le _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · rcases Finset.mem_insert.mp mem with e | h
    · exact e.symm ▸ lr
    · exact (Finset.mem_filter.mp h).2
  · intro a ha
    exact (le_or_gt a l).imp_right fun h =>
      S.min'_le a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha, h⟩))

theorem right (B : Pages) (lr : l < r) : ∃ u, l ≤ u ∧ Slot B u r := by
  let S := insert l (B.pins.filter (fun a => a < r))
  have ne : S.Nonempty := ⟨l, Finset.mem_insert_self _ _⟩
  have mem := S.max'_mem ne
  refine ⟨S.max' ne, S.le_max' _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · rcases Finset.mem_insert.mp mem with e | h
    · exact e.symm ▸ lr
    · exact (Finset.mem_filter.mp h).2
  · intro a ha
    exact (lt_or_ge a r).imp_left fun h =>
      S.le_max' a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha, h⟩))

theorem sub (s : Slot B l r) (la : l ≤ a) (ab : a < b) (br : b ≤ r) :
    Slot B a b :=
  ⟨ab, fun _ mem => (s.empty mem).imp (fun h => h.trans la) (fun h => br.trans h)⟩

theorem unused (s : Slot B l r) (lx : l < x) (xr : x < r) : x ∉ B.pins := by
  intro mem
  exact (s.empty mem).elim (not_le.mpr lx) (not_le.mpr xr)

theorem free (s : Slot B l r) (bound : Bounded H B.pins) (lx : l < x) (xr : x < r) :
    Free H x := by
  intro a b e
  exact ⟨fun h => s.unused lx xr (h.symm ▸ (bound e).1),
    fun h => s.unused lx xr (h.symm ▸ (bound e).2)⟩

theorem face (s : Slot B l r) (bound : Bounded H B.pins)
    (lx : l ≤ x) (xr : x ≤ r) (fx : Free H x)
    (ly : l ≤ y) (yr : y ≤ r) (fy : Free H y) : Face H x y := by
  intro a b e
  obtain ⟨ma, mb⟩ := bound e
  have ca := s.empty ma
  have cb := s.empty mb
  have xa := fx e
  have ya := fy e
  unfold Between
  grind

theorem middle (s : Slot B l r) (bound : Bounded H B.pins)
    (lx : l < x) (xr : x < r) (ly : l < y) (yr : y < r) : Face H x y :=
  s.face bound lx.le xr.le (s.free bound lx xr) ly.le yr.le (s.free bound ly yr)

theorem from_left (s : Slot B l r) (bound : Bounded H B.pins) (fl : Free H l)
    (lx : l < x) (xr : x < r) : Face H l x :=
  s.face bound le_rfl s.lt.le fl lx.le xr.le (s.free bound lx xr)

theorem from_right (s : Slot B l r) (bound : Bounded H B.pins) (fr : Free H r)
    (lx : l < x) (xr : x < r) : Face H r x :=
  s.face bound s.lt.le le_rfl fr lx.le xr.le (s.free bound lx xr)

theorem pair (s : Slot B l r) : ∃ a b : ℚ, l < a ∧ a < b ∧ b < r := by
  obtain ⟨a, la, ar⟩ := exists_between s.lt
  obtain ⟨b, ab, br⟩ := exists_between ar
  exact ⟨a, b, la, ab, br⟩

end Slot

theorem bounded_free (bound : Bounded H B.pins) (nx : x ∉ B.pins) : Free H x := by
  intro a b e
  exact ⟨fun h => nx (h.symm ▸ (bound e).1), fun h => nx (h.symm ▸ (bound e).2)⟩

theorem between_swap (a b x : ℚ) : Between a b x ↔ Between b a x := or_comm

theorem between_flip (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    (Between a b x ↔ Between a b y) ↔ (Between x y a ↔ Between x y b) := by
  unfold Between
  grind

/-- It suffices to check the old face and disjointness for each new chord. -/
theorem Flat.add {N : Sheet} (old : Flat H) (fresh : Flat N)
    (ok : ∀ ⦃a b⦄, N a b → Free H a ∧ Free H b ∧ Face H a b) :
    Flat (fun a b => H a b ∨ N a b) := by
  intro a b h x y k
  rcases h with h | h <;> rcases k with k | k
  · exact old h k
  · obtain ⟨u, v, d⟩ := ok k
    exact (between_flip (u h).1 (u h).2 (v h).1 (v h).2).mpr (d h)
  · exact (ok h).2.2 k
  · exact fresh h k

end MapFolding.RayDiagram.Sweep.Book
