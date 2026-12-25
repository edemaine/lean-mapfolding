import MapFolding.SweepBirthCore
import MapFolding.SweepCredit

/-! Birth rules at the top of an active suffix of a `Chain`: inserting a single
fresh frame (`Chain.start`) or a nested turn pair (`Chain.birth`). -/

namespace MapFolding.RayDiagram.Sweep.Book

variable {B : Pages} {f : Frame} {n : Int} {L : List (Frame × Int)}

private theorem Chain.factor_credit (h : Ready B f) (ch : Chain B f n L) :
    ∃ z, Credit B f n z ∧ Chain B z 0 L := by
  cases ch with
  | nil =>
    obtain ⟨z, cr⟩ := h.preload n
    exact ⟨z, cr, .nil⟩
  | cons cr child rd tail =>
    exact ⟨_, cr, .cons .nil child rd tail⟩

/-- Insert a single fresh real frame at the top of an active suffix. -/
theorem Chain.start (h : Ready B f) (ch : Chain B f n L) :
    ∃ C a, Within B C f ∧ Fresh B C a ∧ Chain C f n ((a, 0) :: L) := by
  obtain ⟨z, cr, ch0⟩ := ch.factor_credit h
  exact start_from_credit h cr ch0

/-- Insert two nested fresh real frames joined by turn links on `!a.page` at the
top of an active suffix. -/
theorem Chain.birth (h : Ready B f) (ch : Chain B f n L) :
    ∃ C a b, Within B C f ∧ Fresh B C a ∧ Fresh B C b ∧ Turned C a b (!a.page) ∧
      Chain C f n ((a, 0) :: (b, 0) :: L) := by
  obtain ⟨z, cr, ch0⟩ := ch.factor_credit h
  exact birth_from_credit h cr ch0

end MapFolding.RayDiagram.Sweep.Book
