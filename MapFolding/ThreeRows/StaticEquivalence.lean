-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridSegments
import MapFolding.Common.ThreeRows

set_option autoImplicit true

/-! Equality of the two existence statements, including all directions
and all same-page pairs, without hypotheses on the program. -/
namespace ThreeRows.Columns
open Lift Transmission
open ThreeRowOriginal (ValidStack)

variable {f : Program}

theorem realize_order {w} (ok : Valid f w) :
    ValidStack (assignment f) (fun a b => w (atFace f a) < w (atFace f b)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun _ => Nat.lt_irrefl _
  · exact fun {_ _ _} h g => Nat.lt_trans h g
  · intro a b ne
    rcases Nat.lt_trichotomy (w (atFace f a)) (w (atFace f b)) with h|h|h
    · exact .inl h
    · exact False.elim (ne (atFace_inj (ok.strict _ _ (atFace_valid a) (atFace_valid b) h)))
    · exact .inr h
  · exact fun e => ok.directs _ _ _ (grid_hinge f e)
  · intro e d side
    have eh := grid_hinge f e
    have dh := grid_hinge f d
    dsimp only at eh dh
    rw [side] at eh
    exact fun bad => bad.elim (ok.pages _ _ _ _ _ eh dh) (ok.pages _ _ _ _ _ dh eh)

def extend (f : Program) (rank : Face f → Nat) (x : Cell) : Nat :=
  if h : row f x < 3 then
    if g : col f x < columns f then rank (⟨row f x,h⟩,⟨col f x,g⟩) else 0
  else 0

theorem extend_at (rank : Face f → Nat) (u : Face f) :
    extend f rank (atFace f u) = rank u := by
  have h : row f (atFace f u) = u.1.val ∧ col f (atFace f u) = u.2.val :=
    global_local _ u.2.isLt
  simp [extend,h.1,h.2]

def Shows (f : Program) (o : Face f → Face f → Prop) (w : Stack) :=
  ∀ a b, o a b ↔ w (atFace f a) < w (atFace f b)

theorem represent (f : Program) {o : Face f → Face f → Prop} (ok : ValidStack (assignment f) o) :
    ∃ w, Valid f w ∧ Shows f o w := by
  obtain ⟨rank, hp⟩ := ((MapFolding.Common.threeRows_validStack _ _).mpr ok).ranking
  let p := fun a => (rank a).val
  obtain ⟨_, _, total, dirs, pages⟩ := ok
  let w := extend f p
  have shown : Shows f o w := by
    intro a b
    unfold w
    rw [extend_at,extend_at]
    exact (hp _ _).symm
  have image (x : Cell) (hx : IsCell f x) : ∃ a, atFace f a = x := by
    obtain ⟨r,c,eq⟩ := local_global hx
    exact ⟨(⟨row f x,r⟩,⟨col f x,c⟩),eq⟩
  refine ⟨w,?_,shown⟩
  constructor
  · intro x y hx hy e
    obtain ⟨a,rfl⟩ := image x hx
    obtain ⟨b,rfl⟩ := image y hy
    by_cases eq : a = b
    · rw [eq]
    rcases total a b eq with h|h
    · exact False.elim (Nat.ne_of_lt ((shown _ _).mp h) e)
    · exact False.elim (Nat.ne_of_gt ((shown _ _).mp h) e)
  · intro x y p edge
    obtain ⟨e,rfl,rfl,_⟩ := hinge_grid edge
    exact (shown _ _).mp (dirs e)
  · intro x y u v p h g bad
    obtain ⟨e,rfl,rfl,s⟩ := hinge_grid h
    obtain ⟨d,rfl,rfl,t⟩ := hinge_grid g
    exact pages e d (Physical.side_inj (s.trans t.symm))
      (.inl ⟨(shown _ _).mpr bad.1,(shown _ _).mpr bad.2.1,(shown _ _).mpr bad.2.2⟩)

theorem static_equivalence (f : Program) :
    (∃ w, Valid f w) ↔ ∃ below, ValidStack (assignment f) below := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,realize_order h⟩
  · rintro ⟨o,h⟩
    obtain ⟨w,ok,_⟩ := represent f h
    exact ⟨w,ok⟩

end ThreeRows.Columns
