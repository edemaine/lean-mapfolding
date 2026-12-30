import MapFolding.Common.Ranking
import MapFolding.Stack

/-! The general order model specializes to the rank model of the two-row solver. -/

namespace MapFolding.Common

variable {n : Nat}

def ofTwoRows (a : MapFolding.Assignment n) : Assignment 2 n
  | .horizontal _ j => a.seam j
  | .vertical i j => a.vertical i j

def toTwoRows (a : Assignment 2 n) : MapFolding.Assignment n :=
  ⟨fun j => a (.horizontal 0 j), fun i j => a (.vertical i j)⟩

@[simp] theorem to_of_twoRows (a : MapFolding.Assignment n) :
    toTwoRows (ofTwoRows a) = a := rfl

@[simp] theorem of_to_twoRows (a : Assignment 2 n) : ofTwoRows (toTwoRows a) = a := by
  funext s
  cases s with
  | vertical => rfl
  | horizontal i j =>
    have : i = 0 := by omega
    subst i; rfl

def fromCrease : Crease n → Segment 2 n
  | .seam j => .horizontal 0 j
  | .vertical i j => .vertical i j

private theorem allCreases (P : Segment 2 n → Prop) :
    (∀ s, P s) ↔ ∀ e, P (fromCrease e) := by
  refine ⟨fun h e => h _, fun h s => ?_⟩
  cases s with
  | vertical i j => exact h (.vertical i j)
  | horizontal i j =>
    have : i = 0 := by omega
    subst i; exact h (.seam j)

private theorem sides (e f : Crease n) :
    (fromCrease e).side = (fromCrease f).side ↔ e.side = f.side := by
  cases e <;> cases f <;> simp [Segment.side, fromCrease, Crease.side] <;>
    split <;> simp <;> split <;> simp_all

private theorem endpoints (a : MapFolding.Assignment n) (e : Crease n) :
    lower (ofTwoRows a) (fromCrease e) = (if a.firstBelow e then e.first else e.second) ∧
    upper (ofTwoRows a) (fromCrease e) = (if a.firstBelow e then e.second else e.first) := by
  cases e <;> exact ⟨rfl, rfl⟩

private theorem oriented (a : MapFolding.Assignment n) (r : Ranking 2 n)
    (inj : ∀ x y, r x = r y → x = y) (e : Crease n) :
    r (lower (ofTwoRows a) (fromCrease e)) < r (upper (ofTwoRows a) (fromCrease e)) ↔
    (r e.first < r e.second ↔ a.firstBelow e = true) := by
  have ne : (r e.first).val ≠ (r e.second).val :=
    fun eq => e.first_ne_second (inj _ _ (Fin.ext eq))
  rw [(endpoints a e).1, (endpoints a e).2]
  cases a.firstBelow e <;> simp [Fin.lt_def] <;> omega

private theorem crossing (a : MapFolding.Assignment n) (r : Ranking 2 n)
    (dir : ∀ e, r e.first < r e.second ↔ a.firstBelow e = true) (e f : Crease n) :
    Alternates (fun x y => r x < r y)
      (lower (ofTwoRows a) (fromCrease e)) (upper (ofTwoRows a) (fromCrease e))
      (lower (ofTwoRows a) (fromCrease f)) (upper (ofTwoRows a) (fromCrease f)) ↔
    Crosses r e f := by
  rw [(endpoints a e).1, (endpoints a e).2, (endpoints a f).1, (endpoints a f).2]
  simp only [← dir, Alternates, Crosses, MapFolding.Alternates, Fin.lt_def]
  split <;> split <;> omega

theorem twoRows_validRanking (a : MapFolding.Assignment n) (r : Ranking 2 n) :
    ValidRanking (ofTwoRows a) r ↔ MapFolding.ValidStack a r := by
  rw [validRanking_iff, MapFolding.ValidStack]
  apply and_congr_right
  intro inj
  rw [allCreases, allCreases (fun s => ∀ t : Segment 2 n, s.side = t.side → _)]
  simp only [oriented a r inj]
  apply and_congr_right
  intro dir
  apply forall_congr'
  intro e
  rw [allCreases]
  simp only [sides, crossing a r dir]

theorem twoRows_iff (a : MapFolding.Assignment n) :
    MapFolding.FlatFoldable a ↔ FlatFoldable (ofTwoRows a) := by
  simp only [MapFolding.FlatFoldable, flatFoldable_iff_ranking, twoRows_validRanking]

end MapFolding.Common
