import MapFolding.SweepReservations

/-! Face access during a ray column. All positions are measured after
making space for the new walls. The old page is an arbitrary family of
chords. The other page can have a different family. -/

namespace MapFolding.RayDiagram.Sweep

abbrev Page := Nat → Nat → Prop

def Planar (page : Page) : Prop :=
  ∀ ⦃a b c d⦄, page a b → page c d → ¬ Alternates a b c d

def Spans (a b x : Nat) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def SameFace (page : Page) (x y : Nat) : Prop :=
  ∀ ⦃a b⦄, page a b → (Spans a b x ↔ Spans a b y)

variable {page : Page} {x y z : Nat}

theorem SameFace.trans (xy : SameFace page x y) (yz : SameFace page y z) :
    SameFace page x z :=
  fun _ _ h => (xy h).trans (yz h)

theorem SameFace.symm (xy : SameFace page x y) : SameFace page y x :=
  fun _ _ h => (xy h).symm

/-- No endpoint of a given page occurs in the closed interval. -/
def Clear (page : Page) (x y : Nat) : Prop :=
  ∀ ⦃a b⦄, page a b →
    (a < min x y ∨ max x y < a) ∧ (b < min x y ∨ max x y < b)

theorem Clear.access (free : Clear page x y) : SameFace page x y := by
  intro a b h
  have := free h
  unfold Spans
  omega

theorem SameFace.no_crossing (access : SameFace page x y) {a b : Nat} (old : page a b) :
    ¬ Alternates a b x y ∧ ¬ Alternates x y a b := by
  have h := access old
  unfold Spans at h
  unfold Alternates
  omega

variable {ι : Type} {old fresh : ι → Nat}

/-- The index labels individual walls, including both walls of every
moving tunnel. A link joins each old position to its new position. -/
def extend (page : Page) (old fresh : ι → Nat) : Page :=
  fun a b => page a b ∨ ∃ i, a = old i ∧ b = fresh i

def Beyond (high : Bool) (x y : Nat) : Prop := if high then x < y else y < x

structure Batch (high : Bool) (old fresh : ι → Nat) : Prop where
  apart : ∀ i j, Beyond high (old i) (fresh j)
  reverse : ∀ i j, old i < old j ↔ fresh j < fresh i

variable {high : Bool}

theorem Batch.nested (batch : Batch high old fresh) (i j : ι) :
    ¬ Alternates (old i) (fresh i) (old j) (fresh j) := by
  have a := batch.apart i i
  have b := batch.apart j j
  have c := batch.reverse i j
  have d := batch.reverse j i
  cases high <;> simp only [Beyond, Bool.false_eq_true, ↓reduceIte] at a b <;>
    unfold Alternates <;> omega

/-- All old moving walls have access to the chosen end of the parent
frame. Placing the batch next to that end preserves the entire page. -/
theorem Batch.planar (batch : Batch high old fresh) (valid : Planar page)
    (access : ∀ i, SameFace page (old i) x) (slot : ∀ i, Clear page x (fresh i)) :
    Planar (extend page old fresh) := by
  have face (i : ι) := (access i).trans (slot i).access
  intro a b c d h k
  rcases h with h | ⟨i,rfl,rfl⟩ <;> rcases k with k | ⟨j,rfl,rfl⟩
  · exact valid h k
  · exact ((face j).no_crossing h).1
  · exact ((face i).no_crossing k).2
  · exact batch.nested i j

/-- On a push the reserved end lies between the batch and the end of
the parent. It stays reachable even after all the new links are drawn. -/
theorem Batch.push_access (batch : Batch high old fresh)
    (past : ∀ i, Beyond high (fresh i) y) (inside : Beyond high y x)
    (slot : Clear page x y) : SameFace (extend page old fresh) x y := by
  intro a b h
  rcases h with h | ⟨i,rfl,rfl⟩
  · exact slot.access h
  · have left := batch.apart i i
    have right := past i
    cases high <;> simp only [Beyond, Bool.false_eq_true, ↓reduceIte] at left right inside <;>
      unfold Spans <;> omega

/-- On a pop the opposite page is unchanged. Access from the parent
through the protected end transfers to every member of the new batch. -/
theorem pop_access {r s : RayMatching.Ray} (opposite : r ≠ s)
    (p : Bool) (ends : Bool → Nat)
    (protectedEnd : SameFace page x (ends (highSide p r)))
    (slot : ∀ i, Clear page (ends (highSide (!p) s)) (fresh i)) :
    ∀ i, SameFace page x (fresh i) := by
  rw [pop_side opposite] at slot
  exact fun i => protectedEnd.trans (slot i).access

/-- A turn joins the lower walls on one flank and the upper walls on
the other. The four positions appear in the order a, b, c, d. -/
def turnPage (page : Page) (a b c d : Nat) : Page :=
  fun u v => page u v ∨ (u = a ∧ v = b) ∨ (u = c ∧ v = d)

theorem turn_planar {a b c d : Nat} (valid : Planar page)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (low : SameFace page a b) (up : SameFace page c d) :
    Planar (turnPage page a b c d) := by
  intro u v w t e f
  rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases f with f | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact valid e f
  · exact (low.no_crossing e).1
  · exact (up.no_crossing e).1
  · exact (low.no_crossing f).2
  · unfold Alternates; omega
  · unfold Alternates; omega
  · exact (up.no_crossing f).2
  · unfold Alternates; omega
  · unfold Alternates; omega

theorem turn_access {a b c d : Nat} (face : SameFace page x y)
    (outside : ∀ u, u = x ∨ u = y → ¬ Spans a b u ∧ ¬ Spans c d u) :
    SameFace (turnPage page a b c d) x y := by
  intro u v h
  rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact face h
  · exact iff_of_false (outside x (.inl rfl)).1 (outside y (.inr rfl)).1
  · exact iff_of_false (outside x (.inl rfl)).2 (outside y (.inr rfl)).2

end MapFolding.RayDiagram.Sweep
