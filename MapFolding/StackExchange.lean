import MapFolding.TunnelWalls

/-! A local move on three-page stacks. Two consecutive rank intervals
may trade places when on each page at least one is closed under links.
The closed interval may differ from page to page. -/

namespace MapFolding

structure Exchange (size : Nat) where
  lo : Nat
  mid : Nat
  hi : Nat
  left : lo < mid
  right : mid < hi
  bound : hi ≤ size

namespace Exchange

variable {size n : Nat} (e : Exchange size)

def block (b : Bool) (x : Nat) : Prop :=
  if b then e.mid ≤ x ∧ x < e.hi else e.lo ≤ x ∧ x < e.mid

instance (b : Bool) (x : Nat) : Decidable (e.block b x) := by
  unfold block
  split <;> infer_instance

def move (x : Nat) :=
  if x < e.lo then x else if x < e.mid then x + (e.hi - e.mid)
  else if x < e.hi then e.lo + (x - e.mid) else x

theorem bounded (x : Fin size) : e.move x.val < size := by
  have := e.left
  have := e.right
  have := e.bound
  unfold move
  split_ifs <;> omega

def perm (x : Fin size) : Fin size := ⟨e.move x.val,e.bounded x⟩

theorem reverse_blocks {x y : Nat} (l : e.block false x) (r : e.block true y) :
    e.move y < e.move x := by
  simp only [block,Bool.false_eq_true,↓reduceIte] at l r
  unfold move
  split_ifs <;> omega

theorem within {x : Nat} (l : e.lo ≤ x) (r : x < e.hi) :
    e.lo ≤ e.move x ∧ e.move x < e.hi := by
  have := e.left
  have := e.right
  unfold move
  split_ifs <;> omega

theorem injective : Function.Injective e.perm := by
  intro x y eq
  have := e.left
  have := e.right
  have same : e.move x.val = e.move y.val := congrArg Fin.val eq
  apply Fin.ext
  unfold move at same
  split_ifs at same <;> omega

theorem order {x y : Nat} {b : Bool} (same : e.block b x ↔ e.block b y) :
    e.move x < e.move y ↔ x < y := by
  have := e.left
  have := e.right
  cases b <;> simp only [block, Bool.false_eq_true, ↓reduceIte] at same <;>
    unfold move <;> split_ifs <;> omega

theorem separates {x y z : Nat} {b : Bool} (a : e.block b x) (c : e.block b y)
    (d : ¬ e.block b z) : (e.move z < e.move x ∧ e.move z < e.move y) ∨
      (e.move x < e.move z ∧ e.move y < e.move z) := by
  have := e.left
  have := e.right
  cases b <;> simp only [block, Bool.false_eq_true, ↓reduceIte] at a c d <;>
    unfold move <;> split_ifs <;> omega

private theorem apart {x y z t : Nat} {b : Bool} (a : e.block b x) (c : e.block b y)
    (d : ¬ e.block b z) (f : ¬ e.block b t) :
    ¬ Alternates (e.move x) (e.move y) (e.move z) (e.move t) := by
  have := e.separates a c d
  have := e.separates a c f
  unfold Alternates
  omega

theorem noncrossing {x y z t : Nat} {b : Bool}
    (a : e.block b x ↔ e.block b y) (c : e.block b z ↔ e.block b t)
    (old : ¬ Alternates x y z t) : ¬ Alternates (e.move x) (e.move y) (e.move z) (e.move t) := by
  by_cases eq : e.block b x ↔ e.block b z
  · have xy := e.order a
    have zt := e.order c
    have xz := e.order eq
    have xt := e.order (eq.trans c)
    have yz := e.order (a.symm.trans eq)
    have yt := e.order (a.symm.trans (eq.trans c))
    have yx := e.order a.symm
    have tz := e.order c.symm
    have zx := e.order eq.symm
    have tx := e.order (eq.trans c).symm
    have zy := e.order (a.symm.trans eq).symm
    have ty := e.order (a.symm.trans (eq.trans c)).symm
    unfold Alternates at old ⊢
    dsimp only at old ⊢
    by_cases l : x < y <;> by_cases r : z < t
    all_goals
      first | rw [min_eq_left (xy.mpr l).le, max_eq_right (xy.mpr l).le]
            | rw [min_eq_right (le_of_not_gt (mt xy.mp l)), max_eq_left (le_of_not_gt (mt xy.mp l))]
      first | rw [min_eq_left (zt.mpr r).le, max_eq_right (zt.mpr r).le]
            | rw [min_eq_right (le_of_not_gt (mt zt.mp r)), max_eq_left (le_of_not_gt (mt zt.mp r))]
      simp only [xz,xt,yz,yt,zx,tx,zy,ty]
      omega
  · by_cases hx : e.block b x
    · have hz : ¬ e.block b z := fun hz => eq (iff_of_true hx hz)
      exact e.apart hx (a.mp hx) hz (mt c.mpr hz)
    · have hz : e.block b z := by_contra fun hz => eq (iff_of_false hx hz)
      have no := e.apart hz (c.mp hz) hx (mt a.mpr hx)
      unfold Alternates at no ⊢
      exact fun h => no h.symm

variable (ex : Exchange (2*n)) (r : Ranking n)

/-- A page is closed in a block if none of its creases has exactly
one endpoint in the block. -/
def Closed (side : Side) (b : Bool) : Prop :=
  ∀ c : Crease n, c.side = side →
    (ex.block b (r c.first).val ↔ ex.block b (r c.second).val)

def Allowed : Prop := ∀ side, ∃ b, ex.Closed r side b

/-- Check a proposed choice of closed block on each of the three pages. -/
def check (pick : Side → Bool) : Bool :=
  (creases n).all fun c => decide
    (ex.block (pick c.side) (r c.first).val ↔ ex.block (pick c.side) (r c.second).val)

theorem allowed_of_check (pick : Side → Bool) (h : ex.check r pick = true) :
    ex.Allowed r := by
  intro side
  refine ⟨pick side,?_⟩
  intro c eq
  subst side
  exact of_decide_eq_true (List.all_eq_true.mp h c (mem_creases c))

def swap : Ranking n := ex.perm ∘ r

theorem valid {mv : Assignment n} (old : ValidStack mv r) (ok : ex.Allowed r) :
    ValidStack mv (ex.swap r) := by
  refine ⟨fun x y h => old.1 x y (ex.injective h),?_,?_⟩
  · intro c
    obtain ⟨b,h⟩ := ok c.side
    exact (ex.order (h c rfl)).trans (old.2.1 c)
  · intro c d same
    obtain ⟨b,h⟩ := ok c.side
    exact ex.noncrossing (h c rfl) (h d same.symm) (old.2.2 c d same)

end Exchange

end MapFolding
