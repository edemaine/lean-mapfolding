import MapFolding.StackAssembly

/-! Split each consecutive block of ranks into ordered copies.
An internal link stays in one copy. Links to another block reverse
the order of the copies, as required by noncrossing. -/

namespace MapFolding.RayDiagram.Sweep.Copies

open TunnelWallOrder

variable {α : Type} {r b n : α → Nat} {t : α → Int}
    {a x y z : α}

structure Order (r b : α → Nat) (t : α → Int) (n : α → Nat) : Prop where
  old : ∀ ⦃x y⦄, b x < b y → r x < r y
  cmp : ∀ x y, n x < n y ↔ b x < b y ∨ b x = b y ∧
    (t x < t y ∨ t x = t y ∧ r x < r y)

theorem Order.same (o : Order r b t n) (h : b x = b y → t x = t y) :
    n x < n y ↔ r x < r y := by
  rw [o.cmp]
  rcases lt_trichotomy (b x) (b y) with l | e | l
  · exact iff_of_true (.inl l) (o.old l)
  · simp [e,h e]
  · have := o.old l
    omega

theorem Order.across (o : Order r b t n) (eq : b x = b y) (lt : t x < t y) :
    n x < n y := (o.cmp _ _).mpr (.inr ⟨eq,.inl lt⟩)

def Link (b : α → Nat) (t : α → Int) (p : Int) (x y : α) :=
  (b x = b y ∧ t x = t y) ∨ (b x ≠ b y ∧ t x + t y = p)

variable {p : Int}

theorem Link.symm (l : Link b t p x y) : Link b t p y x := by
  unfold Link at *
  omega

private theorem alt (a b c d : Nat) : Alternates a b c d ↔
    (a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
    (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
    (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
    (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a) := by
  constructor
  · unfold Alternates
    simp only [Nat.min_def,Nat.max_def]
    split_ifs <;> rintro (h | h)
    all_goals repeat' first | exact Or.inl h | exact h | apply Or.inr
  · rintro (h|h|h|h|h|h|h|h) <;> unfold Alternates <;> omega

private theorem unchanged (o : Order r b t n)
    (ay : b a = b y → t a = t y) (az : b a = b z → t a = t z)
    (xy : b x = b y → t x = t y) (xz : b x = b z → t x = t z)
    (old : ¬ Alternates (r a) (r x) (r y) (r z)) :
    ¬ Alternates (n a) (n x) (n y) (n z) := by
  have ya := o.same (x := y) (y := a) (fun e => (ay e.symm).symm)
  have za := o.same (x := z) (y := a) (fun e => (az e.symm).symm)
  have yx := o.same (x := y) (y := x) (fun e => (xy e.symm).symm)
  have zx := o.same (x := z) (y := x) (fun e => (xz e.symm).symm)
  simpa only [alt,ya,za,yx,zx,o.same ay,o.same az,o.same xy,o.same xz] using old

theorem Order.before (o : Order r b t n) (lt : b a < b x) : n a < n x :=
  (o.cmp _ _).mpr (.inl lt)

private theorem uniform (o : Order r b t n) (e : b a = b x) (m : t a = t x)
    (out : b a = b y → t a ≠ t y) :
    (n a < n y ↔ n x < n y) ∧ (n y < n a ↔ n y < n x) := by
  simp only [o.cmp,← e,← m]
  by_cases eq : b a = b y
  · simp [eq,out eq,Ne.symm (out eq)]
  · simp [eq,Ne.symm eq]

private theorem changed (o : Order r b t n) (l : Link b t p a x) (k : Link b t p y z)
    (match' : b a = b y → b a ≠ b x → b y ≠ b z → b x = b z)
    (eq : b a = b y) (ne : t a ≠ t y) :
    ¬ Alternates (n a) (n x) (n y) (n z) := by
  rw [alt]
  rcases l with ⟨e,m⟩ | ⟨e,m⟩
  · have := uniform o e m (y := y) (fun _ => ne)
    have := uniform o e m (y := z) (by unfold Link at k; omega)
    omega
  rcases k with ⟨f,h⟩ | ⟨f,h⟩
  · have := uniform o f h (y := a) (fun _ => ne.symm)
    have := uniform o f h (y := x) (by omega)
    omega
  have eq' := match' eq e f
  have cross : (n a < n z ∧ n y < n x) ∨ (n z < n a ∧ n x < n y) := by
    rcases lt_or_gt_of_ne e with lt | lt
    · exact .inl ⟨o.before (by omega),o.before (by omega)⟩
    · exact .inr ⟨o.before (by omega),o.before (by omega)⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · have := o.across eq lt
    have := o.across eq'.symm (show t z < t x by omega)
    omega
  · have := o.across eq.symm lt
    have := o.across eq' (show t x < t z by omega)
    omega

theorem Order.planar (o : Order r b t n) (l : Link b t p a x) (k : Link b t p y z)
    (mate : ∀ ⦃u v c d⦄, ((u = a ∧ v = x) ∨ (u = x ∧ v = a)) →
      ((c = y ∧ d = z) ∨ (c = z ∧ d = y)) →
      b u = b c → b u ≠ b v → b c ≠ b d → b v = b d)
    (old : ¬ Alternates (r a) (r x) (r y) (r z)) :
    ¬ Alternates (n a) (n x) (n y) (n z) := by
  by_cases ay : b a = b y → t a = t y
  case neg =>
    push Not at ay
    exact changed o l k (mate (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)) ay.1 ay.2
  by_cases az : b a = b z → t a = t z
  case neg =>
    push Not at az
    simpa only [Alternates,min_comm,max_comm] using
      changed o l k.symm (mate (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)) az.1 az.2
  by_cases xy : b x = b y → t x = t y
  case neg =>
    push Not at xy
    simpa only [Alternates,min_comm,max_comm] using
      changed o l.symm k (mate (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)) xy.1 xy.2
  by_cases xz : b x = b z → t x = t z
  case neg =>
    push Not at xz
    simpa only [Alternates,min_comm,max_comm] using
      changed o l.symm k.symm (mate (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)) xz.1 xz.2
  exact unchanged o ay az xy xz old

/-- A link staying in its original block keeps both ends in one
copy. For links leaving a block it suffices to keep the relative
order of their endpoints there. -/
theorem Order.planar_fixed (o : Order r b t n)
    (l : b a = b x → t a = t x) (k : b y = b z → t y = t z)
    (keep : ∀ ⦃u v c d⦄, ((u = a ∧ v = x) ∨ (u = x ∧ v = a)) →
      ((c = y ∧ d = z) ∨ (c = z ∧ d = y)) →
      b u ≠ b v → b c ≠ b d → b u = b c → t u ≠ t c →
      (t u < t c ↔ r u < r c) ∧ (t c < t u ↔ r c < r u))
    (old : ¬ Alternates (r a) (r x) (r y) (r z)) :
    ¬ Alternates (n a) (n x) (n y) (n z) := by
  by_cases eq : b a = b x
  · refine o.planar (p := t y + t z) (.inl ⟨eq,l eq⟩) ?_ ?_ old
    · by_cases e : b y = b z
      · exact .inl ⟨e,k e⟩
      · exact .inr ⟨e,rfl⟩
    · rintro u v c d (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) _ _ ne <;> exfalso <;> apply ne <;> first | assumption | symm; assumption
  by_cases eq' : b y = b z
  · refine o.planar (p := t a + t x) (.inr ⟨eq,rfl⟩) (.inl ⟨eq',k eq'⟩) ?_ old
    rintro u v c d _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) _ _ ne <;> exfalso <;> apply ne <;> first | assumption | symm; assumption
  have cmp {u v c d} (h : (u = a ∧ v = x) ∨ (u = x ∧ v = a))
      (g : (c = y ∧ d = z) ∨ (c = z ∧ d = y)) :
      (n u < n c ↔ r u < r c) ∧ (n c < n u ↔ r c < r u) := by
    by_cases same : b u = b c → t u = t c
    · exact ⟨o.same same,o.same (fun e => (same e.symm).symm)⟩
    push Not at same
    have diff : b u ≠ b v := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact eq; exact Ne.symm eq
    have other : b c ≠ b d := by rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact eq'; exact Ne.symm eq'
    simpa only [o.cmp,same.1,lt_self_iff_false,eq_self,true_and,false_or,same.2,
      Ne.symm same.2,false_and,or_false] using keep h g diff other same.1 same.2
  have ay := cmp (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have az := cmp (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  have xy := cmp (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have xz := cmp (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  simpa only [alt,ay.1,ay.2,az.1,az.2,xy.1,xy.2,xz.1,xz.2] using old

end MapFolding.RayDiagram.Sweep.Copies
