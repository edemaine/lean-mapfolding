import MapFolding.StackAssembly
import CslibFrontier.Foundations.Relation.Acyclic

/-! Realize a prescribed tunnel containment forest by wall coordinates.
Each requested separation orders the two sibling branches containing its
ends. A global order exists exactly when those branch constraints are acyclic. -/

namespace MapFolding

/-- A strict containment relation in which the containers of each
tunnel form a chain. -/
structure TunnelForest (α : Type*) where
  inside : α → α → Prop
  irrefl : ∀ a, ¬ inside a a
  trans : ∀ {a b c}, inside a b → inside b c → inside a c
  chain : ∀ {a b c}, inside a b → inside a c → b = c ∨ inside b c ∨ inside c b

namespace TunnelForest

variable {α : Type*} (forest : TunnelForest α)

/-- A tunnel belongs to its own branch and to all containing branches. -/
def Within (a b : α) : Prop := a = b ∨ forest.inside a b

theorem within_refl (a : α) : forest.Within a a := Or.inl rfl

theorem within_trans {a b c : α} (ab : forest.Within a b) (bc : forest.Within b c) :
    forest.Within a c := by
  rcases ab with rfl | ab
  · exact bc
  rcases bc with rfl | bc
  · exact Or.inr ab
  exact Or.inr (forest.trans ab bc)

private theorem inside_of_within_of_inside {a b c : α}
    (ab : forest.Within a b) (bc : forest.inside b c) : forest.inside a c :=
  ab.elim (fun eq => eq.symm ▸ bc) (fun h => forest.trans h bc)

theorem within_chain {a b c : α} (ab : forest.Within a b) (ac : forest.Within a c) :
    forest.Within b c ∨ forest.Within c b := by
  rcases ab with rfl | ab
  · exact Or.inl ac
  rcases ac with rfl | ac
  · exact Or.inr (Or.inr ab)
  rcases forest.chain ab ac with eq | bc | cb
  · exact Or.inl (Or.inl eq)
  · exact Or.inl (Or.inr bc)
  · exact Or.inr (Or.inr cb)

/-- Two branches are siblings when their strict ancestors are the same. -/
def Siblings (a b : α) : Prop := ∀ c, forest.inside a c ↔ forest.inside b c

theorem siblings_incomparable {a b : α} (sib : forest.Siblings a b) (ne : a ≠ b) :
    ¬ forest.Within a b ∧ ¬ forest.Within b a :=
  ⟨fun h => h.elim ne (fun ab => forest.irrefl b ((sib b).mp ab)),
    fun h => h.elim ne.symm (fun ba => forest.irrefl a ((sib a).mpr ba))⟩

theorem inside_acyclic : Relation.Acyclic forest.inside := by
  have included {a b : α} (steps : Relation.TransGen forest.inside a b) : forest.inside a b := by
    induction steps with
    | single h => exact h
    | tail _ h ih => exact forest.trans ih h
  exact ⟨fun a h => forest.irrefl a (included h)⟩

section Finite

variable [Fintype α]

private theorem exists_maximal_separate {a b : α} (outside : ¬ forest.Within b a) :
    ∃ A, forest.Within a A ∧ ¬ forest.Within b A ∧
      ∀ t, forest.inside A t → forest.Within b t := by
  classical
  obtain ⟨rank, _, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank forest.inside_acyclic Finset.univ (by simp)
  let candidates := Finset.univ.filter fun t => forest.Within a t ∧ ¬ forest.Within b t
  have mem {t : α} : t ∈ candidates ↔ forest.Within a t ∧ ¬ forest.Within b t := by simp [candidates]
  obtain ⟨A, belongs, maximal⟩ := Finset.exists_max_image candidates rank
    ⟨a, mem.mpr ⟨forest.within_refl a, outside⟩⟩
  refine ⟨A, (mem.mp belongs).1, (mem.mp belongs).2, fun t At => ?_⟩
  by_contra notBt
  have aT := forest.within_trans (mem.mp belongs).1 (Or.inr At)
  exact (increasing A t At).not_ge (maximal t (mem.mpr ⟨aT, notBt⟩))

/-- Incomparable tunnels belong to distinct sibling branches. -/
theorem exists_sibling_ancestors {a b : α} (ab : ¬ forest.Within a b) (ba : ¬ forest.Within b a) :
    ∃ A B, forest.Within a A ∧ forest.Within b B ∧ forest.Siblings A B ∧ A ≠ B := by
  obtain ⟨A, aA, bA, maxA⟩ := forest.exists_maximal_separate ba
  obtain ⟨B, bB, aB, maxB⟩ := forest.exists_maximal_separate ab
  have distinct : A ≠ B := fun eq => aB (eq ▸ aA)
  have notAB : ¬ forest.Within A B := fun h => aB (forest.within_trans aA h)
  have notBA : ¬ forest.Within B A := fun h => bA (forest.within_trans bB h)
  refine ⟨A, B, aA, bB, fun t => ⟨?_, ?_⟩, distinct⟩
  · intro At
    rcases forest.within_chain bB (maxA t At) with Bt | tB
    · exact Bt.resolve_left (fun eq => notAB (Or.inr (eq.symm ▸ At)))
    · exact (notAB (forest.within_trans (Or.inr At) tB)).elim
  · intro Bt
    rcases forest.within_chain aA (maxB t Bt) with At | tA
    · exact At.resolve_left (fun eq => notBA (Or.inr (eq.symm ▸ Bt)))
    · exact (notBA (forest.within_trans (Or.inr Bt) tA)).elim

end Finite

/-- A required separation between two tunnels orders the sibling
branches containing those tunnels. -/
def BranchConstraint (prefer : α → α → Prop) (a b : α) : Prop :=
  a ≠ b ∧ forest.Siblings a b ∧ ∃ p q, forest.Within p a ∧ forest.Within q b ∧ prefer p q

/-- The left-to-right order on disjoint tunnels induced by a rank on
sibling branches. -/
def Below (priority : α → Nat) (a b : α) : Prop :=
  ∃ A B, forest.Within a A ∧ forest.Within b B ∧ forest.Siblings A B ∧ priority A < priority B

variable {forest} {priority : α → Nat}

private theorem below_incomparable {a b : α} (h : forest.Below priority a b) :
    ¬ forest.Within a b ∧ ¬ forest.Within b a := by
  obtain ⟨A, B, aA, bB, siblings, lt⟩ := h
  obtain ⟨notAB, notBA⟩ := forest.siblings_incomparable siblings (fun eq => lt.ne (congrArg priority eq))
  exact ⟨fun ab => (forest.within_chain aA (forest.within_trans ab bB)).elim notAB notBA,
    fun ba => (forest.within_chain bB (forest.within_trans ba aA)).elim notBA notAB⟩

private theorem below_of_within_left {a b c : α} (ab : forest.Within a b) (bc : forest.Below priority b c) :
    forest.Below priority a c := by
  obtain ⟨B, C, bB, cC, sib, before⟩ := bc
  exact ⟨B, C, forest.within_trans ab bB, cC, sib, before⟩

private theorem below_of_within_right {a b c : α} (ab : forest.Below priority a b) (cb : forest.Within c b) :
    forest.Below priority a c := by
  obtain ⟨A, B, aA, bB, sib, before⟩ := ab
  exact ⟨A, B, aA, forest.within_trans cb bB, sib, before⟩

private theorem below_trans {a b c : α} (ab : forest.Below priority a b) (bc : forest.Below priority b c) :
    forest.Below priority a c := by
  obtain ⟨A, B, aA, bB, siblingsAB, orderAB⟩ := ab
  obtain ⟨D, E, bD, cE, siblingsDE, orderDE⟩ := bc
  rcases forest.within_chain bB bD with (rfl | BD) | (rfl | DB)
  · exact ⟨A, E, aA, cE, fun t => (siblingsAB t).trans (siblingsDE t), orderAB.trans orderDE⟩
  · exact ⟨D, E, forest.within_trans aA (Or.inr ((siblingsAB D).mpr BD)), cE, siblingsDE, orderDE⟩
  · exact ⟨A, E, aA, cE, fun t => (siblingsAB t).trans (siblingsDE t), orderAB.trans orderDE⟩
  · exact ⟨A, B, aA, forest.within_trans cE (Or.inr ((siblingsDE B).mp DB)), siblingsAB, orderAB⟩

private theorem below_asymm {a b : α} (ab : forest.Below priority a b) (ba : forest.Below priority b a) : False :=
  (below_incomparable (below_trans ab ba)).1 (forest.within_refl a)

section Finite

variable [Fintype α]

private theorem below_total (distinct : Function.Injective priority) {a b : α}
    (ab : ¬ forest.Within a b) (ba : ¬ forest.Within b a) : forest.Below priority a b ∨ forest.Below priority b a := by
  obtain ⟨A, B, aA, bB, sib, ne⟩ := forest.exists_sibling_ancestors ab ba
  rcases lt_or_gt_of_ne (fun eq => ne (distinct eq) : priority A ≠ priority B) with lt | gt
  · exact Or.inl ⟨A, B, aA, bB, sib, lt⟩
  · exact Or.inr ⟨B, A, bB, aA, fun t => (sib t).symm, gt⟩

private theorem before_outer_right (distinct : Function.Injective priority) {a b c : α}
    (ab : forest.Below priority a b) (bc : forest.inside b c) :
    forest.Below priority a c ∨ forest.inside a c := by
  by_cases ac : forest.Within a c
  · refine Or.inr (ac.resolve_left (fun eq => ?_))
    exact (below_incomparable ab).2 (Or.inr (eq.symm ▸ bc))
  have ca : ¬ forest.Within c a := fun h => (below_incomparable ab).2 (forest.within_trans (Or.inr bc) h)
  exact Or.inl ((below_total distinct ac ca).resolve_right (fun h => below_asymm ab (below_of_within_left (Or.inr bc) h)))

private theorem before_outer_left (distinct : Function.Injective priority) {a b c : α}
    (ba : forest.inside b a) (bc : forest.Below priority b c) :
    forest.Below priority a c ∨ forest.inside c a := by
  by_cases ca : forest.Within c a
  · refine Or.inr (ca.resolve_left (fun eq => ?_))
    exact (below_incomparable bc).1 (Or.inr (eq.symm ▸ ba))
  have ac : ¬ forest.Within a c := fun h => (below_incomparable bc).1 (forest.within_trans (Or.inr ba) h)
  exact Or.inl ((below_total distinct ac ca).resolve_right (fun h => below_asymm bc (below_of_within_right h (Or.inr ba))))

end Finite

/-- Wall comparisons determined by containment and the order of
incomparable branches. -/
inductive WallBefore (forest : TunnelForest α) (priority : α → Nat) :
    Bool × α → Bool × α → Prop
  | separate {a b : α} {p q : Bool} : forest.Below priority a b → WallBefore forest priority (p, a) (q, b)
  | seam (a : α) : WallBefore forest priority (false, a) (true, a)
  | innerUpper {a b : α} {p : Bool} : forest.inside a b → WallBefore forest priority (p, a) (true, b)
  | outerLower {a b : α} {p : Bool} : forest.inside a b → WallBefore forest priority (false, b) (p, a)

theorem wallBefore_iff_cases (forest : TunnelForest α) (priority : α → Nat) (p q : Bool × α) :
    WallBefore forest priority p q ↔
      forest.Below priority p.2 q.2 ∨ (p.2 = q.2 ∧ p.1 = false ∧ q.1 = true) ∨
        (forest.inside p.2 q.2 ∧ q.1 = true) ∨ (forest.inside q.2 p.2 ∧ p.1 = false) := by
  constructor
  · intro h
    cases h with
    | separate h => exact Or.inl h
    | seam a => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | innerUpper h => exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    | outerLower h => exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
  · rcases p with ⟨s, a⟩
    rcases q with ⟨t, b⟩
    rintro (h | ⟨rfl, rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact .separate h
    · exact .seam _
    · exact .innerUpper h
    · exact .outerLower h

section Decidable

variable [Fintype α] [DecidableEq α] [DecidableRel forest.inside]

instance : DecidableRel forest.Within := fun _ _ => by unfold Within; infer_instance

instance : DecidableRel forest.Siblings := fun _ _ => by unfold Siblings; infer_instance

instance : DecidableRel (forest.Below priority) := fun _ _ => by unfold Below; infer_instance

instance : DecidableRel (WallBefore forest priority) := fun p q =>
  decidable_of_iff _ (wallBefore_iff_cases forest priority p q).symm

end Decidable

private theorem wallBefore_irrefl (p : Bool × α) : ¬ WallBefore forest priority p p := by
  rcases p with ⟨side, a⟩
  intro h
  cases h with
  | separate h => exact (below_incomparable h).1 (forest.within_refl a)
  | innerUpper h => exact forest.irrefl _ h
  | outerLower h => exact forest.irrefl _ h

section Finite

variable [Fintype α]

private theorem wallBefore_trans (distinct : Function.Injective priority) {p q r : Bool × α}
    (pq : WallBefore forest priority p q) (qr : WallBefore forest priority q r) :
    WallBefore forest priority p r := by
  cases pq with
  | separate ab =>
    cases qr with
    | separate bc => exact .separate (below_trans ab bc)
    | seam => exact .separate ab
    | innerUpper bc =>
      exact (before_outer_right distinct ab bc).elim WallBefore.separate WallBefore.innerUpper
    | outerLower cb => exact .separate (below_of_within_right ab (Or.inr cb))
  | seam =>
    cases qr with
    | separate bc => exact .separate bc
    | innerUpper bc => exact .innerUpper bc
  | innerUpper ab =>
    cases qr with
    | separate bc => exact .separate (below_of_within_left (Or.inr ab) bc)
    | innerUpper bc => exact .innerUpper (forest.trans ab bc)
  | outerLower ba =>
    cases qr with
    | separate bc => exact (before_outer_left distinct ba bc).elim WallBefore.separate WallBefore.outerLower
    | seam => exact .outerLower ba
    | innerUpper bc =>
      rcases forest.chain ba bc with rfl | ac | ca
      · exact .seam _
      · exact .innerUpper ac
      · exact .outerLower ca
    | outerLower cb => exact .outerLower (forest.trans cb ba)

private theorem wallBefore_total (distinct : Function.Injective priority) {p q : Bool × α} (ne : p ≠ q) :
    WallBefore forest priority p q ∨ WallBefore forest priority q p := by
  obtain ⟨s, a⟩ := p
  obtain ⟨t, b⟩ := q
  by_cases eq : a = b
  · subst b
    cases s <;> cases t
    · exact (ne rfl).elim
    · exact Or.inl (.seam _)
    · exact Or.inr (.seam _)
    · exact (ne rfl).elim
  by_cases ab : forest.inside a b
  · cases t
    · exact Or.inr (.outerLower ab)
    · exact Or.inl (.innerUpper ab)
  by_cases ba : forest.inside b a
  · cases s
    · exact Or.inl (.outerLower ba)
    · exact Or.inr (.innerUpper ba)
  exact (below_total distinct (fun h => h.elim eq ab) (fun h => h.elim (fun e => eq e.symm) ba)).elim
    (fun h => Or.inl (.separate h)) (fun h => Or.inr (.separate h))

end Finite

/-- The two coordinates of a tunnel in a wall order. -/
def interval (wall : Bool × α → Nat) (a : α) : Nat × Nat := (wall (false, a), wall (true, a))

/-- An injective wall order realizing exactly the given strict containment. -/
structure Coordinates (forest : TunnelForest α) where
  wall : Bool × α → Nat
  distinct : Function.Injective wall
  ordered : ∀ a, wall (false, a) < wall (true, a)
  inside_iff : ∀ a b, InsideTunnel (interval wall a) (interval wall b) ↔ forest.inside a b
  laminar : ∀ {a b}, a ≠ b → LaminarTunnels (interval wall a) (interval wall b)

namespace Coordinates

variable (coord : forest.Coordinates)

theorem bounds_of_within {a b : α} (ab : forest.Within a b) :
    coord.wall (false, b) ≤ coord.wall (false, a) ∧ coord.wall (true, a) ≤ coord.wall (true, b) := by
  rcases ab with rfl | inside
  · exact ⟨le_rfl, le_rfl⟩
  · have nest := (coord.inside_iff a b).mpr inside
    exact ⟨nest.1.le, nest.2.le⟩

theorem incomparable_of_below {a b : α} (ab : BelowTunnel (interval coord.wall a) (interval coord.wall b)) :
    ¬ forest.Within a b ∧ ¬ forest.Within b a := by
  have oa := coord.ordered a
  have ob := coord.ordered b
  change coord.wall (true, a) < coord.wall (false, b) at ab
  exact ⟨fun h => (coord.bounds_of_within h).1.not_gt (ab.trans' oa),
    fun h => (coord.bounds_of_within h).2.not_gt (ab.trans ob)⟩

/-- Descendants of disjoint branches have exactly the separation order
of those branches. -/
theorem below_iff_of_siblings {a b A B : α} (aA : forest.Within a A) (bB : forest.Within b B)
    (siblings : forest.Siblings A B) (different : A ≠ B) :
    BelowTunnel (interval coord.wall a) (interval coord.wall b) ↔
      BelowTunnel (interval coord.wall A) (interval coord.wall B) := by
  have ⟨loA, hiA⟩ := coord.bounds_of_within aA
  have ⟨loB, hiB⟩ := coord.bounds_of_within bB
  have oa := coord.ordered a
  have ob := coord.ordered b
  have ⟨notAB, notBA⟩ := forest.siblings_incomparable siblings different
  constructor
  · intro h
    rcases coord.laminar different with ab | ba | ab | ba
    · exact ab
    · simp only [BelowTunnel, interval] at ba h
      omega
    · exact (notAB (Or.inr ((coord.inside_iff A B).mp ab))).elim
    · exact (notBA (Or.inr ((coord.inside_iff B A).mp ba))).elim
  · intro h
    exact hiA.trans_lt (h.trans_le loB)

/-- The lower-wall coordinates give a priority which recovers every
wall comparison of an existing realization. -/
theorem wallBefore_iff [Fintype α] (p q : Bool × α) :
    WallBefore forest (fun a => coord.wall (false, a)) p q ↔ coord.wall p < coord.wall q := by
  have increasing {u v : Bool × α}
      (h : WallBefore forest (fun a => coord.wall (false, a)) u v) : coord.wall u < coord.wall v := by
    cases h with
    | separate ab =>
      rename_i a b s t
      obtain ⟨A, B, aA, bB, sib, lt⟩ := ab
      have ne : A ≠ B := fun eq => lt.ne (congrArg (fun a => coord.wall (false, a)) eq)
      obtain ⟨notAB, notBA⟩ := forest.siblings_incomparable sib ne
      have sep : BelowTunnel (interval coord.wall A) (interval coord.wall B) := by
        have lowerFirst := coord.ordered B
        rcases coord.laminar ne with ab | ba | ab | ba
        · exact ab
        · exact ((lowerFirst.trans ba).not_gt lt).elim
        · exact (notAB (Or.inr ((coord.inside_iff A B).mp ab))).elim
        · exact (notBA (Or.inr ((coord.inside_iff B A).mp ba))).elim
      have lowerA := coord.ordered a
      have lowerB := coord.ordered b
      have apart := (coord.below_iff_of_siblings aA bB sib ne).mpr sep
      simp only [BelowTunnel, interval] at apart
      cases s <;> cases t <;> omega
    | seam a => exact coord.ordered a
    | innerUpper ab =>
      rename_i a b side
      have inner := (coord.inside_iff a b).mpr ab
      have ordered := coord.ordered a
      simp only [InsideTunnel, interval] at inner
      cases side <;> omega
    | outerLower ab =>
      rename_i a b side
      have inner := (coord.inside_iff a b).mpr ab
      have ordered := coord.ordered a
      simp only [InsideTunnel, interval] at inner
      cases side <;> omega
  refine ⟨increasing, fun less => ?_⟩
  have distinct : Function.Injective (fun a => coord.wall (false, a)) :=
    fun _ _ eq => congrArg Prod.snd (coord.distinct eq)
  have ne : p ≠ q := fun eq => less.ne (congrArg coord.wall eq)
  exact (wallBefore_total distinct ne).resolve_right (fun h => (increasing h).not_gt less)

end Coordinates

section Finite

variable [Fintype α]

/-- Every injective branch priority is realized by one global wall order. -/
theorem exists_coordinates_of_priority (distinct : Function.Injective priority) :
    ∃ coord : forest.Coordinates, ∀ p q, WallBefore forest priority p q ↔ coord.wall p < coord.wall q := by
  classical
  have closed {p q} (path : Relation.TransGen (WallBefore forest priority) p q) : WallBefore forest priority p q := by
    induction path with
    | single h => exact h
    | tail _ h ih => exact wallBefore_trans distinct ih h
  have acyclic : Relation.Acyclic (WallBefore forest priority) := ⟨fun p h => wallBefore_irrefl p (closed h)⟩
  obtain ⟨wall, _, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank acyclic Finset.univ (by simp)
  have injective : Function.Injective wall := by
    intro p q eq
    by_contra different
    exact (wallBefore_total distinct different).elim
      (fun h => (increasing _ _ h).ne eq) (fun h => (increasing _ _ h).ne eq.symm)
  have agrees (p q : Bool × α) : WallBefore forest priority p q ↔ wall p < wall q := by
    refine ⟨increasing p q, fun less => ?_⟩
    have ne : p ≠ q := fun eq => less.ne (congrArg wall eq)
    exact (wallBefore_total distinct ne).resolve_right (fun h => (increasing _ _ h).not_gt less)
  have ordered (a : α) : wall (false, a) < wall (true, a) := increasing _ _ (.seam a)
  have inside {a b : α} (ab : forest.inside a b) : InsideTunnel (interval wall a) (interval wall b) :=
    ⟨increasing _ _ (.outerLower ab), increasing _ _ (.innerUpper ab)⟩
  have below {a b : α} (ab : forest.Below priority a b) : BelowTunnel (interval wall a) (interval wall b) :=
    increasing _ _ (.separate ab)
  have casesOfPair {a b : α} (ne : a ≠ b) :
      forest.inside a b ∨ forest.inside b a ∨ forest.Below priority a b ∨ forest.Below priority b a := by
    by_cases ab : forest.inside a b
    · exact Or.inl ab
    by_cases ba : forest.inside b a
    · exact Or.inr (Or.inl ba)
    exact Or.inr (Or.inr (below_total distinct (fun h => h.elim ne ab) (fun h => h.elim ne.symm ba)))
  refine ⟨⟨wall, injective, ordered, ?_, ?_⟩, agrees⟩
  · refine fun a b => ⟨fun h => ?_, inside⟩
    have ne : a ≠ b := fun eq => (lt_irrefl _) (eq ▸ h.1)
    have oa := ordered a
    have ob := ordered b
    rcases casesOfPair ne with ab | ba | ab | ba
    · exact ab
    · have reverse := inside ba
      simp only [InsideTunnel, interval] at h reverse
      omega
    · have separate := below ab
      simp only [BelowTunnel, InsideTunnel, interval] at separate h
      omega
    · have separate := below ba
      simp only [BelowTunnel, InsideTunnel, interval] at separate h
      omega
  · intro a b ne
    rcases casesOfPair ne with ab | ba | ab | ba
    · exact Or.inr (Or.inr (Or.inl (inside ab)))
    · exact Or.inr (Or.inr (Or.inr (inside ba)))
    · exact Or.inl (below ab)
    · exact Or.inr (Or.inl (below ba))

private theorem exists_injective_priority {r : α → α → Prop} (ok : Relation.Acyclic r) :
    ∃ priority : α → Nat, Function.Injective priority ∧ ∀ a b, r a b → priority a < priority b := by
  classical
  obtain ⟨coarse, _, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank ok Finset.univ (by simp)
  let index := Fintype.equivFin α
  let size := Fintype.card α
  let priority (a : α) := coarse a * size + (index a).val
  have next (a : α) : priority a < (coarse a + 1) * size := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (index a).isLt _
  have compare {a b : α} (lt : coarse a < coarse b) : priority a < priority b :=
    (next a).trans_le ((Nat.mul_le_mul_right size lt).trans (Nat.le_add_right _ _))
  refine ⟨priority, ?_, fun a b h => compare (increasing a b h)⟩
  intro a b eq
  rcases lt_trichotomy (coarse a) (coarse b) with lt | same | gt
  · exact ((compare lt).ne eq).elim
  · exact index.injective (Fin.ext (Nat.add_left_cancel (by simpa only [priority, same] using eq)))
  · exact ((compare gt).ne eq.symm).elim

/-- A finite containment forest admits a wall order extending the
prescribed separations exactly when the preferences are between
incomparable tunnels and their branch constraints are acyclic. -/
theorem exists_coordinates_iff (forest : TunnelForest α) (prefer : α → α → Prop) :
    (∃ coord : forest.Coordinates, ∀ a b, prefer a b →
      BelowTunnel (interval coord.wall a) (interval coord.wall b)) ↔
    (∀ a b, prefer a b → ¬ forest.Within a b ∧ ¬ forest.Within b a) ∧
      Relation.Acyclic (forest.BranchConstraint prefer) := by
  constructor
  · rintro ⟨coord, realizes⟩
    refine ⟨fun a b h => coord.incomparable_of_below (realizes a b h),
      Cslib.ForMathlib.Relation.acyclic_of_rank (f := fun a => coord.wall (false, a)) ?_⟩
    rintro A B ⟨ne, sibling, a, b, aA, bB, before⟩
    have h := (coord.below_iff_of_siblings aA bB sibling ne).mp (realizes a b before)
    exact (coord.ordered A).trans h
  · rintro ⟨separated, acyclic⟩
    obtain ⟨priority, distinct, respects⟩ := exists_injective_priority acyclic
    obtain ⟨coord, comparison⟩ := exists_coordinates_of_priority (forest := forest) distinct
    refine ⟨coord, fun a b before => ?_⟩
    obtain ⟨A, B, aA, bB, siblings, ne⟩ := forest.exists_sibling_ancestors (separated a b before).1 (separated a b before).2
    exact (comparison (true, a) (false, b)).mp
      (.separate ⟨A, B, aA, bB, siblings, respects A B ⟨ne, siblings, a, b, aA, bB, before⟩⟩)

end Finite

end TunnelForest

end MapFolding
