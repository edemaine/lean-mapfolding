import MapFolding.TunnelForest
import MapFolding.StackRayCoordinates

/-! The stack constraints in terms of tunnel containment and priorities
of sibling branches. The constraints refer to the original crease links
and never require an independent order of the two walls of each tunnel. -/

namespace MapFolding.TunnelForest

open GluingCandidate StackAssembly

variable {n : Nat} {forest : TunnelForest (Fin (n + 1))}

/-- A crease step specified using containment and branch separation. -/
def Step (forest : TunnelForest (Fin (n + 1))) (priority : Fin (n + 1) → Nat)
    (junction : Junction) (phase : Bool) (left right : Fin (n + 1)) : Prop :=
  match junction with
  | .north => if phase then forest.Below priority right left else forest.Below priority left right
  | .south => if phase then forest.Below priority left right else forest.Below priority right left
  | .east => forest.inside right left
  | .west => forest.inside left right

/-- The point `p` lies between the endpoints of a crease link in the
order induced by the chosen sibling priorities. -/
def Between (forest : TunnelForest (Fin (n + 1))) (priority : Fin (n + 1) → Nat)
    (edge : Wall n × Wall n) (p : Wall n) : Prop :=
  (WallBefore forest priority edge.1 p ∧ WallBefore forest priority p edge.2) ∨
  (WallBefore forest priority edge.2 p ∧ WallBefore forest priority p edge.1)

/-- Constraints on a branch priority that give a static stack. -/
structure PriorityChecks (forest : TunnelForest (Fin (n + 1)))
    (priority : Fin (n + 1) → Nat) (first : Bool) (word : Fin n → Junction) : Prop where
  steps : ∀ j, forest.Step priority (word j) (tunnelPhase first word j.castSucc) j.castSucc j.succ
  links : ∀ j k : Fin n, j ≠ k → j.val % 2 = k.val % 2 → ∀ a b : Bool,
    forest.Between priority (link word j a) (link word k b).1 ↔
    forest.Between priority (link word j a) (link word k b).2

section Decidable

variable [DecidableRel forest.inside] {priority : Fin (n + 1) → Nat}

instance (junction : Junction) (phase : Bool) (left right : Fin (n + 1)) :
    Decidable (forest.Step priority junction phase left right) := by
  cases junction <;> unfold Step <;> infer_instance

instance (edge : Wall n × Wall n) (p : Wall n) : Decidable (forest.Between priority edge p) := by
  unfold Between
  infer_instance

instance (first : Bool) (word : Fin n → Junction) : Decidable (forest.PriorityChecks priority first word) :=
  decidable_of_iff
    ((∀ j, forest.Step priority (word j) (tunnelPhase first word j.castSucc) j.castSucc j.succ) ∧
      (∀ j k : Fin n, j ≠ k → j.val % 2 = k.val % 2 → ∀ a b : Bool,
        forest.Between priority (link word j a) (link word k b).1 ↔
        forest.Between priority (link word j a) (link word k b).2))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.steps, h.links⟩⟩

end Decidable

private theorem priorityChecks_congr {p q : Fin (n + 1) → Nat} (compares : ∀ a b, p a < p b ↔ q a < q b)
    {first : Bool} {word : Fin n → Junction} :
    forest.PriorityChecks p first word ↔ forest.PriorityChecks q first word := by
  have below (a b : Fin (n + 1)) : forest.Below p a b ↔ forest.Below q a b := by
    simp only [Below, compares]
  have wall (a b : Wall n) : WallBefore forest p a b ↔ WallBefore forest q a b := by
    simp only [wallBefore_iff_cases, below]
  have step (j : Fin n) :
      forest.Step p (word j) (tunnelPhase first word j.castSucc) j.castSucc j.succ ↔
        forest.Step q (word j) (tunnelPhase first word j.castSucc) j.castSucc j.succ := by
    cases read : word j <;> simp only [Step, below]
  have between (edge : Wall n × Wall n) (a : Wall n) :
      forest.Between p edge a ↔ forest.Between q edge a := by
    simp only [Between, wall]
  exact ⟨fun checks => ⟨fun j => (step j).mp (checks.steps j),
      fun j k ne parity a b => by simpa only [← between] using checks.links j k ne parity a b⟩,
    fun checks => ⟨fun j => (step j).mpr (checks.steps j),
      fun j k ne parity a b => by simpa only [between] using checks.links j k ne parity a b⟩⟩

private theorem below_iff_of_wallBefore {priority : Fin (n + 1) → Nat} (coord : forest.Coordinates)
    (agrees : ∀ p q, WallBefore forest priority p q ↔ coord.wall p < coord.wall q)
    (a b : Fin (n + 1)) :
    forest.Below priority a b ↔ BelowTunnel (coordinateInterval coord.wall a) (coordinateInterval coord.wall b) := by
  refine ⟨fun h => (agrees _ _).mp (.separate h), fun h => ?_⟩
  have before : WallBefore forest priority (true, a) (false, b) := (agrees _ _).mpr h
  cases before with
  | separate h => exact h

private theorem priorityChecks_iff {priority : Fin (n + 1) → Nat} {first : Bool} {word : Fin n → Junction}
    (coord : forest.Coordinates) (agrees : ∀ p q, WallBefore forest priority p q ↔ coord.wall p < coord.wall q) :
    forest.PriorityChecks priority first word ↔
      (∀ j, TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (coordinateInterval coord.wall j.castSucc) (coordinateInterval coord.wall j.succ)) ∧
      (∀ j k, j ≠ k → j.val % 2 = k.val % 2 → ∀ a b, ¬ linkCrosses coord.wall (link word j a) (link word k b)) := by
  have step (j : Fin n) : forest.Step priority (word j) (tunnelPhase first word j.castSucc) j.castSucc j.succ ↔
      TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (coordinateInterval coord.wall j.castSucc) (coordinateInterval coord.wall j.succ) := by
    cases read : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simp only [Step, TunnelStep, ↓reduceIte, Bool.false_eq_true, below_iff_of_wallBefore coord agrees,
        ← coord.inside_iff] <;> rfl
  have links (j k : Fin n) (ne : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
      (forest.Between priority (link word j a) (link word k b).1 ↔
        forest.Between priority (link word j a) (link word k b).2) ↔
          ¬ linkCrosses coord.wall (link word j a) (link word k b) := by
    obtain ⟨leftLeft, leftRight, rightLeft, rightRight⟩ := TunnelWallOrder.separated_cuts ne parity
    have diff {p q : Wall n} (column : p.2 ≠ q.2) : coord.wall p ≠ coord.wall q :=
      fun eq => column (congrArg Prod.snd (coord.distinct eq))
    simp only [Between, agrees, linkCrosses]
    exact (not_alternates_iff_between_walls
      (diff leftLeft) (diff leftRight) (diff rightLeft) (diff rightRight)).symm
  exact ⟨fun checks => ⟨fun j => (step j).mp (checks.steps j),
      fun j k ne parity a b => (links j k ne parity a b).mp (checks.links j k ne parity a b)⟩,
    fun ⟨steps, noncrossing⟩ => ⟨fun j => (step j).mpr (steps j),
      fun j k ne parity a b => (links j k ne parity a b).mpr (noncrossing j k ne parity a b)⟩⟩

/-- For a fixed containment forest, choosing priorities for branches
and checking the original creases gives exactly the extending stacks. -/
theorem exists_layout_iff_priority (forest : TunnelForest (Fin (n + 1))) (first : Bool) (word : Fin n → Junction) :
    (∃ layout : TunnelWallOrder first word, ∀ a b,
      InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ↔ forest.inside a b) ↔
    (∃ priority : Fin (n + 1) → Nat, Function.Injective priority ∧ forest.PriorityChecks priority first word) := by
  constructor
  · rintro ⟨layout, inside⟩
    let coord : forest.Coordinates :=
      ⟨fun p => (layout.wallRank p).val, fun _ _ eq => layout.distinct (Fin.ext eq),
        layout.ordered, inside, layout.laminar⟩
    refine ⟨fun a => coord.wall (false, a), fun _ _ eq => congrArg Prod.snd (coord.distinct eq), ?_⟩
    exact (priorityChecks_iff coord (coord.wallBefore_iff)).mpr ⟨layout.step, layout.links⟩
  · rintro ⟨priority, distinct, checks⟩
    obtain ⟨coord, agrees⟩ := exists_coordinates_of_priority (forest := forest) distinct
    obtain ⟨steps, links⟩ := (priorityChecks_iff coord agrees).mp checks
    obtain ⟨layout, compare⟩ := exists_wall_order_of_coordinates coord.wall coord.distinct
      coord.ordered (fun ne => coord.laminar ne) steps links
    refine ⟨layout, fun a b => ?_⟩
    rw [← coord.inside_iff]
    simp only [InsideTunnel, wallInterval, interval, ← Fin.lt_def, compare]

/-- There is one finite priority per tunnel. Relabeling the priorities
as consecutive integers preserves all crease constraints. -/
theorem exists_layout_iff_finite_priority (forest : TunnelForest (Fin (n + 1))) (first : Bool)
    (word : Fin n → Junction) :
    (∃ layout : TunnelWallOrder first word, ∀ a b,
      InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ↔ forest.inside a b) ↔
    (∃ priority : Fin (n + 1) → Fin (n + 1), Function.Injective priority ∧
      forest.PriorityChecks (fun a => (priority a).val) first word) := by
  rw [exists_layout_iff_priority]
  constructor
  · rintro ⟨priority, distinct, checks⟩
    obtain ⟨rank, inj, compare⟩ := exists_rank_of_coordinates (n := n + 1) (by simp) distinct
    refine ⟨rank, inj, (priorityChecks_congr (fun a b => ?_)).mpr checks⟩
    exact compare a b
  · rintro ⟨rank, distinct, checks⟩
    exact ⟨fun a => (rank a).val, fun _ _ eq => distinct (Fin.ext eq), checks⟩

/-- The forest induced by a static stack. Its strict ancestors are
ordered by containment because the tunnels are laminar. -/
def ofLayout {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word) :
    TunnelForest (Fin (n + 1)) where
  inside a b := InsideTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b)
  irrefl a h := (Nat.lt_irrefl _ h.1)
  trans ab bc := ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩
  chain := by
    intro a b c ab ac
    by_cases same : b = c
    · exact Or.inl same
    exact Or.inr (LaminarTunnels.containers_comparable (layout.laminar same) (layout.ordered a).le ab ac)

/-- A drawing has a compatible static stack exactly when its overlap
containments extend to a forest with branch priorities satisfying the
crease constraints. The priority variables are indexed by tunnels. -/
theorem exists_layout_respecting_diagram_iff {word : List Junction} {first : Bool}
    (x : WordPoint word → Nat) (height : RunIndex word → Nat) :
    (∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height) ↔
    ∃ (forest : TunnelForest (Fin (word.length + 1))) (priority : Fin (word.length + 1) → Fin (word.length + 1)),
      Function.Injective priority ∧ forest.PriorityChecks (fun a => (priority a).val) first word.get ∧
      ∀ a b, height (gapRun word a) < height (gapRun word b) → GapOverlap x a b → forest.inside a b := by
  constructor
  · rintro ⟨layout, respects⟩
    obtain ⟨priority, distinct, checks⟩ :=
      (exists_layout_iff_finite_priority (ofLayout layout) first word.get).mp ⟨layout, fun _ _ => Iff.rfl⟩
    exact ⟨ofLayout layout, priority, distinct, checks, respects⟩
  · rintro ⟨forest, priority, distinct, checks, respects⟩
    obtain ⟨layout, inside⟩ :=
      (exists_layout_iff_finite_priority forest first word.get).mpr ⟨priority, distinct, checks⟩
    exact ⟨layout, fun a b below overlap => (inside a b).mpr (respects a b below overlap)⟩

end MapFolding.TunnelForest
