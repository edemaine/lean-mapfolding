import MapFolding.SingleDisjointPair

/-! When the disjoint pair of an overlap component is an internal ray,
one ray gap is terminal in the word. The other gaps have the turn order
of a common cross section, with the two ray gaps innermost and disjoint. -/

namespace MapFolding.ComponentAssembly.Blocks

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private theorem interval_away_from_terminal_ray {c : Fin word.length}
    (terminal : c.val = 0 ∨ c.val + 1 = word.length) :
    ∃ e lo hi : Gap word, GapIncident e c ∧ (∀ k, GapIncident e k → k = c) ∧
      (∀ g, g ≠ e → lo ≤ g ∧ g ≤ hi) ∧ ¬ (lo ≤ c.castSucc ∧ c.succ ≤ hi) := by
  rcases terminal with start | finish
  · refine ⟨c.castSucc, c.succ, Fin.last word.length, Or.inl rfl, ?_, ?_, ?_⟩
    · intro k incident
      apply Fin.ext
      rcases incident with eq | eq
      · exact (congrArg Fin.val eq).symm
      · have h := congrArg Fin.val eq
        change c.val = k.val + 1 at h
        omega
    · intro g different
      have ne := Fin.val_injective.ne different
      change g.val ≠ c.val at ne
      exact ⟨show c.val + 1 ≤ g.val by omega, Fin.le_last g⟩
    · exact fun h => (show c.val + 1 ≤ c.val from h.1).not_gt (Nat.lt_succ_self _)
  · refine ⟨c.succ, 0, c.castSucc, Or.inr rfl, ?_, ?_, ?_⟩
    · intro k incident
      apply Fin.ext
      rcases incident with eq | eq
      · have h := congrArg Fin.val eq
        change c.val + 1 = k.val at h
        have bound := k.isLt
        omega
      · exact Nat.succ.inj (congrArg Fin.val eq).symm
    · intro g different
      have ne := Fin.val_injective.ne different
      have bound := g.isLt
      change g.val ≠ c.val + 1 at ne
      exact ⟨Fin.zero_le g, show g.val ≤ c.val by omega⟩
    · exact fun h => (show c.val + 1 ≤ c.val from h.2).not_gt (Nat.lt_succ_self _)

private theorem same_side_cuts_cannot_share_gap
    {j k : Fin word.length} {g : Gap word} (ja : GapIncident g j) (ka : GapIncident g k)
    (side : j.val % 2 = k.val % 2) : j = k := by
  by_contra ne
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne side
  rcases ja with rfl | rfl <;> rcases ka with eq | eq
  · exact ll eq
  · exact lr eq
  · exact rl eq
  · exact rr eq

private theorem ray_step_of_branch_order {c : Fin word.length}
    (ray : (word.get c).switchWalls = true) {l r : Nat × Nat}
    (separated : if (word.get c == .north) ^^ tunnelPhase first word.get c.castSucc
      then BelowTunnel l r else BelowTunnel r l) :
    TunnelStep (word.get c) (tunnelPhase first word.get c.castSucc) l r := by
  cases kind : word.get c with
  | north =>
    have cmp : (Junction.north == Junction.north) = true := rfl
    cases h : tunnelPhase first word.get c.castSucc <;>
      simpa only [kind, h, cmp, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, TunnelStep] using separated
  | south =>
    have cmp : (Junction.south == Junction.north) = false := rfl
    cases h : tunnelPhase first word.get c.castSucc <;>
      simpa only [kind, h, cmp, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, TunnelStep] using separated
  | east => rw [kind] at ray; cases ray
  | west => rw [kind] at ray; cases ray

private theorem exists_lowest_ray_coordinates
    {c : Fin word.length} (kept : RetainedCut (blocks.columns i) c) (ray : (word.get c).switchWalls = true)
    (lowest : ∀ g ∈ blocks.columns i, height (gapRun word c.castSucc) ≤ height (gapRun word g))
    (distinctAbove : ∀ {g k}, g ∈ blocks.columns i → k ∈ blocks.columns i →
      height (gapRun word c.castSucc) < height (gapRun word g) →
      height (gapRun word g) = height (gapRun word k) → g = k) :
    ∃ coord : Wall word.length → Nat, Function.Injective coord ∧
      (∀ a, coord (false, a) < coord (true, a)) ∧
      (∀ {a b}, a ≠ b → LaminarTunnels (coordinateInterval coord a) (coordinateInterval coord b)) ∧
      (∀ {a b}, a ∈ blocks.columns i → b ∈ blocks.columns i →
        (InsideTunnel (coordinateInterval coord a) (coordinateInterval coord b) ↔
          height (gapRun word a) < height (gapRun word b))) ∧
      TunnelStep (word.get c) (tunnelPhase first word.get c.castSucc)
        (coordinateInterval coord c.castSucc) (coordinateInterval coord c.succ) := by
  let level (g : Gap word) := height (gapRun word g)
  let forest : TunnelForest (Gap word) := {
    inside := fun a b => a ∈ blocks.columns i ∧ b ∈ blocks.columns i ∧ level a < level b
    irrefl := fun _ h => lt_irrefl _ h.2.2
    trans := fun ab bc => ⟨ab.1, bc.2.1, ab.2.2.trans bc.2.2⟩
    chain := by
      intro a b c ab ac
      rcases lt_trichotomy (level b) (level c) with lt | eq | gt
      · exact Or.inr (Or.inl ⟨ab.2.1, ac.2.1, lt⟩)
      · exact Or.inl (distinctAbove ab.2.1 ac.2.1 ((lowest a ab.1).trans_lt ab.2.2) eq)
      · exact Or.inr (Or.inr ⟨ac.2.1, ab.2.1, gt⟩)
  }
  let leftBelow := (word.get c == .north) ^^ tunnelPhase first word.get c.castSucc
  let priority (g : Gap word) := if leftBelow then g.val else word.length - g.val
  have injectivePriority : Function.Injective priority := by
    intro a b eq
    apply Fin.ext
    by_cases h : leftBelow = true
    · simpa [priority, h] using eq
    · have ha := a.isLt
      have hb := b.isLt
      simp [priority, h] at eq
      omega
  obtain ⟨coord, compare⟩ := TunnelForest.exists_coordinates_of_priority (forest := forest) injectivePriority
  have inside {a b : Gap word} (ha : a ∈ blocks.columns i) (hb : b ∈ blocks.columns i) :
      InsideTunnel (coordinateInterval coord.wall a) (coordinateInterval coord.wall b) ↔ level a < level b :=
    (coord.inside_iff a b).trans ⟨fun h => h.2.2, fun h => ⟨ha, hb, h⟩⟩
  have same := congrArg height (ray_same_run c ray)
  have siblings : forest.Siblings c.castSucc c.succ := by
    intro g
    change (_ ∧ _ ∧ level c.castSucc < level g) ↔ (_ ∧ _ ∧ level c.succ < level g)
    simp [kept.1, kept.2, level, same]
  have below {a b : Gap word} (sameOuter : forest.Siblings a b) (prior : priority a < priority b) :
      BelowTunnel (coordinateInterval coord.wall a) (coordinateInterval coord.wall b) :=
    (compare (true, a) (false, b)).mp (.separate ⟨a, b, Or.inl rfl, Or.inl rfl, sameOuter, prior⟩)
  refine ⟨coord.wall, coord.distinct, coord.ordered, fun ne => coord.laminar ne, inside,
    ray_step_of_branch_order ray ?_⟩
  change if leftBelow then _ else _
  by_cases h : leftBelow = true
  · simp only [h, ↓reduceIte]
    exact below siblings (by simp [priority, h])
  · have isFalse : leftBelow = false := Bool.eq_false_iff.mpr h
    simp only [isFalse, Bool.false_eq_true, ↓reduceIte]
    apply below (fun g => (siblings g).symm)
    simp only [priority, isFalse, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
    have bound := c.isLt
    omega


private theorem turn_links_avoid_enclosed_ray (coord : Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    {k c : Fin word.length} (turn : (word.get k).switchWalls = false) (ray : (word.get c).switchWalls = true)
    (nested : InsideTunnel (coordinateInterval coord (turnInner word.get k))
      (coordinateInterval coord (turnOuter word.get k)))
    (left : InsideTunnel (coordinateInterval coord c.castSucc) (coordinateInterval coord (turnInner word.get k)))
    (right : InsideTunnel (coordinateInterval coord c.succ) (coordinateInterval coord (turnInner word.get k))) :
    ∀ a b, ¬ linkCrosses coord (link word.get k a) (link word.get c b) := by
  have larger {g : Gap word}
      (h : InsideTunnel (coordinateInterval coord g) (coordinateInterval coord (turnInner word.get k))) :
      InsideTunnel (coordinateInterval coord g) (coordinateInterval coord (turnOuter word.get k)) :=
    ⟨nested.1.trans h.1, h.2.trans nested.2⟩
  have noCross := (turn_ray_links_noncrossing_iff nested (ordered _) (ordered _) (ordered _)
    (Or.inr (Or.inr (Or.inl (larger left)))) (Or.inr (Or.inr (Or.inl left)))
    (Or.inr (Or.inr (Or.inl (larger right)))) (Or.inr (Or.inr (Or.inl right)))).mpr
    (Or.inl ⟨Or.inr left, Or.inr right⟩)
  have wall (g : Gap word) (s : Bool) : wallOf (coordinateInterval coord g) s = coord (s, g) :=
    by cases s <;> rfl
  intro a b
  simp only [linkCrosses, link, turn, ray, Bool.xor_false, Bool.xor_true]
  by_cases east : word.get k = .east <;>
    simpa only [wall, turnInner, turnOuter, east, ↓reduceIte, Alternates, min_comm, max_comm] using noCross a b

variable {a b : Gap word} (pair : blocks.OneDisjointPair i a b)

include pair in
/-- An internal ray in a component with one disjoint pair has a local
wall order. Its terminal gap and neighbor are disjoint inside all
the higher gaps, whose walls nest in height order. -/
theorem OneDisjointPair.exists_local_wall_order_of_internal_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {c : Fin word.length} (hc : RetainedCut (blocks.columns i) c) (ray : (word.get c).switchWalls = true)
    (third : ∃ g ∈ blocks.columns i, g ≠ a ∧ g ≠ b) :
    Nonempty (blocks.LocalWallOrder height i) := by
  have terminal := pair.internal_ray_is_terminal blocks order injective stations checked hc ray third
  obtain ⟨e, lo, hi, eAt, soleCut, inRange, outRay⟩ := interval_away_from_terminal_ray terminal
  obtain ⟨ca, cb⟩ := pair.ray_ends blocks order hc ray
  have disjointPair (g : Gap word) : GapIncident g c ↔ g = a ∨ g = b := by
    rw [← ca, ← cb]
    cases dir : goingRight word c.val <;> simp [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm]
  have levelRay {g} (atRay : GapIncident g c) :
      height (gapRun word g) = height (gapRun word c.castSucc) := by
    rcases atRay with rfl | rfl
    · rfl
    · exact congrArg height (ray_same_run c ray).symm
  have higher {g} (mem : g ∈ blocks.columns i) (away : ¬ GapIncident g c) :
      height (gapRun word c.castSucc) < height (gapRun word g) := by
    exact (pair.through_and_higher blocks order injective checked hc ray mem
      (fun eq => away ((disjointPair g).mpr (Or.inl eq)))
      (fun eq => away ((disjointPair g).mpr (Or.inr eq)))).2
  have lowest (g) (mem : g ∈ blocks.columns i) : height (gapRun word c.castSucc) ≤ height (gapRun word g) := by
    by_cases h : GapIncident g c
    · exact (levelRay h).symm.le
    · exact (higher mem h).le
  have overlap {p q} (mp : p ∈ blocks.columns i) (mq : q ∈ blocks.columns i) (pe : p ≠ e) (qe : q ≠ e) :
      GapOverlap x p q := by
    by_cases eq : p = q
    · subst q
      exact ⟨order.gaps p, order.gaps p⟩
    by_contra no
    rcases (disjointPair e).mp eAt with ea | eb <;>
      rcases pair.unique mp mq eq no with ⟨pa, qb⟩ | ⟨pb, qa⟩
    · exact pe (pa.trans ea.symm)
    · exact qe (qa.trans ea.symm)
    · exact qe (qb.trans eb.symm)
    · exact pe (pb.trans eb.symm)
  have distinctAbove {p q} (mp : p ∈ blocks.columns i) (mq : q ∈ blocks.columns i)
      (above : height (gapRun word c.castSucc) < height (gapRun word p))
      (same : height (gapRun word p) = height (gapRun word q)) : p = q := by
    have pe : p ≠ e := fun eq => by subst p; exact above.ne (levelRay eAt).symm
    have qe : q ≠ e := fun eq => by subst q; exact above.ne (same.trans (levelRay eAt)).symm
    by_contra ne
    exact DiagramCut.gap_run_ne_of_overlap order.gaps ne (overlap mp mq pe qe) (injective same)
  obtain ⟨coord, distinct, ordered, laminar, inside, rayStep⟩ :=
    exists_lowest_ray_coordinates blocks hc ray lowest distinctAbove
  have turns {k} (hk : RetainedCut (blocks.columns i) k) (ne : k ≠ c) : (word.get k).switchWalls = false :=
    Bool.eq_false_iff.mpr fun r => ne (pair.internal_ray_unique blocks order hk hc r ray)
  obtain ⟨v, phase⟩ := blocks.exists_right_end_parity_on_interval lo hi
    (fun k lower upper hk => turns hk (fun eq => outRay (eq ▸ ⟨lower, upper⟩)))
    order injective stations checked
  have phaseAt {g} (mem : g ∈ blocks.columns i) (away : g ≠ e) : rightEndParity word g = v :=
    phase g (inRange g away).1 (inRange g away).2 mem
  have avoidsTerminal {k g} (ne : k ≠ c) (atK : GapIncident g k) : g ≠ e :=
    fun eq => ne (soleCut k (eq ▸ atK))
  have turnLower {k} (turn : (word.get k).switchWalls = false) :
      height (gapRun word (turnInner word.get k)) < height (gapRun word (turnOuter word.get k)) := by
    cases kind : word.get k with
    | north => rw [kind] at turn; cases turn
    | south => rw [kind] at turn; cases turn
    | east => simpa only [turnInner, turnOuter, kind, ↓reduceIte] using order.east k kind
    | west =>
      have away : word.get k ≠ .east := by rw [kind]; decide
      simpa only [turnInner, turnOuter, away, ↓reduceIte] using order.west k kind
  have iMem {k} (hk : RetainedCut (blocks.columns i) k) := blocks.turn_end_mem hk (Or.inl rfl)
  have oMem {k} (hk : RetainedCut (blocks.columns i) k) := blocks.turn_end_mem hk (Or.inr rfl)
  have turnNested {k} (hk : RetainedCut (blocks.columns i) k) (turn : (word.get k).switchWalls = false) :=
    (inside (iMem hk) (oMem hk)).mpr (turnLower turn)
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have step (k : Fin word.length) (hk : RetainedCut (blocks.columns i) k) :
      TunnelStep (word.get k) (tunnelPhase first word.get k.castSucc)
        (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ) := by
    by_cases eq : k = c
    · simpa only [eq] using rayStep
    · have turn := turns hk eq
      have nested := turnNested hk turn
      cases kind : word.get k with
      | north => rw [kind] at turn; cases turn
      | south => rw [kind] at turn; cases turn
      | east => simpa only [kind, TunnelStep, turnInner, turnOuter, ↓reduceIte] using nested
      | west =>
        have away : word.get k ≠ .east := by rw [kind]; decide
        simp only [TunnelStep]
        simpa only [turnInner, turnOuter, away, ↓reduceIte] using nested
  have sameSideTurns {j k : Fin word.length} (hj : RetainedCut (blocks.columns i) j)
      (hk : RetainedCut (blocks.columns i) k) (jne : j ≠ c) (kne : k ≠ c)
      (ne : j ≠ k) (side : j.val % 2 = k.val % 2) :
      ∀ a b, ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
    have jt := turns hj jne
    have kt := turns hk kne
    have compare {u v : Fin word.length} (hu : RetainedCut (blocks.columns i) u)
        (hv : RetainedCut (blocks.columns i) v) (une : u ≠ c) (vne : v ≠ c)
        (uvne : u ≠ v) (sideUV : u.val % 2 = v.val % 2)
        (oo : InsideTunnel (coordinateInterval coord (turnOuter word.get v))
          (coordinateInterval coord (turnOuter word.get u)))
        (io : InsideTunnel (coordinateInterval coord (turnInner word.get u))
          (coordinateInterval coord (turnOuter word.get v))) :
        InsideTunnel (coordinateInterval coord (turnInner word.get u))
          (coordinateInterval coord (turnInner word.get v)) := by
      have ue := avoidsTerminal une (turnInner_mem word.get u)
      have ve := avoidsTerminal vne (turnOuter_mem word.get v)
      have ends := same_end_of_equal_right_end_parity (turnInner_mem word.get u) (turnOuter_mem word.get v)
        sideUV ((phaseAt (iMem hu) ue).trans (phaseAt (oMem hv) ve).symm)
      exact (inside (iMem hu) (iMem hv)).mpr (inner_height_lt_of_same_end_turns order injective stations
        clear uvne (turns hu une) (turns hv vne) (overlap (iMem hu) (oMem hv) ue ve) ends
        ((inside (oMem hv) (oMem hu)).mp oo).le ((inside (iMem hu) (oMem hv)).mp io).le)
    apply (TunnelForest.turn_links_noncrossing_iff coord jt kt (turnNested hj jt) (turnNested hk kt)
      (ordered _) (ordered _)
      (fun aAt bAt => laminar (TunnelForest.separate_turn_columns ne side aAt bAt))).mpr
    exact ⟨compare hj hk jne kne ne side, compare hk hj kne jne ne.symm side.symm⟩
  have mixed {k : Fin word.length} (hk : RetainedCut (blocks.columns i) k) (ne : k ≠ c)
      (side : k.val % 2 = c.val % 2) : ∀ a b, ¬ linkCrosses coord (link word.get k a) (link word.get c b) := by
    have away : ¬ GapIncident (turnInner word.get k) c :=
      fun inc => ne (same_side_cuts_cannot_share_gap (turnInner_mem word.get k) inc side)
    have high := higher (iMem hk) away
    have turn := turns hk ne
    exact turn_links_avoid_enclosed_ray coord ordered turn ray (turnNested hk turn)
      ((inside hc.1 (iMem hk)).mpr high)
      ((inside hc.2 (iMem hk)).mpr ((levelRay (Or.inr rfl)).trans_lt high))
  let localOrder : PartialWallOrder first word.get (blocks.columns i) := {
    coord
    distinct := distinct.injOn
    ordered := fun g _ => ordered g
    laminar := fun _ _ ne => laminar ne
    step
    links := by
      intro j k hj hk ne side a b
      by_cases h : j = c
      · subst j
        exact fun cross => mixed hk ne.symm side.symm b a (Or.symm cross)
      · by_cases h' : k = c
        · subst k
          exact mixed hj h side a b
        · exact sameSideTurns hj hk h h' ne side a b
  }
  refine ⟨⟨localOrder, fun ha hb _ low => (inside ha hb).mpr low, ?_⟩⟩
  intro j crosses p port hp b k hk side a
  have pj : GapIncident p j := port
  have jc : j ≠ c := fun eq => crosses (eq ▸ ((blocks.mem_columns.mp hc.1).symm.trans (blocks.mem_columns.mp hc.2)))
  by_cases eq : k = c
  · subst k
    have high := higher hp (fun inc => jc (same_side_cuts_cannot_share_gap pj inc side.symm))
    have left := (inside hc.1 hp).mpr high
    have right := (inside hc.2 hp).mpr ((levelRay (Or.inr rfl)).trans_lt high)
    change ¬ BetweenWalls (coord (link word.get c a).1) (coord (link word.get c a).2) (coord (b, p))
    have ol := ordered c.castSucc
    have oright := ordered c.succ
    simp only [link, ray, Bool.xor_true]
    cases a <;> cases b <;>
      simp [BetweenWalls, InsideTunnel, coordinateInterval] at left right ⊢ <;> omega
  · have turn := turns hk eq
    have pe := avoidsTerminal jc pj
    have ke := avoidsTerminal eq (Or.inl rfl : GapIncident k.castSucc k)
    have ends := same_end_of_equal_right_end_parity pj (Or.inl rfl : GapIncident k.castSucc k) side.symm
      ((phaseAt hp pe).trans (phaseAt hk.1 ke).symm)
    obtain ⟨rayJ, sep, _⟩ := blocks.atBoundary j crosses
    have pass := through_joining_gap (overlap hp hk.1 pe ke) ends (abscissa_ray_ne_turn stations rayJ turn) sep
    have outside := height_outside_turn_tunnels_of_through order injective stations clear turn pass
    have jk : j ≠ k := fun eq => crosses (eq ▸ ((blocks.mem_columns.mp hk.1).symm.trans (blocks.mem_columns.mp hk.2)))
    have apart {g} (atK : GapIncident g k) : p ≠ g := fun same =>
      jk (same_side_cuts_cannot_share_gap pj (same ▸ atK) side.symm)
    apply (walls_exposed_at_turn_iff coord ordered turn p (turnNested hk turn)
      (laminar (apart (turnOuter_mem word.get k))) (laminar (apart (turnInner_mem word.get k)))).mpr ?_ a b
    intro nested
    exact (inside hp (iMem hk)).mpr (outside.resolve_right ((inside hp (oMem hk)).mp nested).not_gt)

end MapFolding.ComponentAssembly.Blocks
