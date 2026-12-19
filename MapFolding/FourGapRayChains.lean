import MapFolding.FourGapComponents

/-! A component of at most four gaps with two internal rays consists of
one horizontal run of three gaps and a single ceiling. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private theorem gap_ne_at_cut (j : Fin word.length) : j.castSucc ≠ j.succ := by
  intro eq
  have same : j.val = j.val + 1 := congrArg Fin.val eq
  omega

/-- Four distinct members exhaust a component with at most four gaps. -/
theorem Blocks.columns_eq_four_of_mem {a b c d : Gap word}
    (small : (blocks.columns i).card ≤ 4)
    (am : a ∈ blocks.columns i) (bm : b ∈ blocks.columns i)
    (cm : c ∈ blocks.columns i) (dm : d ∈ blocks.columns i)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    blocks.columns i = {a, b, c, d} := by
  let four : Finset (Gap word) := {a, b, c, d}
  have card : four.card = 4 := by
    simp [four, Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd]
  have subset : four ⊆ blocks.columns i := by
    intro s hs
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [am, bm, cm, dm]
  exact (Finset.eq_of_subset_of_card_le subset (card.symm ▸ small)).symm

/-- Two distinct internal rays in a component of at most four gaps
are consecutive in the word. Each needs a higher through gap, so
their pairs of incident gaps cannot exhaust the component separately. -/
theorem Blocks.consecutive_internal_rays_of_card_le_four
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (small : (blocks.columns i).card ≤ 4)
    {j k : Fin word.length} (different : j ≠ k)
    (jRay : (word.get j).switchWalls = true) (kRay : (word.get k).switchWalls = true)
    (jKept : RetainedCut (blocks.columns i) j) (kKept : RetainedCut (blocks.columns i) k) :
    j.succ = k.castSucc ∨ k.succ = j.castSucc := by
  by_contra! notAdjacent
  have all := blocks.columns_eq_four_of_mem small jKept.1 jKept.2 kKept.1 kKept.2
    (gap_ne_at_cut j) (fun eq => different (Fin.castSucc_inj.mp eq)) notAdjacent.2.symm
    notAdjacent.1 (fun eq => different (Fin.succ_inj.mp eq)) (gap_ne_at_cut k)
  have matched := (geometryValid_of_check checked).2
  have levelJ := congrArg height (ray_same_run j jRay)
  have levelK := congrArg height (ray_same_run k kRay)
  obtain ⟨_, g, atJ, visibleJ, gm, _⟩ :=
    blocks.exists_ceiling_of_internal_ray order injective stations checked top jKept jRay
  obtain ⟨_, h, atK, visibleK, hm, _⟩ :=
    blocks.exists_ceiling_of_internal_ray order injective stations checked top kKept kRay
  have throughJ : InGap x (markerPoint j) g := by simpa only [InGap, atJ] using visibleJ.2.1
  have throughK : InGap x (markerPoint k) h := by simpa only [InGap, atK] using visibleK.2.1
  have highJ := RayStationStack.through_higher order injective matched jRay throughJ
  have highK := RayStationStack.through_higher order injective matched kRay throughK
  simp only [all, Finset.mem_insert, Finset.mem_singleton] at gm hm
  rcases gm with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;> omega

/-- Two consecutive internal rays with their three lower tunnels and
the unique gap passing through both ray abscissas. -/
structure FourGapRayChain (height : RunIndex word → Nat) (g : Gap word) (r s : Fin word.length) where
  adjacent : r.succ = s.castSucc
  firstVisible : VisibleToGap x height r g
  secondVisible : VisibleToGap x height s g
  columns : blocks.columns i = {r.castSucc, r.succ, s.succ, g}

/-- In a checked four-gap component, two internal rays determine the
complete geometry of the lower run and the ceiling, whether or not
the ceiling is covered. -/
theorem Blocks.exists_four_gap_ray_chain
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (small : (blocks.columns i).card ≤ 4)
    {j k : Fin word.length} (different : j ≠ k)
    (jRay : (word.get j).switchWalls = true) (kRay : (word.get k).switchWalls = true)
    (jKept : RetainedCut (blocks.columns i) j) (kKept : RetainedCut (blocks.columns i) k) :
    ∃ g r s, Nonempty (FourGapRayChain blocks (i := i) height g r s) := by
  have adjacent := blocks.consecutive_internal_rays_of_card_le_four
    order injective stations checked top small different jRay kRay jKept kKept
  have build {r s : Fin word.length} (next : r.succ = s.castSucc)
      (rRay : (word.get r).switchWalls = true) (sRay : (word.get s).switchWalls = true)
      (rKept : RetainedCut (blocks.columns i) r) (sKept : RetainedCut (blocks.columns i) s) :
      ∃ g, Nonempty (FourGapRayChain blocks (i := i) height g r s) := by
    have nextVal : r.val + 1 = s.val := congrArg Fin.val next
    have eqRL := congrArg height (ray_same_run r rRay)
    have eqRS : height (gapRun word r.succ) = height (gapRun word s.succ) :=
      congrArg (fun q => height (gapRun word q)) next |>.trans (congrArg height (ray_same_run s sRay))
    have rsDiff : r ≠ s := by
      intro eq
      rw [eq] at nextVal
      omega
    have abscissas : x (markerPoint r) ≠ x (markerPoint s) := by
      have width := order.gaps r.succ
      have left : r.succ.castSucc = markerPoint r := rfl
      have right : r.succ.succ = markerPoint s := congrArg Fin.succ next
      intro eq
      cases dir : goingRight word (r.val + 1) <;> simp [gapLeft, gapRight, dir, left, right, eq] at width
    have only {t : Fin word.length} (tRay : (word.get t).switchWalls = true)
        (tKept : RetainedCut (blocks.columns i) t) : t = r ∨ t = s := by
      by_contra! distinct
      have rt := blocks.consecutive_internal_rays_of_card_le_four order injective stations checked top
        small distinct.1 tRay rRay tKept rKept
      have st := blocks.consecutive_internal_rays_of_card_le_four order injective stations checked top
        small distinct.2 tRay sRay tKept sKept
      have pos {u v : Fin word.length} (eq : u.succ = v.castSucc) : u.val + 1 = v.val :=
        congrArg Fin.val eq
      rcases rt with h | h <;> rcases st with p | p <;> have := pos h <;> have := pos p <;> omega
    obtain ⟨u, g, atU, seesU, gMem, keptU⟩ :=
      blocks.exists_ceiling_of_internal_ray order injective stations checked top rKept rRay
    have uIsR : u = r := (only seesU.1 (keptU u atU)).resolve_right (fun eq => abscissas (eq ▸ atU).symm)
    subst u
    obtain ⟨v, h, atV, seesV, hMem, keptV⟩ :=
      blocks.exists_ceiling_of_internal_ray order injective stations checked top sKept sRay
    have vIsS : v = s := (only seesV.1 (keptV v atV)).resolve_left (fun eq => abscissas (eq ▸ atV))
    subst v
    have gLow := seesU.2.2.1
    have hLow := seesV.2.2.1
    rw [← next, ← eqRL] at hLow
    have ab := gap_ne_at_cut r
    have ac : r.castSucc ≠ s.succ := by
      intro eq
      have natEq : r.val = s.val + 1 := congrArg Fin.val eq
      omega
    have bc : r.succ ≠ s.succ := fun eq => rsDiff (Fin.succ_inj.mp eq)
    let level (p : Gap word) := height (gapRun word p)
    have ag : r.castSucc ≠ g := fun eq => gLow.ne (congrArg level eq)
    have bg : r.succ ≠ g := fun eq => gLow.ne (eqRL.trans (congrArg level eq))
    have cg : s.succ ≠ g := fun eq => gLow.ne (eqRL.trans (eqRS.trans (congrArg level eq)))
    have columns := blocks.columns_eq_four_of_mem small rKept.1 rKept.2 sKept.2 gMem ab ac ag bc bg cg
    simp only [columns, Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact (lt_irrefl _ hLow).elim
    · exact (hLow.not_ge eqRL.ge).elim
    · exact (hLow.not_ge (eqRL.trans eqRS).ge).elim
    · exact ⟨_, ⟨next, seesU, seesV, columns⟩⟩
  rcases adjacent with next | next
  · obtain ⟨g, result⟩ := build next jRay kRay jKept kKept
    exact ⟨g, j, k, result⟩
  · obtain ⟨g, result⟩ := build next kRay jRay kKept jKept
    exact ⟨g, k, j, result⟩

private theorem gap_start_not_inside (p : Gap word) : ¬ InGap x p.castSucc p := by
  cases dir : goingRight word p.val <;> simp [InGap, gapLeft, gapRight, dir]

private theorem gap_finish_not_inside (p : Gap word) : ¬ InGap x p.succ p := by
  cases dir : goingRight word p.val <;> simp [InGap, gapLeft, gapRight, dir]

private theorem FourGapRayChain.endpoint_not_inside
    {g : Gap word} {r s : Fin word.length}
    (chain : FourGapRayChain blocks (i := i) height g r s) (order : WordDrawingOrder x height) :
    (0 < r.val → ¬ InGap x r.castSucc.castSucc g) ∧
      (s.val + 1 < word.length → ¬ InGap x s.succ.succ g) := by
  have next : r.val + 1 = s.val := congrArg Fin.val chain.adjacent
  have inside {p : Gap word} (h : GapOverlap x g p) : p ∈ blocks.columns i :=
    blocks.mem_columns.mpr <| (blocks.mem_columns.mp (by simp [chain.columns])).trans (blocks.overlaps h)
  constructor
  · intro before pass
    let p : Gap word := ⟨r.val - 1, by have := r.isLt; omega⟩
    have atP : p.succ = r.castSucc.castSucc := by apply Fin.ext; change r.val - 1 + 1 = r.val; omega
    have mem := inside (gap_overlap_at_end pass (order.gaps p) (Or.inr atP.symm))
    simp only [chain.columns, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with eq | eq | eq | eq
    · have pos : r.val - 1 = r.val := congrArg Fin.val eq
      omega
    · have pos : r.val - 1 = r.val + 1 := congrArg Fin.val eq
      omega
    · have pos : r.val - 1 = s.val + 1 := congrArg Fin.val eq
      omega
    · exact gap_finish_not_inside p (atP ▸ (eq ▸ pass))
  · intro after pass
    let q : Gap word := ⟨s.val + 2, by omega⟩
    have atQ : q.castSucc = s.succ.succ := rfl
    have mem := inside (gap_overlap_at_end pass (order.gaps q) (Or.inl atQ.symm))
    simp only [chain.columns, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with eq | eq | eq | eq
    · have pos : s.val + 2 = r.val := congrArg Fin.val eq
      omega
    · have pos : s.val + 2 = r.val + 1 := congrArg Fin.val eq
      omega
    · have pos : s.val + 2 = s.val + 1 := congrArg Fin.val eq
      omega
    · exact gap_start_not_inside q (atQ ▸ (eq ▸ pass))

/-- If the common ceiling of two internal rays in a four-gap component
is uncovered, the three lower gaps start or finish at a word endpoint. -/
theorem FourGapRayChain.terminal_of_uncovered
    {g : Gap word} {r s : Fin word.length}
    (chain : FourGapRayChain blocks (i := i) height g r s) (order : WordDrawingOrder x height)
    (uncovered : ¬ GapCovered x height g) : r.val = 0 ∨ s.val + 1 = word.length := by
  by_contra! nonterminal
  have finish : s.val + 1 < word.length := by have := s.isLt; omega
  obtain ⟨noStart, noFinish⟩ := chain.endpoint_not_inside blocks order
  have initial := noStart (Nat.pos_of_ne_zero nonterminal.1)
  have final := noFinish finish
  have jInside := chain.firstVisible.2.1
  have kInside := chain.secondVisible.2.1
  have low := chain.firstVisible.2.2.1
  have sameRun := (ray_same_run r chain.firstVisible.1).trans
    ((congrArg (gapRun word) chain.adjacent).trans (ray_same_run s chain.secondVisible.1))
  have sameDir : goingRight word r.val = goingRight word (s.val + 1) :=
    congrArg (fun q : RunIndex word => q.val % 2 == 0) sameRun
  have firstPoint : r.castSucc.succ = markerPoint r := rfl
  have lastPoint : s.succ.castSucc = markerPoint s := rfl
  have firstWidth := order.gaps r.castSucc
  have lastWidth := order.gaps s.succ
  have boundsA := Horizontal.gap_in_run_span_of_gaps order.gaps r.castSucc
  have boundsC := Horizontal.gap_in_run_span_of_gaps order.gaps s.succ
  obtain ⟨sameRunFirst, sameRunLast⟩ := run_endpoints_eq sameRun
  rw [← sameRunFirst, ← sameRunLast] at boundsC
  apply uncovered
  intro p lo hi
  refine ⟨r.castSucc, low, ?_⟩
  constructor <;> cases dir : goingRight word (s.val + 1) <;>
    simp only [gapLeft, gapRight, Fin.val_castSucc, Fin.val_succ, sameDir, dir,
      Bool.false_eq_true, ↓reduceIte, firstPoint, lastPoint]
      at firstWidth lastWidth boundsA boundsC <;>
    unfold InGap at initial final jInside kInside <;> omega

open StackAssembly

private def chainRank (terminalStart middleLow : Bool) (p : Wall 3) : Nat :=
  let slot := if terminalStart then ([1, 2, 0, 3] : List Nat).get p.2
    else ([0, 2, 1, 3] : List Nat).get p.2
  let lower := if middleLow then 5 - 2 * slot else 1 + 2 * slot
  let interval := if p.2 = 3 then (0, 7) else (lower, lower + 1)
  wallOf interval p.1

private instance (a b : Nat × Nat) : Decidable (BelowTunnel a b) := by
  unfold BelowTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (InsideTunnel a b) := by
  unfold InsideTunnel
  infer_instance

private instance (a b : Nat × Nat) : Decidable (LaminarTunnels a b) := by
  unfold LaminarTunnels
  infer_instance

private theorem chainRank_valid (terminalStart middleLow : Bool) :
    let coord := chainRank terminalStart middleLow
    let t := coordinateInterval coord
    Function.Injective coord ∧
    (∀ p, coord (false, p) < coord (true, p)) ∧
    (∀ p q, p ≠ q → LaminarTunnels (t p) (t q)) ∧
    (∀ p : Fin 4, p ≠ 3 → InsideTunnel (t p) (t 3)) ∧
    (if middleLow then BelowTunnel (t 1) (t 0) ∧ BelowTunnel (t 1) (t 2)
      else BelowTunnel (t 0) (t 1) ∧ BelowTunnel (t 2) (t 1)) ∧
    (if terminalStart then
      (BelowTunnel (t 2) (t 0) ∧ BelowTunnel (t 2) (t 1)) ∨
        (BelowTunnel (t 0) (t 2) ∧ BelowTunnel (t 1) (t 2))
      else
      (BelowTunnel (t 0) (t 1) ∧ BelowTunnel (t 0) (t 2)) ∨
        (BelowTunnel (t 1) (t 0) ∧ BelowTunnel (t 2) (t 0))) := by
  unfold Function.Injective
  cases terminalStart <;> cases middleLow <;> decide

private theorem equal_ray_steps {r s : Fin word.length}
    (adjacent : r.succ = s.castSucc) (rRay : (word.get r).switchWalls = true)
    (equal : word.get r = word.get s) {a b c : Nat × Nat}
    (bands : if !((word.get r == .north) ^^ tunnelPhase first word.get r.castSucc)
      then BelowTunnel b a ∧ BelowTunnel b c
      else BelowTunnel a b ∧ BelowTunnel c b) :
    TunnelStep (word.get r) (tunnelPhase first word.get r.castSucc) a b ∧
      TunnelStep (word.get s) (tunnelPhase first word.get s.castSucc) b c := by
  rw [← equal, ← adjacent, tunnelPhase_succ, rRay, Bool.xor_true]
  cases kind : word.get r <;> simp only [kind, Junction.switchWalls, Bool.false_eq_true] at rRay
  all_goals cases phase : tunnelPhase first word.get r.castSucc <;>
    rw [kind, phase] at bands <;> simpa [phase, TunnelStep] using bands

private theorem FourGapRayChain.local_order_of_equal_rays
    {g : Gap word} {r s : Fin word.length}
    (chain : FourGapRayChain blocks (i := i) height g r s) (order : WordDrawingOrder x height)
    (equal : word.get r = word.get s)
    (terminal : r.val = 0 ∨ s.val + 1 = word.length) :
    Nonempty (blocks.LocalWallOrder height i) := by
  let a := r.castSucc
  let b := r.succ
  let c := s.succ
  let level (p : Gap word) := height (gapRun word p)
  have ab : a ≠ b := gap_ne_at_cut r
  have next : r.val + 1 = s.val := congrArg Fin.val chain.adjacent
  have ac : a ≠ c := by
    intro eq
    have pos : r.val = s.val + 1 := congrArg Fin.val eq
    omega
  have bc : b ≠ c := by
    intro eq
    have pos : r.val + 1 = s.val + 1 := congrArg Fin.val eq
    omega
  have abLevel : level a = level b := congrArg height (ray_same_run r chain.firstVisible.1)
  have bcLevel : level b = level c := congrArg level chain.adjacent |>.trans
    (congrArg height (ray_same_run s chain.secondVisible.1))
  have agLevel : level a < level g := chain.firstVisible.2.2.1
  have bgLevel := abLevel.symm.trans_lt agLevel
  have cgLevel := bcLevel.symm.trans_lt bgLevel
  have ag : a ≠ g := fun eq => agLevel.ne (congrArg level eq)
  have bg : b ≠ g := fun eq => bgLevel.ne (congrArg level eq)
  have cg : c ≠ g := fun eq => cgLevel.ne (congrArg level eq)
  let position (p : Gap word) : Fin 4 := if p = a then 0 else if p = b then 1 else if p = c then 2 else 3
  have atA : position a = 0 := by simp [position]
  have atB : position b = 1 := by simp [position, ab.symm]
  have atC : position c = 2 := by simp [position, ac.symm, bc.symm]
  have atG : position g = 3 := by simp [position, ag.symm, bg.symm, cg.symm]
  have cases_of_mem {p : Gap word} (m : p ∈ blocks.columns i) : p = a ∨ p = b ∨ p = c ∨ p = g := by
    simpa only [chain.columns, a, b, c, Finset.mem_insert, Finset.mem_singleton] using m
  have posInj : Set.InjOn position {p | p ∈ blocks.columns i} := by
    intro p pm q qm same
    rcases cases_of_mem pm with rfl | rfl | rfl | rfl <;>
      rcases cases_of_mem qm with rfl | rfl | rfl | rfl <;>
      simp [atA, atB, atC, atG] at same ⊢
  let terminalStart := decide (r.val = 0)
  let middleLow := !((word.get r == .north) ^^ tunnelPhase first word.get r.castSucc)
  let model := chainRank terminalStart middleLow
  let coord (p : Wall word.length) := model (p.1, position p.2)
  let tunnel := coordinateInterval coord
  have transfer (p : Gap word) :
      coordinateInterval coord p = coordinateInterval model (position p) := rfl
  obtain ⟨inj, ordered, laminar, inside, band, extreme⟩ := chainRank_valid terminalStart middleLow
  have agIn : InsideTunnel (tunnel a) (tunnel g) := by
    simpa only [tunnel, transfer, atA, atG] using inside 0 (by decide)
  have bgIn : InsideTunnel (tunnel b) (tunnel g) := by
    simpa only [tunnel, transfer, atB, atG] using inside 1 (by decide)
  have cgIn : InsideTunnel (tunnel c) (tunnel g) := by
    simpa only [tunnel, transfer, atC, atG] using inside 2 (by decide)
  have raySteps := equal_ray_steps (first := first) chain.adjacent chain.firstVisible.1 equal
    (a := tunnel a) (b := tunnel b) (c := tunnel c)
    (by simpa only [tunnel, transfer, atA, atB, atC] using band)
  have step (t : Fin word.length) (kept : RetainedCut (blocks.columns i) t) :
      TunnelStep (word.get t) (tunnelPhase first word.get t.castSucc) (tunnel t.castSucc) (tunnel t.succ) := by
    rcases four_gap_retained_cut_shapes blocks chain.adjacent chain.columns kept with
      rfl | rfl | ⟨left, right⟩ | ⟨left, right⟩
    · exact raySteps.1
    · rw [← chain.adjacent]
      simpa only [← chain.adjacent] using raySteps.2
    · have descending : level t.succ < level t.castSucc := by simpa only [left, right] using agLevel
      have noRay : (word.get t).switchWalls ≠ true := fun ray =>
        descending.ne (congrArg height (ray_same_run t ray)).symm
      cases kind : word.get t with
      | north => exact (noRay (kind ▸ rfl)).elim
      | south => exact (noRay (kind ▸ rfl)).elim
      | west => exact ((order.west t kind).not_gt descending).elim
      | east => rw [left, right]; exact agIn
    · have ascending : level t.castSucc < level t.succ := by simpa only [left, right] using cgLevel
      have noRay : (word.get t).switchWalls ≠ true := fun ray =>
        ascending.ne (congrArg height (ray_same_run t ray))
      cases kind : word.get t with
      | north => exact (noRay (kind ▸ rfl)).elim
      | south => exact (noRay (kind ▸ rfl)).elim
      | east => exact ((order.east t kind).not_gt ascending).elim
      | west => rw [left, right]; exact cgIn
  have aTag : coordinateInterval coord r.castSucc = coordinateInterval model 0 :=
    (transfer a).trans (congrArg (coordinateInterval model) atA)
  have bTag : coordinateInterval coord r.succ = coordinateInterval model 1 :=
    (transfer b).trans (congrArg (coordinateInterval model) atB)
  have cTag : coordinateInterval coord s.succ = coordinateInterval model 2 :=
    (transfer c).trans (congrArg (coordinateInterval model) atC)
  refine blocks.exists_local_wall_order_of_four_gap_coordinates chain.adjacent chain.columns coord ?_
    (fun _ => ordered _) ?_ step ?_ agIn bgIn cgIn ?_ ?_
  · intro p pm q qm same
    have eq := inj same
    exact Prod.ext (congrArg (fun tag : Wall 3 => tag.1) eq) (posInj pm qm (congrArg Prod.snd eq))
  · intro p q pm qm ne
    simpa only [transfer] using laminar (position p) (position q) (fun eq => ne (posInj pm qm eq))
  · intro p q pm qm _ low
    change level p < level q at low
    rcases cases_of_mem pm with rfl | rfl | rfl | rfl <;>
      rcases cases_of_mem qm with rfl | rfl | rfl | rfl <;>
      first | exact agIn | exact bgIn | exact cgIn | omega
  · intro pos
    have mode : terminalStart = false := decide_eq_false (Nat.ne_of_gt pos)
    simpa only [aTag, bTag, cTag, model, mode, Bool.false_eq_true, ↓reduceIte] using extreme
  · intro pos
    have atStart : r.val = 0 := terminal.resolve_right (Nat.ne_of_lt pos)
    have mode : terminalStart = true := decide_eq_true atStart
    simpa only [aTag, bTag, cTag, model, mode, ↓reduceIte] using extreme

/-- The two-ray configuration admits a local wall order regardless of
coverage or of the two ray labels. -/
theorem FourGapRayChain.exists_local_wall_order
    {g : Gap word} {r s : Fin word.length}
    (chain : FourGapRayChain blocks (i := i) height g r s) (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) :
    Nonempty (blocks.LocalWallOrder height i) := by
  by_cases covered : GapCovered x height g
  · have small : (blocks.columns i).card ≤ 4 := by
      rw [chain.columns]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
    obtain ⟨_, _, ⟨coverChain⟩⟩ := blocks.exists_covered_four_gap_chain order injective stations checked small
      (by simp [chain.columns]) covered ⟨r, chain.firstVisible⟩
    exact coverChain.exists_local_wall_order blocks order injective stations checked
  · by_cases equal : word.get r = word.get s
    · exact chain.local_order_of_equal_rays blocks order equal (chain.terminal_of_uncovered blocks order covered)
    · exact blocks.exists_local_wall_order_of_consecutive_opposite_rays chain.adjacent chain.firstVisible
        chain.secondVisible equal chain.columns order injective stations checked

/-- The two external interfaces of a four-gap component with two
internal rays have opposite folded sides. In the uncovered case an
end of the word occupies one of the four gaps. A traversal between
interfaces cannot visit that end, or span the component in two gaps
of the three-gap lower run. -/
theorem FourGapRayChain.opposite_interface_sides
    {g : Gap word} {r s : Fin word.length}
    (chain : FourGapRayChain blocks (i := i) height g r s)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) : u.val % 2 ≠ v.val % 2 := by
  have small : (blocks.columns i).card ≤ 4 := by
    rw [chain.columns]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
  by_cases covered : GapCovered x height g
  · obtain ⟨_, _, ⟨coverChain⟩⟩ := blocks.exists_covered_four_gap_chain order injective stations checked small
      (by simp [chain.columns]) covered ⟨r, chain.firstVisible⟩
    exact coverChain.opposite_interface_sides blocks order injective stations checked uCross vCross entry exit
  intro side
  have shared := entry.trans exit.symm
  obtain ⟨before, walk, within⟩ := blocks.exists_traversal_of_adjacent_interfaces uCross vCross shared
  have notStation {p : WordPoint word} (atMarker : x p = x (markerPoint u) ∨ x p = x (markerPoint v)) :
      ¬ IsStation word p := by
    intro station
    rcases atMarker with atU | atV
    · have ray := (blocks.atBoundary u uCross).1
      exact markerPoint_not_station ((switchWalls_eq_isRay u).symm.trans ray)
        (stations station atU ▸ station)
    · have ray := (blocks.atBoundary v vCross).1
      exact markerPoint_not_station ((switchWalls_eq_isRay v).symm.trans ray)
        (stations station atV ▸ station)
  have firstInside : 0 < walk.first.val := by
    by_contra! zero
    exact notStation (walk.ends.imp And.left And.left)
      (Or.inl (Fin.ext (Nat.eq_zero_of_le_zero zero)))
  have lastInside : walk.last.val < word.length := by
    by_contra! last
    have limit := walk.last.isLt
    apply notStation (walk.ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    exact Or.inr (Or.inl (by change walk.last.val + 1 = word.length + 1; omega))
  obtain ⟨p, pm, pOutside⟩ : ∃ p ∈ blocks.columns i, p ∉ Finset.Icc walk.first walk.last := by
    rcases chain.terminal_of_uncovered blocks order covered with start | finish
    · refine ⟨r.castSucc, by simp [chain.columns], fun mem => ?_⟩
      have lo : walk.first.val ≤ r.val := (Finset.mem_Icc.mp mem).1
      omega
    · refine ⟨s.succ, by simp [chain.columns], fun mem => ?_⟩
      have hi : s.val + 1 ≤ walk.last.val := (Finset.mem_Icc.mp mem).2
      omega
  have subset : Finset.Icc walk.first walk.last ⊆ (blocks.columns i).erase p := by
    intro q mem
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_erase.mpr ⟨fun eq => pOutside (eq ▸ mem),
      blocks.mem_columns.mpr (entry.symm.trans (within q lo hi).symm)⟩
  have count := Finset.card_le_card subset
  rw [Fin.card_Icc, Finset.card_erase_of_mem pm] at count
  have odd := mt (walk.opposite_sides_iff_even_interior_rays order injective stations checked rfl rfl before).mpr
    (fun ne => ne side)
  have parity := walk.interior_ray_parity before order.gaps
  have one : walk.last.val - walk.first.val = 1 := by
    have diff := walk.ordered
    rw [Nat.even_iff, parity] at odd
    omega
  obtain ⟨letter, mem, switch⟩ : ∃ letter ∈ walk.interiorWord, letter.switchWalls = true := by
    by_contra none
    have zero : walk.interiorWord.countP Junction.switchWalls = 0 := by
      rw [List.countP_eq_zero]
      exact fun letter mem ray => none ⟨letter, mem, ray⟩
    exact odd (zero ▸ (by decide : Even 0))
  obtain ⟨t, read, lower, upper⟩ := walk.cut_of_mem_interiorWord mem
  have tl : walk.first.val ≤ t.val := lower
  have tu : t.val + 1 ≤ walk.last.val := upper
  have start : walk.first = t.castSucc := Fin.ext (by change walk.first.val = t.val; omega)
  have finish : walk.last = t.succ := Fin.ext (by change walk.last.val = t.val + 1; omega)
  have tKept : RetainedCut (blocks.columns i) t :=
    ⟨blocks.mem_columns.mpr (entry.symm.trans (within t.castSucc lower (by rw [← start]; exact walk.ordered)).symm),
     blocks.mem_columns.mpr (entry.symm.trans (within t.succ (by rw [← finish]; exact walk.ordered) upper).symm)⟩
  have ray : (word.get t).switchWalls = true := read ▸ switch
  let level (p : Gap word) := height (gapRun word p)
  have low := chain.firstVisible.2.2.1
  have lowC := (congrArg level chain.adjacent).symm.trans_lt
    ((congrArg height (ray_same_run r chain.firstVisible.1)).symm.trans_lt low)
  have lowFinish := (congrArg height (ray_same_run s chain.secondVisible.1)).symm.trans_lt lowC
  have tLevel := congrArg height (ray_same_run t ray)
  have ends := walk.ends
  rw [start, finish] at ends
  have center := walk.interior (markerPoint t)
    (by rw [start]; exact Nat.lt_succ_self _) (by rw [finish]; exact le_rfl)
  rcases four_gap_retained_cut_shapes blocks chain.adjacent chain.columns tKept with
    tIsR | tIsS | ⟨left, right⟩ | ⟨left, right⟩
  · subst t
    have leftC : s.succ.castSucc = r.succ.succ := by
      exact (congrArg Fin.succ chain.adjacent).symm
    have dirEq : goingRight word (r.val + 1) = goingRight word (s.val + 1) :=
      congrArg (fun a : RunIndex word => a.val % 2 == 0)
        ((congrArg (gapRun word) chain.adjacent).trans (ray_same_run s chain.secondVisible.1))
    have sBound := blocks.gap_bounds_of_adjacent_interfaces uCross vCross shared
      ((blocks.mem_columns.mp (by simp [chain.columns] : s.succ ∈ blocks.columns i)).symm.trans entry.symm)
    have rwid := order.gaps r.succ
    have swid := order.gaps s.succ
    have startR : r.succ.castSucc = markerPoint r := rfl
    cases dir : goingRight word (s.val + 1) <;>
      simp only [gapLeft, gapRight, Fin.val_succ, dirEq, dir, Bool.false_eq_true, ↓reduceIte, leftC, startR]
        at sBound rwid swid <;> omega
  · subst t
    have rightA : r.castSucc.succ = s.castSucc.castSucc := by
      exact congrArg Fin.castSucc chain.adjacent
    have dirEq : goingRight word r.val = goingRight word s.val :=
      congrArg (fun a : RunIndex word => a.val % 2 == 0)
        ((ray_same_run r chain.firstVisible.1).trans (congrArg (gapRun word) chain.adjacent))
    have rBound := blocks.gap_bounds_of_adjacent_interfaces uCross vCross shared
      ((blocks.mem_columns.mp (by simp [chain.columns] : r.castSucc ∈ blocks.columns i)).symm.trans entry.symm)
    have rwid := order.gaps r.castSucc
    have swid := order.gaps s.castSucc
    have endS : s.castSucc.succ = markerPoint s := rfl
    cases dir : goingRight word s.val <;>
      simp only [gapLeft, gapRight, Fin.val_castSucc, dirEq, dir, Bool.false_eq_true, ↓reduceIte, rightA, endS]
        at rBound rwid swid <;> omega
  · rw [left, right] at tLevel
    exact low.ne tLevel.symm
  · rw [left, right] at tLevel
    exact lowFinish.ne tLevel

end MapFolding.ComponentAssembly
