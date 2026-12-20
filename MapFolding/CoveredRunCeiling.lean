import MapFolding.CeilingComponents
import MapFolding.RayChainBalance
import MapFolding.ThreeGapRayOrders
import MapFolding.TurnForest

/-! A ceiling above a single run of rays can be assembled without a bound
on the number of lower tunnels. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting RayMatching
  StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- The consecutive lower gaps from `start` to `start + n`. -/
def rayRunColumns (word : List Junction) (start n : Nat) : Finset (Gap word) :=
  Finset.univ.filter fun p => start ≤ p.val ∧ p.val ≤ start + n

@[simp] theorem mem_rayRunColumns {start n : Nat} {p : Gap word} :
    p ∈ rayRunColumns word start n ↔ start ≤ p.val ∧ p.val ≤ start + n := by
  simp [rayRunColumns]

/-- A consecutive interval of columns with only ray cuts between them. -/
structure RayRun (word : List Junction) (start n : Nat) where
  bound : start + n ≤ word.length
  rays : ∀ j : Fin word.length, start ≤ j.val → j.val < start + n →
    (word.get j).switchWalls = true

/-- A ceiling above a contiguous run whose interior markers
are visible to that gap. -/
structure RunCeiling (height : RunIndex word → Nat) (g : Gap word) (start n : Nat) where
  bound : start + n ≤ word.length
  columns : blocks.columns i = insert g (rayRunColumns word start n)
  absent : g ∉ rayRunColumns word start n
  sameRun : ∀ {p q}, p ∈ rayRunColumns word start n → q ∈ rayRunColumns word start n →
    gapRun word p = gapRun word q
  low : ∀ {p}, p ∈ rayRunColumns word start n → height (gapRun word p) < height (gapRun word g)
  overlap : ∀ {p}, p ∈ rayRunColumns word start n → GapOverlap x p g
  visible : ∀ j : Fin word.length, start ≤ j.val → j.val < start + n → VisibleToGap x height j g

/-- A run ceiling with a balanced set of visible rays. -/
structure CoveredRunCeiling (height : RunIndex word → Nat) (g : Gap word) (start n : Nat)
    extends RunCeiling blocks (i := i) height g start n where
  covered : GapCovered x height g

variable {blocks}

def RayRun.gap {start n : Nat}
    (chain : RayRun word start n) (k : Fin (n + 1)) : Gap word :=
  ⟨start + k.val, by have := chain.bound; have := k.isLt; omega⟩

/-- The junction at a given index within a ray run. -/
def RayRun.cut {start n : Nat}
    (chain : RayRun word start n) (k : Fin n) : Fin word.length :=
  ⟨start + k.val, by have := chain.bound; have := k.isLt; omega⟩

theorem RayRun.gap_mem {start n : Nat}
    (chain : RayRun word start n) (k : Fin (n + 1)) :
    chain.gap k ∈ rayRunColumns word start n := by
  rw [mem_rayRunColumns]
  have b := k.isLt
  change start ≤ start + k.val ∧ start + k.val ≤ start + n
  omega

private theorem RunCeiling.toRayRun {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) : RayRun word start n :=
  ⟨chain.bound, fun j lo hi => (chain.visible j lo hi).1⟩

private abbrev RunCeiling.gap {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) := chain.toRayRun.gap

private abbrev RunCeiling.cut {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) := chain.toRayRun.cut

private theorem RunCeiling.gap_mem {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (k : Fin (n + 1)) :
    chain.gap k ∈ rayRunColumns word start n :=
  chain.toRayRun.gap_mem k

private theorem RayRun.cut_is_ray {start n : Nat} (chain : RayRun word start n) (k : Fin n) :
    (word.get (chain.cut k)).switchWalls = true :=
  chain.rays _ (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt start)

/-- All columns of a ray run have the same run index. -/
theorem RayRun.sameRun {start n : Nat} (chain : RayRun word start n)
    {p q : Gap word} (pm : p ∈ rayRunColumns word start n) (qm : q ∈ rayRunColumns word start n) :
    gapRun word p = gapRun word q := by
  have same (k : Fin (n + 1)) : gapRun word (chain.gap k) = gapRun word (chain.gap 0) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have left : (chain.cut k).castSucc = chain.gap k.castSucc := rfl
      have right : (chain.cut k).succ = chain.gap k.succ := Fin.ext (Nat.add_assoc start k.val 1)
      rw [← right, ← ray_same_run _ (chain.cut_is_ray _), left]
      exact ih
  have lifts {p : Gap word} (mem : p ∈ rayRunColumns word start n) :
      ∃ k : Fin (n + 1), chain.gap k = p := by
    obtain ⟨lo, hi⟩ := mem_rayRunColumns.mp mem
    exact ⟨⟨p.val - start, by omega⟩, Fin.ext (Nat.add_sub_of_le lo)⟩
  obtain ⟨a, rfl⟩ := lifts pm
  obtain ⟨b, rfl⟩ := lifts qm
  exact (same a).trans (same b).symm

private theorem RunCeiling.visible_cut {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (k : Fin n) :
    VisibleToGap x height (chain.cut k) g :=
  chain.visible (chain.cut k) (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt start)

/-- Read the compass label of a ray in the run. -/
def RayRun.rayAt {start n : Nat}
    (chain : RayRun word start n) (k : Fin n) : Ray :=
  if word.get (chain.cut k) = .north then .north else .south

private abbrev RunCeiling.rayAt {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) := chain.toRayRun.rayAt

private theorem RayRun.read_ray {start n : Nat}
    (chain : RayRun word start n) (k : Fin n) :
    toRay (word.get (chain.cut k)) = some (chain.rayAt k) := by
  have ray := chain.cut_is_ray k
  cases read : word.get (chain.cut k) <;> simp only [read, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals simp only [RayRun.rayAt, read, toRay, reduceCtorEq, ↓reduceIte]

private theorem RunCeiling.visible_iff_cut {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) {j : Fin word.length} :
    VisibleToGap x height j g ↔ ∃ k : Fin n, chain.cut k = j := by
  constructor
  · intro sees
    have gm : g ∈ blocks.columns i := by simp [chain.columns]
    have a := gap_overlap_at_end sees.2.1 (order.gaps j.castSucc) (Or.inr rfl)
    have b := gap_overlap_at_end sees.2.1 (order.gaps j.succ) (Or.inl rfl)
    have am : j.castSucc ∈ blocks.columns i :=
      blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps a))
    have bm : j.succ ∈ blocks.columns i :=
      blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps b))
    have negA : j.castSucc ≠ g := fun eq => sees.2.2.1.ne (congrArg (height ∘ gapRun word) eq)
    have negB : j.succ ≠ g := fun eq => sees.2.2.1.ne
      ((congrArg height (ray_same_run j sees.1)).trans (congrArg (height ∘ gapRun word) eq))
    have limitsA := mem_rayRunColumns.mp ((Finset.mem_insert.mp (chain.columns ▸ am)).resolve_left negA)
    have limitsB := mem_rayRunColumns.mp ((Finset.mem_insert.mp (chain.columns ▸ bm)).resolve_left negB)
    change start ≤ j.val ∧ j.val ≤ start + n at limitsA
    change start ≤ j.val + 1 ∧ j.val + 1 ≤ start + n at limitsB
    exact ⟨⟨j.val - start, by omega⟩, Fin.ext (by change start + (j.val - start) = j.val; omega)⟩
  · rintro ⟨k, rfl⟩
    exact chain.visible_cut k

private theorem balance_eq_sum (rays : List Ray) : balance rays = (rays.map Ray.turn).sum := by
  induction rays with
  | nil => rfl
  | cons a rest ih => simp [balance, ih]

/-- If the visible cuts at a covered gap are exactly a ray run,
the drawing check forces that run's compass balance to vanish. -/
theorem RayRun.balance_of_visible_cuts {g : Gap word} {start n : Nat}
    (chain : RayRun word start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (visible : ∀ j, VisibleToGap x height j g ↔ ∃ k : Fin n, chain.cut k = j) :
    balance (List.ofFn chain.rayAt) = 0 := by
  have original := ((check_iff_indexed_balance order injective).mp checked).2 _ covered
  rw [balance_eq_sum, List.map_ofFn, List.sum_ofFn]
  rw [← original]
  classical
  unfold indexedVisibleBalance
  refine Finset.sum_bij (fun k _ => chain.cut k) (fun k _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (visible _).mpr ⟨k,rfl⟩⟩) ?_ ?_ ?_
  · intro a _ b _ eq
    have idx : start + a.val = start + b.val := congrArg Fin.val eq
    exact Fin.ext (Nat.add_left_cancel idx)
  · intro j mem
    obtain ⟨k, eq⟩ := (visible _).mp (Finset.mem_filter.mp mem).2
    exact ⟨k, Finset.mem_univ _, eq⟩
  · intro k _
    change (chain.rayAt k).turn = signedRay (word.get (chain.cut k))
    rw [signedRay, chain.read_ray k]
    rfl


private theorem RunCeiling.balanced {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g) :
    balance (List.ofFn chain.rayAt) = 0 :=
  chain.toRayRun.balance_of_visible_cuts order injective checked covered (fun _ => chain.visible_iff_cut order)

private theorem RayRun.phase {start n : Nat}
    (chain : RayRun word start n) (k : Fin (n + 1)) :
    tunnelPhase first word.get (chain.gap k) =
      (tunnelPhase first word.get (chain.gap 0) ^^ decide (k.val % 2 = 1)) := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    have left : (chain.cut k).castSucc = chain.gap k.castSucc := rfl
    have right : (chain.cut k).succ = chain.gap k.succ := Fin.ext (Nat.add_assoc start k.val 1)
    rw [← right, tunnelPhase_succ, left, ih, chain.cut_is_ray k, Bool.xor_true]
    have different : decide ((k.val + 1) % 2 = 1) = !decide (k.val % 2 = 1) := by
      by_cases odd : k.val % 2 = 1
      · simp [odd, show (k.val + 1) % 2 ≠ 1 by omega]
      · simp [odd, show (k.val + 1) % 2 = 1 by omega]
    change (!(tunnelPhase first word.get (chain.gap 0) ^^ decide (k.val % 2 = 1))) =
      (tunnelPhase first word.get (chain.gap 0) ^^ decide ((k.val + 1) % 2 = 1))
    rw [different]
    cases tunnelPhase first word.get (chain.gap 0) <;> cases decide (k.val % 2 = 1) <;> rfl

private theorem RayRun.direction_eq {start n : Nat}
    (chain : RayRun word start n) (k : Fin n) :
    RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt) k.val =
      ((word.get (chain.cut k) == .north) ^^ tunnelPhase first word.get (chain.cut k).castSucc) := by
  have phase := chain.phase (first := first) k.castSucc
  have left : (chain.cut k).castSucc = chain.gap k.castSucc := rfl
  rw [left, phase]
  unfold RayChain.direction
  rw [List.getElem?_ofFn, dite_eq_left k.isLt]
  have ray := chain.cut_is_ray k
  cases read : word.get (chain.cut k) <;> rw [read] at ray <;>
    simp only [Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals simp only [RayRun.rayAt, read, reduceCtorEq, ↓reduceIte, Option.getD_some]; rfl

private def runWall (initial : Bool) (k : Nat) : Bool :=
  initial ^^ decide (k % 2 = 1)

private theorem RayRun.exists_order_of_exposed_wall_path {start n : Nat} (chain : RayRun word start n)
    (old : PartialWallOrder first word.get (rayRunColumns word start n))
    (initial : Bool)
    (startFree : ∀ k : Fin n, k.val % 2 = 1 →
      let e := link word.get (chain.cut k) (runWall initial k.val)
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (initial, chain.gap 0)))
    (finishFree : ∀ k : Fin n, k.val % 2 = n % 2 →
      let e := link word.get (chain.cut k) (runWall initial k.val)
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (runWall initial n, chain.gap (Fin.last n)))) :
    ∃ order : RayChain.Order n
      (RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt)),
      order.rank 0 = old.coord (initial, chain.gap 0) ∧
      order.rank n = old.coord (runWall initial n, chain.gap (Fin.last n)) := by
  let selected := runWall initial
  let path (k : Nat) : Wall word.length :=
    (selected k, if hk : k ≤ n then chain.gap ⟨k, by omega⟩ else chain.gap 0)
  let rank (k : Nat) := old.coord (path k)
  have atGap (k : Fin (n+1)) : path k.val = (selected k.val, chain.gap k) := by
    have le : k.val ≤ n := by have := k.isLt; omega
    simp [path, le]
  have startPath : path 0 = (initial, chain.gap 0) := by simpa [selected, runWall] using atGap 0
  have finishPath : path n = (runWall initial n, chain.gap (Fin.last n)) :=
    atGap (Fin.last n)
  have flip (k : Nat) : selected (k+1) = (selected k ^^ true) := by
    unfold selected runWall
    by_cases odd : k % 2 = 1
    · cases initial <;> simp [odd, show (k+1)%2 ≠ 1 by omega]
    · cases initial <;> simp [odd, show (k+1)%2 = 1 by omega]
  have reads {k : Nat} (bound : k < n) :
      let j := chain.cut ⟨k, bound⟩
      link word.get j (selected k) = (path k, path (k+1)) := by
    let j := chain.cut ⟨k, bound⟩
    have ray : (word.get j).switchWalls = true := chain.cut_is_ray ⟨k,bound⟩
    have left : j.castSucc = chain.gap ⟨k, by omega⟩ := rfl
    have right : j.succ = chain.gap ⟨k+1, by omega⟩ := Fin.ext (Nat.add_assoc start k 1)
    change link word.get j (selected k) = _
    rw [show path k = _ from atGap ⟨k, by omega⟩, show path (k+1) = _ from atGap ⟨k+1, by omega⟩]
    simp only [link, ray, left, right, flip]
  have retained {k : Nat} (bound : k < n) :
      RetainedCut (rayRunColumns word start n) (chain.cut ⟨k, bound⟩) :=
    ⟨chain.gap_mem ⟨k, by omega⟩, show _ from (chain.gap_mem ⟨k+1, by omega⟩)⟩
  let made : RayChain.Order n
      (RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt)) := by
    refine ⟨rank, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj same
      have inI : (path i).2 ∈ rayRunColumns word start n := by
        rw [show path i = _ from atGap ⟨i, by omega⟩]
        exact chain.gap_mem _
      have inJ : (path j).2 ∈ rayRunColumns word start n := by
        rw [show path j = _ from atGap ⟨j, by omega⟩]
        exact chain.gap_mem _
      have eq := old.distinct (x₁ := path i) (x₂ := path j) inI inJ same
      rw [show path i = _ from atGap ⟨i, by omega⟩, show path j = _ from atGap ⟨j, by omega⟩] at eq
      have proj := congrArg (fun a : Wall word.length => a.2.val) eq
      change start + i = start + j at proj
      omega
    · intro j hj
      rw [chain.direction_eq (first := first) ⟨j, hj⟩]
      have kept := retained hj
      let cut := chain.cut ⟨j, hj⟩
      have kind := chain.cut_is_ray ⟨j, hj⟩
      have step := old.step cut kept
      have low₁ := old.ordered cut.castSucc kept.1
      have low₂ := old.ordered cut.succ kept.2
      have paths := reads hj
      have ranks₁ : rank j = old.coord ((selected j),cut.castSucc) :=
        congrArg (fun e : Wall word.length × Wall word.length => old.coord e.1) paths.symm
      have ranks₂ : rank (j+1) = old.coord (selected j ^^ (word.get cut).switchWalls,cut.succ) :=
        congrArg (fun e : Wall word.length × Wall word.length => old.coord e.2) paths.symm
      change (if (word.get cut == .north) ^^ tunnelPhase first word.get cut.castSucc then
        rank j < rank (j+1) else rank (j+1) < rank j)
      rw [ranks₁, ranks₂]
      generalize word.get cut = color at kind step ⊢
      generalize tunnelPhase first word.get cut.castSucc = face at step ⊢
      generalize selected j = selectedWall at ⊢
      cases selectedWall <;> cases color <;> cases face <;>
        simp [Junction.switchWalls, TunnelStep, coordinateInterval, BelowTunnel] at kind step ⊢ <;> omega
    · intro j k hj hk ne side
      have cuts : chain.cut ⟨j,hj⟩ ≠ chain.cut ⟨k,hk⟩ := by
        intro eq
        have values := congrArg Fin.val eq
        change start + j = start + k at values
        omega
      have parity : (chain.cut ⟨j,hj⟩).val % 2 = (chain.cut ⟨k,hk⟩).val % 2 := by
        change (start+j)%2 = (start+k)%2
        omega
      have nc := old.links _ _ (retained hj) (retained hk) cuts parity (selected j) (selected k)
      simpa only [linkCrosses, reads hj, reads hk, rank] using nc
    · intro j hj side
      have clear := startFree ⟨j,hj⟩ side
      simpa only [show runWall initial j = selected j from rfl, reads hj, startPath, rank] using clear
    · intro j hj side
      have clear := finishFree ⟨j,hj⟩ side
      simpa only [show runWall initial j = selected j from rfl, reads hj, finishPath, rank] using clear
  exact ⟨made, congrArg old.coord startPath, congrArg old.coord finishPath⟩

private theorem RayRun.balance_of_exposed_wall_path {start n : Nat} (chain : RayRun word start n)
    (old : PartialWallOrder first word.get (rayRunColumns word start n))
    (even : n % 2 = 0) (initial : Bool)
    (startFree : ∀ k : Fin n, k.val % 2 = 1 →
      let e := link word.get (chain.cut k) (runWall initial k.val)
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (initial, chain.gap 0)))
    (finishFree : ∀ k : Fin n, k.val % 2 = 0 →
      let e := link word.get (chain.cut k) (runWall initial k.val)
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (initial, chain.gap (Fin.last n)))) :
    balance (List.ofFn chain.rayAt) = 0 := by
  obtain ⟨made, _, _⟩ := chain.exists_order_of_exposed_wall_path old initial startFree (by
    intro k side
    simpa only [runWall, even, Nat.zero_ne_one, decide_false, Bool.xor_false] using
      finishFree k (side.trans even))
  apply RayChain.balance_eq_zero_of_order_of_even_length
  · simpa only [List.length_ofFn] using even
  · simpa only [List.length_ofFn] using made

/-- If both endpoints of a ray run are exposed on their outward folded
sides in a layer order, an even run has zero signed ray balance. -/
theorem RayRun.balance_of_exposed_ends {start n : Nat} (chain : RayRun word start n)
    (old : PartialWallOrder first word.get (rayRunColumns word start n))
    (even : n % 2 = 0)
    (startFree : ∀ a, old.Exposed ((start + 1) % 2) (a, chain.gap 0))
    (finishFree : ∀ a, old.Exposed ((start + n) % 2) (a, chain.gap (Fin.last n))) :
    balance (List.ofFn chain.rayAt) = 0 := by
  have retained (k : Fin n) : RetainedCut (rayRunColumns word start n) (chain.cut k) := by
    have next : (chain.cut k).succ = chain.gap k.succ := Fin.ext (Nat.add_assoc start k.val 1)
    exact ⟨chain.gap_mem k.castSucc, next.symm ▸ chain.gap_mem k.succ⟩
  apply chain.balance_of_exposed_wall_path old even false
  · intro k side
    exact startFree false (chain.cut k) (retained k) (by change (start+k.val)%2 = _; omega) _
  · intro k side
    exact finishFree false (chain.cut k) (retained k) (by change (start+k.val)%2 = _; omega) _

/-- An odd ray run with both end tunnels exposed on their outward folded
sides has disjoint end tunnels. The two wall paths exchange lower and upper
walls, yet their endpoint comparisons must yield the same ray balance. -/
theorem RayRun.disjoint_of_odd_exposed_ends {start n : Nat} (chain : RayRun word start n)
    (old : PartialWallOrder first word.get (rayRunColumns word start n))
    (odd : n % 2 = 1)
    (startFree : ∀ a, old.Exposed ((start + 1) % 2) (a, chain.gap 0))
    (finishFree : ∀ a, old.Exposed ((start + n) % 2) (a, chain.gap (Fin.last n))) :
    BelowTunnel (coordinateInterval old.coord (chain.gap 0))
      (coordinateInterval old.coord (chain.gap (Fin.last n))) ∨
    BelowTunnel (coordinateInterval old.coord (chain.gap (Fin.last n)))
      (coordinateInterval old.coord (chain.gap 0)) := by
  have retained (k : Fin n) : RetainedCut (rayRunColumns word start n) (chain.cut k) := by
    have next : (chain.cut k).succ = chain.gap k.succ := Fin.ext (Nat.add_assoc start k.val 1)
    exact ⟨chain.gap_mem k.castSucc, next.symm ▸ chain.gap_mem k.succ⟩
  have sign {face : Bool} {rays : List Ray} {m : Nat} (length : rays.length = m)
      (oddLength : m % 2 = 1) (order : RayChain.Order m (RayChain.direction face rays)) :
      balance rays = if face ^^ decide (order.rank 0 < order.rank m) then 1 else -1 := by
    subst m
    exact RayChain.balance_eq_endpoint_sign_of_order_of_odd_length oddLength order
  have read (a : Bool) : balance (List.ofFn chain.rayAt) =
      if tunnelPhase first word.get (chain.gap 0) ^^ decide
        (old.coord (a, chain.gap 0) < old.coord (!a, chain.gap (Fin.last n))) then 1 else -1 := by
    obtain ⟨order, startAt, finishAt⟩ := chain.exists_order_of_exposed_wall_path old a
      (fun k side => startFree a (chain.cut k) (retained k) (by change (start+k.val)%2 = _; omega) _)
      (fun k side => finishFree _ (chain.cut k) (retained k) (by change (start+k.val)%2 = _; omega) _)
    rw [sign List.length_ofFn odd order, startAt, finishAt]
    simp only [runWall, odd, decide_true, Bool.xor_true]
  have distinct : chain.gap 0 ≠ chain.gap (Fin.last n) := by
    intro eq
    have same := congrArg Fin.val eq
    change start + 0 = start + n at same
    omega
  have lower := read false
  have upper := read true
  simp only [Bool.not_false, Bool.not_true] at lower upper
  have startOrdered := old.ordered _ (chain.gap_mem 0)
  have finishOrdered := old.ordered _ (chain.gap_mem (Fin.last n))
  rcases old.laminar (chain.gap_mem 0) (chain.gap_mem (Fin.last n)) distinct with
    apart | apart | inside | inside
  · exact Or.inl apart
  · exact Or.inr apart
  all_goals
    simp only [InsideTunnel, coordinateInterval] at inside startOrdered finishOrdered
    have rise : old.coord (false, chain.gap 0) < old.coord (true, chain.gap (Fin.last n)) := by omega
    have fall : ¬ old.coord (true, chain.gap 0) < old.coord (false, chain.gap (Fin.last n)) := by omega
    cases h : tunnelPhase first word.get (chain.gap 0) <;>
      simp [h, rise, fall] at lower upper <;> omega

private theorem RayRun.exposed_ends_of_neighbors {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (starts : 0 < start) (finishes : start + n < word.length)
    (before : ∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+1)%2) (a, ⟨start-1, by omega⟩))
    (after : ∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+n)%2) (a, ⟨start+n+1, by omega⟩)) :
    (∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+1)%2) (a, chain.gap 0)) ∧
    (∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+n)%2) (a, chain.gap (Fin.last n))) := by
  let l : Fin word.length := ⟨start-1, by omega⟩
  let r : Fin word.length := ⟨start+n, finishes⟩
  have leftAbsent : l.castSucc ∉ rayRunColumns word start n := by simp [l]; omega
  have rightAbsent : r.succ ∉ rayRunColumns word start n := by simp [r]
  have leftPort : l.succ = chain.gap 0 := Fin.ext (by change start-1+1 = start+0; omega)
  have rightPort : r.castSucc = chain.gap (Fin.last n) := rfl
  have leftIncident : IncidentCut (rayRunColumns word start n) l.castSucc l :=
    Or.inl ⟨rfl, leftPort.symm ▸ chain.gap_mem 0⟩
  have rightIncident : IncidentCut (rayRunColumns word start n) r.succ r :=
    Or.inr ⟨rfl, rightPort.symm ▸ chain.gap_mem (Fin.last n)⟩
  constructor
  · intro a
    have parity : l.val % 2 = (start+1) % 2 := by change (start-1)%2 = _; omega
    have free := (PartialWallOrder.exposed_iff_across_incident_cut layout leftAbsent leftIncident a).mpr
      (by rw [parity]; exact before _)
    simp only [portColumn, ↓reduceIte] at free
    rw [leftPort, parity] at free
    exact free
  · intro a
    have here : r.castSucc ≠ r.succ := fun eq => Nat.succ_ne_self r.val (congrArg Fin.val eq).symm
    have free := (PartialWallOrder.exposed_iff_across_incident_cut layout rightAbsent rightIncident a).mpr (after _)
    simp only [portColumn, here, ↓reduceIte] at free
    exact rightPort ▸ free

/-- If the walls outside both boundaries of an even ray run are
exposed to its internal links, the run is balanced. Neither
boundary cut needs to be a turn. -/
theorem RayRun.balance_of_exposed_neighbors {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (even : n % 2 = 0) (starts : 0 < start) (finishes : start + n < word.length)
    (before : ∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+1)%2) (a, ⟨start-1, by omega⟩))
    (after : ∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+n)%2) (a, ⟨start+n+1, by omega⟩)) :
    balance (List.ofFn chain.rayAt) = 0 := by
  obtain ⟨startFree, finishFree⟩ := chain.exposed_ends_of_neighbors layout starts finishes before after
  exact chain.balance_of_exposed_ends _ even startFree finishFree

private theorem exposed_neighbors_before_exit {start n : Nat}
    (layout : TunnelWallOrder first word.get)
    (starts : 0 < start) (finishes : start + n < word.length)
    (inside : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start-1, by omega⟩))
    (disjoint : BelowTunnel (wallInterval layout.wallRank ⟨start-1, by omega⟩)
        (wallInterval layout.wallRank ⟨start+n+1, by omega⟩) ∨
      BelowTunnel (wallInterval layout.wallRank ⟨start+n+1, by omega⟩)
        (wallInterval layout.wallRank ⟨start-1, by omega⟩)) :
    (∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+1)%2) (a, ⟨start-1, by omega⟩)) ∧
    (∀ a, (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed
      ((start+n)%2) (a, ⟨start+n+1, by omega⟩)) := by
  let host : Gap word := ⟨start-1, by omega⟩
  let exit : Gap word := ⟨start+n+1, by omega⟩
  have bounds (p : Gap word) (pm : p ∈ rayRunColumns word start n) (a : Bool) :
      (layout.wallRank (false, host)).val < (layout.wallRank (a,p)).val ∧
      (layout.wallRank (a,p)).val < (layout.wallRank (true,host)).val := by
    have container := inside p pm
    have ordered := layout.ordered p
    change InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host) at container
    change (layout.wallRank (false,p)).val < (layout.wallRank (true,p)).val at ordered
    cases a <;> simp only [InsideTunnel, wallInterval] at container ⊢ <;> omega
  constructor
  · intro a j kept _ b
    have lo := bounds j.castSucc kept.1 b
    have hi := bounds j.succ kept.2 (b ^^ (word.get j).switchWalls)
    change ¬ BetweenWalls (layout.wallRank (b,j.castSucc)).val
      (layout.wallRank (b ^^ (word.get j).switchWalls, j.succ)).val (layout.wallRank (a,host)).val
    cases a <;> simp only [BetweenWalls] <;> omega
  · intro a j kept _ b
    have lo := bounds j.castSucc kept.1 b
    have hi := bounds j.succ kept.2 (b ^^ (word.get j).switchWalls)
    have outside := layout.ordered exit
    change (layout.wallRank (false,exit)).val < (layout.wallRank (true,exit)).val at outside
    change BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank exit) ∨
      BelowTunnel (wallInterval layout.wallRank exit) (wallInterval layout.wallRank host) at disjoint
    change ¬ BetweenWalls (layout.wallRank (b,j.castSucc)).val
      (layout.wallRank (b ^^ (word.get j).switchWalls, j.succ)).val (layout.wallRank (a,exit)).val
    cases a <;> simp only [BelowTunnel, wallInterval, BetweenWalls] at disjoint ⊢ <;> omega

/-- If the entire run lies within the start tunnel and the exit goes
to a disjoint tunnel, both outside walls miss every retained link.
An even run in this configuration must be balanced. -/
theorem RayRun.balance_before_exit {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (even : n % 2 = 0) (starts : 0 < start) (finishes : start + n < word.length)
    (inside : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start-1, by omega⟩))
    (disjoint : BelowTunnel (wallInterval layout.wallRank ⟨start-1, by omega⟩)
        (wallInterval layout.wallRank ⟨start+n+1, by omega⟩) ∨
      BelowTunnel (wallInterval layout.wallRank ⟨start+n+1, by omega⟩)
        (wallInterval layout.wallRank ⟨start-1, by omega⟩)) :
    balance (List.ofFn chain.rayAt) = 0 := by
  obtain ⟨before, after⟩ := exposed_neighbors_before_exit layout starts finishes inside disjoint
  exact chain.balance_of_exposed_neighbors layout even starts finishes before after

/-- Before a ray first leaves the outer tunnel of a descent, the
intervening run has even length and zero signed balance. -/
theorem RayRun.balance_of_first_ray_exit {j k : Fin word.length} {n : Nat}
    (chain : RayRun word (j.val+1) n) (layout : TunnelWallOrder first word.get)
    (endAt : k.val = j.val+1+n)
    (descent : word.get j = .east) (exitRay : (word.get k).switchWalls = true)
    (held : ∀ p ∈ rayRunColumns word (j.val+1) n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank j.castSucc))
    (exits : ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank j.castSucc)) :
    n % 2 = 0 ∧ balance (List.ofFn chain.rayAt) = 0 := by
  let intervals := wallInterval layout.wallRank
  have different : j ≠ k := by
    intro eq
    have same := congrArg Fin.val eq
    omega
  have firstGap : chain.gap 0 = j.succ := rfl
  have lastGap : chain.gap (Fin.last n) = k.castSucc := Fin.ext endAt.symm
  have lastHeld : InsideTunnel (intervals k.castSucc) (intervals j.castSucc) :=
    held _ (lastGap ▸ chain.gap_mem (Fin.last n))
  have distinct : j.castSucc ≠ k.succ := by
    intro eq
    have values := congrArg Fin.val eq
    change j.val = k.val+1 at values
    omega
  have separated : BelowTunnel (intervals k.castSucc) (intervals k.succ) ∨
      BelowTunnel (intervals k.succ) (intervals k.castSucc) := by
    have apart := layout.disjoint_ray_columns k exitRay
    cases side : goingRight word k.val
    · simpa [leftTunnelColumn,rightTunnelColumn,side,intervals,or_comm] using apart
    · simpa [leftTunnelColumn,rightTunnelColumn,side,intervals] using apart
  have lastOrdered : (intervals k.castSucc).1 < (intervals k.castSucc).2 := layout.ordered _
  have firstOrdered : (intervals j.succ).1 < (intervals j.succ).2 := layout.ordered _
  have exitOrdered : (intervals k.succ).1 < (intervals k.succ).2 := layout.ordered _
  have apart : BelowTunnel (intervals j.castSucc) (intervals k.succ) ∨
      BelowTunnel (intervals k.succ) (intervals j.castSucc) := by
    rcases layout.laminar distinct with low | high | encloses | enclosed
    · exact Or.inl low
    · exact Or.inr high
    · change InsideTunnel (intervals j.castSucc) (intervals k.succ) at encloses
      simp only [InsideTunnel,BelowTunnel] at encloses lastHeld separated
      rcases separated with low | high <;> omega
    · exact False.elim (exits enclosed)
  have starts : 0 < j.val+1 := by omega
  have finishes : j.val+1+n < word.length := endAt ▸ k.isLt
  have host : (⟨j.val+1-1,by omega⟩ : Gap word) = j.castSucc := Fin.ext (by simp)
  have finish : (⟨j.val+1+n+1,by omega⟩ : Gap word) = k.succ := Fin.ext (by simp [endAt])
  have interior : ∀ p ∈ rayRunColumns word (j.val+1) n,
      InsideTunnel (intervals p) (intervals ⟨j.val+1-1,by omega⟩) :=
    fun p pm => host.symm ▸ held p pm
  have outside :
      BelowTunnel (intervals ⟨j.val+1-1,by omega⟩) (intervals ⟨j.val+1+n+1,by omega⟩) ∨
      BelowTunnel (intervals ⟨j.val+1+n+1,by omega⟩) (intervals ⟨j.val+1-1,by omega⟩) :=
    host.symm ▸ finish.symm ▸ apart
  have even : n % 2 = 0 := by
    by_contra odd
    have sameSide : j.val % 2 = k.val % 2 := by omega
    have isTurn : (word.get j).switchWalls = false := by rw [descent]; rfl
    have regions := TunnelForest.turn_ray_regions layout different sameSide isTurn exitRay
    simp only [turnInner,turnOuter,descent,ite_true] at regions
    have nested : InsideTunnel (intervals k.castSucc) (intervals j.succ) := by
      rcases regions with direct | inside
      · exact direct.1.resolve_left (fun no => no lastHeld)
      · exact False.elim (exits inside.2.1)
    obtain ⟨before,after⟩ := exposed_neighbors_before_exit layout starts finishes interior outside
    obtain ⟨startFree,finishFree⟩ := chain.exposed_ends_of_neighbors layout starts finishes before after
    have ends := chain.disjoint_of_odd_exposed_ends _ (by omega) startFree finishFree
    change BelowTunnel (intervals (chain.gap 0)) (intervals (chain.gap (Fin.last n))) ∨
      BelowTunnel (intervals (chain.gap (Fin.last n))) (intervals (chain.gap 0)) at ends
    rw [firstGap,lastGap] at ends
    simp only [InsideTunnel,BelowTunnel] at nested ends
    rcases ends with low | high <;> omega
  exact ⟨even,chain.balance_before_exit layout even starts finishes interior outside⟩

/-- A ray that enters the outer tunnel of a later ascent begins a
balanced run if all intervening tunnels stay inside that outer tunnel. -/
theorem RayRun.balance_of_last_ray_entry {j k : Fin word.length} {n : Nat}
    (chain : RayRun word (j.val+1) n) (layout : TunnelWallOrder first word.get)
    (endAt : k.val = j.val+1+n)
    (entryRay : (word.get j).switchWalls = true) (ascent : word.get k = .west)
    (held : ∀ p ∈ rayRunColumns word (j.val+1) n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank k.succ))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank k.succ)) :
    n % 2 = 0 ∧ balance (List.ofFn chain.rayAt) = 0 := by
  let intervals := wallInterval layout.wallRank
  have different : j ≠ k := by intro eq; have := congrArg Fin.val eq; omega
  have firstGap : chain.gap 0 = j.succ := rfl
  have lastGap : chain.gap (Fin.last n) = k.castSucc := Fin.ext endAt.symm
  have firstHeld : InsideTunnel (intervals j.succ) (intervals k.succ) :=
    held _ (firstGap ▸ chain.gap_mem 0)
  have distinct : j.castSucc ≠ k.succ := by
    intro eq
    have values := congrArg Fin.val eq
    change j.val = k.val+1 at values
    omega
  have separated : BelowTunnel (intervals j.castSucc) (intervals j.succ) ∨
      BelowTunnel (intervals j.succ) (intervals j.castSucc) := by
    have apart := layout.disjoint_ray_columns j entryRay
    cases side : goingRight word j.val
    · simpa [leftTunnelColumn,rightTunnelColumn,side,intervals,or_comm] using apart
    · simpa [leftTunnelColumn,rightTunnelColumn,side,intervals] using apart
  have firstOrdered : (intervals j.succ).1 < (intervals j.succ).2 := layout.ordered _
  have lastOrdered : (intervals k.castSucc).1 < (intervals k.castSucc).2 := layout.ordered _
  have outsideOrdered : (intervals j.castSucc).1 < (intervals j.castSucc).2 := layout.ordered _
  have apart : BelowTunnel (intervals j.castSucc) (intervals k.succ) ∨
      BelowTunnel (intervals k.succ) (intervals j.castSucc) := by
    rcases layout.laminar distinct with low | high | encloses | enclosed
    · exact Or.inl low
    · exact Or.inr high
    · exact (outside encloses).elim
    · change InsideTunnel (intervals k.succ) (intervals j.castSucc) at enclosed
      simp only [InsideTunnel,BelowTunnel] at enclosed firstHeld separated
      rcases separated with low | high <;> omega
  let kept := rayRunColumns word (j.val+1) n
  let order := PartialWallOrder.restrict layout kept
  have inside {p : Gap word} (pm : p ∈ kept) (a : Bool) :
      (intervals k.succ).1 < order.coord (a,p) ∧ order.coord (a,p) < (intervals k.succ).2 := by
    have band := held p pm
    have well := layout.ordered p
    change (intervals p).1 < (intervals p).2 at well
    change InsideTunnel (intervals p) (intervals k.succ) at band
    cases a <;> simp only [intervals,wallInterval,order,PartialWallOrder.restrict,InsideTunnel] at band well ⊢ <;> omega
  have prePort (a : Bool) (side : Nat) : order.Exposed side (a,j.castSucc) := by
    intro u keptCut _ b
    have lo := inside keptCut.1 b
    have hi := inside keptCut.2 (b ^^ (word.get u).switchWalls)
    change ¬ BetweenWalls (order.coord (b,u.castSucc))
      (order.coord (b ^^ (word.get u).switchWalls,u.succ)) (layout.wallRank (a,j.castSucc)).val
    rcases apart with low | high
    · have below : (layout.wallRank (a,j.castSucc)).val < (intervals k.succ).1 := by
        cases a
        · exact (layout.ordered j.castSucc).trans low
        · exact low
      rintro (⟨cross,_⟩ | ⟨cross,_⟩)
      · exact (below.trans lo.1).not_gt cross
      · exact (below.trans hi.1).not_gt cross
    · have above : (intervals k.succ).2 < (layout.wallRank (a,j.castSucc)).val := by
        cases a
        · exact high
        · exact high.trans (layout.ordered j.castSucc)
      rintro (⟨_,cross⟩ | ⟨_,cross⟩)
      · exact (hi.2.trans above).not_gt cross
      · exact (lo.2.trans above).not_gt cross
  have postPort (a : Bool) (side : Nat) : order.Exposed side (a,k.succ) := by
    intro u keptCut _ b
    have lo := inside keptCut.1 b
    have hi := inside keptCut.2 (b ^^ (word.get u).switchWalls)
    change ¬ BetweenWalls (order.coord (b,u.castSucc))
      (order.coord (b ^^ (word.get u).switchWalls,u.succ)) (layout.wallRank (a,k.succ)).val
    cases a
    · rintro (⟨cross,_⟩ | ⟨cross,_⟩)
      · exact lo.1.not_gt cross
      · exact hi.1.not_gt cross
    · rintro (⟨_,cross⟩ | ⟨_,cross⟩)
      · exact hi.2.not_gt cross
      · exact lo.2.not_gt cross
  have starts : 0 < j.val+1 := by omega
  have finishes : j.val+1+n < word.length := endAt ▸ k.isLt
  have before : (⟨j.val+1-1,by omega⟩ : Gap word) = j.castSucc := Fin.ext (by simp)
  have after : (⟨j.val+1+n+1,by omega⟩ : Gap word) = k.succ := Fin.ext (by simp [endAt])
  obtain ⟨startFree,finishFree⟩ := chain.exposed_ends_of_neighbors layout starts finishes
    (fun a => before.symm ▸ prePort a _) (fun a => after.symm ▸ postPort a _)
  have even : n % 2 = 0 := by
    by_contra odd
    have side : k.val % 2 = j.val % 2 := by omega
    have turn : (word.get k).switchWalls = false := by rw [ascent]; rfl
    have westNE : Junction.west ≠ .east := by decide
    have bands := TunnelForest.turn_ray_regions layout different.symm side turn entryRay
    simp only [turnInner,turnOuter,ascent,westNE,ite_false] at bands
    have nested : InsideTunnel (intervals j.succ) (intervals k.castSucc) := by
      rcases bands with direct | band
      · exact direct.2.resolve_left (fun no => no firstHeld)
      · exact (outside band.1).elim
    have ends := chain.disjoint_of_odd_exposed_ends _ (by omega) startFree finishFree
    change BelowTunnel (intervals (chain.gap 0)) (intervals (chain.gap (Fin.last n))) ∨
      BelowTunnel (intervals (chain.gap (Fin.last n))) (intervals (chain.gap 0)) at ends
    rw [firstGap,lastGap] at ends
    simp only [InsideTunnel,BelowTunnel] at nested ends
    rcases ends with low | high <;> omega
  exact ⟨even,chain.balance_of_exposed_ends _ even startFree finishFree⟩

/-- Before a middle run exits the outer tunnel of a descent through
a ray on the side of the preceding outer ray, its interior rays
balance. The exiting ray agrees in label with that outer ray. -/
theorem RayRun.balance_and_match_of_same_side_exit {j k : Fin word.length} {n : Nat}
    (chain : RayRun word (j.val+2) n) (layout : TunnelWallOrder first word.get)
    (endAt : k.val = j.val+2+n) (side : j.val % 2 = k.val % 2)
    (leftRay : (word.get j).switchWalls = true) (exitRay : (word.get k).switchWalls = true)
    (descent : word.get ⟨j.val+1, by have := k.isLt; omega⟩ = .east)
    (held : ∀ p ∈ rayRunColumns word (j.val+2) n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank j.succ))
    (exits : ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank j.succ)) :
    balance (List.ofFn chain.rayAt) = 0 ∧ word.get k = word.get j := by
  let intervals := wallInterval layout.wallRank
  have even : n % 2 = 0 := by omega
  have lastGap : chain.gap (Fin.last n) = k.castSucc := Fin.ext endAt.symm
  have startInside : InsideTunnel (intervals k.castSucc) (intervals j.succ) :=
    held _ (lastGap ▸ chain.gap_mem (Fin.last n))
  have distinct : j ≠ k := fun eq => by have := congrArg Fin.val eq; omega
  have sameBand := ray_interiors_iff_of_noncrossing distinct side leftRay layout.ordered layout.laminar
    (layout.step j) (layout.links j k distinct side)
  have other : InsideTunnel (intervals k.succ) (intervals j.castSucc) :=
    ((sameBand.mp (Or.inr startInside)).resolve_right exits)
  have stepLeft := layout.step j
  have stepExit := layout.step k
  have apart : BelowTunnel (intervals j.succ) (intervals k.succ) ∨
      BelowTunnel (intervals k.succ) (intervals j.succ) := by
    change TunnelStep _ _ (intervals j.castSucc) (intervals j.succ) at stepLeft
    cases c : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
      simp only [c, phase, Junction.switchWalls, TunnelStep, Bool.false_eq_true, ↓reduceIte] at leftRay stepLeft <;>
      simp only [BelowTunnel, InsideTunnel] at stepLeft other ⊢ <;> omega
  have startBound : 0 < j.val + 2 := by omega
  have finishBound : j.val + 2 + n < word.length := endAt ▸ k.isLt
  have host : (⟨j.val+2-1, by omega⟩ : Gap word) = j.succ := Fin.ext (by simp)
  have finish : (⟨j.val+2+n+1, by omega⟩ : Gap word) = k.succ := Fin.ext (by simp [endAt])
  refine ⟨chain.balance_before_exit layout even startBound finishBound (fun p pm => host.symm ▸ held p pm)
    (host.symm ▸ finish.symm ▸ apart), ?_⟩
  let d : Fin word.length := ⟨j.val+1, by have := k.isLt; omega⟩
  have startGap : d.succ = chain.gap 0 := rfl
  have before : d.castSucc = j.succ := rfl
  have firstPhase : tunnelPhase first word.get (chain.gap 0) = !tunnelPhase first word.get j.castSucc := by
    rw [← startGap, tunnelPhase_succ, before, tunnelPhase_succ, leftRay]
    rw [show word.get d = .east from descent]
    simp [Junction.switchWalls]
  have endPhase := chain.phase (first := first) (Fin.last n)
  rw [lastGap, firstPhase] at endPhase
  change tunnelPhase first word.get k.castSucc = (!tunnelPhase first word.get j.castSucc ^^ decide (n % 2 = 1)) at endPhase
  have phaseOpp : tunnelPhase first word.get k.castSucc = !tunnelPhase first word.get j.castSucc := by
    simpa [even] using endPhase
  rw [phaseOpp] at stepExit
  have startOrdered := layout.ordered k.castSucc
  have finishOrdered := layout.ordered k.succ
  change (intervals k.castSucc).1 < (intervals k.castSucc).2 at startOrdered
  change (intervals k.succ).1 < (intervals k.succ).2 at finishOrdered
  dsimp only [intervals] at startOrdered finishOrdered
  cases a : word.get j <;> cases b : word.get k <;> cases phase : tunnelPhase first word.get j.castSucc <;>
    simp only [a, b, phase, Junction.switchWalls, TunnelStep, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      ↓reduceIte] at leftRay exitRay stepLeft stepExit ⊢ <;>
    simp only [intervals, BelowTunnel, InsideTunnel] at stepLeft stepExit startInside other <;> omega

/-- The first ray exiting the outer tunnel of an east turn is on the same
folded side as the preceding outer ray. Its label agrees with that ray,
and the middle prefix before it has zero signed balance. -/
theorem RayRun.balance_and_match_of_first_exit {j k : Fin word.length} {n : Nat}
    (chain : RayRun word (j.val+2) n) (layout : TunnelWallOrder first word.get)
    (endAt : k.val = j.val+2+n)
    (leftRay : (word.get j).switchWalls = true) (exitRay : (word.get k).switchWalls = true)
    (descent : word.get ⟨j.val+1, by have := k.isLt; omega⟩ = .east)
    (held : ∀ p ∈ rayRunColumns word (j.val+2) n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank j.succ))
    (exits : ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank j.succ)) :
    j.val % 2 = k.val % 2 ∧ balance (List.ofFn chain.rayAt) = 0 ∧ word.get k = word.get j := by
  let d : Fin word.length := ⟨j.val+1, by have := k.isLt; omega⟩
  have firstExit := RayRun.balance_of_first_ray_exit (j := d) (n := n) chain layout endAt descent exitRay held exits
  have side : j.val % 2 = k.val % 2 := by have := firstExit.1; omega
  exact ⟨side, chain.balance_and_match_of_same_side_exit layout endAt side leftRay exitRay descent held exits⟩

/-- If an even ray run stays on one side of its starting tunnel,
a following ray returning to the band of that starting tunnel
can only follow a balanced run. -/
theorem RayRun.balance_of_return_to_start {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get) (above : Bool)
    (even : n % 2 = 0) {k : Fin word.length} (exitAt : k.val = start+n)
    (exitRay : (word.get k).switchWalls = true)
    (stays : ∀ p ∈ rayRunColumns word start n, p ≠ chain.gap 0 →
      if above then BelowTunnel (wallInterval layout.wallRank (chain.gap 0)) (wallInterval layout.wallRank p)
      else BelowTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (chain.gap 0)))
    (returns : ¬ (if above then BelowTunnel (wallInterval layout.wallRank (chain.gap 0))
        (wallInterval layout.wallRank k.succ) else BelowTunnel (wallInterval layout.wallRank k.succ)
        (wallInterval layout.wallRank (chain.gap 0)))) :
    balance (List.ofFn chain.rayAt) = 0 := by
  let old := PartialWallOrder.restrict layout (rayRunColumns word start n)
  let firstWall := (above, chain.gap 0)
  let returned := (!above, k.succ)
  have lastGap : chain.gap (Fin.last n) = k.castSucc := Fin.ext exitAt.symm
  have startRank (p : Gap word) (pm : p ∈ rayRunColumns word start n) (ne : p ≠ chain.gap 0) (a : Bool) :
      if above then old.coord firstWall < old.coord (a,p)
      else old.coord (a,p) < old.coord firstWall := by
    have h := stays p pm ne
    have well := layout.ordered p
    change (layout.wallRank (false,p)).val < (layout.wallRank (true,p)).val at well
    cases a <;> cases dir : above <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, BelowTunnel, wallInterval, old,
        PartialWallOrder.restrict, firstWall] at h ⊢ <;> omega
  have pastStart : if above then old.coord returned < old.coord firstWall
      else old.coord firstWall < old.coord returned := by
    have ne : returned ≠ firstWall := by
      intro eq
      have sizes := congrArg (fun x : Wall word.length => x.2.val) eq
      change k.val+1 = start at sizes
      omega
    have different : old.coord returned ≠ old.coord firstWall :=
      fun same => ne (layout.distinct (Fin.ext same))
    cases dir : above <;>
      simp only [dir, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, BelowTunnel,
        wallInterval, old, PartialWallOrder.restrict, returned, firstWall] at returns different ⊢ <;> omega
  have leftGap (j : Fin n) : (chain.cut j).castSucc = chain.gap j.castSucc := rfl
  have rightGap (j : Fin n) : (chain.cut j).succ = chain.gap j.succ :=
    Fin.ext (Nat.add_assoc start j.val 1)
  have leftAway (j : Fin n) (pos : 0 < j.val) : (chain.cut j).castSucc ≠ chain.gap 0 := by
    intro eq
    have read := congrArg Fin.val eq
    change start+j.val = start+0 at read
    omega
  have rightAway (j : Fin n) : (chain.cut j).succ ≠ chain.gap 0 := by
    intro eq
    have read := congrArg Fin.val eq
    change start+j.val+1 = start+0 at read
    omega
  apply chain.balance_of_exposed_wall_path old even above
  · intro j odd
    have l := startRank _ ((leftGap j).symm ▸ chain.gap_mem j.castSucc)
      (leftAway j (by omega)) (runWall above j.val)
    have r := startRank _ ((rightGap j).symm ▸ chain.gap_mem j.succ)
      (rightAway j) (runWall above j.val ^^ (word.get (chain.cut j)).switchWalls)
    change ¬ BetweenWalls (old.coord (runWall above j.val,(chain.cut j).castSucc))
      (old.coord (runWall above j.val ^^ (word.get (chain.cut j)).switchWalls,(chain.cut j).succ)) (old.coord firstWall)
    cases dir : above <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, BetweenWalls] at l r ⊢ <;> omega
  · intro j je
    let u := chain.cut j
    have ne : u ≠ k := by
      intro eq
      have read := congrArg Fin.val eq
      change start+j.val = k.val at read
      have := j.isLt
      omega
    have side : u.val % 2 = k.val % 2 := by change (start+j.val)%2 = k.val%2; omega
    have selected : runWall above j.val = above := by simp [runWall, je]
    have notWithin : ¬ BetweenWalls (old.coord (above,u.castSucc))
        (old.coord (above ^^ (word.get u).switchWalls,u.succ)) (old.coord returned) := by
      have right := startRank u.succ ((rightGap j).symm ▸ chain.gap_mem j.succ)
        (rightAway j) (above ^^ (word.get u).switchWalls)
      by_cases init : u.castSucc = chain.gap 0
      · rw [init]
        change ¬ BetweenWalls (old.coord firstWall) _ _
        cases dir : above <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, BetweenWalls] at pastStart right ⊢ <;> omega
      · have left := startRank u.castSucc ((leftGap j).symm ▸ chain.gap_mem j.castSucc) init above
        cases dir : above <;> simp only [dir, Bool.false_eq_true, ↓reduceIte, BetweenWalls] at pastStart left right ⊢ <;> omega
    have transfer := layout.link_endpoints_between_iff ne side above above
    have flipped : (above ^^ (word.get k).switchWalls) = !above := by rw [exitRay, Bool.xor_true]
    rw [flipped] at transfer
    change ¬ BetweenWalls (old.coord (runWall above j.val,u.castSucc))
      (old.coord (runWall above j.val ^^ (word.get u).switchWalls,u.succ)) (old.coord (above,chain.gap (Fin.last n)))
    rw [selected, lastGap]
    exact fun between => notWithin (transfer.mp between)

/-- An outer tunnel enclosing the entire run exposes its joining
walls on the folded side of the incident turn. -/
private theorem exposed_of_enclosing_turn_for_run {start n : Nat}
    (layout : TunnelWallOrder first word.get)
    {g : Gap word} (absent : g ∉ rayRunColumns word start n)
    (turns : EnclosingTurns (rayRunColumns word start n) g word.get)
    (inside : ∀ p ∈ rayRunColumns word start n, InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank g))
    {j : Fin word.length} (joins : IncidentCut (rayRunColumns word start n) g j) (a : Bool) :
    (PartialWallOrder.restrict layout (rayRunColumns word start n)).Exposed (j.val % 2)
      (a, portColumn g j) := by
  let old := PartialWallOrder.restrict layout (rayRunColumns word start n)
  let extension := PartialWallOrder.restrict layout (insert g (rayRunColumns word start n))
  have valid : SameComparisons (rayRunColumns word start n) extension.coord old.coord ∧
      ∀ p ∈ rayRunColumns word start n, InsideTunnel (coordinateInterval extension.coord p)
        (coordinateInterval extension.coord g) := ⟨fun _ _ => Iff.rfl, inside⟩
  intro k kept same b
  exact (outermost_extension_iff_exposed old absent turns).mp ⟨extension, valid⟩ j k joins kept same.symm a b

private theorem RayRun.exposed_ends_of_enclosing_turns {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (starts : 0 < start) (finishes : start + n < word.length)
    (east : word.get ⟨start-1, by omega⟩ = .east) (west : word.get ⟨start+n, finishes⟩ = .west)
    (insideLeft : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start-1, by omega⟩))
    (insideRight : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start+n+1, by omega⟩)) :
    let old := PartialWallOrder.restrict layout (rayRunColumns word start n)
    (∀ a, old.Exposed ((start+1)%2) (a,chain.gap 0)) ∧
      (∀ a, old.Exposed ((start+n)%2) (a,chain.gap (Fin.last n))) := by
  let l : Fin word.length := ⟨start-1, by omega⟩
  let r : Fin word.length := ⟨start+n, finishes⟩
  have leftAbsent : l.castSucc ∉ rayRunColumns word start n := by
    simp [l]
    omega
  have rightAbsent : r.succ ∉ rayRunColumns word start n := by simp [r]
  have leftPort : l.succ = chain.gap 0 := Fin.ext (by change start-1+1 = start+0; omega)
  have rightPort : r.castSucc = chain.gap (Fin.last n) := rfl
  have first : IncidentCut (rayRunColumns word start n) l.castSucc l :=
    Or.inl ⟨rfl, leftPort.symm ▸ chain.gap_mem 0⟩
  have last : IncidentCut (rayRunColumns word start n) r.succ r :=
    Or.inr ⟨rfl, rightPort.symm ▸ chain.gap_mem (Fin.last n)⟩
  have leftTurns : EnclosingTurns (rayRunColumns word start n) l.castSucc word.get := by
    intro j incident
    rcases incident with ⟨same, _⟩ | ⟨same, here⟩
    · have eq := Fin.castSucc_injective _ same
      subst j
      simpa only [↓reduceIte] using east
    · have h := mem_rayRunColumns.mp here
      have eq := congrArg Fin.val same
      change j.val + 1 = start-1 at eq
      change start ≤ j.val ∧ j.val ≤ start+n at h
      omega
  have rightTurns : EnclosingTurns (rayRunColumns word start n) r.succ word.get := by
    intro j incident
    rcases incident with ⟨same, here⟩ | ⟨same, _⟩
    · have h := mem_rayRunColumns.mp here
      have eq := congrArg Fin.val same
      change j.val = start+n+1 at eq
      change start ≤ j.val+1 ∧ j.val+1 ≤ start+n at h
      omega
    · have eq := Fin.succ_injective _ same
      subst j
      simpa only [show r.castSucc ≠ r.succ from fun eq => Nat.succ_ne_self r.val (congrArg Fin.val eq).symm,
        ↓reduceIte] using west
  constructor
  · intro a
    have parity : l.val % 2 = (start+1) % 2 := by change (start-1)%2 = _; omega
    simpa only [parity, portColumn, ↓reduceIte, leftPort] using
      exposed_of_enclosing_turn_for_run layout leftAbsent leftTurns insideLeft first a
  · intro a
    have ne : r.castSucc ≠ r.succ := fun eq => Nat.succ_ne_self r.val (congrArg Fin.val eq).symm
    have exposed := exposed_of_enclosing_turn_for_run layout rightAbsent rightTurns insideRight last a
    simp only [portColumn, ne, ↓reduceIte] at exposed
    exact rightPort ▸ exposed

/-- An even ray run between two enclosing turns has zero signed balance. -/
theorem RayRun.balance_of_enclosing_turns {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (even : n % 2 = 0) (starts : 0 < start) (finishes : start + n < word.length)
    (east : word.get ⟨start-1, by omega⟩ = .east) (west : word.get ⟨start+n, finishes⟩ = .west)
    (insideLeft : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start-1, by omega⟩))
    (insideRight : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start+n+1, by omega⟩)) :
    balance (List.ofFn chain.rayAt) = 0 := by
  obtain ⟨left,right⟩ := chain.exposed_ends_of_enclosing_turns layout starts finishes east west insideLeft insideRight
  exact chain.balance_of_exposed_ends _ even left right

/-- If the two enclosing turns of a ray run are nested, the run must
have even length and zero signed balance. -/
theorem RayRun.balance_of_nested_enclosing_turns {start n : Nat}
    (chain : RayRun word start n) (layout : TunnelWallOrder first word.get)
    (starts : 0 < start) (finishes : start+n < word.length)
    (east : word.get ⟨start-1, by omega⟩ = .east) (west : word.get ⟨start+n, finishes⟩ = .west)
    (inside : ∀ p ∈ rayRunColumns word start n,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank ⟨start+n+1, by omega⟩))
    (nested : InsideTunnel (wallInterval layout.wallRank ⟨start+n+1, by omega⟩)
      (wallInterval layout.wallRank ⟨start-1, by omega⟩)) :
    n % 2 = 0 ∧ balance (List.ofFn chain.rayAt) = 0 := by
  let t := wallInterval layout.wallRank
  let l : Fin word.length := ⟨start-1, by omega⟩
  let r : Fin word.length := ⟨start+n, finishes⟩
  have leftAt : l.succ = chain.gap 0 := Fin.ext (by dsimp [l,RayRun.gap]; omega)
  have insideLeft (p : Gap word) (mem : p ∈ rayRunColumns word start n) :
      InsideTunnel (t p) (t l.castSucc) := ⟨nested.1.trans (inside p mem).1,(inside p mem).2.trans nested.2⟩
  obtain ⟨freeL,freeR⟩ := chain.exposed_ends_of_enclosing_turns layout starts finishes east west insideLeft inside
  have even : n % 2 = 0 := by
    by_contra odd
    have same : l.val % 2 = r.val % 2 := by dsimp [l,r]; omega
    have separate : l ≠ r := by intro eq; have := congrArg Fin.val eq; dsimp [l,r] at this; omega
    have lTurn : (word.get l).switchWalls = false := by rw [east]; rfl
    have rTurn : (word.get r).switchWalls = false := by rw [west]; rfl
    have fromLeft : InsideTunnel (t l.succ) (t r.succ) := inside l.succ (leftAt.symm ▸ chain.gap_mem 0)
    have westKind : word.get r = .west := west
    have eastKind : word.get l = .east := east
    have westNotEast : Junction.west ≠ .east := by decide
    have smaller := layout.same_side_turns_force_inside separate same lTurn rTurn
    simp only [turnOuter,turnInner,eastKind,westKind,westNotEast,ite_true,ite_false] at smaller
    have contained : InsideTunnel (t (chain.gap 0)) (t (chain.gap (Fin.last n))) :=
      leftAt ▸ smaller nested fromLeft
    have apart := chain.disjoint_of_odd_exposed_ends _ (by omega) freeL freeR
    change BelowTunnel (t (chain.gap 0)) (t (chain.gap (Fin.last n))) ∨
      BelowTunnel (t (chain.gap (Fin.last n))) (t (chain.gap 0)) at apart
    have ordered := layout.ordered (chain.gap 0)
    change (t (chain.gap 0)).1 < (t (chain.gap 0)).2 at ordered
    simp only [InsideTunnel,BelowTunnel] at contained apart
    rcases apart with lower | higher <;> omega
  exact ⟨even,chain.balance_of_exposed_ends _ even freeL freeR⟩

private theorem ray_step_of_comparison {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {a b : Nat × Nat}
    (along : if (word.get j == .north) ^^ tunnelPhase first word.get j.castSucc then
      BelowTunnel a b else BelowTunnel b a) :
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) a b := by
  cases letter : word.get j <;> simp only [letter, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals cases phase : tunnelPhase first word.get j.castSucc <;>
    rw [letter, phase] at along <;> simpa [TunnelStep, phase] using along

private theorem scaled_between_iff {a b p u v w : Nat}
    (uBound : u ≤ 1) (vBound : v ≤ 1) (wBound : w ≤ 1) (pa : p ≠ a) (pb : p ≠ b) :
    BetweenWalls (2 * a + u) (2 * b + v) (2 * p + w) ↔ BetweenWalls a b p := by
  unfold BetweenWalls
  omega

private theorem scaled_noncrossing {a b p q u v w z : Nat}
    (uBound : u ≤ 1) (vBound : v ≤ 1) (wBound : w ≤ 1) (zBound : z ≤ 1)
    (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (noncrossing : ¬ Alternates a b p q) :
    ¬ Alternates (2 * a + u) (2 * b + v) (2 * p + w) (2 * q + z) := by
  have same := (not_alternates_iff_between_walls ap aq bp bq).mp noncrossing
  have left := scaled_between_iff uBound vBound wBound ap.symm bp.symm
  have right := scaled_between_iff uBound vBound zBound aq.symm bq.symm
  unfold Alternates
  unfold BetweenWalls at same left right
  omega

private theorem endpoint_cut_position {start n : Nat} {p : Gap word} {j : Fin word.length}
    (mem : p ∈ rayRunColumns word start n) (incident : p = j.castSucc ∨ p = j.succ)
    (outside : ¬ RetainedCut (rayRunColumns word start n) j) :
    (p.val = start ∧ j.val + 1 = start) ∨ (p.val = start + n ∧ j.val = start + n) := by
  rw [mem_rayRunColumns] at mem
  simp only [RetainedCut, mem_rayRunColumns, Fin.val_castSucc, Fin.val_succ] at outside
  rcases incident with rfl | rfl <;> simp only [Fin.val_castSucc, Fin.val_succ] at mem ⊢ <;> omega


/-- A terminal run has at most one cut leaving it. -/
theorem RayRun.eq_of_leaving_cuts {start n : Nat} (_chain : RayRun word start n)
    (terminal : start = 0 ∨ start + n = word.length)
    {j k : Fin word.length} {p q : Gap word}
    (pm : p ∈ rayRunColumns word start n) (qm : q ∈ rayRunColumns word start n)
    (pj : GapIncident p j) (qk : GapIncident q k)
    (jOut : ¬ RetainedCut (rayRunColumns word start n) j) (kOut : ¬ RetainedCut (rayRunColumns word start n) k) :
    j = k := by
  have jb := j.isLt
  have kb := k.isLt
  have jEnd := (endpoint_cut_position pm pj jOut).imp And.right And.right
  have kEnd := (endpoint_cut_position qm qk kOut).imp And.right And.right
  apply Fin.ext
  omega

private theorem RayRun.lower_order {start n : Nat}
    (chain : RayRun word start n)
    (strip : RayChain.EndOrder n
      (RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt))
      (0 < start) (start + n < word.length)) :
    ∃ old : PartialWallOrder first word.get (rayRunColumns word start n),
      ∀ {j p}, p ∈ rayRunColumns word start n → (p = j.castSucc ∨ p = j.succ) →
        ¬ RetainedCut (rayRunColumns word start n) j →
        ∀ a, old.Exposed (j.val % 2) (a, p) := by
  let rays := List.ofFn chain.rayAt
  let rel (p : Gap word) := p.val - start
  let coord (a : Wall word.length) := 2 * strip.rank (rel a.2) + a.1.toNat
  have bit (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have cutBounds {j : Fin word.length} (kept : RetainedCut (rayRunColumns word start n) j) :
      start ≤ j.val ∧ j.val < start + n := by
    have a := mem_rayRunColumns.mp kept.1
    have b := mem_rayRunColumns.mp kept.2
    change start ≤ j.val ∧ j.val ≤ start + n at a
    change start ≤ j.val + 1 ∧ j.val + 1 ≤ start + n at b
    omega
  have relBound {p : Gap word} (mem : p ∈ rayRunColumns word start n) : rel p ≤ n := by
    have h := (mem_rayRunColumns.mp mem).2
    change p.val - start ≤ n
    omega
  have diffRank {p q : Gap word} (pm : p ∈ rayRunColumns word start n)
      (qm : q ∈ rayRunColumns word start n) (ne : p ≠ q) :
      strip.rank (rel p) ≠ strip.rank (rel q) := by
    intro eq
    have pl := (mem_rayRunColumns.mp pm).1
    have ql := (mem_rayRunColumns.mp qm).1
    have same := strip.distinct (relBound pm) (relBound qm) eq
    change p.val - start = q.val - start at same
    exact ne (Fin.ext (by omega))
  have next {j : Fin word.length} (lo : start ≤ j.val) : rel j.succ = rel j.castSucc + 1 := by
    change j.val + 1 - start = j.val - start + 1
    omega
  have wallsBelow {p q : Gap word} (lt : strip.rank (rel p) < strip.rank (rel q)) :
      BelowTunnel (coordinateInterval coord p) (coordinateInterval coord q) := by
    change 2 * strip.rank (rel p) + 1 < 2 * strip.rank (rel q) + 0
    omega
  let old : PartialWallOrder first word.get (rayRunColumns word start n) := {
    coord := coord
    distinct := by
      intro a am b bm eq
      have ba := bit a.1
      have bb := bit b.1
      change 2 * strip.rank (rel a.2) + a.1.toNat = 2 * strip.rank (rel b.2) + b.1.toNat at eq
      have rankEq : strip.rank (rel a.2) = strip.rank (rel b.2) := by omega
      have pSame : a.2 = b.2 := by_contra fun ne => diffRank am bm ne rankEq
      have sSame : a.1.toNat = b.1.toNat := by omega
      have sameSide : a.1 = b.1 := by
        cases sa : a.1 <;> cases sb : b.1 <;> simp [sa, sb] at sSame ⊢
      exact Prod.ext sameSide pSame
    ordered := by
      intro p _
      change 2 * strip.rank (rel p) + 0 < 2 * strip.rank (rel p) + 1
      omega
    laminar := by
      intro p q pm qm ne
      exact (lt_or_gt_of_ne (diffRank pm qm ne)).imp wallsBelow wallsBelow
        |> fun h => h.elim Or.inl (fun lt => Or.inr (Or.inl lt))
    step := by
      intro j kept
      obtain ⟨lo, hi⟩ := cutBounds kept
      let k : Fin n := ⟨j.val - start, by omega⟩
      have eq : chain.cut k = j := Fin.ext (by change start + (j.val - start) = j.val; omega)
      have ray := eq ▸ chain.cut_is_ray k
      have direction := chain.direction_eq (first := first) k
      rw [eq] at direction
      have atK : k.val = rel j.castSucc := rfl
      have lt : rel j.castSucc < n := by change j.val - start < n; omega
      have step := strip.step (rel j.castSucc) lt
      rw [← next lo, ← atK] at step
      apply ray_step_of_comparison ray
      rw [← direction]
      change if RayChain.direction (tunnelPhase first word.get (chain.gap 0)) rays k.val then
        BelowTunnel (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) else
        BelowTunnel (coordinateInterval coord j.succ) (coordinateInterval coord j.castSucc)
      change (if RayChain.direction (tunnelPhase first word.get (chain.gap 0)) rays k.val then
        strip.rank (rel j.castSucc) < strip.rank (rel j.succ) else
        strip.rank (rel j.succ) < strip.rank (rel j.castSucc)) at step
      cases dir : RayChain.direction (tunnelPhase first word.get (chain.gap 0)) rays k.val <;>
        simp only [dir, Bool.false_eq_true, ↓reduceIte] at step ⊢ <;> exact wallsBelow step
    links := by
      intro j k jKept kKept ne side a b
      obtain ⟨jl, jh⟩ := cutBounds jKept
      obtain ⟨kl, kh⟩ := cutBounds kKept
      have idxJ : rel j.castSucc < n := by change j.val - start < n; omega
      have idxK : rel k.castSucc < n := by change k.val - start < n; omega
      have neIndex : rel j.castSucc ≠ rel k.castSucc := fun same => ne (Fin.ext (by
        change j.val - start = k.val - start at same
        omega))
      have parity : rel j.castSucc % 2 = rel k.castSucc % 2 := by
        change (j.val - start) % 2 = (k.val - start) % 2
        omega
      have nc := strip.links idxJ idxK neIndex parity
      rw [← next jl, ← next kl] at nc
      obtain ⟨ll, lr, rl, rr⟩ := separated_cuts ne side
      exact scaled_noncrossing (bit a) (bit (a ^^ (word.get j).switchWalls))
        (bit b) (bit (b ^^ (word.get k).switchWalls))
        (diffRank jKept.1 kKept.1 ll) (diffRank jKept.1 kKept.2 lr)
        (diffRank jKept.2 kKept.1 rl) (diffRank jKept.2 kKept.2 rr) nc
  }
  refine ⟨old, fun {j p} pm port outside a k kept side b => ?_⟩
  obtain ⟨kl, kh⟩ := cutBounds kept
  have jNe : j ≠ k := fun eq => outside (eq ▸ kept)
  obtain ⟨ll, lr, rl, rr⟩ := separated_cuts jNe side.symm
  have leftNe : p ≠ k.castSucc := port.elim (fun eq => eq ▸ ll) (fun eq => eq ▸ rl)
  have rightNe : p ≠ k.succ := port.elim (fun eq => eq ▸ lr) (fun eq => eq ▸ rr)
  have idxK : rel k.castSucc < n := by change k.val - start < n; omega
  have avoid : ¬ BetweenWalls (strip.rank (rel k.castSucc)) (strip.rank (rel k.succ)) (strip.rank (rel p)) := by
    rw [next kl]
    obtain ⟨pVal, jVal⟩ | ⟨pVal, jVal⟩ := endpoint_cut_position pm port outside
    · have atP : rel p = 0 := by change p.val - start = 0; omega
      rw [atP]
      exact strip.startFree (by omega) _ idxK (by change (k.val - start) % 2 = 1; omega)
    · have atP : rel p = n := by change p.val - start = n; omega
      rw [atP]
      exact strip.finishFree (by have := j.isLt; omega) _ idxK (by change (k.val - start) % 2 = n % 2; omega)
  exact fun inside => avoid ((scaled_between_iff (bit b) (bit (b ^^ (word.get k).switchWalls))
    (bit a) (diffRank pm kept.1 leftNe) (diffRank pm kept.2 rightNe)).mp inside)


/-- If a ray run reaches a word endpoint, an order can expose every
wall incident to a cut leaving the run. -/
theorem RayRun.exists_order_of_terminal {start n : Nat} (chain : RayRun word start n)
    (terminal : start = 0 ∨ start + n = word.length) :
    ∃ old : PartialWallOrder first word.get (rayRunColumns word start n),
      ∀ {j p}, p ∈ rayRunColumns word start n → GapIncident p j →
        ¬ RetainedCut (rayRunColumns word start n) j →
        ∀ a, old.Exposed (j.val % 2) (a, p) := by
  rcases terminal with left | right
  · obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed (tunnelPhase first word.get (chain.gap 0))
      (List.ofFn chain.rayAt)
    rw [List.length_ofFn] at strip
    exact chain.lower_order (strip.weaken (by omega) (fun _ => trivial))
  · obtain ⟨strip⟩ := RayChain.exists_order_with_start_exposed (tunnelPhase first word.get (chain.gap 0))
      (List.ofFn chain.rayAt)
    rw [List.length_ofFn] at strip
    exact chain.lower_order (strip.weaken (fun _ => trivial) (by omega))

/-- Each retained neighbor of the highest gap attaches to it by an
enclosing turn. A ray would require equal run heights. -/
theorem enclosing_turns_of_lower_gaps {g : Gap word} {columns : Finset (Gap word)}
    (order : WordDrawingOrder x height) (absent : g ∉ columns)
    (low : ∀ {p}, p ∈ columns → height (gapRun word p) < height (gapRun word g)) :
    EnclosingTurns columns g word.get := by
  intro j incident
  rcases incident with ⟨left, right⟩ | ⟨right, left⟩
  · have high : height (gapRun word j.succ) < height (gapRun word j.castSucc) :=
      left.symm ▸ low right
    rw [ite_eq_left left]
    cases kind : word.get j
    · exact (high.ne' (ray_same_run j (by rw [kind]; rfl) |> congrArg height)).elim
    · exact (high.ne' (ray_same_run j (by rw [kind]; rfl) |> congrArg height)).elim
    · rfl
    · exact ((order.west j kind).not_gt high).elim
  · have high : height (gapRun word j.castSucc) < height (gapRun word j.succ) :=
      right.symm ▸ low left
    have notLeft : j.castSucc ≠ g := fun eq => absent (eq ▸ left)
    rw [ite_eq_right notLeft]
    cases kind : word.get j
    · exact (high.ne (ray_same_run j (by rw [kind]; rfl) |> congrArg height)).elim
    · exact (high.ne (ray_same_run j (by rw [kind]; rfl) |> congrArg height)).elim
    · exact ((order.east j kind).not_gt high).elim
    · rfl

private theorem RunCeiling.enclosing_turns {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) : EnclosingTurns (rayRunColumns word start n) g word.get :=
  enclosing_turns_of_lower_gaps order chain.absent (fun hp => chain.low hp)

private theorem incident_port_data {g : Gap word} {start n : Nat} {j : Fin word.length}
    (absent : g ∉ rayRunColumns word start n)
    (incident : IncidentCut (rayRunColumns word start n) g j) :
    portColumn g j ∈ rayRunColumns word start n ∧
      (portColumn g j = j.castSucc ∨ portColumn g j = j.succ) ∧
      ¬ RetainedCut (rayRunColumns word start n) j := by
  rcases incident with ⟨left, right⟩ | ⟨right, left⟩
  · exact ⟨by simpa [portColumn, left] using right,
      Or.inr (by simp [portColumn, left]), fun h => absent (left ▸ h.1)⟩
  · have notLeft : j.castSucc ≠ g := fun eq => absent (eq ▸ left)
    exact ⟨by simpa [portColumn, notLeft] using left,
      Or.inl (by simp [portColumn, notLeft]), fun h => absent (right ▸ h.2)⟩

private theorem eq_of_outside_same_side {start n : Nat}
    (ends : n % 2 = 0 ∨ start = 0 ∨ start + n = word.length) {j k : Fin word.length} (same : j.val % 2 = k.val % 2)
    (jEnds : j.val + 1 = start ∨ j.val = start + n)
    (kEnds : k.val + 1 = start ∨ k.val = start + n) : j = k := by
  have jl := j.isLt
  have kl := k.isLt
  apply Fin.ext
  omega

private theorem cast_order_coord {m : Nat} {first : Bool} {word : Fin m → Junction}
    {s t : Finset (Fin (m + 1))} (same : s = t) (o : PartialWallOrder first word s) :
    (same ▸ o : PartialWallOrder first word t).coord = o.coord := by subst t; rfl

private theorem cast_order_exposed {m : Nat} {first : Bool} {word : Fin m → Junction}
    {s t : Finset (Fin (m + 1))} (same : s = t) (o : PartialWallOrder first word s)
    (parity : Nat) (p : Wall m) :
    (same ▸ o : PartialWallOrder first word t).Exposed parity p ↔ o.Exposed parity p := by subst t; rfl

/-- Place a ceiling around a ray run. Every wall incident to a cut
leaving the resulting set stays exposed on that cut's side. -/
private theorem RayRun.assemble_enclosing_order {g : Gap word} {start n : Nat}
    (chain : RayRun word start n) (order : WordDrawingOrder x height)
    (absent : g ∉ rayRunColumns word start n)
    (low : ∀ {p}, p ∈ rayRunColumns word start n → height (gapRun word p) < height (gapRun word g))
    (strip : RayChain.EndOrder n
      (RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt))
      (0 < start) (start + n < word.length))
    (ends : n % 2 = 0 ∨ start = 0 ∨ start + n = word.length) :
    ∃ walls : PartialWallOrder first word.get (insert g (rayRunColumns word start n)),
      (∀ p ∈ rayRunColumns word start n,
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)) ∧
      ∀ j : Fin word.length, ¬ RetainedCut (insert g (rayRunColumns word start n)) j →
        ∀ {p}, p ∈ insert g (rayRunColumns word start n) → GapIncident p j →
          ∀ a, walls.Exposed (j.val % 2) (a, p) := by
  obtain ⟨old, free⟩ := chain.lower_order strip
  let ports : Set (Nat × Wall word.length) := {tag |
    ∃ j : Fin word.length, ¬ RetainedCut (insert g (rayRunColumns word start n)) j ∧
      GapIncident tag.2.2 j ∧ tag.2.2 ∈ insert g (rayRunColumns word start n) ∧ tag.1 = j.val % 2}
  have active {side : Nat} {p : Wall word.length} (hp : (side, p) ∈ ports) :
      p.2 ∈ insert g (rayRunColumns word start n) := by
    obtain ⟨_, _, _, mem, _⟩ := hp
    exact mem
  have insertable : OutermostExposure old g ports := by
    constructor
    · intro j incident a
      obtain ⟨mem, port, outside⟩ := incident_port_data absent incident
      exact free mem port outside a
    · rintro side p ⟨j, jOut, jPort, _, rfl⟩ mem
      have outsideJ : ¬ RetainedCut (rayRunColumns word start n) j := fun retained =>
        jOut ⟨Finset.mem_insert_of_mem retained.1,Finset.mem_insert_of_mem retained.2⟩
      refine ⟨free mem jPort outsideJ p.1, fun k incident sameSide => ?_⟩
      obtain ⟨km, kPort, kOutside⟩ := incident_port_data absent incident
      have jEnds := (endpoint_cut_position mem jPort outsideJ).imp And.right And.right
      have kEnds := (endpoint_cut_position km kPort kOutside).imp And.right And.right
      have eq := eq_of_outside_same_side ends sameSide.symm jEnds kEnds
      subst k
      have gm := Finset.mem_insert_self g (rayRunColumns word start n)
      exact (jOut (incident.elim
        (fun h => ⟨h.1.symm ▸ gm,Finset.mem_insert_of_mem h.2⟩)
        (fun h => ⟨Finset.mem_insert_of_mem h.2,h.1.symm ▸ gm⟩))).elim
  obtain ⟨extension, _, enclosed, exposed⟩ :=
    (outermost_extension_with_exposure_iff old absent (enclosing_turns_of_lower_gaps order absent low)
      ports (fun {_ _} hp => active hp)).mpr insertable
  exact ⟨extension,enclosed,fun j out p pm inc a => exposed _ _ ⟨j,out,inc,pm,rfl⟩⟩

/-- A ceiling around a balanced ray run preserves the exposure
of both the ceiling and run ports at cuts leaving the component. -/
theorem RayRun.exists_enclosing_order_of_balance {g : Gap word} {start n : Nat}
    (chain : RayRun word start n) (order : WordDrawingOrder x height)
    (absent : g ∉ rayRunColumns word start n)
    (low : ∀ {p}, p ∈ rayRunColumns word start n → height (gapRun word p) < height (gapRun word g))
    (balanced : balance (List.ofFn chain.rayAt) = 0) :
    ∃ walls : PartialWallOrder first word.get (insert g (rayRunColumns word start n)),
      (∀ p ∈ rayRunColumns word start n,
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)) ∧
      ∀ j : Fin word.length, ¬ RetainedCut (insert g (rayRunColumns word start n)) j →
        ∀ {p}, p ∈ insert g (rayRunColumns word start n) → GapIncident p j →
          ∀ a, walls.Exposed (j.val % 2) (a, p) := by
  obtain ⟨strip⟩ := RayChain.exists_order_of_balance (tunnelPhase first word.get (chain.gap 0)) _ balanced
  rw [List.length_ofFn] at strip
  have even : n % 2 = 0 := by simpa only [List.length_ofFn] using RayChain.even_length_of_balance balanced
  exact chain.assemble_enclosing_order order absent low (strip.withEndRequirements _ _) (Or.inl even)

private theorem RunCeiling.assemble_order {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height)
    (strip : RayChain.EndOrder n
      (RayChain.direction (tunnelPhase first word.get (chain.gap 0)) (List.ofFn chain.rayAt))
      (0 < start) (start + n < word.length))
    (ends : n % 2 = 0 ∨ start = 0 ∨ start + n = word.length) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨extension, enclosed, exposed⟩ :=
    chain.toRayRun.assemble_enclosing_order order chain.absent (fun {_} => chain.low) strip ends
  refine ⟨⟨chain.columns.symm ▸ extension, ?_, ?_⟩⟩
  · intro p q pm qm _ lower
    rw [cast_order_coord]
    have options {a : Gap word} (mem : a ∈ blocks.columns i) :
        a = g ∨ a ∈ rayRunColumns word start n := Finset.mem_insert.mp (chain.columns ▸ mem)
    rcases options pm with rfl | pOld <;> rcases options qm with rfl | qOld
    · exact (lt_irrefl _ lower).elim
    · exact ((chain.low qOld).not_gt lower).elim
    · exact enclosed p pOld
    · exact (lower.ne (congrArg height (chain.sameRun pOld qOld))).elim
  · intro j cross p port pm a
    apply (cast_order_exposed _ _ _ _).mpr
    refine exposed j ?_ (chain.columns ▸ pm) port a
    intro kept
    exact cross ((blocks.mem_columns.mp (chain.columns.symm ▸ kept.1)).symm.trans
      (blocks.mem_columns.mp (chain.columns.symm ▸ kept.2)))


/-- A covered ceiling and its lower run admit a local wall order
without a bound on the number of rays. -/
theorem CoveredRunCeiling.exists_local_wall_order {g : Gap word} {start n : Nat}
    (chain : CoveredRunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) :
    Nonempty (blocks.LocalWallOrder height i) := by
  let run := chain.toRunCeiling
  have balance := run.balanced order injective checked chain.covered
  obtain ⟨strip⟩ := RayChain.exists_order_of_balance (tunnelPhase first word.get (run.gap 0)) _ balance
  rw [List.length_ofFn] at strip
  exact run.assemble_order order (strip.withEndRequirements _ _) (Or.inl
    (by simpa only [List.length_ofFn] using RayChain.even_length_of_balance balance))

/-- If a lower run reaches a word endpoint, the corresponding outer
cut is absent, so only the other end needs to be exposed. -/
theorem RunCeiling.exists_local_wall_order_of_terminal {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (order : WordDrawingOrder x height)
    (terminal : start = 0 ∨ start + n = word.length) :
    Nonempty (blocks.LocalWallOrder height i) := by
  rcases terminal with left | right
  · obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed (tunnelPhase first word.get (chain.gap 0))
      (List.ofFn chain.rayAt)
    rw [List.length_ofFn] at strip
    exact chain.assemble_order order (strip.weaken (by omega) (fun _ => trivial)) (Or.inr (Or.inl left))
  · obtain ⟨strip⟩ := RayChain.exists_order_with_start_exposed (tunnelPhase first word.get (chain.gap 0))
      (List.ofFn chain.rayAt)
    rw [List.length_ofFn] at strip
    exact chain.assemble_order order (strip.weaken (fun _ => trivial) (by omega)) (Or.inr (Or.inr right))

private def RunCeiling.leftGap {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) : Gap word :=
  if goingRight word (chain.gap 0).val then chain.gap 0 else chain.gap (Fin.last n)

private def RunCeiling.rightGap {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) : Gap word :=
  if goingRight word (chain.gap 0).val then chain.gap (Fin.last n) else chain.gap 0

private theorem RunCeiling.extremes_mem {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) :
    chain.leftGap ∈ rayRunColumns word start n ∧ chain.rightGap ∈ rayRunColumns word start n := by
  cases dir : goingRight word (chain.gap 0).val <;>
    simp only [RunCeiling.leftGap, RunCeiling.rightGap, dir, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨chain.gap_mem _, chain.gap_mem _⟩

private theorem RunCeiling.extreme_points {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) :
    (gapLeft word chain.leftGap, gapRight word chain.rightGap) =
      if goingRight word (chain.gap 0).val then ((chain.gap 0).castSucc, (chain.gap (Fin.last n)).succ)
      else ((chain.gap (Fin.last n)).succ, (chain.gap 0).castSucc) := by
  have direction := congrArg (fun k : RunIndex word => k.val % 2 == 0)
    (chain.sameRun (chain.gap_mem (Fin.last n)) (chain.gap_mem 0))
  change goingRight word (chain.gap (Fin.last n)).val = goingRight word (chain.gap 0).val at direction
  cases dir : goingRight word (chain.gap 0).val <;>
    simp [RunCeiling.leftGap, RunCeiling.rightGap, gapLeft, gapRight, direction, dir]

private theorem RunCeiling.lower_bounds {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) {p : Gap word} (pm : p ∈ rayRunColumns word start n) :
    x (gapLeft word chain.leftGap) ≤ x (gapLeft word p) ∧
      x (gapRight word p) ≤ x (gapRight word chain.rightGap) := by
  let l := chain.gap 0
  let r := chain.gap (Fin.last n)
  obtain ⟨lo, hi⟩ := mem_rayRunColumns.mp pm
  have same := congrArg Fin.val (chain.sameRun (chain.gap_mem 0) (chain.gap_mem (Fin.last n)))
  have dirP : goingRight word p.val = goingRight word l.val :=
    congrArg (fun k : RunIndex word => k.val % 2 == 0) (chain.sameRun pm (chain.gap_mem 0))
  have firstLe := Horizontal.weak_order_on_run_of_gaps order.gaps same
    (s := l.castSucc) (u := p.castSucc) le_rfl (by change p.val ≤ start + n + 1; omega) lo
  have lastGe := Horizontal.weak_order_on_run_of_gaps order.gaps same
    (s := p.succ) (u := r.succ) (by change start ≤ p.val + 1; omega) le_rfl (Nat.succ_le_succ hi)
  have points := chain.extreme_points
  change goingRight word p.val = goingRight word (chain.gap 0).val at dirP
  cases dir : goingRight word (chain.gap 0).val <;>
    simp only [dir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at points <;>
    rw [points.1, points.2] <;>
    simp only [l, gapLeft, gapRight, dirP, dir, Bool.false_eq_true, ↓reduceIte] at firstLe lastGe ⊢
  exacts [⟨lastGe, firstLe⟩, ⟨firstLe, lastGe⟩]

private theorem CoveredRunCeiling.spans {g : Gap word} {start n : Nat}
    (chain : CoveredRunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    ∃ a ∈ blocks.columns i, ∃ b ∈ blocks.columns i,
      (∀ p ∈ blocks.columns i, x (gapLeft word a) ≤ x (gapLeft word p) ∧
        x (gapRight word p) ≤ x (gapRight word b)) ∧
      (gapLeft word a).val % 2 = start % 2 ∧ (gapRight word b).val % 2 = (start + n + 1) % 2 ∨
      (∀ p ∈ blocks.columns i, x (gapLeft word a) ≤ x (gapLeft word p) ∧
        x (gapRight word p) ≤ x (gapRight word b)) ∧
      (gapLeft word a).val % 2 = (start + n + 1) % 2 ∧ (gapRight word b).val % 2 = start % 2 := by
  let a := chain.toRunCeiling.leftGap
  let b := chain.toRunCeiling.rightGap
  obtain ⟨am, bm⟩ := chain.toRunCeiling.extremes_mem
  have subset : rayRunColumns word start n ⊆ blocks.columns i := by
    intro p pm
    rw [chain.columns]
    exact Finset.mem_insert_of_mem pm
  have lowSpan {p : Gap word} (pm : p ∈ rayRunColumns word start n) :
      x (gapLeft word a) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word b) :=
    chain.toRunCeiling.lower_bounds order pm
  have gw := order.gaps g
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  have lowerAt {t : Nat} (lo : x (gapLeft word g) ≤ t) (hi : t < x (gapRight word g)) :
      ∃ p ∈ rayRunColumns word start n, x (gapLeft word p) ≤ t ∧ t < x (gapRight word p) := by
    obtain ⟨p, low, pLo, pHi⟩ := exists_lower_gap_covering order injective chain.covered lo hi
    have overlap : GapOverlap x g p := by unfold GapOverlap; omega
    have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
    have ne : p ≠ g := fun eq => low.ne (congrArg (height ∘ gapRun word) eq)
    exact ⟨p, (Finset.mem_insert.mp (chain.columns ▸ pm)).resolve_left ne, pLo, pHi⟩
  have gSpan : x (gapLeft word a) ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x (gapRight word b) := by
    obtain ⟨p, pm, lo, _⟩ := lowerAt le_rfl gw
    obtain ⟨q, qm, _, hi⟩ := lowerAt (t := x (gapRight word g) - 1) (by omega) (by omega)
    exact ⟨(lowSpan pm).1.trans lo, by have := (lowSpan qm).2; omega⟩
  have all (p : Gap word) (pm : p ∈ blocks.columns i) :
      x (gapLeft word a) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word b) := by
    rcases Finset.mem_insert.mp (chain.columns ▸ pm) with rfl | other
    exacts [gSpan, lowSpan other]
  refine ⟨a, subset am, b, subset bm, ?_⟩
  have points := chain.toRunCeiling.extreme_points
  change (gapLeft word a, gapRight word b) = _ at points
  cases dir : goingRight word (chain.toRunCeiling.gap 0).val <;>
    simp only [dir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at points
  · exact Or.inr ⟨all, congrArg (fun p : WordPoint word => p.val % 2) points.1,
      congrArg (fun p : WordPoint word => p.val % 2) points.2⟩
  · exact Or.inl ⟨all, congrArg (fun p : WordPoint word => p.val % 2) points.1,
      congrArg (fun p : WordPoint word => p.val % 2) points.2⟩

/-- The external interfaces, if both are present, lie on opposite
folded sides because balance gives an odd number of lower gaps. -/
theorem CoveredRunCeiling.opposite_interface_sides
    {g : Gap word} {start n : Nat} (chain : CoveredRunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) : u.val % 2 ≠ v.val % 2 := by
  obtain ⟨a, am, b, bm, span⟩ := chain.spans order injective
  have even : n % 2 = 0 := by
    simpa only [List.length_ofFn] using RayChain.even_length_of_balance (chain.toRunCeiling.balanced order injective checked chain.covered)
  have shared := entry.trans exit.symm
  have aBounds := blocks.gap_bounds_of_adjacent_interfaces uCross vCross shared
    ((blocks.mem_columns.mp am).symm.trans entry.symm)
  have bBounds := blocks.gap_bounds_of_adjacent_interfaces uCross vCross shared
    ((blocks.mem_columns.mp bm).symm.trans entry.symm)
  have uStart := (adjacent_ray_gaps u (blocks.atBoundary u uCross).1).2
  have vEnd := (adjacent_ray_gaps v (blocks.atBoundary v vCross).1).1
  have conclude (all : ∀ p ∈ blocks.columns i, x (gapLeft word a) ≤ x (gapLeft word p) ∧
      x (gapRight word p) ≤ x (gapRight word b))
      (ends : (gapLeft word a).val % 2 ≠ (gapRight word b).val % 2) : u.val % 2 ≠ v.val % 2 := by
    have uBounds := all _ (blocks.mem_columns.mpr entry.symm)
    have vBounds := all _ (blocks.mem_columns.mpr exit.symm)
    rw [uStart] at uBounds
    rw [vEnd] at vBounds
    have uVal := RayStationStack.coincident_point_parity order injective stations checked
      (le_antisymm aBounds.1 uBounds.1)
    have vVal := RayStationStack.coincident_point_parity order injective stations checked
      (le_antisymm vBounds.2 bBounds.2)
    change (u.val + 1) % 2 = (gapLeft word a).val % 2 at uVal
    change (v.val + 1) % 2 = (gapRight word b).val % 2 at vVal
    omega
  rcases span with ⟨all, lo, hi⟩ | ⟨all, lo, hi⟩ <;> exact conclude all (by omega)


private theorem RunCeiling.overhang {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (uncovered : ¬ GapCovered x height g) :
    x (gapLeft word g) < x (gapLeft word chain.leftGap) ∨
      x (gapRight word chain.rightGap) < x (gapRight word g) := by
  by_contra! bounds
  apply uncovered
  intro p lo hi
  obtain ⟨leftMem, rightMem⟩ := chain.extremes_mem
  have left := (Horizontal.gap_in_run_span_of_gaps order.gaps chain.leftGap).1
  have right := (Horizontal.gap_in_run_span_of_gaps order.gaps chain.rightGap).2
  rw [(run_endpoints_eq (chain.sameRun rightMem leftMem)).2] at right
  exact ⟨chain.leftGap, chain.low leftMem, left.trans (bounds.1.trans lo),
    hi.trans_le (bounds.2.trans right)⟩

private theorem RunCeiling.mem_at_inside_endpoint {g p : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (order : WordDrawingOrder x height)
    {q : WordPoint word} (inside : InGap x q g) (endpt : q = p.castSucc ∨ q = p.succ) :
    p ∈ rayRunColumns word start n := by
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  have overlap := gap_overlap_at_end inside (order.gaps p) endpt
  have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
  apply (Finset.mem_insert.mp (chain.columns ▸ pm)).resolve_left
  intro eq
  subst g
  rcases endpt with rfl | rfl <;>
    cases dir : goingRight word p.val <;> simp [InGap, gapLeft, gapRight, dir] at inside

private theorem RunCeiling.start_of_inside {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (order : WordDrawingOrder x height)
    (inside : InGap x (chain.gap 0).castSucc g) : start = 0 := by
  by_contra nonzero
  let p : Gap word := ⟨start - 1, by have := chain.bound; omega⟩
  have endpt : (chain.gap 0).castSucc = p.succ := Fin.ext (by change start + 0 = (start - 1) + 1; omega)
  have mem := mem_rayRunColumns.mp (chain.mem_at_inside_endpoint order inside (Or.inr endpt))
  change start ≤ start - 1 ∧ _ at mem
  omega

private theorem RunCeiling.finish_of_inside {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (order : WordDrawingOrder x height)
    (inside : InGap x (chain.gap (Fin.last n)).succ g) : start + n = word.length := by
  by_contra notLast
  let p : Gap word := ⟨start + n + 1, by have := chain.bound; omega⟩
  have endpt : (chain.gap (Fin.last n)).succ = p.castSucc := rfl
  have mem := mem_rayRunColumns.mp (chain.mem_at_inside_endpoint order inside (Or.inl endpt))
  change _ ∧ start + n + 1 ≤ start + n at mem
  omega

private theorem RunCeiling.incident_at_finish {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (terminal : start = 0)
    {j : Fin word.length} (incident : IncidentCut (rayRunColumns word start n) g j) :
    markerPoint j = (chain.gap (Fin.last n)).succ := by
  obtain ⟨mem, port, outside⟩ := incident_port_data chain.absent incident
  have ends := (endpoint_cut_position mem port outside).imp And.right And.right
  apply Fin.ext
  change j.val + 1 = start + n + 1
  omega

private theorem RunCeiling.incident_at_start {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (terminal : start + n = word.length)
    {j : Fin word.length} (incident : IncidentCut (rayRunColumns word start n) g j) :
    markerPoint j = (chain.gap 0).castSucc := by
  obtain ⟨mem, port, outside⟩ := incident_port_data chain.absent incident
  have ends := (endpoint_cut_position mem port outside).imp And.right And.right
  have bound := j.isLt
  apply Fin.ext
  change j.val + 1 = start + 0
  omega

private theorem RunCeiling.terminal_at_overhang {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n) (order : WordDrawingOrder x height)
    (left : Bool) (past : if left then x (gapLeft word g) < x (gapLeft word chain.leftGap)
      else x (gapRight word chain.rightGap) < x (gapRight word g)) :
    (start = 0 ∨ start + n = word.length) ∧
      ∀ j : Fin word.length, IncidentCut (rayRunColumns word start n) g j →
        markerPoint j = if left then gapRight word chain.rightGap else gapLeft word chain.leftGap := by
  have points := chain.extreme_points
  cases left
  · have inside : InGap x (gapRight word chain.rightGap) g :=
      ⟨(chain.overlap chain.extremes_mem.2).2, past⟩
    cases dir : goingRight word (chain.gap 0).val <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at points ⊢
    · rw [points.2] at inside
      have terminal := chain.start_of_inside order inside
      exact ⟨Or.inl terminal, fun _ incident => (chain.incident_at_finish terminal incident).trans points.1.symm⟩
    · rw [points.2] at inside
      have terminal := chain.finish_of_inside order inside
      exact ⟨Or.inr terminal, fun _ incident => (chain.incident_at_start terminal incident).trans points.1.symm⟩
  · have inside : InGap x (gapLeft word chain.leftGap) g :=
      ⟨past, (chain.overlap chain.extremes_mem.1).1⟩
    cases dir : goingRight word (chain.gap 0).val <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at points ⊢
    · rw [points.1] at inside
      have terminal := chain.finish_of_inside order inside
      exact ⟨Or.inr terminal, fun _ incident => (chain.incident_at_start terminal incident).trans points.2.symm⟩
    · rw [points.1] at inside
      have terminal := chain.start_of_inside order inside
      exact ⟨Or.inl terminal, fun _ incident => (chain.incident_at_finish terminal incident).trans points.2.symm⟩

/-- An uncovered ceiling contains one endpoint of its lower run, which
must be a word endpoint. -/
theorem RunCeiling.terminal_of_uncovered {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (uncovered : ¬ GapCovered x height g) :
    start = 0 ∨ start + n = word.length :=
  (chain.overhang order uncovered).elim
    (fun left => (chain.terminal_at_overhang order true left).1)
    (fun right => (chain.terminal_at_overhang order false right).1)

private theorem RunCeiling.traversal_ends_eq_of_no_incident {g : Gap word} {start n a b : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (walk : SeparatorTraversal x a b)
    (within : ∀ p, walk.first ≤ p → p ≤ walk.last → p ∈ blocks.columns i)
    (noTurn : ¬ ∃ j, IncidentCut (rayRunColumns word start n) g j)
    (endpt : walk.first = g ∨ walk.last = g) : walk.first = g ∧ walk.last = g := by
  have bounds : walk.first.val ≤ walk.last.val := walk.ordered
  have lower {p : Gap word} (after : walk.first ≤ p) (before : p ≤ walk.last) (ne : p ≠ g) :
      p ∈ rayRunColumns word start n :=
    (Finset.mem_insert.mp (chain.columns ▸ within p after before)).resolve_left ne
  by_cases same : walk.first = walk.last
  · rcases endpt with first | last
    · exact ⟨first, same.symm.trans first⟩
    · exact ⟨same.trans last, last⟩
  have strict : walk.first.val < walk.last.val :=
    lt_of_le_of_ne bounds (fun eq => same (Fin.ext eq))
  have lastBound := walk.last.isLt
  exfalso
  apply noTurn
  rcases endpt with first | last
  · let j : Fin word.length := ⟨walk.first.val, by omega⟩
    have atFirst : j.castSucc = walk.first := rfl
    have after : walk.first ≤ j.succ := Nat.le_succ _
    have before : j.succ ≤ walk.last := strict
    have ne : j.succ ≠ g := fun eq => (Nat.ne_of_gt (Nat.lt_succ_self _))
      (congrArg Fin.val (eq.trans first.symm))
    exact ⟨j, Or.inl ⟨atFirst.trans first, lower after before ne⟩⟩
  · let j : Fin word.length := ⟨walk.last.val - 1, by omega⟩
    have atLast : j.succ = walk.last := Fin.ext (by change walk.last.val - 1 + 1 = walk.last.val; omega)
    have after : walk.first ≤ j.castSucc := by change walk.first.val ≤ walk.last.val - 1; omega
    have before : j.castSucc ≤ walk.last := Nat.sub_le _ _
    have ne : j.castSucc ≠ g := by
      intro eq
      have eqVal := congrArg Fin.val (eq.trans last.symm)
      change walk.last.val - 1 = walk.last.val at eqVal
      omega
    exact ⟨j, Or.inr ⟨atLast.trans last, lower after before ne⟩⟩

private theorem RunCeiling.interfaces_at_ceiling {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (uncovered : ¬ GapCovered x height g)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) :
    x (markerPoint u) = x (gapLeft word g) ∧ x (markerPoint v) = x (gapRight word g) := by
  classical
  have shared := entry.trans exit.symm
  have gm : g ∈ blocks.columns i := by simp [chain.columns]
  have gBounds := blocks.gap_bounds_of_adjacent_interfaces uCross vCross shared
    ((blocks.mem_columns.mp gm).symm.trans entry.symm)
  have uMem := blocks.mem_columns.mpr entry.symm
  have vMem := blocks.mem_columns.mpr exit.symm
  have uStart := congrArg x (adjacent_ray_gaps u (blocks.atBoundary u uCross).1).2
  have vEnd := congrArg x (adjacent_ray_gaps v (blocks.atBoundary v vCross).1).1
  have options {p : Gap word} (mem : p ∈ blocks.columns i) :=
    Finset.mem_insert.mp (chain.columns ▸ mem)
  by_cases turn : ∃ j : Fin word.length, IncidentCut (rayRunColumns word start n) g j
  · obtain ⟨j, incident⟩ := turn
    have atG : GapIncident g j := incident.elim (fun info => Or.inl info.1.symm) (fun info => Or.inr info.1.symm)
    have atEnd := marker_at_end_of_incident_gap (x := x) atG
    have conclude (left : x (gapLeft word g) ≤ x (gapLeft word chain.leftGap))
        (right : x (gapRight word chain.rightGap) ≤ x (gapRight word g)) :
        x (markerPoint u) = x (gapLeft word g) ∧ x (markerPoint v) = x (gapRight word g) := by
      constructor
      · rcases options uMem with hu | hm
        · simpa only [hu] using uStart.symm
        · have lo := (chain.lower_bounds order hm).1
          omega
      · rcases options vMem with hv | hm
        · simpa only [hv] using vEnd.symm
        · have hi := (chain.lower_bounds order hm).2
          omega
    rcases chain.overhang order uncovered with left | right
    · have other := congrArg x ((chain.terminal_at_overhang order true left).2 j incident)
      change x (markerPoint j) = x (gapRight word chain.rightGap) at other
      apply conclude left.le
      have width := order.gaps chain.leftGap
      have span := (chain.lower_bounds order chain.extremes_mem.1).2
      rcases atEnd with lo | hi <;> omega
    · have other := congrArg x ((chain.terminal_at_overhang order false right).2 j incident)
      change x (markerPoint j) = x (gapLeft word chain.leftGap) at other
      apply conclude _ right.le
      have width := order.gaps chain.rightGap
      have span := (chain.lower_bounds order chain.extremes_mem.2).1
      rcases atEnd with lo | hi <;> omega
  · obtain ⟨before, walk, within⟩ := blocks.exists_traversal_of_adjacent_interfaces uCross vCross shared
    have mem (p : Gap word) (lo : walk.first ≤ p) (hi : p ≤ walk.last) : p ∈ blocks.columns i :=
      blocks.mem_columns.mpr (entry.symm.trans (within p lo hi).symm)
    have endpt : walk.first = g ∨ walk.last = g := by
      rcases options (mem _ le_rfl walk.ordered) with first | first
      · exact Or.inl first
      rcases options (mem _ walk.ordered le_rfl) with last | last
      · exact Or.inr last
      obtain ⟨firstLo, firstHi⟩ := chain.lower_bounds order first
      obtain ⟨lastLo, lastHi⟩ := chain.lower_bounds order last
      have firstWidth := order.gaps walk.first
      have lastWidth := order.gaps walk.last
      have firstEnd : walk.first.castSucc = gapLeft word walk.first ∨
          walk.first.castSucc = gapRight word walk.first := by
        cases dir : goingRight word walk.first.val <;> simp [gapLeft, gapRight, dir]
      have lastEnd : walk.last.succ = gapLeft word walk.last ∨
          walk.last.succ = gapRight word walk.last := by
        cases dir : goingRight word walk.last.val <;> simp [gapLeft, gapRight, dir]
      have firstBetween : x (gapLeft word chain.leftGap) ≤ x walk.first.castSucc ∧
          x walk.first.castSucc ≤ x (gapRight word chain.rightGap) := by
        rcases firstEnd with eq | eq <;> rw [eq] <;> omega
      have lastBetween : x (gapLeft word chain.leftGap) ≤ x walk.last.succ ∧
          x walk.last.succ ≤ x (gapRight word chain.rightGap) := by
        rcases lastEnd with eq | eq <;> rw [eq] <;> omega
      rcases chain.overhang order uncovered with left | right <;>
        rcases walk.ends with ⟨s, t⟩ | ⟨s, t⟩ <;> omega
    obtain ⟨atFirst, atLast⟩ := chain.traversal_ends_eq_of_no_incident walk mem turn endpt
    have ends := walk.ends
    rw [atFirst, atLast] at ends
    have width := order.gaps g
    cases dir : goingRight word g.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width ⊢ <;> omega

/-- An uncovered ceiling spans its two exterior interfaces, which inherit
the opposite folded sides of its endpoints. -/
theorem RunCeiling.opposite_interface_sides_of_uncovered {g : Gap word} {start n : Nat}
    (chain : RunCeiling blocks (i := i) height g start n)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) : u.val % 2 ≠ v.val % 2 := by
  obtain ⟨left, right⟩ := chain.interfaces_at_ceiling order uncovered uCross vCross entry exit
  have uVal := RayStationStack.coincident_point_parity order injective stations checked left
  have vVal := RayStationStack.coincident_point_parity order injective stations checked right
  change (u.val + 1) % 2 = (gapLeft word g).val % 2 at uVal
  change (v.val + 1) % 2 = (gapRight word g).val % 2 at vVal
  cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir] at uVal vVal <;> omega

/-- A nonempty set on one run is a consecutive ray run if it contains
all the columns with endpoints between the respective endpoints of
two columns already in the set. -/
theorem RayRun.exists_of_endpoint_convex (order : WordDrawingOrder x height)
    {piece : Finset (Gap word)} (nonempty : piece.Nonempty)
    (sameRun : ∀ p ∈ piece, ∀ q ∈ piece, gapRun word p = gapRun word q)
    (closed : ∀ {a b p : Gap word}, a ∈ piece → b ∈ piece → gapRun word p = gapRun word a →
      min (x (gapLeft word a)) (x (gapLeft word b)) ≤ x (gapLeft word p) →
      x (gapLeft word p) ≤ max (x (gapLeft word a)) (x (gapLeft word b)) →
      min (x (gapRight word a)) (x (gapRight word b)) ≤ x (gapRight word p) →
      x (gapRight word p) ≤ max (x (gapRight word a)) (x (gapRight word b)) → p ∈ piece) :
    ∃ start n, RayRun word start n ∧ piece = rayRunColumns word start n := by
  let a := piece.min' nonempty
  let b := piece.max' nonempty
  have aMem : a ∈ piece := Finset.min'_mem _ _
  have bMem : b ∈ piece := Finset.max'_mem _ _
  have ab : a.val ≤ b.val := Finset.min'_le _ _ bMem
  let start := a.val
  let n := b.val - a.val
  have finish : start + n = b.val := Nat.add_sub_of_le ab
  have same := sameRun a aMem b bMem
  have interval {p : Gap word} (pa : a.val ≤ p.val) (pb : p.val ≤ b.val) :
      gapRun word p = gapRun word a := by
    apply Fin.ext
    exact le_antisymm ((runNumber_mono word pb).trans_eq (congrArg Fin.val same).symm) (runNumber_mono word pa)
  have identified : piece = rayRunColumns word start n := by
    ext p
    rw [mem_rayRunColumns, finish]
    constructor
    · exact fun mem => ⟨Finset.min'_le _ _ mem, Finset.le_max' _ _ mem⟩
    · rintro ⟨pa, pb⟩
      have run := interval pa pb
      have dirP : goingRight word p.val = goingRight word a.val :=
        congrArg (fun r : RunIndex word => r.val % 2 == 0) run
      have dirB : goingRight word b.val = goingRight word a.val :=
        congrArg (fun r : RunIndex word => r.val % 2 == 0) same.symm
      have al := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
        (s := a.castSucc) (u := p.castSucc) le_rfl (Nat.le_succ_of_le pb) pa
      have ar := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
        (s := a.succ) (u := p.succ) (Nat.le_succ _) (Nat.succ_le_succ pb) (Nat.succ_le_succ pa)
      have bl := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
        (s := p.castSucc) (u := b.castSucc) pa (Nat.le_succ _) pb
      have br := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
        (s := p.succ) (u := b.succ) (Nat.le_succ_of_le pa) le_rfl (Nat.succ_le_succ pb)
      have fill := @closed a b p aMem bMem run
      cases direction : goingRight word a.val <;>
        simp only [gapLeft, gapRight, dirP, dirB, direction, Bool.false_eq_true, ↓reduceIte] at fill al ar bl br
      · exact fill ((min_le_right ..).trans br) (ar.trans (le_max_left ..))
          ((min_le_right ..).trans bl) (al.trans (le_max_left ..))
      · exact fill ((min_le_left ..).trans al) (bl.trans (le_max_right ..))
          ((min_le_left ..).trans ar) (br.trans (le_max_right ..))
  refine ⟨start, n, ⟨by rw [finish]; exact Nat.le_of_lt_succ b.isLt, ?_⟩, identified⟩
  intro j lo hi
  have pm : j.castSucc ∈ piece := identified.symm ▸ mem_rayRunColumns.mpr ⟨lo, hi.le⟩
  have qm : j.succ ∈ piece := identified.symm ▸ mem_rayRunColumns.mpr ⟨by
    change start ≤ j.val + 1
    omega, by
    change j.val + 1 ≤ start + n
    omega⟩
  have level := congrArg height (sameRun _ pm _ qm)
  cases letter : word.get j
  · rfl
  · rfl
  · exact ((order.east j letter).ne level.symm).elim
  · exact ((order.west j letter).ne level).elim

/-- A maximal overlap component with one highest gap and all
lower gaps on a common run has a consecutive chain of visible rays. -/
theorem Blocks.exists_run_ceiling
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i) (someLower : ∃ p ∈ blocks.columns i, p ≠ g)
    (low : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (oneRun : ∀ {p q}, p ∈ blocks.columns i → p ≠ g → q ∈ blocks.columns i → q ≠ g →
      gapRun word p = gapRun word q) :
    ∃ start n, Nonempty (RunCeiling blocks (i := i) height g start n) := by
  classical
  let lower := (blocks.columns i).erase g
  have lower_mem {p : Gap word} : p ∈ lower ↔ p ≠ g ∧ p ∈ blocks.columns i := Finset.mem_erase
  have lowerOverlap {p : Gap word} (mem : p ∈ lower) : GapOverlap x p g := by
    obtain ⟨pg, pm⟩ := lower_mem.mp mem
    by_contra apart
    have stable {q : Gap word} (path : Relation.ReflTransGen (GapOverlap x) p q) : q = p := by
      induction path with
      | refl => rfl
      | tail _ edge ih =>
        rw [ih] at edge
        by_contra ne
        have qg : _ ≠ g := fun eq => apart (eq ▸ edge)
        have qm := blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans (blocks.overlaps edge))
        exact DiagramCut.gap_run_ne_of_overlap order.gaps (Ne.symm ne) edge (oneRun pm pg qm qg)
    have path := overlap_walk_of_same_top order injective checked
      ((top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm)))
    exact pg (stable path).symm
  have nonempty : lower.Nonempty := by
    obtain ⟨p, pm, pg⟩ := someLower
    exact ⟨p, lower_mem.mpr ⟨pg, pm⟩⟩
  have onRun (p : Gap word) (pm : p ∈ lower) (q : Gap word) (qm : q ∈ lower) : gapRun word p = gapRun word q :=
    oneRun (lower_mem.mp pm).2 (lower_mem.mp pm).1 (lower_mem.mp qm).2 (lower_mem.mp qm).1
  obtain ⟨start, n, run, identified⟩ := RayRun.exists_of_endpoint_convex order nonempty onRun (by
    intro a b p aMem bMem same _ left right _
    have aOverlap := lowerOverlap aMem
    have bOverlap := lowerOverlap bMem
    have touches : GapOverlap x p g :=
      ⟨left.trans_lt (max_lt aOverlap.1 bOverlap.1), (lt_min aOverlap.2 bOverlap.2).trans_le right⟩
    have aLow := low (lower_mem.mp aMem).2 (lower_mem.mp aMem).1
    have pLow : height (gapRun word p) < height (gapRun word g) := same.symm ▸ aLow
    have ne : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ pLow)
    exact lower_mem.mpr ⟨ne, blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps touches).symm)⟩)
  have data {p : Gap word} (pm : p ∈ rayRunColumns word start n) : p ≠ g ∧ p ∈ blocks.columns i :=
    lower_mem.mp (identified.symm ▸ pm)
  refine ⟨start, n, ⟨run.bound,
    ?_, ?_, fun pm qm => oneRun (data pm).2 (data pm).1 (data qm).2 (data qm).1,
    fun pm => low (data pm).2 (data pm).1, fun pm => lowerOverlap (identified.symm ▸ pm), ?_⟩⟩
  · rw [← identified, Finset.insert_erase gm]
  · exact fun mem => (data mem).1 rfl
  · intro j lo hi
    have jmA : j.castSucc ∈ rayRunColumns word start n := mem_rayRunColumns.mpr ⟨lo, hi.le⟩
    have jmB : j.succ ∈ rayRunColumns word start n := mem_rayRunColumns.mpr ⟨by change start ≤ j.val + 1; omega, by
      change j.val + 1 ≤ start + n; omega⟩
    have ray := run.rays j lo hi
    have leftRight : GapOverlap x (leftTunnelColumn word j) g ∧ GapOverlap x (rightTunnelColumn word j) g := by
      have a := lowerOverlap (identified.symm ▸ jmA)
      have b := lowerOverlap (identified.symm ▸ jmB)
      cases dir : goingRight word j.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir, a, b]
    obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
    have inside : InGap x (markerPoint j) g :=
      ⟨(congrArg x left) ▸ leftRight.1.2, (congrArg x right) ▸ leftRight.2.1⟩
    refine ⟨ray, inside, low (data jmA).2 (data jmA).1, ?_⟩
    rintro ⟨q, lowerQ, upperQ, covers⟩
    obtain ⟨p, atRun, pLo, pHi⟩ := covered_run_has_ordered_gap order.gaps q covers
    have overlap : GapOverlap x g p := ⟨inside.1.trans_le pHi, pLo.trans_lt inside.2⟩
    have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
    have pg : p ≠ g := fun eq => upperQ.ne ((congrArg height atRun).symm.trans
      (congrArg (height ∘ gapRun word) eq))
    exact lowerQ.ne ((congrArg height (oneRun (data jmA).2 (data jmA).1 pm pg)).trans (congrArg height atRun))

/-- A covered ceiling above one lower run supplies a balanced chain
even when the run has no interior rays. -/
theorem Blocks.exists_covered_run_ceiling
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i) (covered : GapCovered x height g)
    (low : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (oneRun : ∀ {p q}, p ∈ blocks.columns i → p ≠ g → q ∈ blocks.columns i → q ≠ g →
      gapRun word p = gapRun word q) :
    ∃ start n, Nonempty (CoveredRunCeiling blocks (i := i) height g start n) := by
  obtain ⟨p, lowerHeight, lo, hi⟩ := exists_lower_gap_covering order injective covered le_rfl (order.gaps g)
  have ov : GapOverlap x g p := by unfold GapOverlap; have := order.gaps g; omega
  have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps ov))
  have pg : p ≠ g := fun eq => lowerHeight.ne (congrArg (height ∘ gapRun word) eq)
  obtain ⟨start, n, ⟨run⟩⟩ := blocks.exists_run_ceiling order injective checked top gm ⟨p, pm, pg⟩ low oneRun
  exact ⟨start, n, ⟨⟨run, covered⟩⟩⟩

/-- A highest gap with a nonempty set of lower gaps on a common run. -/
def Blocks.HasCeilingOverSingleLowerRun (blocks : Blocks first x)
    (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ g ∈ blocks.columns i, (∃ p ∈ blocks.columns i, p ≠ g) ∧
    (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) ∧
    (∀ {p q}, p ∈ blocks.columns i → p ≠ g → q ∈ blocks.columns i → q ≠ g →
      gapRun word p = gapRun word q)

/-- A covered highest gap whose remaining component gaps all lie on one
lower run. -/
def Blocks.HasCoveredCeilingOverSingleLowerRun (blocks : Blocks first x)
    (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ g ∈ blocks.columns i, GapCovered x height g ∧
    (∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) ∧
    (∀ {p q}, p ∈ blocks.columns i → p ≠ g → q ∈ blocks.columns i → q ≠ g →
      gapRun word p = gapRun word q)

end MapFolding.ComponentAssembly
