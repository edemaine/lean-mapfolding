import MapFolding.AlternatingRayContraction

/-! Two adjacent opposite rays move in the same layer direction. This
orders all tunnels of an alternating run monotonically. Disjoint pairs
of inner tunnels then compete for obstructions from outside the run. -/

namespace MapFolding.AlternatingRayContraction

open StackAssembly TunnelWallOrder TurnSubdivision

/-- A consecutive run of ray cuts whose signs alternate. -/
structure AlternatingRun {m : Nat} (word : Fin m → Junction) (start length : Nat) : Prop where
  fits : start + length ≤ m
  rays : ∀ j : Fin m, start ≤ j.val → j.val < start + length → (word j).switchWalls = true
  alternates : ∀ (j : Fin m) (_lower : start ≤ j.val) (upper : j.val + 1 < start + length),
    word ⟨j.val + 1, by omega⟩ = (word j).reflectRows

section ExteriorWalls

variable {m start length : Nat}

private def Exterior (m start length : Nat) :=
  {i : Fin (m + 1) // i.val < start ∨ start + length < i.val}

private def compactExterior (fits : start + length ≤ m) (col : Exterior m start length) :
    Fin (m - length) :=
  ⟨if col.val.val < start then col.val.val else col.val.val - (length + 1), by
    have range := col.val.isLt
    have outside := col.property
    split_ifs <;> omega⟩

private theorem compactExterior_injective (fits : start + length ≤ m) :
    Function.Injective (compactExterior fits) := by
  intro a b eq
  have ap := a.property
  have bp := b.property
  have val := congrArg Fin.val eq
  change (if a.val.val < start then a.val.val else a.val.val - (length + 1)) =
    (if b.val.val < start then b.val.val else b.val.val - (length + 1)) at val
  apply Subtype.ext
  apply Fin.ext
  split_ifs at val <;> omega

private theorem card_le_exterior_walls {ι : Type*} [Fintype ι] (fits : start + length ≤ m)
    (wall : ι → Wall m) (outside : ∀ i, (wall i).2.val < start ∨ start + length < (wall i).2.val)
    (inj : Function.Injective wall) : Fintype.card ι ≤ 2 * (m - length) := by
  let col (i : ι) : Exterior m start length := ⟨(wall i).2, outside i⟩
  let pick (i : ι) : Bool × Fin (m - length) := ((wall i).1, compactExterior fits (col i))
  have pickInj : Function.Injective pick := by
    intro i j eq
    apply inj
    have sides : (wall i).1 = (wall j).1 := congrArg (fun p : Bool × Fin (m - length) => p.1) eq
    have columns : col i = col j := compactExterior_injective fits (congrArg Prod.snd eq)
    exact Prod.ext sides (congrArg Subtype.val columns)
  have count := Fintype.card_le_of_injective pick pickInj
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using count

end ExteriorWalls

section Order

variable {m start length : Nat} {first : Bool} {word : Fin m → Junction}

private def upward (first : Bool) (word : Fin m → Junction) (j : Fin m) : Bool :=
  (word j == .north) ^^ tunnelPhase first word j.castSucc

private theorem upward_succ (run : AlternatingRun word start length) (j : Fin m)
    (lower : start ≤ j.val) (upper : j.val + 1 < start + length) :
    upward first word ⟨j.val + 1, by have := run.fits; omega⟩ = upward first word j := by
  let k : Fin m := ⟨j.val + 1, by have := run.fits; omega⟩
  have next : word k = (word j).reflectRows := run.alternates j lower upper
  have col : k.castSucc = j.succ := rfl
  have ray := run.rays j lower (by omega)
  change upward first word k = _
  rw [upward, next, col, tunnelPhase_succ, ray, Bool.xor_true, upward]
  cases letter : word j <;> cases p : tunnelPhase first word j.castSucc <;>
    simp_all [Junction.reflectRows, Junction.switchWalls]

private theorem upward_const (run : AlternatingRun word start length) (nonempty : 0 < length) :
    ∃ asc : Bool, ∀ j : Fin m, start ≤ j.val → j.val < start + length → upward first word j = asc := by
  have fits := run.fits
  let asc := upward first word ⟨start, by omega⟩
  refine ⟨asc, ?_⟩
  have eq (k : Nat) (lower : start ≤ k) (upper : k < start + length) :
      upward first word ⟨k, by omega⟩ = asc := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases atStart : start = k
      · subst k
        rfl
      · let prev : Fin m := ⟨k - 1, by omega⟩
        have same := upward_succ (first := first) run prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
        have next : (⟨prev.val + 1, by dsimp [prev]; omega⟩ : Fin m) = ⟨k, by omega⟩ := by
          apply Fin.ext
          dsimp [prev]
          omega
        rw [next] at same
        exact same.trans (ih (k - 1) (by omega) (by omega) (by omega))
  intro j lower upper
  exact eq j.val lower upper

variable (layout : TunnelWallOrder first word)

private def rank (i : Fin (m + 1)) (side : Bool) : Nat := (layout.wallRank (side, i)).val

private def before (asc : Bool) (i j : Fin (m + 1)) : Prop :=
  if asc then rank layout i true < rank layout j false
  else rank layout j true < rank layout i false

private theorem before_trans {asc : Bool} {i j k : Fin (m + 1)}
    (ij : before layout asc i j) (jk : before layout asc j k) : before layout asc i k := by
  have mid : rank layout j false < rank layout j true := layout.ordered j
  cases asc <;> simp only [before, Bool.false_eq_true, ↓reduceIte] at ij jk ⊢ <;> omega

private theorem before_rank {asc : Bool} {i j : Fin (m + 1)}
    (ij : before layout asc i j) (a b : Bool) :
    if asc then rank layout i a < rank layout j b else rank layout j b < rank layout i a := by
  have li : rank layout i false < rank layout i true := layout.ordered i
  have lj : rank layout j false < rank layout j true := layout.ordered j
  cases asc <;> cases a <;> cases b <;>
    simp only [before, Bool.false_eq_true, ↓reduceIte] at ij ⊢ <;> omega

private theorem step_before (j : Fin m) (ray : (word j).switchWalls = true) :
    before layout (upward first word j) j.castSucc j.succ := by
  have move := layout.step j
  cases letter : word j <;> cases p : tunnelPhase first word j.castSucc <;>
    simp_all [Junction.switchWalls, upward, before, rank, TunnelStep, BelowTunnel, wallInterval]

private theorem run_order (run : AlternatingRun word start length) (nonempty : 0 < length) :
    ∃ asc : Bool, ∀ (i j : Fin (m + 1)), start ≤ i.val → i.val < j.val →
      j.val ≤ start + length → before layout asc i j := by
  obtain ⟨asc, directions⟩ := upward_const (first := first) run nonempty
  refine ⟨asc, ?_⟩
  intro i j lower lt upper
  induction j using Fin.induction with
  | zero => simp at lt
  | succ k ih =>
    simp only [Fin.val_succ] at lt upper
    have kUpper : k.val < start + length := by omega
    by_cases same : i = k.castSucc
    · subst i
      have ordered := step_before layout k (run.rays k lower kUpper)
      rw [directions k lower kUpper] at ordered
      exact ordered
    · have ilt : i.val < k.val := by
        have ne : i.val ≠ k.val := fun eq => same (Fin.ext eq)
        omega
      have kLower : start ≤ k.val := by omega
      have ordered := step_before layout k (run.rays k kLower kUpper)
      rw [directions k kLower kUpper] at ordered
      exact before_trans layout (ih ilt (by simpa only [Fin.val_castSucc] using Nat.le_of_lt kUpper)) ordered

/-- A nonempty alternating ray run orders its tunnels all upwards or all
downwards. -/
theorem AlternatingRun.tunnels_monotone (run : AlternatingRun word start length) (nonempty : 0 < length) :
    ∃ asc : Bool, ∀ (i j : Fin (m + 1)), start ≤ i.val → i.val < j.val → j.val ≤ start + length →
      if asc then BelowTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j)
      else BelowTunnel (wallInterval layout.wallRank j) (wallInterval layout.wallRank i) := by
  obtain ⟨asc,order⟩ := run_order layout run nonempty
  exact ⟨asc,fun i j lower lt upper => order i j lower lt upper⟩

/-- An alternating run with more ray cuts than exterior walls has an
empty tunnel immediately before one of its cuts. A wall in another run
tunnel cannot obstruct the site because the run tunnels are disjoint. -/
theorem AlternatingRun.exists_empty_tunnel (run : AlternatingRun word start length)
    (many : 2 * (m - length) < length) :
    ∃ j : Fin m, start ≤ j.val ∧ j.val < start + length ∧ TunnelHasEmptyInterior layout j.castSucc := by
  classical
  have fits := run.fits
  obtain ⟨asc, order⟩ := run_order layout run (by omega)
  let cut (i : Fin length) : Fin m := ⟨start + i.val, by have := i.isLt; omega⟩
  let col (i : Fin length) : Fin (m + 1) := (cut i).castSucc
  have within (i : Fin length) : start ≤ (col i).val ∧ (col i).val < start + length := by
    change start ≤ start + i.val ∧ start + i.val < start + length
    have := i.isLt
    omega
  have clear : ∃ i, TunnelHasEmptyInterior layout (col i) := by
    by_contra! blocked
    simp only [TunnelHasEmptyInterior, not_forall, not_not] at blocked
    choose wall hit using blocked
    have interior (i) :
        rank layout (col i) false < rank layout (wall i).2 (wall i).1 ∧
          rank layout (wall i).2 (wall i).1 < rank layout (col i) true := by
      have inside := hit i
      change BetweenWalls (rank layout (col i) false) (rank layout (col i) true)
        (rank layout (wall i).2 (wall i).1) at inside
      have ordered : rank layout (col i) false < rank layout (col i) true := layout.ordered _
      unfold BetweenWalls at inside
      omega
    have outside i : (wall i).2.val < start ∨ start + length < (wall i).2.val := by
      by_contra! withinWall
      have ⟨left, right⟩ := interior i
      rcases lt_trichotomy (wall i).2.val (col i).val with lt | eq | gt
      · have localOrder := order _ _ withinWall.1 lt (within i).2.le
        have lo := before_rank layout localOrder (wall i).1 false
        have hi := before_rank layout localOrder (wall i).1 true
        cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at lo hi <;> omega
      · have same : (wall i).2 = col i := Fin.ext eq
        rw [same] at left right
        cases side : (wall i).1 <;> simp [side] at left right <;> omega
      · have localOrder := order _ _ (within i).1 gt withinWall.2
        have lo := before_rank layout localOrder false (wall i).1
        have hi := before_rank layout localOrder true (wall i).1
        cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at lo hi <;> omega
    have separate {i j : Fin length} (lt : i.val < j.val) (eq : wall i = wall j) : False := by
      have colLt : (col i).val < (col j).val := by change start + i.val < start + j.val; omega
      have localOrder := order _ _ (within i).1 colLt (within j).2.le
      have first := interior i
      have second := interior j
      rw [eq] at first
      cases asc <;> simp only [before, Bool.false_eq_true, ↓reduceIte] at localOrder <;> omega
    have inj : Function.Injective wall := by
      intro i j eq
      by_contra ne
      rcases lt_or_gt_of_ne (mt Fin.ext ne : i.val ≠ j.val) with lt | gt
      · exact separate lt eq
      · exact separate gt eq.symm
    have count := card_le_exterior_walls fits wall outside inj
    rw [Fintype.card_fin] at count
    omega
  obtain ⟨i, clear⟩ := clear
  exact ⟨cut i, (within i).1, (within i).2, clear⟩

end Order

section Bands

variable {n start length : Nat} {first : Bool} {word : Fin (n + 2) → Junction}
  (layout : TunnelWallOrder first word)

private def candidate (run : AlternatingRun word start length) (i : Fin ((length - 1) / 2)) : Fin n :=
  ⟨start + 2 * i.val, by have := run.fits; have := i.isLt; omega⟩

private theorem candidate_fits (run : AlternatingRun word start length) (i : Fin ((length - 1) / 2)) :
    start ≤ (candidate run i).val ∧ (candidate run i).val + 3 ≤ start + length := by
  have := i.isLt
  dsimp [candidate]
  omega

/-- Any three consecutive cuts inside an alternating run form an
alternating block. -/
theorem AlternatingRun.isAlternating (run : AlternatingRun word start length) (p : Fin n)
    (lower : start ≤ p.val) (upper : p.val + 3 ≤ start + length) :
    IsAlternating word p := by
  have s₀ : (blockCut p 0).val = p.val := by simp [blockCut]
  have s₁ : (blockCut p 1).val = p.val + 1 := rfl
  have s₂ : (blockCut p 2).val = p.val + 2 := rfl
  have next := run.alternates (blockCut p 0) (by omega) (by omega)
  have next' := run.alternates (blockCut p 1) (by omega) (by omega)
  rw [show (⟨(blockCut p 0).val + 1, by have := run.fits; omega⟩ : Fin (n + 2)) =
    blockCut p 1 from Fin.ext (by change (blockCut p 0).val + 1 = (blockCut p 1).val; omega)] at next
  rw [show (⟨(blockCut p 1).val + 1, by have := run.fits; omega⟩ : Fin (n + 2)) =
    blockCut p 2 from Fin.ext (by change (blockCut p 1).val + 1 = (blockCut p 2).val; omega)] at next'
  exact ⟨run.rays _ (by omega) (by omega), next, by rw [next', next, Junction.reflectRows_reflectRows]⟩

/-- All three-cut contraction sites in one alternating run give the same
word. A cut that shifts by two at only one of the sites keeps its letter
because its original and shifted positions lie in the alternating run. -/
theorem contract_eq_of_same_run (run : AlternatingRun word start length) {p q : Fin n}
    (pLower : start ≤ p.val) (pUpper : p.val + 3 ≤ start + length)
    (qLower : start ≤ q.val) (qUpper : q.val + 3 ≤ start + length) :
    contract word p = contract word q := by
  funext j
  have period (lower : start ≤ j.val) (upper : j.val + 3 ≤ start + length) :
      word ⟨j.val + 2, by have := j.isLt; omega⟩ = word ⟨j.val, by have := j.isLt; omega⟩ :=
    (run.isAlternating j lower upper).last
  by_cases jp : j.val ≤ p.val <;> by_cases jq : j.val ≤ q.val <;>
    simp only [contract, Function.comp_apply, keepCut, jp, jq, ↓reduceIte]
  · exact (period (by omega) (by omega)).symm
  · exact period (by omega) (by omega)

private def InBand (p : Fin n) (x : Nat) : Prop :=
  min (blockRank layout p 1 false) (blockRank layout p 2 false) ≤ x ∧
    x ≤ max (blockRank layout p 1 true) (blockRank layout p 2 true)

private theorem band_bounds {asc : Bool} {p : Fin n} {x : Nat}
    (middle : before layout asc (blockColumn p 1) (blockColumn p 2)) :
    InBand layout p x ↔
      if asc then rank layout (blockColumn p 1) false ≤ x ∧ x ≤ rank layout (blockColumn p 2) true
      else rank layout (blockColumn p 2) false ≤ x ∧ x ≤ rank layout (blockColumn p 1) true := by
  have lower := before_rank layout middle false false
  have upper := before_rank layout middle true true
  change min (rank layout (blockColumn p 1) false) (rank layout (blockColumn p 2) false) ≤ x ∧
    x ≤ max (rank layout (blockColumn p 1) true) (rank layout (blockColumn p 2) true) ↔ _
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at lower upper ⊢ <;> omega

private theorem middle_order {p : Fin n} (range : start ≤ p.val ∧ p.val + 3 ≤ start + length) :
    start ≤ (blockColumn p 1).val ∧ (blockColumn p 1).val < (blockColumn p 2).val ∧
      (blockColumn p 2).val ≤ start + length := by
  change start ≤ p.val + 1 ∧ p.val + 1 < p.val + 2 ∧ p.val + 2 ≤ start + length
  omega

private theorem inside_run (p : Fin n) (range : start ≤ p.val ∧ p.val + 3 ≤ start + length)
    {asc : Bool} (order : ∀ i j : Fin (n + 3), start ≤ i.val → i.val < j.val →
      j.val ≤ start + length → before layout asc i j)
    (w : Wall n) (hit : InBand layout p (retainedRank layout p w)) :
    (keepColumn p w.2).val < start ∨ start + length < (keepColumn p w.2).val := by
  let col := keepColumn p w.2
  let a := blockColumn p 1
  let b := blockColumn p 2
  by_contra! inside
  have ⟨startA, ab, endB⟩ := middle_order range
  have hit' := (band_bounds layout (order a b startA ab endB)).mp hit
  have ne := keep_away_from_removed p w.2
  have pos : col.val < a.val ∨ b.val < col.val := by
    have na : col.val ≠ a.val := fun eq => ne.1 (Fin.ext eq)
    have nb : col.val ≠ b.val := fun eq => ne.2 (Fin.ext eq)
    change col.val ≠ p.val + 1 at na
    change col.val ≠ p.val + 2 at nb
    change col.val < p.val + 1 ∨ p.val + 2 < col.val
    omega
  change start ≤ col.val ∧ col.val ≤ start + length at inside
  rcases pos with left | right
  · have move := order col a inside.1 left (le_trans (Nat.le_of_lt ab) endB)
    have low := before_rank layout move w.1 false
    have high := before_rank layout move w.1 true
    change (if asc then rank layout a false ≤ rank layout col w.1 ∧ rank layout col w.1 ≤ rank layout b true
      else rank layout b false ≤ rank layout col w.1 ∧ rank layout col w.1 ≤ rank layout a true) at hit'
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at low high hit' <;> omega
  · have move := order b col (le_trans startA (Nat.le_of_lt ab)) right inside.2
    have low := before_rank layout move false w.1
    have high := before_rank layout move true w.1
    change (if asc then rank layout a false ≤ rank layout col w.1 ∧ rank layout col w.1 ≤ rank layout b true
      else rank layout b false ≤ rank layout col w.1 ∧ rank layout col w.1 ≤ rank layout a true) at hit'
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at low high hit' <;> omega

private theorem disjoint_bands {asc : Bool} (p q : Fin n)
    (rp : start ≤ p.val ∧ p.val + 3 ≤ start + length)
    (rq : start ≤ q.val ∧ q.val + 3 ≤ start + length) (separated : p.val + 2 < q.val + 1)
    (order : ∀ i j : Fin (n + 3), start ≤ i.val → i.val < j.val →
      j.val ≤ start + length → before layout asc i j)
    (x : Nat) (hitP : InBand layout p x) (hitQ : InBand layout q x) : False := by
  have ⟨sp, midP, ep⟩ := middle_order rp
  have ⟨sq, midQ, eq⟩ := middle_order rq
  have p' := (band_bounds layout (order _ _ sp midP ep)).mp hitP
  have q' := (band_bounds layout (order _ _ sq midQ eq)).mp hitQ
  have sep := order (blockColumn p 2) (blockColumn q 1) (le_trans sp (Nat.le_of_lt midP))
    separated (le_trans (Nat.le_of_lt midQ) eq)
  cases asc <;> simp only [before, Bool.false_eq_true, ↓reduceIte] at p' q' sep <;> omega

/-- An alternating run has a clear contraction site whenever there are
more disjoint internal pairs than walls outside the run. The bound counts
the columns before and after the run, excluding its two endpoint columns. -/
theorem exists_clear_band (run : AlternatingRun word start length)
    (many : 2 * (n + 2 - length) < (length - 1) / 2) :
    ∃ p : Fin n, start ≤ p.val ∧ p.val + 3 ≤ start + length ∧
      IsAlternating word p ∧ BandClear layout p := by
  obtain ⟨asc, order⟩ := run_order layout run (by omega)
  have clear : ∃ i : Fin ((length - 1) / 2), BandClear layout (candidate run i) := by
    classical
    by_contra! blocked
    have witness (i : Fin ((length - 1) / 2)) :
        ∃ w : Wall n, InBand layout (candidate run i) (retainedRank layout (candidate run i) w) := by
      have missing := blocked i
      simp only [BandClear, not_forall, not_or, not_lt] at missing
      exact missing
    choose wall hit using witness
    let retained (i : Fin ((length - 1) / 2)) : Wall (n + 2) :=
      ((wall i).1, keepColumn (candidate run i) (wall i).2)
    have outside i := inside_run layout _ (candidate_fits run i) order _ (hit i)
    have inj : Function.Injective retained := by
      intro i j eq
      by_contra ne
      have sameRank :
          retainedRank layout (candidate run i) (wall i) = retainedRank layout (candidate run j) (wall j) :=
        congrArg (fun w : Wall (n + 2) => (layout.wallRank w).val) eq
      have separated {a b : Fin ((length - 1) / 2)} (lt : a.val < b.val) :
          (candidate run a).val + 2 < (candidate run b).val + 1 := by
        dsimp [candidate]
        omega
      rcases lt_or_gt_of_ne (mt Fin.ext ne : i.val ≠ j.val) with lt | gt
      · exact disjoint_bands layout _ _ (candidate_fits run i) (candidate_fits run j)
          (separated lt) order _ (hit i) (sameRank.symm ▸ hit j)
      · exact disjoint_bands layout _ _ (candidate_fits run j) (candidate_fits run i)
          (separated gt) order _ (hit j) (sameRank ▸ hit i)
    have count := card_le_exterior_walls run.fits retained outside inj
    rw [Fintype.card_fin] at count
    omega
  obtain ⟨i, clear⟩ := clear
  have ⟨lower, upper⟩ := candidate_fits run i
  exact ⟨candidate run i, lower, upper, run.isAlternating _ lower upper, clear⟩

/-- A long alternating run can be contracted at any position in the word,
since all its possible sites have the same result as a clear one. -/
theorem flatFoldable_contract_long_run (layout : TunnelWallOrder first word)
    (run : AlternatingRun word start length) (many : 2 * (n + 2 - length) < (length - 1) / 2)
    {p : Fin n} (lower : start ≤ p.val) (upper : p.val + 3 ≤ start + length) :
    FlatFoldable (Assignment.fromJunctions first (contract word p)) := by
  obtain ⟨site, siteLower, siteUpper, alternating, clear⟩ := exists_clear_band layout run many
  rw [contract_eq_of_same_run run lower upper siteLower siteUpper]
  exact flatFoldable_contract layout alternating clear

end Bands

end MapFolding.AlternatingRayContraction
