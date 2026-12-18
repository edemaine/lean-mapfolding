import MapFolding.GluingSearch
import MapFolding.StripCost
import MapFolding.PreparationCost
import MapFolding.FacingCache
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Compose the costed gluing oracles with the actual recurrence query
program. The oracle interpreter uses shared candidate and station tables
for each exterior opening. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean

private abbrev Work := TimeM Nat

private theorem allM_ret {α : Type} (test : α → Work Bool) (items : List α) :
    (items.allM test).ret = items.all fun item => (test item).ret := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.allM_cons, List.all_cons, TimeM.ret_bind]
    cases h : (test a).ret <;> simp [ih]

private theorem allM_time_le {α : Type} (test : α → Work Bool) (items : List α) (budget : Nat)
    (bound : ∀ a, (test a).time ≤ budget) : (items.allM test).time ≤ items.length * budget := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    simp only [List.allM_cons, TimeM.time_bind, List.length_cons, Nat.succ_mul]
    have first := bound a
    cases (test a).ret <;> (simp; omega)

private def vertexWork {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : Work Bool :=
  (List.finRange 3).allM fun p => do
    TimeM.tick 4
    if v.active p then return true
    checkCapWork word exterior v.state (v.port p)

@[simp] private theorem vertexWork_ret {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) :
    (vertexWork v).ret =
      (List.finRange 3).all (fun p => v.active p || checkCap word exterior v.state (v.port p)) := by
  rw [vertexWork, allM_ret]
  congr 1
  funext p
  cases v.active p <;> simp

private theorem vertexWork_bound {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : (vertexWork v).time ≤ 507 * (word.length + 1) := by
  rw [vertexWork]
  have perPort (p : Fin 3) :
      (do
         TimeM.tick (4 : Nat)
         if v.active p then return true
         checkCapWork word exterior v.state (v.port p) : Work Bool).time ≤ 169 * (word.length + 1) := by
    have cap := checkCapWork_bound word exterior v.state (v.port p)
    cases v.active p <;> (simp; omega)
  have time := allM_time_le _ (List.finRange 3) _ perPort
  rw [List.length_finRange] at time
  exact time.trans (by omega)

private theorem guarded_time_le (flag : Bool) (body : Work Bool) :
    (if flag then body else pure false : Work Bool).time ≤ body.time := by
  cases flag <;> simp

private theorem guarded_ret (flag : Bool) (body : Work Bool) :
    (if flag then body else pure false : Work Bool).ret = (flag && body.ret) := by
  cases flag <;> rfl

private def rankComparison {n : Nat} (leftRank rightRank : Option Nat) (left : Option (Mouth n)) : Bool :=
  match leftRank, rightRank, left with
  | some i, some j, some m => if m.rightward then decide (i < j) else decide (j < i)
  | _, _, _ => true

private def rankGuardAt {word : List Junction} {exterior : Fin (word.length + 2)}
    (a b : Prepared word exterior) (left : Option (Mouth word.length)) : Bool :=
  rankComparison a.candidate.rank? b.candidate.rank? left

private def rankGuard {word : List Junction} {exterior : Fin (word.length + 2)}
    (a b : Prepared word exterior) (p : Fin 3) : Bool :=
  rankGuardAt a b (mouth word a.state.gluing (a.port p))

private def edgeWork {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (v u : Fin vertices) : Work Bool := do
  -- Array reads, the two separation tests, and the rank guard's mouth.
  TimeM.tick (128 + 12 * (word.length + 1))
  match (separation candidate).portOf v u, (separation candidate).portOf u v with
  | some p, some q =>
    let a := candidate v
    let b := candidate u
    if rankGuard a b p then checkPortsWork word a.state b.state (a.port p) (b.port q) else return false
  | _, _ => return false

@[simp] private theorem edgeWork_ret {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (v u : Fin vertices) :
    (edgeWork candidate v u).ret = edge candidate v u := by
  simp only [edgeWork, edge, TimeM.ret_bind]
  cases (separation candidate).portOf v u <;> cases (separation candidate).portOf u v <;>
    simp only [TimeM.ret_pure]
  rename_i vp up
  rw [guarded_ret (rankGuard (candidate v) (candidate u) vp), checkPortsWork_ret]
  cases vr : (candidate v).candidate.rank? <;> cases ur : (candidate u).candidate.rank? <;>
    cases m : mouth word (candidate v).state.gluing ((candidate v).port vp) <;>
    simp [rankGuard, rankGuardAt, rankComparison, vr, ur, m]

private theorem edgeWork_bound {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (v u : Fin vertices) :
    (edgeWork candidate v u).time ≤ 216 * (word.length + 1) := by
  cases p : (separation candidate).portOf v u with
  | none => simp [edgeWork, p]; omega
  | some vp =>
    cases q : (separation candidate).portOf u v with
    | none => simp [edgeWork, p, q]; omega
    | some up =>
      have ports := checkPortsWork_bound word (candidate v).state (candidate u).state
        ((candidate v).port vp) ((candidate u).port up)
      simp only [edgeWork, TimeM.time_bind, TimeM.time_tick, p, q]
      have time := guarded_time_le (rankGuard (candidate v) (candidate u) vp) (checkPortsWork word (candidate v).state (candidate u).state
        ((candidate v).port vp) ((candidate u).port up))
      exact (Nat.add_le_add_left (time.trans ports) _).trans (by omega)

private def joinWork {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (v u : Fin vertices) : Work Bool := do
  TimeM.tick 8
  if !(← vertexWork (candidate v)) then return false
  if !(← vertexWork (candidate u)) then return false
  if !(← edgeWork candidate v u) then return false
  -- A fixed number of separation and prefix-count table operations.
  TimeM.tick 128
  return edgeAccounts candidate counts v u

@[simp] private theorem joinWork_ret {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (v u : Fin vertices) :
    let vertexOK := fun v =>
      (List.finRange 3).all fun p => (candidate v).active p || checkCap word exterior (candidate v).state ((candidate v).port p)
    (joinWork candidate counts v u).ret =
      (vertexOK v && vertexOK u && edge candidate v u && edgeAccounts candidate counts v u) := by
  dsimp only
  rw [← vertexWork_ret, ← vertexWork_ret, ← edgeWork_ret]
  cases hv : (vertexWork (candidate v)).ret <;>
    cases hu : (vertexWork (candidate u)).ret <;> cases he : (edgeWork candidate v u).ret <;>
    simp only [joinWork, TimeM.ret_bind, TimeM.ret_pure, hv, hu, he, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]

private theorem joinWork_bound {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (v u : Fin vertices) : (joinWork candidate counts v u).time ≤ 1366 * (word.length + 1) := by
  have vBound := vertexWork_bound (candidate v)
  have uBound := vertexWork_bound (candidate u)
  have edgeBound := edgeWork_bound candidate v u
  cases hv : (vertexWork (candidate v)).ret <;>
    cases hu : (vertexWork (candidate u)).ret <;> cases he : (edgeWork candidate v u).ret <;>
    (simp only [joinWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hv, hu, he,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega)

private def queryWork {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    {α : Type} : HiddenTree.Query vertices 3 α → Work α
  | .separate v u => do
    TimeM.tick 64
    return (separation candidate).portOf v u
  | .leafEdge v u | .openEdge v u => joinWork candidate counts v u

/-- Interpret recurrence queries using array lookups in the prepared
candidate table and the boundary station-count table. -/
def answerWork (word : List Junction) (exterior : Fin (word.length + 2)) {α : Type}
    (q : HiddenTree.Query (Prepared.all word exterior).length 3 α) : Work α :=
  let table := (Prepared.all word exterior).toArray
  let counts := BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)
  let lookup (i : Fin (Prepared.all word exterior).length) :=
    table[i.val]'(by rw [show table.size = (Prepared.all word exterior).length by simp [table]]; exact i.isLt)
  queryWork lookup counts q

@[simp] theorem answerWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) {α : Type}
    (q : HiddenTree.Query (Prepared.all word exterior).length 3 α) :
    (answerWork word exterior q).ret =
      (searchOracles word exterior (fun v p => checkCap word exterior v.state (v.port p))).answer q := by
  rw [searchOracles_answer_eq]
  have get : (fun i : Fin (Prepared.all word exterior).length => (Prepared.all word exterior)[i.val]) =
      (Prepared.all word exterior).get := by funext i; rfl
  cases q <;> simp [answerWork, queryWork, get]

theorem answerWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) {α : Type}
    (q : HiddenTree.Query (Prepared.all word exterior).length 3 α) :
    (answerWork word exterior q).time ≤ 1366 * (word.length + 1) := by
  cases q <;> simp only [answerWork, queryWork]
  · simp; omega
  · exact joinWork_bound _ _ _ _
  · exact joinWork_bound _ _ _ _

/-- Run the recurrence at one exterior opening, charging the concrete
work of each query. -/
def solveAtQueryWork (word : List Junction) (exterior : Fin (word.length + 2)) : Work Bool :=
  let o := searchOracles word exterior fun v p => checkCap word exterior v.state (v.port p)
  (HiddenTree.solveQueries o).liftM (answerWork word exterior)

@[simp] theorem solveAtQueryWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtQueryWork word exterior).ret = solveAt word exterior := by
  rw [solveAtQueryWork, Cslib.FreeM.timeMRet_liftM, solveAt, solve, ← HiddenTree.eval_solveQueries]
  simp only [Cslib.FreeM.eval, answerWork_ret]

theorem solveAtQueryWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtQueryWork word exterior).time ≤ 1366 * (word.length + 1) * (1728 * (word.length + 1) ^ 4) ^ 2 := by
  let o := searchOracles word exterior fun v p => checkCap word exterior v.state (v.port p)
  let program := HiddenTree.solveQueries o
  let weight : {α : Type} → HiddenTree.Query (Prepared.all word exterior).length 3 α → Nat :=
    fun {_} q => (answerWork word exterior q).time
  have timeEq : (solveAtQueryWork word exterior).time = program.cost o.answer weight := by
    have same : (fun {α : Type} (q : HiddenTree.Query (Prepared.all word exterior).length 3 α) =>
        (⟨o.answer q, weight q⟩ : Work α)) = (@answerWork word exterior) := by
      funext α q
      exact TimeM.ext (by simp [o]) rfl
    simp only [solveAtQueryWork, Cslib.FreeM.cost, same, program, o]
  rw [timeEq]
  exact (Cslib.FreeM.cost_le_mul_countQueries o.answer weight (answerWork_bound word exterior) program).trans
    (Nat.mul_le_mul_left _ (search_query_bound word exterior _))

/-- The query work across the exterior openings tried by the solver. -/
def solveWordQueryWork (word : List Junction) : Work Bool :=
  (List.finRange (word.length + 2)).anyM (solveAtQueryWork word)

theorem solveWordQueryWork_ret (word : List Junction) :
    (solveWordQueryWork word).ret = solveWord word := by
  simp [solveWordQueryWork, solveWord, HiddenTree.anyWork_ret]

/-- The concrete oracle work of the executable recurrence is bounded
by a degree-ten polynomial, including the trials at all openings. -/
theorem solveWordQueryWork_bound (word : List Junction) :
    (solveWordQueryWork word).time ≤
      (word.length + 2) * (1366 * (word.length + 1) * (1728 * (word.length + 1) ^ 4) ^ 2) := by
  simpa only [solveWordQueryWork, List.length_finRange] using
    HiddenTree.anyWork_bound (solveAtQueryWork word) (List.finRange (word.length + 2)) _
      (solveAtQueryWork_bound word)

private def arrayAccess {α : Type} (data : Array α) : Σ vertices : Nat, Fin vertices → α :=
  ⟨data.size, fun i => data[i.val]'i.isLt⟩

private def candidateDataWork (word : List Junction) (exterior : Fin (word.length + 2)) :
    Work (Σ vertices : Nat, Fin vertices → Prepared word exterior) :=
  arrayAccess <$> candidateTableWork word exterior

@[simp] private theorem candidateDataWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (candidateDataWork word exterior).ret = ⟨(Prepared.all word exterior).length, (Prepared.all word exterior).get⟩ := by
  rw [candidateDataWork, TimeM.ret_map, candidateTableWork_ret]
  rfl

private def rootWork {word : List Junction} {exterior : Fin (word.length + 2)}
    (entries : List (Fin (word.length + 2) × Nat)) (v : Prepared word exterior) : Work Bool := do
  -- Check the root label and the opening direction, including its
  -- station lookup and direction prefix.
  TimeM.tick (12 * (word.length + 1))
  if v.state.gluing.station == exterior && stationFacesRight word exterior then
    if ← vertexWork v then
      -- Check each station against at most three port interiors.
      TimeM.tick (48 * entries.length)
      return entries.all (accountsFrom v none)
    else return false
  else return false

@[simp] private theorem rootWork_ret {word : List Junction} {exterior : Fin (word.length + 2)}
    (entries : List (Fin (word.length + 2) × Nat)) (v : Prepared word exterior) :
    (rootWork entries v).ret =
      (v.state.gluing.station == exterior && stationFacesRight word exterior &&
        ((List.finRange 3).all fun p => v.active p || checkCap word exterior v.state (v.port p)) &&
        entries.all (accountsFrom v none)) := by
  simp only [rootWork, TimeM.ret_bind]
  split <;> simp_all
  split <;> simp_all

private theorem rootWork_bound {word : List Junction} {exterior : Fin (word.length + 2)}
    (entries : List (Fin (word.length + 2) × Nat)) (size : entries.length ≤ word.length + 2)
    (v : Prepared word exterior) : (rootWork entries v).time ≤ 615 * (word.length + 1) := by
  have vertex := vertexWork_bound v
  simp only [rootWork, TimeM.time_bind, TimeM.time_tick]
  split
  · simp only [TimeM.time_bind]
    split <;> (simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]; omega)
  · simp only [TimeM.time_pure]
    omega

private def driveFromTablesWork (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    (run : {α : Type} → HiddenTree.Query vertices 3 α → Work α) : Work Bool := do
  let cap := fun (v : Prepared word exterior) p => checkCap word exterior v.state (v.port p)
  let o : HiddenTree.Oracles _ 3 := oraclesFromTables word exterior candidate entries counts cap
  let ss ← HiddenTree.scheduleWork (separation candidate)
  HiddenTree.solveDriverWork o ss run (fun v => rootWork entries (candidate v))

private theorem scheduleFromTables_ret (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts) :
    let cap := fun v p => checkCap word exterior v.state (v.port p)
    (HiddenTree.scheduleWork (separation candidate)).ret =
      HiddenTree.schedule (oraclesFromTables word exterior candidate entries counts cap) := by
  dsimp only
  apply HiddenTree.scheduleWork_ret

private theorem queryWork_fromTables_ret (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    {α : Type} (q : HiddenTree.Query vertices 3 α) :
    let cap := fun v p => checkCap word exterior v.state (v.port p)
    (queryWork candidate counts q).ret =
      (oraclesFromTables word exterior candidate entries counts cap).answer q := by
  cases q <;> simp [queryWork, HiddenTree.Oracles.answer, oraclesFromTables, HiddenTree.Oracles.ofSeparation]

private theorem driveFromTablesWork_ret (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    (run : {α : Type} → HiddenTree.Query vertices 3 α → Work α)
    (agree : ∀ {α} (q : HiddenTree.Query vertices 3 α), (run q).ret =
      (oraclesFromTables word exterior candidate entries counts
        (fun v p => checkCap word exterior v.state (v.port p))).answer q) :
    let cap := fun v p => checkCap word exterior v.state (v.port p)
    (driveFromTablesWork word exterior candidate entries counts run).ret =
      HiddenTree.solve (oraclesFromTables word exterior candidate entries counts cap) := by
  let cap := fun (v : Prepared word exterior) p => checkCap word exterior v.state (v.port p)
  let o := oraclesFromTables word exterior candidate entries counts cap
  have driver := HiddenTree.solveDriverWork_ret o (fun {_} q => run q)
    (fun v => rootWork entries (candidate v)) agree (fun v => rootWork_ret entries (candidate v))
  change (driveFromTablesWork word exterior candidate entries counts run).ret = HiddenTree.solve o
  unfold driveFromTablesWork
  rw [TimeM.ret_bind, scheduleFromTables_ret word exterior candidate entries counts]
  exact driver

/-- The complete costed search at one exterior opening. The station and
candidate tables are built once and used by both the schedule and the
driver. -/
def solveAtWork (word : List Junction) (exterior : Fin (word.length + 2)) : Work Bool := do
  let ⟨_, candidate⟩ ← candidateDataWork word exterior
  let (entries, counts) ← stationDataWork word exterior
  driveFromTablesWork word exterior candidate entries counts (queryWork candidate counts)

@[simp] theorem solveAtWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtWork word exterior).ret = solveAt word exterior := by
  rw [solveAtWork, TimeM.ret_bind, candidateDataWork_ret]
  simp only [TimeM.ret_bind, stationDataWork_ret, solveAt, solve, searchOracles_eq_fromTables]
  exact driveFromTablesWork_ret word exterior _ _ _ _ (queryWork_fromTables_ret word exterior _ _ _)

private def driverBudget (length vertices queryBudget : Nat) : Nat :=
  let states := vertices * 3
  let rootBudget := 615 * (length + 1)
  (8 * states + 4 * vertices + 72 * (states * vertices) + 80 * (states * states)) +
    (states + vertices + 8 + states * (vertices + 8 + vertices * (16 * 3 + 16 + 3 * queryBudget)) +
      vertices * (16 * 3 + 8 + rootBudget))

private theorem driveFromTablesWork_bound (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    (size : entries.length ≤ word.length + 2)
    (run : {α : Type} → HiddenTree.Query vertices 3 α → Work α) (queryBudget : Nat)
    (agree : ∀ {α} (q : HiddenTree.Query vertices 3 α), (run q).ret =
      (oraclesFromTables word exterior candidate entries counts
        (fun v p => checkCap word exterior v.state (v.port p))).answer q)
    (priced : ∀ {α} (q : HiddenTree.Query vertices 3 α), (run q).time ≤ queryBudget) :
    (driveFromTablesWork word exterior candidate entries counts run).time ≤
      driverBudget word.length vertices queryBudget := by
  let cap := fun (v : Prepared word exterior) p => checkCap word exterior v.state (v.port p)
  let o : HiddenTree.Oracles _ 3 := oraclesFromTables word exterior candidate entries counts cap
  have drive := HiddenTree.solveDriverWork_bound o run
    (fun v => rootWork entries (candidate v)) agree queryBudget _ priced
    (fun v => rootWork_bound entries size (candidate v))
  have schedule := HiddenTree.scheduleWork_bound (separation candidate)
  have logBound : Nat.clog 2 (vertices * 3) ≤ vertices * 3 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have schedule' :
      (HiddenTree.scheduleWork (separation candidate)).time ≤
        8 * (vertices * 3) + 4 * vertices + 72 * ((vertices * 3) * vertices) + 80 * ((vertices * 3) * (vertices * 3)) :=
    schedule.trans (by gcongr)
  unfold driveFromTablesWork
  rw [TimeM.time_bind, scheduleFromTables_ret word exterior candidate entries counts]
  exact Nat.add_le_add schedule' drive

private theorem driverBudget_mono (length queryBudget : Nat) :
    Monotone (fun vertices => driverBudget length vertices queryBudget) := by
  intro a b ab
  dsimp only [driverBudget]
  gcongr

/-- A word-length polynomial bounding preparation, schedule construction,
table filling and the root scan at one opening. -/
def openingWorkBudget (length : Nat) : Nat :=
  let n := length + 1
  (36 * n ^ 4 * (160 * n + 8) + 576 * n ^ 4) +
    ((length + 2) * (32 * n + 3) + (4 * n + 1) * (2 * (length + 3))) +
    driverBudget length (576 * n ^ 4) (1366 * n)

theorem solveAtWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtWork word exterior).time ≤ openingWorkBudget word.length := by
  have entryLength : (stationEntries word exterior).length ≤ word.length + 2 := by
    unfold stationEntries
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have count := Prepared.length_all_bound word exterior
  let cs := (Prepared.all word exterior).get
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  have priced {α : Type} (q : HiddenTree.Query (Prepared.all word exterior).length 3 α) :
      (queryWork cs counts q).time ≤ 1366 * (word.length + 1) := by
    cases q <;> simp only [queryWork]
    · simp; omega
    · exact joinWork_bound _ _ _ _
    · exact joinWork_bound _ _ _ _
  have driver := driveFromTablesWork_bound word exterior cs entries counts entryLength
    (queryWork cs counts) _ (queryWork_fromTables_ret word exterior cs entries counts) priced
  have station : (stationDataWork word exterior).time ≤
      (word.length + 2) * (32 * (word.length + 1) + 3) +
        (4 * (word.length + 1) + 1) * (2 * (word.length + 3)) := stationTableWork_bound word exterior
  have candidate : (candidateDataWork word exterior).time ≤
      (36 * (word.length + 1) ^ 4) * (160 * (word.length + 1) + 8) + 576 * (word.length + 1) ^ 4 :=
    candidateTableWork_bound word exterior
  rw [solveAtWork, TimeM.time_bind, candidateDataWork_ret]
  simp only [TimeM.time_bind, stationDataWork_ret, openingWorkBudget]
  rw [Nat.add_assoc]
  exact Nat.add_le_add candidate (Nat.add_le_add station (driver.trans (driverBudget_mono _ _ count)))

/-- The whole search in the word-RAM cost model. Each trial includes
preparation, recurrence bookkeeping, oracle work, and the root scan. -/
def solveWordWork (word : List Junction) : Work Bool := do
  TimeM.tick (word.length + 2)
  (List.finRange (word.length + 2)).anyM (solveAtWork word)

theorem solveWordWork_ret (word : List Junction) :
    (solveWordWork word).ret = solveWord word := by
  simp [solveWordWork, solveWord, HiddenTree.anyWork_ret]

theorem solveWordWork_bound (word : List Junction) :
    (solveWordWork word).time ≤ (word.length + 2) * (openingWorkBudget word.length + 1) := by
  have trials := HiddenTree.anyWork_bound (solveAtWork word) (List.finRange (word.length + 2)) _
    (solveAtWork_bound word)
  simp only [solveWordWork, TimeM.time_bind, TimeM.time_tick, Nat.mul_add, Nat.mul_one]
  rw [List.length_finRange] at trials
  omega

private theorem driverBudget_coarse (length vertices : Nat) :
    driverBudget length vertices (1366 * (length + 1)) ≤ 14000 * (length + 1) * (vertices + 1) ^ 2 := by
  let m := length + 1
  have square : 12294 * m + 1131 ≤ 13425 * m := by dsimp [m]; omega
  have linear : 615 * m + 112 ≤ 728 * m := by dsimp [m]; omega
  have unit : 8 ≤ 8 * m := by dsimp [m]; omega
  calc
    driverBudget length vertices (1366 * (length + 1)) =
        (12294 * m + 1131) * vertices ^ 2 + (615 * m + 112) * vertices + 8 := by
      simp only [driverBudget, m]
      ring
    _ ≤ (13425 * m) * vertices ^ 2 + (728 * m) * vertices + 8 * m := by gcongr
    _ ≤ (14000 * m) * vertices ^ 2 + (28000 * m) * vertices + 14000 * m := by gcongr <;> omega
    _ = 14000 * m * (vertices + 1) ^ 2 := by ring

private theorem candidateBudget_coarse (length : Nat) :
    let m := length + 1
    36 * m ^ 4 * (160 * m + 8) + 576 * m ^ 4 ≤ 6624 * m ^ 5 := by
  let m := length + 1
  have one : 1 ≤ m := Nat.succ_pos _
  have fourth : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right one (by decide)
  have prep : 160 * m + 8 ≤ 168 * m := by omega
  calc
    _ ≤ 36 * m ^ 4 * (168 * m) + 576 * m ^ 5 := by gcongr
    _ = _ := by ring

private theorem stationBudget_coarse (length : Nat) :
    let m := length + 1
    (length + 2) * (32 * m + 3) + (4 * m + 1) * (2 * (length + 3)) ≤ 100 * m ^ 2 := by
  let m := length + 1
  have m2 : length + 2 ≤ 2 * m := by dsimp [m]; omega
  have m3 : length + 3 ≤ 3 * m := by dsimp [m]; omega
  have slots : 4 * m + 1 ≤ 5 * m := by dsimp [m]; omega
  have scan : 32 * m + 3 ≤ 35 * m := by dsimp [m]; omega
  calc
    _ ≤ (2 * m) * (35 * m) + (5 * m) * (2 * (3 * m)) := by gcongr
    _ = _ := by ring

private theorem openingWorkBudget_coarse (length : Nat) :
    openingWorkBudget length ≤ (6724 + 14000 * 577 ^ 2) * (length + 1) ^ 9 := by
  let m := length + 1
  have one : 1 ≤ m := Nat.succ_pos _
  have fifth : m ^ 5 ≤ m ^ 9 := Nat.pow_le_pow_right one (by decide)
  have second : m ^ 2 ≤ m ^ 9 := Nat.pow_le_pow_right one (by decide)
  have slotsBound : 576 * m ^ 4 + 1 ≤ 577 * m ^ 4 := by
    have nonzero : 1 ≤ m ^ 4 := by simpa only [Nat.one_pow] using Nat.pow_le_pow_left one 4
    omega
  have candidates : 36 * m ^ 4 * (160 * m + 8) + 576 * m ^ 4 ≤ 6624 * m ^ 9 :=
    (candidateBudget_coarse length).trans (Nat.mul_le_mul_left _ fifth)
  have stations : (length + 2) * (32 * m + 3) + (4 * m + 1) * (2 * (length + 3)) ≤ 100 * m ^ 9 :=
    (stationBudget_coarse length).trans (Nat.mul_le_mul_left _ second)
  have driver : driverBudget length (576 * m ^ 4) (1366 * m) ≤ (14000 * 577 ^ 2) * m ^ 9 := by
    calc
      _ ≤ 14000 * m * (576 * m ^ 4 + 1) ^ 2 := driverBudget_coarse _ _
      _ ≤ 14000 * m * (577 * m ^ 4) ^ 2 := by gcongr
      _ = (14000 * 577 ^ 2) * m ^ 9 := by ring
  calc
    openingWorkBudget length ≤ 6624 * m ^ 9 + 100 * m ^ 9 + (14000 * 577 ^ 2) * m ^ 9 :=
      Nat.add_le_add (Nat.add_le_add candidates stations) driver
    _ = _ := by ring

/-- An explicit polynomial bound for the entire word-RAM search,
including the trials of all exterior openings. -/
theorem solveWordWork_polynomial (word : List Junction) :
    (solveWordWork word).time ≤ 10000000000 * (word.length + 1) ^ 10 := by
  let m := word.length + 1
  have one : 1 ≤ m := Nat.succ_pos _
  have openings : word.length + 2 ≤ 2 * m := by dsimp [m]; omega
  have nonzero : 1 ≤ m ^ 9 := by simpa only [Nat.one_pow] using Nat.pow_le_pow_left one 9
  calc
    _ ≤ (word.length + 2) * (openingWorkBudget word.length + 1) := solveWordWork_bound word
    _ ≤ (2 * m) * ((6724 + 14000 * 577 ^ 2) * m ^ 9 + m ^ 9) := by
      exact Nat.mul_le_mul openings (Nat.add_le_add (openingWorkBudget_coarse _) nonzero)
    _ = (2 * (6725 + 14000 * 577 ^ 2)) * m ^ 10 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)


/-- The information used repeatedly when testing edges out of a candidate. -/
private structure CandidateCheck (n : Nat) where
  mouths : Vector (Option (Mouth n)) 3
  validCaps : Bool
  state : CandidateState n
  rank : Option Nat

private def candidateCheck {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : CandidateCheck word.length :=
  ⟨Vector.ofFn (fun p => mouth word v.state.gluing (v.port p)),
    ((List.finRange 3).all fun p => v.active p || checkCap word exterior v.state (v.port p)),
    v.state, v.candidate.rank?⟩

private def candidateCheckWork {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : Work (CandidateCheck word.length) := do
  let mouths ← tabulateWork fun p : Fin 3 => do
    TimeM.tick (12 * (word.length + 1))
    return mouth word v.state.gluing (v.port p)
  let valid ← vertexWork v
  -- Keep the decoded state and exterior rank beside the prepared mouths.
  TimeM.tick (12 * (word.length + 1))
  return ⟨mouths, valid, v.state, v.candidate.rank?⟩

@[simp] private theorem candidateCheckWork_ret {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : (candidateCheckWork v).ret = candidateCheck v := by
  simp [candidateCheckWork, candidateCheck]

private theorem candidateCheckWork_bound {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : (candidateCheckWork v).time ≤ 567 * (word.length + 1) := by
  have mouths := tabulateWork_bound (fun p : Fin 3 => do
    TimeM.tick (12 * (word.length + 1))
    return mouth word v.state.gluing (v.port p)) (12 * (word.length + 1)) (fun _ => by simp)
  have valid := vertexWork_bound v
  simp only [candidateCheckWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  omega

private def cacheCandidatesWork {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) : Work (Vector (CandidateCheck word.length) vertices) :=
  tabulateWork (fun i => candidateCheckWork (candidate i))

@[simp] private theorem cacheCandidatesWork_get {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) (i : Fin vertices) :
    (cacheCandidatesWork candidate).ret[i.val] = candidateCheck (candidate i) := by
  simp [cacheCandidatesWork]

private theorem cacheCandidatesWork_bound {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) :
    (cacheCandidatesWork candidate).time ≤ vertices * (571 * (word.length + 1)) := by
  exact (tabulateWork_bound _ _ (fun i => candidateCheckWork_bound (candidate i))).trans
    (Nat.mul_le_mul_left _ (by omega))

/-- The outer search supplies the word length with the cached mouths,
decoded states, and exterior ranks. -/
private def cachedEdge {word : List Junction} {exterior : Fin (word.length + 2)} {vertices n : Nat}
    (candidate : Fin vertices → Prepared word exterior) (checks : Fin vertices → CandidateCheck word.length)
    (lengthEq : word.length = n) (cache : FacingCache n) (v u : Fin vertices) : Bool :=
  match (separation candidate).portOf v u, (separation candidate).portOf u v with
  | some p, some q =>
    let a := checks v
    let b := checks u
    let left : Option (Mouth n) := lengthEq ▸ a.mouths[p.val]
    let right : Option (Mouth n) := lengthEq ▸ b.mouths[q.val]
    let stateA : CandidateState n := lengthEq ▸ a.state
    let stateB : CandidateState n := lengthEq ▸ b.state
    rankComparison a.rank b.rank left &&
      cachedPorts (n := n) cache left right stateA stateB ((candidate v).port p) ((candidate u).port q)
  | _, _ => false

private theorem cachedEdge_eq {word : List Junction} {exterior : Fin (word.length + 2)} {vertices : Nat}
    (candidate : Fin vertices → Prepared word exterior) (checks : Fin vertices → CandidateCheck word.length)
    (lookup : ∀ i, checks i = candidateCheck (candidate i)) (v u : Fin vertices) :
    cachedEdge candidate checks rfl (buildFacingCache word) v u = edge candidate v u := by
  unfold cachedEdge edge
  cases a : (separation candidate).portOf v u <;> cases b : (separation candidate).portOf u v <;>
    simp [lookup, candidateCheck, rankComparison, cachedPorts_eq]
  rename_i vp up
  cases vr : (candidate v).candidate.rank? <;> cases ur : (candidate u).candidate.rank? <;>
    cases m : mouth word (candidate v).state.gluing ((candidate v).port vp) <;> simp_all

private def cachedJoin {word : List Junction} {exterior : Fin (word.length + 2)} {vertices n : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (checks : Fin vertices → CandidateCheck word.length) (lengthEq : word.length = n) (cache : FacingCache n)
    (v u : Fin vertices) : Bool :=
  (checks v).validCaps && (checks u).validCaps &&
    cachedEdge candidate checks lengthEq cache v u && edgeAccounts candidate counts v u

private def cachedQueryWork {word : List Junction} {exterior : Fin (word.length + 2)} {vertices n : Nat}
    (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (checks : Fin vertices → CandidateCheck word.length) (lengthEq : word.length = n) (cache : FacingCache n)
    {α : Type} : HiddenTree.Query vertices 3 α → Work α
  | .separate v u => do
    TimeM.tick 64
    return (separation candidate).portOf v u
  | .leafEdge v u | .openEdge v u => do
    -- Both cap results, both mouths, and the strip result are lookups.
    -- The separation, rank guard, and station counts take fixed work.
    TimeM.tick 400
    return cachedJoin candidate counts checks lengthEq cache v u

private theorem cachedQueryWork_ret (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    (checks : Fin vertices → CandidateCheck word.length) (lookup : ∀ i, checks i = candidateCheck (candidate i))
    {α : Type} (q : HiddenTree.Query vertices 3 α) :
    (cachedQueryWork candidate counts checks rfl (buildFacingCache word) q).ret =
      (oraclesFromTables word exterior candidate entries counts
        (fun v p => checkCap word exterior v.state (v.port p))).answer q := by
  cases q <;> simp [cachedQueryWork, cachedJoin, HiddenTree.Oracles.answer, oraclesFromTables,
    HiddenTree.Oracles.ofSeparation, cachedEdge_eq candidate checks lookup, lookup, candidateCheck]

private theorem cachedQueryWork_bound {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices n : Nat} (candidate : Fin vertices → Prepared word exterior) (counts : BoundaryCut.StationCounts)
    (checks : Fin vertices → CandidateCheck word.length) (lengthEq : word.length = n) (cache : FacingCache n)
    {α : Type} (q : HiddenTree.Query vertices 3 α) :
    (cachedQueryWork candidate counts checks lengthEq cache q).time ≤ 400 := by
  cases q <;> simp [cachedQueryWork]


private def solveAtCachedWork (word : List Junction) (exterior : Fin (word.length + 2))
    (n : Nat) (lengthEq : word.length = n) (cache : FacingCache n) : Work Bool := do
  let ⟨_, candidate⟩ ← candidateDataWork word exterior
  let (entries, counts) ← stationDataWork word exterior
  let checks ← cacheCandidatesWork candidate
  driveFromTablesWork word exterior candidate entries counts
    (cachedQueryWork candidate counts (fun i => checks[i.val]) lengthEq cache)

private theorem solveAtCachedWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtCachedWork word exterior word.length rfl (buildFacingCache word)).ret = solveAt word exterior := by
  let candidate := (Prepared.all word exterior).get
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  let checks (i : Fin (Prepared.all word exterior).length) := (cacheCandidatesWork candidate).ret[i.val]
  have lookup (i : Fin (Prepared.all word exterior).length) : checks i = candidateCheck (candidate i) :=
    cacheCandidatesWork_get candidate i
  rw [solveAtCachedWork, TimeM.ret_bind, candidateDataWork_ret]
  simp only [TimeM.ret_bind, stationDataWork_ret, solveAt, solve, searchOracles_eq_fromTables]
  exact driveFromTablesWork_ret word exterior candidate entries counts _
    (cachedQueryWork_ret word exterior candidate entries counts checks lookup)

private def cachedOpeningBudget (length : Nat) : Nat :=
  let m := length + 1
  let vertices := 576 * m ^ 4
  (36 * m ^ 4 * (160 * m + 8) + 576 * m ^ 4) +
    ((length + 2) * (32 * m + 3) + (4 * m + 1) * (2 * (length + 3))) +
    (vertices * (571 * m) + driverBudget length vertices 400)

private theorem solveAtCachedWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (solveAtCachedWork word exterior word.length rfl (buildFacingCache word)).time ≤ cachedOpeningBudget word.length := by
  let candidate := (Prepared.all word exterior).get
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  let checks (i : Fin (Prepared.all word exterior).length) := (cacheCandidatesWork candidate).ret[i.val]
  have lookup (i : Fin (Prepared.all word exterior).length) : checks i = candidateCheck (candidate i) :=
    cacheCandidatesWork_get candidate i
  have entryLength : entries.length ≤ word.length + 2 := by
    simp only [entries, stationEntries]
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have count := Prepared.length_all_bound word exterior
  have driver := driveFromTablesWork_bound word exterior candidate entries counts entryLength
    (cachedQueryWork candidate counts checks rfl (buildFacingCache word)) 400
    (cachedQueryWork_ret word exterior candidate entries counts checks lookup)
    (cachedQueryWork_bound candidate counts checks rfl (buildFacingCache word))
  have station : (stationDataWork word exterior).time ≤
      (word.length + 2) * (32 * (word.length + 1) + 3) +
        (4 * (word.length + 1) + 1) * (2 * (word.length + 3)) := stationTableWork_bound word exterior
  have prepared : (candidateDataWork word exterior).time ≤
      (36 * (word.length + 1) ^ 4) * (160 * (word.length + 1) + 8) + 576 * (word.length + 1) ^ 4 :=
    candidateTableWork_bound word exterior
  have checked := (cacheCandidatesWork_bound candidate).trans (Nat.mul_le_mul_right _ count)
  rw [solveAtCachedWork, TimeM.time_bind, candidateDataWork_ret]
  simp only [TimeM.time_bind, stationDataWork_ret, cachedOpeningBudget]
  rw [Nat.add_assoc]
  exact Nat.add_le_add prepared
    (Nat.add_le_add station (Nat.add_le_add checked (driver.trans (driverBudget_mono _ _ count))))

/-- A complete metered search that evaluates each facing-strip test once
for the word. Each exterior trial also caches its per-candidate mouth
and cap data. -/
def solveWordCachedWork (word : List Junction) : Work Bool := do
  let n := word.length
  let cache : FacingCache n ← buildFacingCacheWork word
  TimeM.tick (2 * n + 2)
  (List.finRange (n + 2)).anyM (fun exterior => solveAtCachedWork word exterior n rfl cache)

@[simp] theorem solveWordCachedWork_ret (word : List Junction) :
    (solveWordCachedWork word).ret = solveWord word := by
  simp [solveWordCachedWork, solveAtCachedWork_ret, solveWord, HiddenTree.anyWork_ret]

private theorem solveWordCachedWork_bound (word : List Junction) :
    (solveWordCachedWork word).time ≤
      28672 * (word.length + 1) ^ 7 + (word.length + 2) * (cachedOpeningBudget word.length + 2) := by
  have cache := buildFacingCacheWork_bound word
  have trials := HiddenTree.anyWork_bound (fun exterior => solveAtCachedWork word exterior word.length rfl (buildFacingCache word))
    (List.finRange (word.length + 2)) _ (solveAtCachedWork_bound word)
  simp only [solveWordCachedWork, TimeM.time_bind, TimeM.time_tick, buildFacingCacheWork_ret,
    Nat.mul_add]
  rw [List.length_finRange] at trials
  omega

private def solveAtCached (word : List Junction) (exterior : Fin (word.length + 2))
    (n : Nat) (lengthEq : word.length = n) (cache : FacingCache n) : Bool :=
  let ⟨vertices, candidate⟩ := arrayAccess (Prepared.all word exterior).toArray
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  let data : Vector (CandidateCheck word.length) vertices := Vector.ofFn (fun i => candidateCheck (candidate i))
  let o := oraclesFromTables word exterior candidate entries counts
    (fun v p => checkCap word exterior v.state (v.port p))
  let join := cachedJoin candidate counts (fun i : Fin vertices => data[i.val]) lengthEq cache
  HiddenTree.solve {o with leafEdge := join, openEdge := join}

private theorem solveAtCached_eq (word : List Junction) (exterior : Fin (word.length + 2)) :
    solveAtCached word exterior word.length rfl (buildFacingCache word) = solveAt word exterior := by
  let candidate := (Prepared.all word exterior).get
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  let o := oraclesFromTables word exterior candidate entries counts
    (fun v p => checkCap word exterior v.state (v.port p))
  let checks := fun v => candidateCheck (candidate v)
  let join := cachedJoin candidate counts checks rfl (buildFacingCache word)
  have leaf : join = o.leafEdge := by
    funext v u
    exact cachedQueryWork_ret word exterior candidate entries counts checks (fun _ => rfl) (.leafEdge v u)
  unfold solveAtCached
  rw [show arrayAccess (Prepared.all word exterior).toArray =
    ⟨(Prepared.all word exterior).length, candidate⟩ from rfl]
  simp only [Vector.getElem_ofFn, solveAt, solve, searchOracles_eq_fromTables]
  change HiddenTree.solve {o with leafEdge := join, openEdge := join} = HiddenTree.solve o
  rw [leaf]
  rfl

/-- The executable cached compass-word search, using the ordinary
array recurrence on cached edge tests. -/
def solveWordCached (word : List Junction) : Bool :=
  let n := word.length
  let cache : FacingCache n := buildFacingCache word
  (List.finRange (n + 2)).any (fun exterior => solveAtCached word exterior n rfl cache)

theorem solveWordCached_eq (word : List Junction) : solveWordCached word = solveWord word := by
  simp [solveWordCached, solveAtCached_eq, solveWord]

theorem solveWordCachedWork_refines (word : List Junction) :
    (solveWordCachedWork word).ret = solveWordCached word :=
  (solveWordCachedWork_ret word).trans (solveWordCached_eq word).symm

private theorem cachedDriverBudget_coarse (length vertices : Nat) :
    let m := length + 1
    vertices * (571 * m) + driverBudget length vertices 400 ≤
      5000 * (vertices + 1) ^ 2 + 1300 * m * (vertices + 1) := by
  let m := length + 1
  have linear : 1186 * m + 112 ≤ 1300 * m := by dsimp [m]; omega
  calc
    _ = 4731 * vertices ^ 2 + (1186 * m + 112) * vertices + 8 := by
      simp only [driverBudget, m]
      ring
    _ ≤ 5000 * vertices ^ 2 + (1300 * m) * vertices + 8 := by gcongr; omega
    _ ≤ 5000 * vertices ^ 2 + 10000 * vertices + 5000 + 1300 * m * vertices + 1300 * m := by omega
    _ = _ := by ring

private theorem cachedOpeningBudget_coarse (length : Nat) :
    cachedOpeningBudget length ≤ (6724 + 5000 * 577 ^ 2 + 1300 * 577) * (length + 1) ^ 8 := by
  let m := length + 1
  let vertices := 576 * m ^ 4
  have one : 1 ≤ m := Nat.succ_pos _
  have fifth : m ^ 5 ≤ m ^ 8 := Nat.pow_le_pow_right one (by decide)
  have second : m ^ 2 ≤ m ^ 8 := Nat.pow_le_pow_right one (by decide)
  have slots : vertices + 1 ≤ 577 * m ^ 4 := by
    have nonzero : 1 ≤ m ^ 4 := by simpa only [Nat.one_pow] using Nat.pow_le_pow_left one 4
    dsimp only [vertices]
    omega
  have driver : vertices * (571 * m) + driverBudget length vertices 400 ≤
      (5000 * 577 ^ 2 + 1300 * 577) * m ^ 8 := by
    calc
      _ ≤ 5000 * (vertices + 1) ^ 2 + 1300 * m * (vertices + 1) := cachedDriverBudget_coarse _ _
      _ ≤ 5000 * (577 * m ^ 4) ^ 2 + 1300 * m * (577 * m ^ 4) := by gcongr
      _ = (5000 * 577 ^ 2) * m ^ 8 + (1300 * 577) * m ^ 5 := by ring
      _ ≤ (5000 * 577 ^ 2) * m ^ 8 + (1300 * 577) * m ^ 8 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ fifth) _
      _ = _ := by ring
  have candidates := (candidateBudget_coarse length).trans (Nat.mul_le_mul_left 6624 fifth)
  have stations := (stationBudget_coarse length).trans (Nat.mul_le_mul_left 100 second)
  calc
    _ ≤ 6624 * m ^ 8 + 100 * m ^ 8 + (5000 * 577 ^ 2 + 1300 * 577) * m ^ 8 :=
      Nat.add_le_add (Nat.add_le_add candidates stations) driver
    _ = _ := by ring

/-- The complete cached search has a degree-nine word-RAM work bound.
The shared strip cache is built once, before trying the openings. -/
theorem solveWordCachedWork_polynomial (word : List Junction) :
    (solveWordCachedWork word).time ≤ 4000000000 * (word.length + 1) ^ 9 := by
  let m := word.length + 1
  have one : 1 ≤ m := Nat.succ_pos _
  have openings : word.length + 2 ≤ 2 * m := by dsimp [m]; omega
  have seventh : m ^ 7 ≤ m ^ 9 := Nat.pow_le_pow_right one (by decide)
  have nonzero : 2 ≤ 2 * m ^ 8 := by
    have positive : 1 ≤ m ^ 8 := by simpa only [Nat.one_pow] using Nat.pow_le_pow_left one 8
    omega
  calc
    _ ≤ 28672 * m ^ 7 + (word.length + 2) * (cachedOpeningBudget word.length + 2) :=
      solveWordCachedWork_bound word
    _ ≤ 28672 * m ^ 9 + (2 * m) * ((6724 + 5000 * 577 ^ 2 + 1300 * 577) * m ^ 8 + 2 * m ^ 8) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ seventh)
        (Nat.mul_le_mul openings (Nat.add_le_add (cachedOpeningBudget_coarse _) nonzero))
    _ = (28672 + 2 * (6726 + 5000 * 577 ^ 2 + 1300 * 577)) * m ^ 9 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end MapFolding.GluingCandidate
