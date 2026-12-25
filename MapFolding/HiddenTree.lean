import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import Init.Data.List.FinRange
import Init.Data.List.Nat.Basic
import Init.Data.List.Sort.Lemmas
import Init.Data.Array.Lemmas
import Init.Omega

/-! Morgan's hidden-tree recurrence (§4.1), given the local oracles and an order
in which every child subproblem precedes its parent. -/

namespace MapFolding.HiddenTree

/-- A subproblem asks for the branch at one port of a candidate vertex. -/
abbrev State (vertices ports : Nat) := Fin vertices × Fin ports

/-- `separate v u` gives the port at `v` whose region contains `u`, if any.
`leafEdge v u` checks the edge with `v` partial and `u` complete.
`openEdge v u` checks it with both endpoints partial.
The active ports are those that must receive an edge. The root check can also
supply local conditions for an isolated root. -/
structure Oracles (vertices ports : Nat) where
  separate : Fin vertices → Fin vertices → Option (Fin ports)
  active : Fin vertices → Fin ports → Bool
  leafEdge : Fin vertices → Fin vertices → Bool
  openEdge : Fin vertices → Fin vertices → Bool
  rootOK : Fin vertices → Bool
  rank : State vertices ports → Nat
  decreases : ∀ {v u : Fin vertices} {p q r : Fin ports},
    separate v u = some p → separate u v = some q → active u q = true →
    active u r = true → r ≠ q → rank (u, r) < rank (v, p)

variable {vertices ports : Nat}

/-- The regions at one vertex are disjoint because the separator returns at
most one port. Across an edge, all regions at the neighbouring vertex other
than the one leading back are contained in the region at the parent. -/
structure Separation (vertices ports : Nat) where
  portOf : Fin vertices → Fin vertices → Option (Fin ports)
  noSelf : ∀ v, portOf v v = none
  nested : ∀ {v u w : Fin vertices} {p q r : Fin ports},
    portOf v u = some p → portOf u v = some q → r ≠ q →
    portOf u w = some r → portOf v w = some p

private def region (sep : Separation vertices ports) (s : State vertices ports) :
    List (Fin vertices) :=
  (List.finRange vertices).filter fun u => sep.portOf s.1 u == some s.2

private theorem region_smaller (sep : Separation vertices ports)
    {v u : Fin vertices} {p q r : Fin ports}
    (out : sep.portOf v u = some p) (back : sep.portOf u v = some q) (ne : r ≠ q) :
    (region sep (u, r)).length < (region sep (v, p)).length := by
  let inside := fun w => sep.portOf u w == some r
  have intersection : (region sep (v, p)).filter inside = region sep (u, r) := by
    simp only [region, List.filter_filter, inside]
    apply List.filter_congr
    intro w _
    by_cases h : sep.portOf u w = some r
    · simp [h, sep.nested out back ne h]
    · simp [h]
  rw [← intersection, List.length_filter_lt_length_iff_exists]
  exact ⟨u, by simp [region, out], by simp [inside, sep.noSelf u]⟩

/-- Morgan's decreasing measure is the number of candidates in a port's region.
The child region omits at least the neighbouring vertex itself. -/
def Oracles.ofSeparation (sep : Separation vertices ports)
    (active : Fin vertices → Fin ports → Bool)
    (leafEdge openEdge : Fin vertices → Fin vertices → Bool)
    (rootOK : Fin vertices → Bool) : Oracles vertices ports where
  separate := sep.portOf
  active := active
  leafEdge := leafEdge
  openEdge := openEdge
  rootOK := rootOK
  rank s := (region sep s).length
  decreases out back _ _ ne := region_smaller sep out back ne

/-- A branch joins the parent to a compatible neighbour. It either ends at a
complete leaf or uses a valid open edge and continues from every other active
port of the neighbour. -/
inductive Branch (o : Oracles vertices ports) : State vertices ports → Prop where
  | leaf {v u : Fin vertices} {p q : Fin ports} :
      o.separate v u = some p → o.separate u v = some q →
      o.active u q = true → (∀ r, r ≠ q → o.active u r = false) →
      o.leafEdge v u = true → Branch o (v, p)
  | join {v u : Fin vertices} {p q : Fin ports} :
      o.separate v u = some p → o.separate u v = some q →
      o.active u q = true → o.openEdge v u = true →
      (∃ r, r ≠ q ∧ o.active u r = true) →
      (∀ r, r ≠ q → o.active u r = true → Branch o (u, r)) → Branch o (v, p)

/-- A complete solution supplies a branch at each active port of a valid root. -/
def HasSolution (o : Oracles vertices ports) : Prop :=
  ∃ v, o.rootOK v = true ∧ ∀ p, o.active v p = true → Branch o (v, p)

/-- Local choices from a set of admissible candidates suffice to build a
tree. The separation rank decreases at every child port, so no separate
global tree construction is needed. -/
theorem HasSolution.of_local (o : Oracles vertices ports) (admissible : Fin vertices → Prop)
    (root : ∃ v, admissible v ∧ o.rootOK v = true)
    (neighbor : ∀ {v p}, admissible v → o.active v p = true →
      ∃ u q, admissible u ∧ o.separate v u = some p ∧ o.separate u v = some q ∧
        o.active u q = true ∧
        ((∀ r, r ≠ q → o.active u r = false) → o.leafEdge v u = true) ∧
        ((∃ r, r ≠ q ∧ o.active u r = true) → o.openEdge v u = true)) :
    HasSolution o := by
  classical
  have branch (s : State vertices ports) :
      admissible s.1 → o.active s.1 s.2 = true → Branch o s := by
    induction s using (measure o.rank).wf.induction with
    | h s ih =>
      intro admitted active
      obtain ⟨u, q, next, out, back, on, leaf, openEdge⟩ := neighbor admitted active
      by_cases rest : ∃ r, r ≠ q ∧ o.active u r = true
      · refine Branch.join out back on (openEdge rest) rest ?_
        intro r ne hr
        exact ih (u, r) (o.decreases out back on hr ne) next hr
      · have closed : ∀ r, r ≠ q → o.active u r = false := by
          intro r ne
          cases h : o.active u r
          · rfl
          · exact (rest ⟨r, ne, h⟩).elim
        exact Branch.leaf out back on closed (leaf closed)
  obtain ⟨v, allowed, checks⟩ := root
  exact ⟨v, checks, fun p active => branch (v, p) allowed active⟩

private def otherPorts (o : Oracles vertices ports) (u : Fin vertices) (q : Fin ports) :
    List (Fin ports) :=
  (List.finRange ports).filter fun r => (r != q) && o.active u r

private theorem mem_otherPorts (o : Oracles vertices ports) {u : Fin vertices}
    {q r : Fin ports} :
    r ∈ otherPorts o u q ↔ r ≠ q ∧ o.active u r = true := by
  simp [otherPorts, Bool.and_eq_true]

private def step (o : Oracles vertices ports) (lookup : State vertices ports → Bool)
    (v : Fin vertices) (p : Fin ports) : Bool :=
  (List.finRange vertices).any fun u =>
    if o.separate v u == some p then
      match o.separate u v with
      | none => false
      | some q =>
        o.active u q &&
          match otherPorts o u q with
          | [] => o.leafEdge v u
          | r :: rs => o.openEdge v u && (r :: rs).all (fun s => lookup (u, s))
    else false

private theorem step_iff (o : Oracles vertices ports) (lookup : State vertices ports → Bool)
    (v : Fin vertices) (p : Fin ports)
    (correct : ∀ s, o.rank s < o.rank (v, p) → (lookup s = true ↔ Branch o s)) :
    step o lookup v p = true ↔ Branch o (v, p) := by
  have test (u : Fin vertices) (q : Fin ports) (out : o.separate v u = some p)
      (back : o.separate u v = some q) (active : o.active u q = true) :
      ((otherPorts o u q).all (fun r => lookup (u, r)) = true) ↔
        ∀ r, r ≠ q → o.active u r = true → Branch o (u, r) := by
    rw [List.all_eq_true]
    simp only [mem_otherPorts, and_imp]
    exact forall_congr' fun r => forall_congr' fun ne => forall_congr' fun ar =>
      correct (u, r) (o.decreases out back active ar ne)
  have empty (u : Fin vertices) (q : Fin ports) :
      otherPorts o u q = [] ↔ ∀ r, r ≠ q → o.active u r = false := by
    simp only [List.eq_nil_iff_forall_not_mem, mem_otherPorts, not_and, Bool.not_eq_true]
  simp only [step, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    split at hu
    next out =>
      have out := beq_iff_eq.mp out
      split at hu
      next => contradiction
      next q back =>
        obtain ⟨active, hu⟩ := Bool.and_eq_true_iff.mp hu
        split at hu
        next hn => exact .leaf out back active ((empty u q).mp hn) hu
        next r rs hn =>
          obtain ⟨edge, all⟩ := Bool.and_eq_true_iff.mp hu
          have hr := (mem_otherPorts o).mp (hn ▸ List.mem_cons_self (a := r) (l := rs))
          exact .join out back active edge ⟨r, hr⟩
            ((test u q out back active).mp (hn.symm ▸ all))
    next => contradiction
  · intro h
    cases h with
    | leaf out back active closed edge =>
      rename_i u q
      exact ⟨u, by simp [out, back, active, (empty u q).mpr closed, edge]⟩
    | join out back active edge nonempty children =>
      rename_i u q
      have all := (test u q out back active).mpr children
      obtain ⟨r, hr⟩ := nonempty
      have hm := (mem_otherPorts (o := o)).mpr hr
      cases hn : otherPorts o u q with
      | nil => simp [hn] at hm
      | cons s ss => exact ⟨u, by simp [out, back, active, hn, edge, hn ▸ all]⟩

private def states (vertices ports : Nat) : List (State vertices ports) :=
  (List.finRange vertices).flatMap fun v => (List.finRange ports).map fun p => (v, p)

private theorem mem_states (s : State vertices ports) : s ∈ states vertices ports := by
  rcases s with ⟨v, p⟩
  simp [states]

/-- Annotate states before sorting so the region size is computed once per state. -/
private def rankedStates (o : Oracles vertices ports) : List (State vertices ports × Nat) :=
  (states vertices ports).map fun s => (s, o.rank s)

private def rankLE (a b : State vertices ports × Nat) : Bool :=
  decide (a.2 ≤ b.2)

/-- The table order, obtained by sorting the stored region sizes. -/
def schedule (o : Oracles vertices ports) : List (State vertices ports) :=
  ((rankedStates o).mergeSort rankLE).map Prod.fst

private theorem sorted_schedule (o : Oracles vertices ports) :
    (schedule o).Pairwise fun a b => o.rank a ≤ o.rank b := by
  unfold schedule
  rw [List.pairwise_map]
  have key {x : State vertices ports × Nat} (h : x ∈ (rankedStates o).mergeSort rankLE) :
      o.rank x.1 = x.2 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp h)
    rfl
  apply (List.pairwise_mergeSort (le := rankLE) ?_ ?_ _).imp_of_mem
  · intro a b ha hb hab
    rw [key ha, key hb]
    simpa [rankLE] using hab
  · intro a b c hab hbc
    simp only [rankLE, decide_eq_true_eq] at *
    exact Nat.le_trans hab hbc
  · intro a b
    simpa [rankLE] using Nat.le_total a.2 b.2

private theorem mem_schedule (o : Oracles vertices ports) (s : State vertices ports) :
    s ∈ schedule o :=
  List.mem_map.mpr ⟨(s, o.rank s), List.mem_mergeSort.mpr (List.mem_map_of_mem (mem_states s)), rfl⟩

private def index (s : State vertices ports) : Nat :=
  s.1.val * ports + s.2.val

private theorem index_lt (s : State vertices ports) : index s < vertices * ports := by
  have col := s.2.isLt
  have row := Nat.mul_le_mul_right ports s.1.isLt
  rw [Nat.succ_mul] at row
  unfold index
  omega

private theorem index_eq {s t : State vertices ports} (h : index s = index t) : s = t := by
  have row (u : State vertices ports) : index u / ports = u.1.val := by
    rw [index, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt u.2.isLt),
      Nat.div_eq_of_lt u.2.isLt, Nat.zero_add]
  have col (u : State vertices ports) : index u % ports = u.2.val := by
    simp [index, Nat.mod_eq_of_lt u.2.isLt]
  exact Prod.ext (Fin.ext (by rw [← row s, ← row t, h]))
    (Fin.ext (by rw [← col s, ← col t, h]))

private structure Table (vertices ports : Nat) where
  data : Array Bool
  size : data.size = vertices * ports

private def Table.empty (vertices ports : Nat) : Table vertices ports :=
  ⟨Array.replicate (vertices * ports) false, by simp⟩

private theorem Table.inBounds (t : Table vertices ports) (s : State vertices ports) :
    index s < t.data.size := by rw [t.size]; exact index_lt s

private def Table.get (t : Table vertices ports) (s : State vertices ports) : Bool :=
  t.data[index s]'(t.inBounds s)

private def Table.set (t : Table vertices ports) (s : State vertices ports) (b : Bool) :
    Table vertices ports :=
  ⟨t.data.set (index s) b (t.inBounds s), by simp [t.size]⟩

private theorem Table.get_set (t : Table vertices ports) (s u : State vertices ports) (b : Bool) :
    (t.set s b).get u = if s = u then b else t.get u := by
  by_cases h : s = u
  · subst u
    simp [Table.get, Table.set]
  · have distinct : index s ≠ index u := fun he => h (index_eq he)
    simp only [Table.get, Table.set, ite_eq_right h]
    exact Array.getElem_set_ne (t.inBounds s) (t.inBounds u) distinct

private def fill (o : Oracles vertices ports) (remaining : List (State vertices ports))
    (table : Table vertices ports) : Table vertices ports :=
  remaining.foldl (fun t s => t.set s (step o t.get s.1 s.2)) table

private theorem fill_correct (o : Oracles vertices ports) (remaining : List (State vertices ports))
    (table : Table vertices ports)
    (sorted : remaining.Pairwise fun a b => o.rank a ≤ o.rank b)
    (previous : ∀ s, s ∉ remaining → (table.get s = true ↔ Branch o s)) :
    ∀ s, (fill o remaining table).get s = true ↔ Branch o s := by
  induction remaining generalizing table with
  | nil => exact fun s => previous s (List.not_mem_nil)
  | cons s ss ih =>
    have ⟨least, restSorted⟩ := List.pairwise_cons.mp sorted
    have current := step_iff o table.get s.1 s.2 fun t smaller =>
      previous t (by
        intro hmem
        rcases List.mem_cons.mp hmem with same | later
        · subst t; exact (Nat.lt_irrefl _) smaller
        · exact (Nat.not_lt_of_ge (least t later)) smaller)
    rw [fill, List.foldl_cons]
    apply ih _ restSorted
    intro t later
    rw [Table.get_set]
    by_cases same : t = s
    · subst t
      simpa using current
    · simpa [Ne.symm same] using
        previous t (fun hm => (List.mem_cons.mp hm).elim same later)

/-- Evaluate each candidate/port pair once, in increasing order of rank. -/
private def compute (o : Oracles vertices ports) : Table vertices ports :=
  fill o (schedule o) (Table.empty vertices ports)

private theorem compute_correct (o : Oracles vertices ports) (s : State vertices ports) :
    (compute o).get s = true ↔ Branch o s :=
  fill_correct o (schedule o) (Table.empty vertices ports) (sorted_schedule o)
    (fun t ht => False.elim (ht (mem_schedule o t))) s

/-- Decide whether a root can be supplied with all of its required branches. -/
def solve (o : Oracles vertices ports) : Bool :=
  let table := compute o
  (List.finRange vertices).any fun v =>
    o.rootOK v && (List.finRange ports).all fun p =>
      !o.active v p || table.get (v, p)

theorem solve_iff (o : Oracles vertices ports) : solve o = true ↔ HasSolution o := by
  simp only [solve, HasSolution, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_and, true_implies, Bool.and_eq_true, Bool.or_eq_true, compute_correct]
  refine exists_congr (fun v => and_congr_right (fun _ => ?_))
  exact forall_congr' fun p => by cases o.active v p <;> simp


/-- The three oracle operations in the recurrence. The active ports and the
root predicate are supplied separately as local data. -/
inductive Query (vertices ports : Nat) : Type → Type where
  | separate (v u : Fin vertices) : Query vertices ports (Option (Fin ports))
  | leafEdge (v u : Fin vertices) : Query vertices ports Bool
  | openEdge (v u : Fin vertices) : Query vertices ports Bool

def Oracles.answer (o : Oracles vertices ports) {α : Type} : Query vertices ports α → α
  | .separate v u => o.separate v u
  | .leafEdge v u => o.leafEdge v u
  | .openEdge v u => o.openEdge v u

open Cslib.FreeM in
private def probe (o : Oracles vertices ports) (get : State vertices ports → Bool)
    (v : Fin vertices) (p : Fin ports) (u : Fin vertices) :
    Cslib.FreeM (Query vertices ports) Bool := do
  let port ← lift (.separate v u)
  if port != some p then return false
  else
    let parentPort ← lift (.separate u v)
    match parentPort with
    | none => return false
    | some q =>
      if !o.active u q then return false
      else
        match otherPorts o u q with
        | [] => lift (.leafEdge v u)
        | r :: rs =>
          let valid ← lift (.openEdge v u)
          return valid && (r :: rs).all (fun s => get (u, s))

private theorem eval_probe (o : Oracles vertices ports) (get : State vertices ports → Bool)
    (v : Fin vertices) (p : Fin ports) (u : Fin vertices) :
    (probe o get v p u).eval o.answer =
      (if o.separate v u == some p then
        match o.separate u v with
        | none => false
        | some q =>
          o.active u q &&
            match otherPorts o u q with
            | [] => o.leafEdge v u
            | r :: rs => o.openEdge v u && (r :: rs).all (fun s => get (u, s))
      else false) := by
  by_cases out : o.separate v u = some p
  · cases back : o.separate u v with
    | none => simp [probe, Oracles.answer, out, back]
    | some q =>
      cases active : o.active u q <;> cases next : otherPorts o u q <;>
        simp [probe, Oracles.answer, out, back, active, next]
  · simp [probe, Oracles.answer, out]

private theorem probe_queries_le (o : Oracles vertices ports) (get : State vertices ports → Bool)
    (v : Fin vertices) (p : Fin ports) (u : Fin vertices) :
    (probe o get v p u).countQueries o.answer ≤ 3 := by
  by_cases out : o.separate v u = some p
  · cases back : o.separate u v with
    | none => simp [probe, Oracles.answer, out, back]
    | some q =>
      cases active : o.active u q <;> cases next : otherPorts o u q <;>
        simp [probe, Oracles.answer, out, back, active, next]
  · simp [probe, Oracles.answer, out]

private theorem eval_anyM {α : Type} (o : Oracles vertices ports)
    (f : α → Cslib.FreeM (Query vertices ports) Bool) (xs : List α) :
    (xs.anyM f).eval o.answer = xs.any (fun x => (f x).eval o.answer) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.anyM_cons, List.any_cons, Cslib.FreeM.eval_bind]
    cases (f x).eval o.answer <;> simp [ih]

private theorem anyM_bound {α : Type} (o : Oracles vertices ports)
    (f : α → Cslib.FreeM (Query vertices ports) Bool) (xs : List α)
    (perItem : Nat) (bound : ∀ x, (f x).countQueries o.answer ≤ perItem) :
    (xs.anyM f).countQueries o.answer ≤ xs.length * perItem := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.anyM_cons, List.length_cons, Cslib.FreeM.countQueries_bind, Nat.succ_mul]
    cases (f x).eval o.answer <;> simp
    · have := bound x
      omega
    · have := bound x
      omega

private def updateQueries (o : Oracles vertices ports) (t : Table vertices ports)
    (s : State vertices ports) : Cslib.FreeM (Query vertices ports) (Table vertices ports) :=
  t.set s <$> (List.finRange vertices).anyM (probe o t.get s.1 s.2)

/-- The solver as a CSLib free-monad oracle algorithm. It uses the same schedule
and table as `solve`. -/
def solveQueries (o : Oracles vertices ports) : Cslib.FreeM (Query vertices ports) Bool := do
  let table ← (schedule o).foldlM (updateQueries o) (Table.empty vertices ports)
  return (List.finRange vertices).any fun v =>
    o.rootOK v && (List.finRange ports).all fun p => !o.active v p || table.get (v, p)

theorem eval_solveQueries (o : Oracles vertices ports) :
    (solveQueries o).eval o.answer = solve o := by
  have hstep (t : Table vertices ports) (s : State vertices ports) :
      (updateQueries o t s).eval o.answer = t.set s (step o t.get s.1 s.2) := by
    simp [updateQueries, eval_anyM, eval_probe, step]
  simp only [solveQueries, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    Cslib.FreeM.eval_foldlM o.answer _ _ hstep]
  rfl

/-- At most two separation calls and one edge-validity call per neighbour
considered, with at most `vertices` neighbours considered at each table entry. -/
theorem solveQueries_bound (o : Oracles vertices ports) :
    (solveQueries o).countQueries o.answer ≤ (vertices * ports) * (vertices * 3) := by
  have stepBound (t : Table vertices ports) (s : State vertices ports) :
      (updateQueries o t s).countQueries o.answer ≤ vertices * 3 := by
    simpa [updateQueries] using anyM_bound o (probe o t.get s.1 s.2) (List.finRange vertices)
      3 (probe_queries_le o t.get s.1 s.2)
  have foldBound (ss : List (State vertices ports)) (t : Table vertices ports) :
      (ss.foldlM (updateQueries o) t).countQueries o.answer ≤ ss.length * (vertices * 3) := by
    induction ss generalizing t with
    | nil => simp
    | cons s ss ih =>
      simp only [List.foldlM_cons, Cslib.FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
      have first := stepBound t s
      have rest := ih ((updateQueries o t s).eval o.answer)
      omega
  have size : (schedule o).length = vertices * ports := by
    simp [schedule, rankedStates, states, List.length_flatMap, List.map_const']
  simpa [solveQueries, size] using foldBound (schedule o) (Table.empty vertices ports)

/-- Operations used in the preparation of the dynamic-programming
schedule. Candidate separations are charged during rank annotation,
and sorting only compares the stored ranks. -/
inductive ScheduleQuery (vertices ports : Nat) : Type → Type where
  | separate (v u : Fin vertices) : ScheduleQuery vertices ports (Option (Fin ports))
  | compare (a b : Nat) : ScheduleQuery vertices ports Bool

def ScheduleQuery.answer (sep : Separation vertices ports) {α : Type} : ScheduleQuery vertices ports α → α
  | .separate v u => sep.portOf v u
  | .compare a b => decide (a ≤ b)

private def countRegionQueries (s : State vertices ports) : Cslib.FreeM (ScheduleQuery vertices ports) Nat :=
  (List.finRange vertices).foldlM (fun count u => do
    let branch ← Cslib.FreeM.lift (ScheduleQuery.separate s.1 u)
    return count + if branch == some s.2 then 1 else 0) 0

private theorem eval_countRegionQueries (sep : Separation vertices ports) (s : State vertices ports) :
    (countRegionQueries s).eval (ScheduleQuery.answer sep) = (region sep s).length := by
  let pass := fun u => sep.portOf s.1 u == some s.2
  have scan (items : List (Fin vertices)) (count : Nat) :
      (items.foldlM (fun count u => do
        let branch ← Cslib.FreeM.lift (ScheduleQuery.separate s.1 u)
        return count + if branch == some s.2 then 1 else 0) count).eval (ScheduleQuery.answer sep) =
        count + (items.filter pass).length := by
    induction items generalizing count with
    | nil => simp
    | cons u items ih =>
      simp only [List.foldlM_cons, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
        ScheduleQuery.answer, ih]
      change (count + if pass u then 1 else 0) + (items.filter pass).length =
        count + ((u :: items).filter pass).length
      cases take : pass u with
      | false => simp [take]
      | true => simp [take]; omega
  simpa [countRegionQueries, region, pass] using scan (List.finRange vertices) 0

private theorem countRegionQueries_count (sep : Separation vertices ports) (s : State vertices ports) :
    (countRegionQueries s).countQueries (ScheduleQuery.answer sep) = vertices := by
  have scan (items : List (Fin vertices)) (count : Nat) :
      (items.foldlM (fun count u => do
        let branch ← Cslib.FreeM.lift (ScheduleQuery.separate s.1 u)
        return count + if branch == some s.2 then 1 else 0) count).countQueries (ScheduleQuery.answer sep) =
        items.length := by
    induction items generalizing count with
    | nil => simp
    | cons u items ih =>
      simp only [List.foldlM_cons, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
        Cslib.FreeM.countQueries_pure, add_zero, ih, List.length_cons]
      omega
  exact (scan (List.finRange vertices) 0).trans List.length_finRange

private def rankScheduleQueries (vertices ports : Nat) :
    Cslib.FreeM (ScheduleQuery vertices ports) (List (State vertices ports × Nat)) :=
  (states vertices ports).mapM fun s => (s, ·) <$> countRegionQueries s

/-- Prepare the same schedule as the executable solver, with the
separation scans and comparisons exposed as CSLib queries. -/
def scheduleQueries (vertices ports : Nat) :
    Cslib.FreeM (ScheduleQuery vertices ports) (List (State vertices ports)) := do
  let withRanks ← rankScheduleQueries vertices ports
  let sorted ← List.mergeSortM withRanks fun a b => Cslib.FreeM.lift (.compare a.2 b.2)
  return sorted.map Prod.fst

theorem eval_scheduleQueries (sep : Separation vertices ports)
    (active : Fin vertices → Fin ports → Bool) (leafEdge openEdge : Fin vertices → Fin vertices → Bool)
    (rootOK : Fin vertices → Bool) :
    (scheduleQueries vertices ports).eval (ScheduleQuery.answer sep) =
      schedule (Oracles.ofSeparation sep active leafEdge openEdge rootOK) := by
  simp [scheduleQueries, rankScheduleQueries, Cslib.Query.eval_mergeSortM, ScheduleQuery.answer,
    eval_countRegionQueries, schedule, rankedStates, Oracles.ofSeparation]
  rfl

/-- Rank annotation tests every candidate at each state exactly once.
Sorting the stored ranks takes at most the usual merge-sort bound. -/
theorem scheduleQueries_bound (sep : Separation vertices ports) :
    (scheduleQueries vertices ports).countQueries (ScheduleQuery.answer sep) ≤
      (vertices * ports) * vertices + (vertices * ports) * Nat.clog 2 (vertices * ports) := by
  let ranked := rankScheduleQueries vertices ports
  let answer : {α : Type} → ScheduleQuery vertices ports α → α := @ScheduleQuery.answer _ _ sep
  have size : (states vertices ports).length = vertices * ports := by
    simp [states, List.length_flatMap, List.map_const']
  have annotation (ss : List (State vertices ports)) :
      (ss.mapM (fun s => (s, ·) <$> countRegionQueries s)).countQueries answer = ss.length * vertices := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp [List.mapM_cons, Cslib.FreeM.countQueries_bind, countRegionQueries_count, answer, ih, Nat.succ_mul,
        Nat.add_comm vertices]
  have rankCount : ranked.countQueries answer = (vertices * ports) * vertices := by
    simpa only [ranked, rankScheduleQueries, size] using annotation (states vertices ports)
  have rankSize : (ranked.eval answer).length = vertices * ports := by
    simp [ranked, rankScheduleQueries, size]
  simp only [scheduleQueries, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, Nat.add_zero]
  change ranked.countQueries answer + _ ≤ _
  rw [rankCount]
  have sorted := Cslib.Query.mergeSortM_countQueries_le answer (ranked.eval answer)
    (fun a b => Cslib.FreeM.lift (.compare a.2 b.2)) (fun _ _ => by simp)
  rw [rankSize] at sorted
  exact Nat.add_le_add_left sorted _

open Cslib.Algorithms.Lean

private abbrev Work := TimeM Nat

theorem anyWork_ret {α : Type} (test : α → Work Bool) (items : List α) :
    (items.anyM test).ret = items.any (fun x => (test x).ret) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.anyM_cons, List.any_cons, TimeM.ret_bind]
    cases (test a).ret <;> simp [ih]

theorem anyWork_bound {α : Type} (test : α → Work Bool) (items : List α) (budget : Nat)
    (bound : ∀ a, (test a).time ≤ budget) : (items.anyM test).time ≤ items.length * budget := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    simp only [List.anyM_cons, List.length_cons, TimeM.time_bind]
    rw [Nat.add_mul, Nat.one_mul]
    have first := bound a
    cases (test a).ret <;> (simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]; omega)

private theorem queryWork_ret {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) (answer : {β : Type} → Q β → β)
    (agree : ∀ {β : Type} (q : Q β), (run q).ret = answer q) (program : Cslib.FreeM Q α) :
    (program.liftM (fun {_} q => run q)).ret = program.eval answer := by
  rw [Cslib.FreeM.timeMRet_liftM]
  simp only [Cslib.FreeM.eval, agree]

private theorem queryWork_bound {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) (answer : {β : Type} → Q β → β)
    (agree : ∀ {β : Type} (q : Q β), (run q).ret = answer q) (program : Cslib.FreeM Q α)
    (budget : Nat) (bound : ∀ {β : Type} (q : Q β), (run q).time ≤ budget) :
    (program.liftM (fun {_} q => run q)).time ≤ budget * program.countQueries answer := by
  let weight : {β : Type} → Q β → Nat := fun {_} q => (run q).time
  have same : (fun {β : Type} (q : Q β) => (⟨answer q, weight q⟩ : Work β)) =
      (fun {β : Type} (q : Q β) => run q) := by
    funext β q
    exact TimeM.ext (agree q).symm rfl
  have exactTime : (program.liftM (fun {_} q => run q)).time = program.cost answer weight := by
    simp only [Cslib.FreeM.cost, same]
  rw [exactTime]
  exact Cslib.FreeM.cost_le_mul_countQueries answer weight bound program

private def probeWork (o : Oracles vertices ports) (run : {α : Type} → Query vertices ports α → Work α)
    (table : Table vertices ports) (s : State vertices ports) (u : Fin vertices) : Work Bool := do
  -- The neighbour loop, active-port filter, and table lookup at each
  -- remaining port. The word-dependent operations are in the queries.
  TimeM.tick (16 * ports + 16)
  (probe o table.get s.1 s.2 u).liftM run

private def updateWork (o : Oracles vertices ports) (run : {α : Type} → Query vertices ports α → Work α)
    (table : Table vertices ports) (s : State vertices ports) : Work (Table vertices ports) := do
  -- Generate the neighbour indices and write the final table entry.
  TimeM.tick (vertices + 8)
  let result ← (List.finRange vertices).anyM (probeWork o run table s)
  return table.set s result

private theorem updateWork_ret (o : Oracles vertices ports)
    (run : {α : Type} → Query vertices ports α → Work α)
    (agree : ∀ {α : Type} (q : Query vertices ports α), (run q).ret = o.answer q)
    (table : Table vertices ports) (s : State vertices ports) :
    (updateWork o run table s).ret = table.set s (step o table.get s.1 s.2) := by
  simp only [updateWork, TimeM.ret_bind, TimeM.ret_pure, anyWork_ret, probeWork,
    queryWork_ret (fun {_} q => run q) o.answer agree, eval_probe, step]

private theorem updateWork_bound (o : Oracles vertices ports)
    (run : {α : Type} → Query vertices ports α → Work α)
    (agree : ∀ {α : Type} (q : Query vertices ports α), (run q).ret = o.answer q)
    (budget : Nat) (bound : ∀ {α : Type} (q : Query vertices ports α), (run q).time ≤ budget)
    (table : Table vertices ports) (s : State vertices ports) :
    (updateWork o run table s).time ≤ vertices + 8 + vertices * (16 * ports + 16 + 3 * budget) := by
  have neighbour (u : Fin vertices) :
      (probeWork o run table s u).time ≤ 16 * ports + 16 + 3 * budget := by
    have cost := queryWork_bound (fun {_} q => run q) o.answer agree
      (probe o table.get s.1 s.2 u) budget bound
    have calls := probe_queries_le o table.get s.1 s.2 u
    simp only [probeWork, TimeM.time_bind, TimeM.time_tick]
    exact Nat.add_le_add_left (cost.trans (by
      simpa only [Nat.mul_comm budget 3] using Nat.mul_le_mul_left budget calls)) _
  have scan := anyWork_bound (probeWork o run table s) (List.finRange vertices) _ neighbour
  rw [List.length_finRange] at scan
  simp only [updateWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  exact Nat.add_le_add_left scan _

private def rootTestWork (o : Oracles vertices ports) (root : Fin vertices → Work Bool)
    (table : Table vertices ports) (v : Fin vertices) : Work Bool := do
  TimeM.tick (16 * ports + 8)
  let good ← root v
  return good && (List.finRange ports).all (fun p => !o.active v p || table.get (v, p))

/-- Evaluate the table on a supplied schedule. Each tested neighbour,
table update, and final root check is charged. -/
def solveDriverWork (o : Oracles vertices ports) (ss : List (State vertices ports))
    (run : {α : Type} → Query vertices ports α → Work α)
    (root : Fin vertices → Work Bool) : Work Bool := do
  -- Allocate the result array and generate the final root indices.
  TimeM.tick (vertices * ports + vertices + 8)
  let table ← ss.foldlM (updateWork o run) (Table.empty vertices ports)
  (List.finRange vertices).anyM (rootTestWork o root table)

theorem solveDriverWork_ret (o : Oracles vertices ports)
    (run : {α : Type} → Query vertices ports α → Work α) (root : Fin vertices → Work Bool)
    (agree : ∀ {α : Type} (q : Query vertices ports α), (run q).ret = o.answer q)
    (rootAgree : ∀ v, (root v).ret = o.rootOK v) :
    (solveDriverWork o (schedule o) run root).ret = solve o := by
  have fillRet (ss : List (State vertices ports)) (table : Table vertices ports) :
      (ss.foldlM (updateWork o run) table).ret = fill o ss table := by
    induction ss generalizing table with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.foldlM_cons, TimeM.ret_bind, updateWork_ret o run agree, ih, fill, List.foldl_cons]
  simp only [solveDriverWork, TimeM.ret_bind, fillRet, anyWork_ret, rootTestWork, TimeM.ret_pure, rootAgree,
    solve, compute]

theorem solveDriverWork_bound (o : Oracles vertices ports)
    (run : {α : Type} → Query vertices ports α → Work α) (root : Fin vertices → Work Bool)
    (agree : ∀ {α : Type} (q : Query vertices ports α), (run q).ret = o.answer q)
    (queryBudget rootBudget : Nat)
    (queries : ∀ {α : Type} (q : Query vertices ports α), (run q).time ≤ queryBudget)
    (roots : ∀ v, (root v).time ≤ rootBudget) :
    (solveDriverWork o (schedule o) run root).time ≤
      vertices * ports + vertices + 8 +
        (vertices * ports) * (vertices + 8 + vertices * (16 * ports + 16 + 3 * queryBudget)) +
        vertices * (16 * ports + 8 + rootBudget) := by
  let perUpdate := vertices + 8 + vertices * (16 * ports + 16 + 3 * queryBudget)
  have fillBound (ss : List (State vertices ports)) (table : Table vertices ports) :
      (ss.foldlM (updateWork o run) table).time ≤ ss.length * perUpdate := by
    induction ss generalizing table with
    | nil => simp
    | cons s rest ih =>
      simp only [List.foldlM_cons, TimeM.time_bind, List.length_cons, Nat.add_mul, Nat.one_mul]
      have head : (updateWork o run table s).time ≤ perUpdate :=
        updateWork_bound o run agree queryBudget queries table s
      exact (Nat.add_le_add head (ih _)).trans_eq (Nat.add_comm _ _)
  have scan (table : Table vertices ports) :
      ((List.finRange vertices).anyM (rootTestWork o root table)).time ≤
        vertices * (16 * ports + 8 + rootBudget) := by
    have checked (v : Fin vertices) :
        (rootTestWork o root table v).time ≤ 16 * ports + 8 + rootBudget := by
      simp only [rootTestWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      exact Nat.add_le_add_left (roots v) _
    simpa only [List.length_finRange] using anyWork_bound _ (List.finRange vertices) _ checked
  have size : (schedule o).length = vertices * ports := by
    simp [schedule, rankedStates, states, List.length_flatMap, List.map_const']
  have filling := fillBound (schedule o) (Table.empty vertices ports)
  rw [size] at filling
  simp only [solveDriverWork, TimeM.time_bind, TimeM.time_tick]
  let table := ((schedule o).foldlM (updateWork o run) (Table.empty vertices ports)).ret
  have total := Nat.add_le_add_left (Nat.add_le_add filling (scan table)) (vertices * ports + vertices + 8)
  simpa only [Nat.add_assoc, perUpdate, table] using total

/-- Cells traversed by the splits of merge sort. A nontrivial split
traverses the input once and recurses on its two halves. -/
private def splitVisits : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => splitVisits ((n + 3) / 2) + splitVisits ((n + 2) / 2) + (n + 2)

private theorem splitVisits_bound (n : Nat) :
    splitVisits n ≤ 2 * Cslib.Query.mergeSortCountBound n := by
  fun_induction splitVisits n with
  | case1 | case2 => simp
  | case3 n left right =>
    rw [Cslib.Query.mergeSortCountBound_add_two]
    omega

private def scheduleOpWork (sep : Separation vertices ports) {α : Type} (q : ScheduleQuery vertices ports α) :
    Work α :=
  ⟨ScheduleQuery.answer sep q, match q with
    | .separate _ _ => 72
    | .compare _ _ => 8⟩

private def runFreeMAcc {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) : Cslib.FreeM Q α → Nat → Work α
  | .pure a, n => ⟨a, n⟩
  | .liftBind op cont, n =>
    let r := run op
    runFreeMAcc run (cont r.ret) (n + r.time)

private def runFreeM {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) (program : Cslib.FreeM Q α) : Work α :=
  runFreeMAcc run program 0

private theorem runFreeMAcc_eq {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) (program : Cslib.FreeM Q α) (n : Nat) :
    runFreeMAcc run program n =
      ⟨(program.liftM run).ret, n + (program.liftM run).time⟩ := by
  induction program generalizing n with
  | pure a =>
    exact TimeM.ext rfl (Nat.add_zero n).symm
  | lift_bind op cont ih =>
    change runFreeMAcc run (cont (run op).ret) (n + (run op).time) =
      ⟨(run op >>= fun x => (cont x).liftM run).ret,
        n + (run op >>= fun x => (cont x).liftM run).time⟩
    rw [ih, TimeM.ret_bind, TimeM.time_bind]
    exact TimeM.ext rfl (Nat.add_assoc n (run op).time _)

private theorem runFreeM_eq {Q : Type → Type} {α : Type}
    (run : {β : Type} → Q β → Work β) (program : Cslib.FreeM Q α) :
    runFreeM run program = program.liftM run := by
  rw [runFreeM, runFreeMAcc_eq]
  exact TimeM.ext rfl (Nat.zero_add _)

/-- Rank the table entries and sort the ranks. In addition to the
queries, charge state-list creation, rank records, and the merge-sort
splits. The comparator charge includes the merge step. -/
def scheduleWork (sep : Separation vertices ports) : Work (List (State vertices ports)) := do
  TimeM.tick (8 * (vertices * ports) + 4 * vertices + 4 * splitVisits (vertices * ports))
  runFreeM (scheduleOpWork sep) (scheduleQueries vertices ports)

theorem scheduleWork_ret (sep : Separation vertices ports)
    (active : Fin vertices → Fin ports → Bool) (leaf openEdge : Fin vertices → Fin vertices → Bool)
    (root : Fin vertices → Bool) :
    (scheduleWork sep).ret = schedule (Oracles.ofSeparation sep active leaf openEdge root) := by
  simp only [scheduleWork, TimeM.ret_bind, runFreeM_eq, queryWork_ret (fun {_} q => scheduleOpWork sep q)
    (ScheduleQuery.answer sep) (fun _ => rfl), eval_scheduleQueries sep active leaf openEdge root]

theorem scheduleWork_bound (sep : Separation vertices ports) :
    (scheduleWork sep).time ≤
      8 * (vertices * ports) + 4 * vertices +
        72 * ((vertices * ports) * vertices) + 80 * ((vertices * ports) * Nat.clog 2 (vertices * ports)) := by
  have price {α : Type} (q : ScheduleQuery vertices ports α) :
      (scheduleOpWork sep q).time ≤ 72 := by cases q <;> simp [scheduleOpWork]
  have cost := queryWork_bound (fun {_} q => scheduleOpWork sep q) (ScheduleQuery.answer sep)
    (fun _ => rfl) (scheduleQueries vertices ports) 72 price
  have calls := Nat.mul_le_mul_left 72 (scheduleQueries_bound sep)
  rw [Nat.mul_add] at calls
  have work : ((scheduleQueries vertices ports).liftM (scheduleOpWork sep)).time ≤
      72 * ((vertices * ports) * vertices) + 72 * ((vertices * ports) * Nat.clog 2 (vertices * ports)) :=
    cost.trans calls
  have splitting := splitVisits_bound (vertices * ports)
  have comparisons := Cslib.Query.mergeSortCountBound_le_mul_clog (vertices * ports)
  simp only [scheduleWork, TimeM.time_bind, TimeM.time_tick, runFreeM_eq]
  omega

end MapFolding.HiddenTree
