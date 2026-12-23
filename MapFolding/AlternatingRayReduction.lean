import MapFolding.AlternatingRayRun
import MapFolding.AlternatingRayExpansion
import MapFolding.AlternatingRayInsertion

/-! The stack contraction and checked reinsertion shorten the
completeness problem when one alternating run is sufficiently long. -/

namespace MapFolding

open RayMatching RayDiagram AlternatingRayContraction TurnSubdivision

private theorem ray_letter_at (ray : Ray) (n j : Nat) (h : j < n) :
    ((alternatingRayWord ray n)[j]'(by simpa using h)).switchWalls = true := by
  induction n generalizing j ray with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases ray <;> rfl
    | succ j => exact ih ray.reflectRows j (by omega)

private theorem next_alternating_letter (ray : Ray) (n j : Nat) (h : j + 1 < n) :
    (alternatingRayWord ray n)[j + 1]'(by simpa using h) =
      ((alternatingRayWord ray n)[j]'(by rw [alternatingRayWord_length]; omega)).reflectRows := by
  induction n generalizing j ray with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases n with
      | zero => omega
      | succ n => cases ray <;> rfl
    | succ j => exact ih ray.reflectRows j (by omega)

private theorem alternating_prefix (ray : Ray) (n : Nat) :
    ∃ tail : List Junction, tail.length = 2 ∧
      alternatingRayWord ray (n + 2) = alternatingRayWord ray n ++ tail := by
  induction n generalizing ray with
  | zero => exact ⟨_, alternatingRayWord_length ray 2, rfl⟩
  | succ n ih =>
    obtain ⟨tail, length, reads⟩ := ih ray.reflectRows
    exact ⟨tail, length, congrArg (fun l => (if ray = .north then Junction.north else Junction.south) :: l) reads⟩

private theorem contract_inserted_pair (left pair right : List Junction)
    (large : 0 < left.length) (two : pair.length = 2)
    (len : (left ++ right).length + 2 = (left ++ pair ++ right).length)
    (p : Fin (left ++ right).length) (position : p.val = left.length - 1) :
    contract (fun j => (left ++ pair ++ right).get (j.cast len)) p = (left ++ right).get := by
  funext j
  have bound := j.isLt
  by_cases before : j.val < left.length
  · have keep : (keepCut p j).val = j.val := by
      simp [keepCut, show j.val ≤ p.val by omega]
    have inLeft : j.val < (left ++ pair).length := by simp; omega
    simp only [contract, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, keep,
      List.getElem_append_left before, List.getElem_append_left inLeft]
  · have past : left.length ≤ j.val := by omega
    have keep : (keepCut p j).val = j.val + 2 := by
      simp [keepCut, show ¬ j.val ≤ p.val by omega]
    have after : (left ++ pair).length ≤ j.val + 2 := by simp [two, past]
    have same : j.val + 2 - (left ++ pair).length = j.val - left.length := by simp [two]
    simp only [contract, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, keep,
      List.getElem_append_right past, List.getElem_append_right after, same]

private theorem layout_cast {m k : Nat} {first : Bool} (len : m = k) (word : Fin k → Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first word)) :
    Nonempty (TunnelWallOrder first (fun i => word (i.cast len))) := by
  subst k
  exact (flatFoldable_iff_tunnelWallOrder first _).mp folded

private theorem factor_run (leading trailing : List Junction) (ray : Ray) (n : Nat)
    {m : Nat} (len : m = (leading ++ alternatingRayWord ray n ++ trailing).length) :
    AlternatingRun (fun i => (leading ++ alternatingRayWord ray n ++ trailing).get (i.cast len))
      leading.length n := by
  let letters (i : Fin m) := (leading ++ alternatingRayWord ray n ++ trailing).get (i.cast len)
  have size : m = leading.length + n + trailing.length := by simpa [Nat.add_assoc] using len
  have reads (i : Fin m) (lo : leading.length ≤ i.val) (hi : i.val < leading.length + n) :
      letters i = (alternatingRayWord ray n)[i.val - leading.length]'(by
        rw [alternatingRayWord_length]; omega) := by
    have inLeft : i.val < (leading ++ alternatingRayWord ray n).length := by
      simpa only [List.length_append, alternatingRayWord_length] using hi
    simp only [letters, List.get_eq_getElem, Fin.val_cast, List.getElem_append_left inLeft, List.getElem_append_right lo]
  change AlternatingRun letters leading.length n
  refine ⟨by omega, ?_, ?_⟩
  · intro j lo hi
    rw [reads j lo hi]
    exact ray_letter_at ray n (j.val - leading.length) (by omega)
  · intro j lo hi
    have next : leading.length ≤ j.val + 1 := by omega
    rw [reads _ next hi, reads j lo (by omega)]
    have diff : j.val + 1 - leading.length = j.val - leading.length + 1 := by omega
    simpa only [diff] using next_alternating_letter ray n (j.val - leading.length) (by omega)

private theorem factor_contract (leading trailing : List Junction) (ray : Ray) (n : Nat) :
    let short := leading ++ alternatingRayWord ray n ++ trailing
    let long := leading ++ alternatingRayWord ray (n + 2) ++ trailing
    ∀ (len : short.length + 2 = long.length) (p : Fin short.length),
      leading.length ≤ p.val → p.val + 3 ≤ leading.length + (n + 2) →
      contract (fun i => long.get (i.cast len)) p = short.get := by
  intro short long len p lower upper
  let letters (i : Fin (short.length + 2)) := long.get (i.cast len)
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  let last : Fin short.length := ⟨leading.length + n - 1, by omega⟩
  have run := factor_run leading trailing ray (n + 2) len
  rw [contract_eq_of_same_run run lower upper (p := p) (q := last)
    (by dsimp [last]; omega) (by dsimp [last]; omega)]
  change contract letters last = short.get
  obtain ⟨pair, two, eq⟩ := alternating_prefix ray n
  let left := leading ++ alternatingRayWord ray n
  have eqLong : long = left ++ pair ++ trailing := by simp only [long, left, eq, List.append_assoc]
  have sameLen : (left ++ trailing).length + 2 = (left ++ pair ++ trailing).length :=
    len.trans (congrArg List.length eqLong)
  have sameWord : letters = fun i => (left ++ pair ++ trailing).get (i.cast sameLen) := by
    funext i
    simp only [letters, List.get_eq_getElem, Fin.val_cast]
    exact List.getElem_of_eq eqLong (by have := i.isLt; omega)
  rw [sameWord]
  apply contract_inserted_pair left pair trailing (by simp [left]; omega) two sameLen last
  simp [last, left]

/-- A stack for a sufficiently long alternating factor yields a stack
for the exact compass word obtained by removing its last two rays. -/
theorem flatFoldable_shorten_alternating_rays_of_exterior_count (first : Bool) (leading trailing : List Junction)
    (ray : Ray) (n : Nat) (many : 2 * (leading.length + trailing.length) < n)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (leading ++ alternatingRayWord ray (n + 2) ++ trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ alternatingRayWord ray n ++ trailing).get) := by
  let short := leading ++ alternatingRayWord ray n ++ trailing
  let long := leading ++ alternatingRayWord ray (n + 2) ++ trailing
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  have len : short.length + 2 = long.length := by simp [short, long]; omega
  obtain ⟨layout⟩ := layout_cast len long.get folded
  obtain ⟨site, lower, upper, alternating, clear⟩ :=
    exists_clear_band_of_exterior_tunnel_count layout (factor_run leading trailing ray (n + 2) len) (by omega)
  have shortFolded := flatFoldable_contract layout alternating clear
  rwa [factor_contract leading trailing ray n len site lower upper] at shortFolded

theorem flatFoldable_shorten_alternating_rays (first : Bool) (leading trailing : List Junction)
    (ray : Ray) (n : Nat) (many : 2 * (leading.length + trailing.length) < (n + 1) / 2)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (leading ++ alternatingRayWord ray (n + 2) ++ trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ alternatingRayWord ray n ++ trailing).get) :=
  flatFoldable_shorten_alternating_rays_of_exterior_count first leading trailing ray n (by omega) folded

private theorem expand_at_tunnel {m : Nat} {first : Bool} {long : Fin (m + 2) → Junction}
    {short : Fin m → Junction} {p : Fin m} (same : contract long p = short)
    (alternating : IsAlternating long p) (layout : TunnelWallOrder first short)
    (clear : TunnelHasEmptyInterior layout p.castSucc) :
    FlatFoldable (Assignment.fromJunctions first long) := by
  subst short
  exact flatFoldable_expand_of_empty_tunnel layout alternating clear

/-- The same long-factor bound allows the shortened alternating run to
be expanded in a stack. Counting exterior walls supplies a ray whose
first tunnel has empty interior. -/
theorem flatFoldable_expand_alternating_rays (first : Bool) (leading trailing : List Junction)
    (ray : Ray) (n : Nat) (many : 2 * (leading.length + trailing.length) < (n + 1) / 2)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ alternatingRayWord ray n ++ trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ alternatingRayWord ray (n + 2) ++ trailing).get) := by
  let short := leading ++ alternatingRayWord ray n ++ trailing
  let long := leading ++ alternatingRayWord ray (n + 2) ++ trailing
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  have len : short.length + 2 = long.length := by simp [short, long]; omega
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first short.get).mp folded
  have shortRun : AlternatingRun short.get leading.length n := factor_run leading trailing ray n rfl
  obtain ⟨p, lower, upper, clear⟩ := shortRun.exists_empty_tunnel layout (by omega)
  have upperLong : p.val + 3 ≤ leading.length + (n + 2) := by omega
  have longRun := factor_run leading trailing ray (n + 2) len
  have expanded := expand_at_tunnel (factor_contract leading trailing ray n len p lower upperLong)
    (longRun.isAlternating p lower upperLong) layout clear
  have transfer {k m : Nat} (eq : k = m) (letters : Fin m → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun i => letters (i.cast eq))) →
        FlatFoldable (Assignment.fromJunctions first letters) := by
    subst m
    exact id
  exact transfer len long.get expanded

/-- Shortening a sufficiently long alternating ray run preserves
terminal exposure along with static foldability. -/
theorem exists_terminal_page_exposed_shorten_alternating_rays (first : Bool)
    (leading trailing : List Junction) (ray : Ray) (n : Nat)
    (many : 2 * (leading.length + trailing.length) < (n + 1) / 2)
    (exposed : ∃ layout : TunnelWallOrder first (leading ++ alternatingRayWord ray (n+2) ++ trailing).get,
      layout.TerminalPageExposed) :
    ∃ layout : TunnelWallOrder first (leading ++ alternatingRayWord ray n ++ trailing).get,
      layout.TerminalPageExposed := by
  let short := leading ++ alternatingRayWord ray n ++ trailing
  let long := leading ++ alternatingRayWord ray (n+2) ++ trailing
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  have len : short.length + 2 = long.length := by simp [short,long]; omega
  have transport {k l : Nat} (eq : k = l) (labels : Fin l → Junction)
      (witness : ∃ order : TunnelWallOrder first labels, order.TerminalPageExposed) :
      ∃ order : TunnelWallOrder first (fun i => labels (i.cast eq)), order.TerminalPageExposed := by
    subst l
    exact witness
  obtain ⟨layout,free⟩ := transport len long.get exposed
  obtain ⟨site,lower,upper,alternating,clear⟩ :=
    exists_clear_band layout (factor_run leading trailing ray (n+2) len) (by omega)
  have result := exists_wall_order_contract_with_terminal_page layout site alternating clear free
  rwa [factor_contract leading trailing ray n len site lower upper] at result

/-- A long alternating run can be restored while retaining an exposed
split. The retained column representing the split need not be outside
the alternating run. -/
theorem exists_exposed_split_expand_alternating_rays (first : Bool) (leading trailing : List Junction)
    (ray : Ray) (n : Nat) (many : 2 * (leading.length + trailing.length) < (n + 1) / 2)
    (shortSplit : ∃ layout : TunnelWallOrder first (leading ++ alternatingRayWord ray n ++ trailing).get,
      ∃ p, layout.SplitPageExposedAt p) :
    ∃ layout : TunnelWallOrder first (leading ++ alternatingRayWord ray (n + 2) ++ trailing).get,
      ∃ p, layout.SplitPageExposedAt p := by
  let short := leading ++ alternatingRayWord ray n ++ trailing
  let long := leading ++ alternatingRayWord ray (n + 2) ++ trailing
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  have len : short.length + 2 = long.length := by simp [short, long]; omega
  change (∃ layout : TunnelWallOrder first short.get, ∃ p, layout.SplitPageExposedAt p) at shortSplit
  obtain ⟨layout,split,free⟩ := shortSplit
  have shortRun : AlternatingRun short.get leading.length n := factor_run leading trailing ray n rfl
  have enough : 2 * (short.length - n) < n := by rw [shortLen]; omega
  obtain ⟨j,lower,upper,clear⟩ := shortRun.exists_empty_tunnel layout enough
  have upperLong : j.val + 3 ≤ leading.length + (n + 2) := by omega
  have longRun := factor_run leading trailing ray (n + 2) len
  have letters := factor_contract leading trailing ray n len j lower upperLong
  have expanded {word : Fin (short.length+2) → Junction} {q : Fin short.length}
      (read : contract word q = short.get) (alternating : IsAlternating word q)
      (empty : TunnelHasEmptyInterior layout q.castSucc) :
      ∃ result : TunnelWallOrder first word, ∃ p, result.SplitPageExposedAt p := by
    have ready : ∃ old : TunnelWallOrder first (contract word q),
        old.SplitPageExposedAt split ∧ FirstTunnelEmpty old := by
      change ∃ old : TunnelWallOrder first (contract word q),
        old.SplitPageExposedAt split ∧ TunnelHasEmptyInterior old q.castSucc
      rw [read]
      exact ⟨layout,free,empty⟩
    obtain ⟨old,oldFree,oldEmpty⟩ := ready
    obtain ⟨out,exposed⟩ := exists_wall_order_expand_with_split old alternating oldEmpty oldFree
    exact ⟨out,keepColumn q split,exposed⟩
  have ready := expanded letters (longRun.isAlternating j lower upperLong) clear
  have transfer {k l : Nat} (eq : k = l) (labels : Fin l → Junction)
      (result : ∃ order : TunnelWallOrder first (fun i => labels (i.cast eq)),
        ∃ p, order.SplitPageExposedAt p) :
      ∃ order : TunnelWallOrder first labels, ∃ p, order.SplitPageExposedAt p := by
    subst l
    exact result
  exact transfer len long.get ready

/-- A word contains an alternating factor with more disjoint internal
tunnel pairs than there are walls outside the factor. -/
def HasLongAlternatingRayRun (w : List Junction) : Prop :=
  ∃ (leading trailing : List Junction) (ray : Ray) (length : Nat),
    w = leading ++ alternatingRayWord ray (length + 2) ++ trailing ∧
      2 * (leading.length + trailing.length) < (length + 1) / 2

/-- A long alternating run can be shortened without changing solver
acceptance or static foldability. -/
theorem HasLongAlternatingRayRun.exists_shorter_equivalent {w : List Junction} (first : Bool)
    (run : HasLongAlternatingRayRun w) :
    ∃ short : List Junction, short.length < w.length ∧
      (GluingCandidate.solveWordCached w = true ↔ GluingCandidate.solveWordCached short = true) ∧
      (FlatFoldable (Assignment.fromJunctions first w.get) ↔
        FlatFoldable (Assignment.fromJunctions first short.get)) := by
  obtain ⟨leading, trailing, ray, n, rfl, bound⟩ := run
  exact ⟨leading ++ alternatingRayWord ray n ++ trailing, by simp,
    solveWordCached_alternating_rays_iff leading trailing ray n bound,
    flatFoldable_shorten_alternating_rays first leading trailing ray n bound,
    flatFoldable_expand_alternating_rays first leading trailing ray n bound⟩

/-- An alternating factor has more contraction bands than twice the
number of exterior tunnels. This suffices for shortening a static fold
and extending a checked diagram. -/
def HasContractibleAlternatingRayRun (w : List Junction) : Prop :=
  ∃ (leading trailing : List Junction) (ray : Ray) (length : Nat),
    w = leading ++ alternatingRayWord ray (length + 2) ++ trailing ∧
      2 * (leading.length + trailing.length) < length

/-- Shorten a static fold at a clear alternating band. Acceptance of
the shorter word implies acceptance of the original. -/
theorem HasContractibleAlternatingRayRun.exists_shorter {w : List Junction} {first : Bool}
    (run : HasContractibleAlternatingRayRun w) (lastRay : w.getLast?.any Junction.switchWalls = true)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    ∃ short : List Junction, short.length < w.length ∧ short.head? = w.head? ∧
      short.getLast?.any Junction.switchWalls = true ∧
      FlatFoldable (Assignment.fromJunctions first short.get) ∧
      (GluingCandidate.solveWordCached short = true → GluingCandidate.solveWordCached w = true) := by
  obtain ⟨leading, trailing, ray, n, rfl, bound⟩ := run
  have large : 0 < n := by omega
  let short := leading ++ alternatingRayWord ray n ++ trailing
  have last : short.getLast?.any Junction.switchWalls = true := by
    cases trailing with
    | nil =>
      have nonempty : alternatingRayWord ray n ≠ [] := by
        intro empty
        have eq := alternatingRayWord_length ray n
        rw [empty, List.length_nil] at eq
        omega
      simp only [short, List.append_nil, List.getLast?_append_of_ne_nil _ nonempty]
      cases atEnd : (alternatingRayWord ray n).getLast? with
      | none => exact (nonempty (List.getLast?_eq_none_iff.mp atEnd)).elim
      | some j =>
        obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (List.mem_of_getLast? atEnd)
        change j.switchWalls = true
        rw [← eq]
        exact ray_letter_at ray n i (by simpa using hi)
    | cons t rest =>
      simpa only [short, List.getLast?_append_cons] using lastRay
  have head : short.head? = (leading ++ alternatingRayWord ray (n + 2) ++ trailing).head? := by
    cases leading <;> cases n <;> first | omega | rfl
  exact ⟨short, by simp [short], head, last,
    flatFoldable_shorten_alternating_rays_of_exterior_count first leading trailing ray n bound folded,
    solveWordCached_extend_alternating_rays leading trailing ray n (by omega)⟩

theorem HasLongAlternatingRayRun.contractible {w : List Junction} (run : HasLongAlternatingRayRun w) :
    HasContractibleAlternatingRayRun w := by
  obtain ⟨leading, trailing, ray, n, read, bound⟩ := run
  exact ⟨leading, trailing, ray, n, read, by omega⟩

theorem HasLongAlternatingRayRun.exists_shorter {w : List Junction} {first : Bool}
    (run : HasLongAlternatingRayRun w) (lastRay : w.getLast?.any Junction.switchWalls = true)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    ∃ short : List Junction, short.length < w.length ∧ short.head? = w.head? ∧
      short.getLast?.any Junction.switchWalls = true ∧
      FlatFoldable (Assignment.fromJunctions first short.get) ∧
      (GluingCandidate.solveWordCached short = true → GluingCandidate.solveWordCached w = true) :=
  run.contractible.exists_shorter lastRay folded

end MapFolding
