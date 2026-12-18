import MapFolding.Stack

/-! The local N/S/E/W normalization of a two-row map (§1.1.1). -/

namespace MapFolding

/-- The compass direction of the unique crease whose label differs from the other three. -/
inductive Junction where
  | north | south | east | west
  deriving DecidableEq, Repr

/-- The labels of the four creases incident to one interior vertex. -/
structure IncidentLabels where
  north : Bool
  south : Bool
  east : Bool
  west : Bool

/-- A local vertex has one or three mountain creases. -/
def IncidentLabels.odd (x : IncidentLabels) : Bool :=
  (x.north ^^ x.south) ^^ (x.east ^^ x.west)

/-- Decode a compass direction and the label immediately to its west. -/
def Junction.labels (j : Junction) (west : Bool) : IncidentLabels :=
  match j with
  | .north => ⟨!west, west, west, west⟩
  | .south => ⟨west, !west, west, west⟩
  | .east => ⟨west, west, !west, west⟩
  | .west => ⟨!west, !west, !west, west⟩

/-- Reject a vertex where there is no unique minority label. -/
def IncidentLabels.junction (x : IncidentLabels) : Option Junction :=
  if !x.odd then none
  else if x.north == x.west then
    if x.south == x.west then some .east else some .south
  else if x.south == x.west then some .north else some .west

theorem Junction.decode_encode (j : Junction) (west : Bool) :
    (j.labels west).junction = some j := by
  cases j <;> cases west <;> decide

theorem IncidentLabels.encode_decode {x : IncidentLabels} {j : Junction}
    (h : x.junction = some j) : j.labels x.west = x := by
  rcases x with ⟨n, s, e, w⟩
  cases n <;> cases s <;> cases e <;> cases w <;>
    cases j <;> simp_all [IncidentLabels.junction, IncidentLabels.odd, Junction.labels]

theorem IncidentLabels.junction_exists (x : IncidentLabels) :
    (∃ j, x.junction = some j) ↔ x.odd = true := by
  rcases x with ⟨n, s, e, w⟩
  cases n <;> cases s <;> cases e <;> cases w <;>
    simp [IncidentLabels.junction, IncidentLabels.odd]

/-- The left and right horizontal labels come from consecutive seam segments.
The north and south labels come from the upper and lower halves of the cut. -/
def Assignment.incident {n : Nat} (a : Assignment (n + 1)) (j : Fin n) : IncidentLabels :=
  ⟨a.vertical 0 (Fin.cast (Nat.add_sub_cancel n 1).symm j),
    a.vertical 1 (Fin.cast (Nat.add_sub_cancel n 1).symm j),
    a.seam j.succ, a.seam j.castSucc⟩

/-- Read the N/S/E/W word from left to right, failing on any even vertex. -/
def Assignment.junctions {n : Nat} (a : Assignment (n + 1)) : Option (List Junction) :=
  (List.finRange n).mapM fun j => (a.incident j).junction

private theorem odd_of_four_ranks {a b c d : Nat}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : ¬ Alternates a b c d) (h₂ : ¬ Alternates a c b d) :
    ((decide (a < b) ^^ decide (d < c)) ^^ (decide (d < b) ^^ decide (a < c))) = true := by
  unfold Alternates at h₁ h₂
  by_cases ab : a < b <;> by_cases dc : d < c <;> by_cases db : d < b <;> by_cases ac : a < c <;>
    simp [ab, dc, db, ac] <;> omega


private theorem label_eq {label below even : Bool}
    (h : below = true ↔ (label == even) = true) : label = (below == even) := by
  cases label <;> cases below <;> cases even <;> simp_all

private theorem opposite_label {label even : Bool} {a b : Nat} (ne : a ≠ b)
    (h : a < b ↔ (label == !even) = true) : label = (decide (b < a) == even) := by
  apply label_eq
  rw [decide_eq_true_eq, show b < a ↔ ¬ a < b by omega, h]
  cases label <;> cases even <;> decide

private theorem same_odd_after_flip (north south east west even : Bool) :
    (((north == even) ^^ (south == even)) ^^ ((east == even) ^^ (west == even))) =
      ((north ^^ south) ^^ (east ^^ west)) := by
  cases north <;> cases south <;> cases east <;> cases west <;> cases even <;> decide

/-- Recover the four crease labels from the corresponding comparisons of
the four layer ranks, with the parity of the first square fixed. -/
theorem ValidStack.incident_labels {n : Nat} {mv : Assignment (n + 1)} {rank : Ranking (n + 1)}
    (valid : ValidStack mv rank) (j : Fin n) :
    let a := (rank (0, j.castSucc)).val
    let b := (rank (0, j.succ)).val
    let c := (rank (1, j.castSucc)).val
    let d := (rank (1, j.succ)).val
    let even := decide (j.val % 2 = 0)
    mv.incident j = ⟨decide (a < b) == even, decide (d < c) == even,
      decide (d < b) == even, decide (a < c) == even⟩ := by
  let cut : Fin (n + 1 - 1) := Fin.cast (Nat.add_sub_cancel n 1).symm j
  let a : Nat := (rank (0, j.castSucc)).val
  let b : Nat := (rank (0, j.succ)).val
  let c : Nat := (rank (1, j.castSucc)).val
  let d : Nat := (rank (1, j.succ)).val
  have ranks_ne {x y : Cell (n + 1)} (ne : x ≠ y) : (rank x).val ≠ (rank y).val :=
    fun h => ne (valid.1 x y (Fin.ext h))
  have cols : j.castSucc ≠ j.succ := by
    intro h
    have eq := congrArg Fin.val h
    change j.val = j.val + 1 at eq
    omega
  have bd : b ≠ d := ranks_ne (by simp)
  have cd : c ≠ d := ranks_ne (by simpa using cols)
  have hn := valid.2.1 (.vertical 0 cut)
  have hs := valid.2.1 (.vertical 1 cut)
  have he := valid.2.1 (.seam j.succ)
  have hw := valid.2.1 (.seam j.castSucc)
  let even := decide (j.val % 2 = 0)
  have otherParity : decide ((1 + j.val) % 2 = 0) = !even := by
    dsimp [even]
    by_cases h : j.val % 2 = 0
    · have h' : (1 + j.val) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (1 + j.val) % 2 = 0 := by omega
      simp [h, h']
  change a < b ↔ (mv.vertical 0 cut == decide ((0 + j.val) % 2 = 0)) = true at hn
  change c < d ↔ (mv.vertical 1 cut == decide ((1 + j.val) % 2 = 0)) = true at hs
  change b < d ↔ (mv.seam j.succ == decide ((0 + (j.val + 1)) % 2 = 0)) = true at he
  change a < c ↔ (mv.seam j.castSucc == decide ((0 + j.val) % 2 = 0)) = true at hw
  simp only [Nat.zero_add] at hn he hw
  change a < b ↔ (mv.vertical 0 cut == even) = true at hn
  change a < c ↔ (mv.seam j.castSucc == even) = true at hw
  rw [otherParity] at hs
  rw [Nat.add_comm j.val 1, otherParity] at he
  have hn' := label_eq (below := decide (a < b)) (by simpa using hn)
  have hw' := label_eq (below := decide (a < c)) (by simpa using hw)
  have hs' := opposite_label cd hs
  have he' := opposite_label bd he
  change (⟨mv.vertical 0 cut, mv.vertical 1 cut, mv.seam j.succ, mv.seam j.castSucc⟩ :
    IncidentLabels) = _
  rw [hn', hs', he', hw']

/-- The local Maekawa condition follows from noncrossing of opposite creases
and the four distinct ranks around an interior vertex. -/
theorem ValidStack.incident_odd {n : Nat} {mv : Assignment (n + 1)} {rank : Ranking (n + 1)}
    (valid : ValidStack mv rank) (j : Fin n) : (mv.incident j).odd = true := by
  let cut : Fin (n + 1 - 1) := Fin.cast (Nat.add_sub_cancel n 1).symm j
  let a : Nat := (rank (0, j.castSucc)).val
  let b : Nat := (rank (0, j.succ)).val
  let c : Nat := (rank (1, j.castSucc)).val
  let d : Nat := (rank (1, j.succ)).val
  have ranks_ne {x y : Cell (n + 1)} (ne : x ≠ y) : (rank x).val ≠ (rank y).val :=
    fun h => ne (valid.1 x y (Fin.ext h))
  have cols : j.castSucc ≠ j.succ := by
    intro h
    have eq := congrArg Fin.val h
    change j.val = j.val + 1 at eq
    omega
  have h₁ : ¬ Alternates a b c d :=
    valid.2.2 (.vertical 0 cut) (.vertical 1 cut) rfl
  have h₂ : ¬ Alternates a c b d := valid.2.2 (.seam j.castSucc) (.seam j.succ) rfl
  rw [valid.incident_labels j]
  change (((decide (a < b) == _) ^^ (decide (d < c) == _)) ^^
    ((decide (d < b) == _) ^^ (decide (a < c) == _))) = true
  rw [same_odd_after_flip]
  exact odd_of_four_ranks (ranks_ne (by simpa using cols)) (ranks_ne (by simp))
    (ranks_ne (by simp)) (ranks_ne (by simp)) (ranks_ne (by simp))
    (ranks_ne (by simpa using cols)) h₁ h₂

/-- Reconstruct the crease assignment from the leftmost seam label and the
junctions. At each junction its west label determines the other three. -/
def Assignment.fromJunctions {n : Nat} (first : Bool) (word : Fin n → Junction) :
    Assignment (n + 1) :=
  let seam : Fin (n + 1) → Bool :=
    Fin.induction first fun j west => ((word j).labels west).east
  let vertical := fun (row : Fin 2) (cut : Fin (n + 1 - 1)) =>
    let j := Fin.cast (Nat.add_sub_cancel n 1) cut
    let labels := (word j).labels (seam j.castSucc)
    if row = 0 then labels.north else labels.south
  ⟨seam, vertical⟩

@[simp] theorem Assignment.fromJunctions_first {n : Nat} (first : Bool) (word : Fin n → Junction) :
    (Assignment.fromJunctions first word).seam 0 = first := rfl

theorem Assignment.fromJunctions_incident {n : Nat} (first : Bool)
    (word : Fin n → Junction) (j : Fin n) :
    let mv := Assignment.fromJunctions first word
    mv.incident j = (word j).labels (mv.seam j.castSucc) := by
  simp [Assignment.fromJunctions, Assignment.incident]
  generalize word j = direction
  cases direction <;> rfl

theorem Assignment.fromJunctions_decode {n : Nat} (first : Bool)
    (word : Fin n → Junction) (j : Fin n) :
    ((Assignment.fromJunctions first word).incident j).junction = some (word j) := by
  rw [Assignment.fromJunctions_incident]
  exact Junction.decode_encode _ _

/-- The word and the first seam label determine every crease label. -/
theorem Assignment.fromJunctions_encode {n : Nat} (mv : Assignment (n + 1))
    (word : Fin n → Junction) (encodes : ∀ j, (mv.incident j).junction = some (word j)) :
    Assignment.fromJunctions (mv.seam 0) word = mv := by
  let recovered := Assignment.fromJunctions (mv.seam 0) word
  have labels (j : Fin n) : (word j).labels (mv.seam j.castSucc) = mv.incident j :=
    IncidentLabels.encode_decode (encodes j)
  have seam (j : Fin (n + 1)) : recovered.seam j = mv.seam j := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have east := congrArg IncidentLabels.east (Assignment.fromJunctions_incident (mv.seam 0) word j)
      change recovered.seam j.succ = (Junction.labels (word j) (recovered.seam j.castSucc)).east at east
      rw [east, ih, labels]
      rfl
  have northSouth (j : Fin n) : recovered.incident j = mv.incident j := by
    rw [show recovered.incident j = (word j).labels (recovered.seam j.castSucc) from
      Assignment.fromJunctions_incident (mv.seam 0) word j, seam, labels]
  have vertical (row : Fin 2) (j : Fin (n + 1 - 1)) :
      recovered.vertical row j = mv.vertical row j := by
    have h := northSouth (Fin.cast (Nat.add_sub_cancel n 1) j)
    cases row using Fin.cases with
    | zero => simpa [Assignment.incident] using congrArg IncidentLabels.north h
    | succ row =>
      have e : row.succ = (1 : Fin 2) := by have := row.isLt; apply Fin.ext; change row.val + 1 = 1; omega
      rw [e]
      simpa [Assignment.incident] using congrArg IncidentLabels.south h
  change recovered = mv
  have hs := funext seam
  have hv := funext fun row => funext (vertical row)
  cases e : recovered with
  | mk leftSeam leftVertical =>
    rw [e] at hs hv
    cases mv
    cases hs
    cases hv
    rfl


private theorem junctions_eq {n : Nat} {mv : Assignment (n + 1)} {word : Fin n → Junction}
    (encodes : ∀ j, (mv.incident j).junction = some (word j)) :
    mv.junctions = some ((List.finRange n).map word) := by
  unfold Assignment.junctions
  generalize List.finRange n = indices
  induction indices with
  | nil => rfl
  | cons j js ih => simp only [List.mapM_cons, encodes j, ih, List.map_cons]; rfl

@[simp] theorem Assignment.fromJunctions_junctions {n : Nat} (first : Bool)
    (word : Fin n → Junction) :
    (Assignment.fromJunctions first word).junctions = some ((List.finRange n).map word) :=
  junctions_eq (Assignment.fromJunctions_decode first word)

/-- A valid static folding has a well-defined N/S/E/W word. -/
theorem ValidStack.junctions_exists {n : Nat} {mv : Assignment (n + 1)} {rank : Ranking (n + 1)}
    (valid : ValidStack mv rank) : ∃ word, mv.junctions = some word := by
  let word (j : Fin n) := ((mv.incident j).junction).getD .north
  have encodes (j : Fin n) : (mv.incident j).junction = some (word j) := by
    obtain ⟨direction, h⟩ := (mv.incident j).junction_exists.mpr (valid.incident_odd j)
    simp [word, h]
  exact ⟨_, junctions_eq encodes⟩


private theorem Assignment.flip_junction {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    (mv.flip.incident j).junction = (mv.incident j).junction := by
  have unchanged (x : IncidentLabels) :
      (IncidentLabels.mk (!x.north) (!x.south) (!x.east) (!x.west)).junction = x.junction := by
    rcases x with ⟨north, south, east, west⟩
    cases north <;> cases south <;> cases east <;> cases west <;> rfl
  exact unchanged (mv.incident j)

/-- For a locally admissible map, the N/S/E/W word determines flat foldability.
The reconstructed map uses a valley as its first seam crease. -/
theorem flatFoldable_iff_word {n : Nat} (mv : Assignment (n + 1)) (word : Fin n → Junction)
    (encodes : ∀ j, (mv.incident j).junction = some (word j)) :
    FlatFoldable mv ↔ FlatFoldable (Assignment.fromJunctions false word) := by
  cases first : mv.seam 0 with
  | false =>
    have eq := Assignment.fromJunctions_encode mv word encodes
    rw [first] at eq
    rw [eq]
  | true =>
    have eq := Assignment.fromJunctions_encode mv.flip word
      (fun j => (mv.flip_junction j).trans (encodes j))
    have flippedFirst : mv.flip.seam 0 = false := by simp [Assignment.flip, first]
    rw [flippedFirst] at eq
    rw [eq, flatFoldable_flip]

end MapFolding
