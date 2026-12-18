import MapFolding.Junction
import MapFolding.BoundaryCut
import MapFolding.RayMatching

/-! Finite codes for the gluing data in Morgan §4.2.1 and the finite-strip
part of the validity check in §4.2.4. -/

namespace MapFolding

/-- A gluing code for a word of length `n`. The station is an endpoint or
a junction. Each contact is one of the `n + 1` gaps between markers, or
the final index denoting infinity. Only turns may serve as interior stations. -/
structure GluingCandidate (n : Nat) where
  station : Fin (n + 2)
  top : Fin (n + 2)
  bottom : Fin (n + 2)
  offset : Fin (2 * n + 1)
  deriving DecidableEq

namespace GluingCandidate

def topGap {n : Nat} (g : GluingCandidate n) : Option (Fin (n + 1)) :=
  if h : g.top.val < n + 1 then some ⟨g.top.val, h⟩ else none

def bottomGap {n : Nat} (g : GluingCandidate n) : Option (Fin (n + 1)) :=
  if h : g.bottom.val < n + 1 then some ⟨g.bottom.val, h⟩ else none

theorem topGap_val {n : Nat} (g : GluingCandidate n) :
    g.topGap.map Fin.val = if g.top.val < n + 1 then some g.top.val else none := by
  unfold topGap
  split <;> simp_all

theorem bottomGap_val {n : Nat} (g : GluingCandidate n) :
    g.bottomGap.map Fin.val = if g.bottom.val < n + 1 then some g.bottom.val else none := by
  unfold bottomGap
  split <;> simp_all

/-- The stored imbalance is between `-n` and `n`. -/
def difference {n : Nat} (g : GluingCandidate n) : Int := (g.offset.val : Int) - n

theorem difference_bounds {n : Nat} (g : GluingCandidate n) :
    -(n : Int) ≤ g.difference ∧ g.difference ≤ n := by
  have h := g.offset.isLt
  unfold difference
  omega

/-- Enumerate all codes before filtering for geometric compatibility. -/
def all (n : Nat) : List (GluingCandidate n) :=
  let locations := List.finRange (n + 2)
  locations.flatMap fun station => locations.flatMap fun top => locations.flatMap fun bottom =>
    (List.finRange (2 * n + 1)).map fun offset => ⟨station, top, bottom, offset⟩

@[simp] theorem mem_all {n : Nat} (g : GluingCandidate n) : g ∈ all n := by
  rcases g with ⟨s, t, b, d⟩
  simp [all, List.mem_flatMap, List.mem_map]

theorem length_all (n : Nat) : (all n).length = (n + 2) ^ 3 * (2 * n + 1) := by
  simp [all, List.length_flatMap, List.map_const', Nat.pow_succ, Nat.mul_assoc]

/-- The raw list of gluing candidates has quartic size. -/
theorem length_all_bound (n : Nat) : (all n).length ≤ 16 * (n + 1) ^ 4 := by
  have hl : n + 2 ≤ 2 * (n + 1) := by omega
  have hd : 2 * n + 1 ≤ 2 * (n + 1) := by omega
  calc
    (all n).length = (n + 2) ^ 3 * (2 * n + 1) := length_all n
    _ ≤ (2 * (n + 1)) ^ 3 * (2 * (n + 1)) := Nat.mul_le_mul (Nat.pow_le_pow_left hl 3) hd
    _ = 16 * (n + 1) ^ 4 := by rw [← Nat.pow_succ, Nat.mul_pow]

def goingRight (word : List Junction) (gap : Nat) : Bool :=
  (word.take gap).countP (fun j => decide (j = .east ∨ j = .west)) % 2 == 0

/-- Number the boundary of the doubled centerline. The forward face has
increasing coordinates and the return face has decreasing coordinates along
the centerline. Odd positions stand for gaps, even positions for junctions. -/
def onFace (n position : Nat) (forward : Bool) : Nat :=
  if forward then position else 4 * (n + 1) - position

/-- Coordinate of a station on the doubled centerline before opening. -/
def stationOnBoundary (word : List Junction) (station : Fin (word.length + 2)) :
    Option Nat :=
  if station = 0 then some 0
  else if station.val = word.length + 1 then some (2 * station.val)
  else
    let index := station.val - 1
    match word[index]? with
    | some .east => some (onFace word.length (2 * station.val) (goingRight word index))
    | some .west => some (onFace word.length (2 * station.val) (!goingRight word index))
    | _ => none

/-- A cut's station and contacts on the boundary obtained by opening the
diagram along the lower extension of its leftmost station. -/
structure OpenCut where
  station : Nat
  upper : Nat
  lower : Nat

/-- Open the circular order at the origin and start its coordinates at one. -/
def rotated (period origin point : Nat) : Nat :=
  (if point < origin then period - origin + point else point - origin) + 1

theorem rotated_bounds {period origin point : Nat}
    (ho : origin < period) (hp : point < period) :
    0 < rotated period origin point ∧ rotated period origin point ≤ period := by
  unfold rotated
  split <;> omega

theorem rotated_injective {period origin a b : Nat}
    (ho : origin < period) (ha : a < period) (hb : b < period)
    (eq : rotated period origin a = rotated period origin b) : a = b := by
  unfold rotated at eq
  split at eq <;> split at eq <;> omega

theorem stationOnBoundary_bounds {word : List Junction} {q : Fin (word.length + 2)}
    {x : Nat} (h : stationOnBoundary word q = some x) :
    x < 4 * (word.length + 1) ∧ x % 2 = 0 := by
  have bound := q.isLt
  unfold stationOnBoundary at h
  split at h
  · cases h
    omega
  split at h
  · cases h
    omega
  · rename_i first last
    have pos : q.val ≠ 0 := fun hx => first (Fin.ext hx)
    cases e : word[q.val - 1]? with
    | none => simp [e] at h
    | some k =>
      cases k <;> simp [e] at h
      all_goals
        rw [← h]
        unfold onFace
        split <;> omega

/-- A station uses the boundary face prescribed by its junction. Both
endpoints can be represented on the forward face. -/
theorem stationOnBoundary_onFace {word : List Junction} {s : Fin (word.length + 2)}
    {x : Nat} (h : stationOnBoundary word s = some x) :
    ∃ face, x = onFace word.length (2 * s.val) face := by
  unfold stationOnBoundary at h
  split at h
  · rename_i first
    exact ⟨true, by simpa [first, onFace] using (Option.some.inj h).symm⟩
  · split at h
    · exact ⟨true, (Option.some.inj h).symm⟩
    · cases ht : word[s.val - 1]? with
      | none => simp [ht] at h
      | some j =>
        cases j <;> simp [ht] at h
        · exact ⟨_, h.symm⟩
        · exact ⟨_, h.symm⟩

theorem stationOnBoundary_injective {word : List Junction} {s t : Fin (word.length + 2)}
    {x : Nat} (hs : stationOnBoundary word s = some x) (ht : stationOnBoundary word t = some x) :
    s = t := by
  obtain ⟨sf, se⟩ := stationOnBoundary_onFace hs
  obtain ⟨tf, te⟩ := stationOnBoundary_onFace ht
  have sb := s.isLt
  have tb := t.isLt
  apply Fin.ext
  cases sf <;> cases tf <;> simp [onFace] at se te <;> omega

theorem gapOnFace_bounds {n : Nat} (p : Fin (n + 1)) (f : Bool) :
    onFace n (2 * p.val + 1) f < 4 * (n + 1) ∧
      onFace n (2 * p.val + 1) f % 2 = 1 := by
  have bound := p.isLt
  cases f <;> simp [onFace] <;> omega

theorem gapOnFace_eq {n : Nat} {a b : Fin (n + 1)} {f g : Bool}
    (h : onFace n (2 * a.val + 1) f = onFace n (2 * b.val + 1) g) : a = b := by
  have aBound := a.isLt
  have bBound := b.isLt
  apply Fin.ext
  cases f <;> cases g <;> simp [onFace] at h <;> omega

/-- The station's coordinate on the opened boundary. N/S markers do not
have station coordinates. -/
def openStation (word : List Junction) (exterior station : Fin (word.length + 2)) :
    Option Nat := do
  let origin ← stationOnBoundary word exterior
  let p ← stationOnBoundary word station
  return rotated (4 * (word.length + 1)) origin p

theorem openStation_bounds {word : List Junction} {root s : Fin (word.length + 2)} {x : Nat}
    (h : openStation word root s = some x) : 0 < x ∧ x ≤ 4 * (word.length + 1) := by
  cases origin : stationOnBoundary word root with
  | none => simp [openStation, origin] at h
  | some o =>
    cases station : stationOnBoundary word s with
    | none => simp [openStation, origin, station] at h
    | some p =>
      simp [openStation, origin, station] at h
      rw [← h]
      exact rotated_bounds (stationOnBoundary_bounds origin).1 (stationOnBoundary_bounds station).1

/-- Each station has a distinct position on a fixed opened boundary. -/
theorem openStation_injective {word : List Junction} {root s t : Fin (word.length + 2)}
    {x : Nat} (hs : openStation word root s = some x) (ht : openStation word root t = some x) :
    s = t := by
  cases origin : stationOnBoundary word root with
  | none => simp [openStation, origin] at hs
  | some o =>
    cases sc : stationOnBoundary word s with
    | none => simp [openStation, origin, sc] at hs
    | some a =>
      cases tc : stationOnBoundary word t with
      | none => simp [openStation, origin, tc] at ht
      | some b =>
        simp [openStation, origin, sc] at hs
        simp [openStation, origin, tc] at ht
        have same := rotated_injective (stationOnBoundary_bounds origin).1
          (stationOnBoundary_bounds sc).1 (stationOnBoundary_bounds tc).1 (hs.trans ht.symm)
        exact stationOnBoundary_injective sc (same.symm ▸ tc)

/-- Endpoints and E/W letters are the stations of the doubled boundary. -/
def IsStation (word : List Junction) (q : Fin (word.length + 2)) : Prop :=
  q = 0 ∨ q.val = word.length + 1 ∨ word[q.val - 1]? = some .east ∨
    word[q.val - 1]? = some .west

theorem stationOnBoundary_exists {word : List Junction} {s : Fin (word.length + 2)} :
    IsStation word s ↔ ∃ x, stationOnBoundary word s = some x := by
  unfold IsStation stationOnBoundary
  by_cases first : s = 0
  · simp [first]
  by_cases last : s.val = word.length + 1
  · simp [first, last]
  cases e : word[s.val - 1]? with
  | none => simp [first, last, e]
  | some k => cases k <;> simp [first, last, e]

theorem openStation_exists {word : List Junction} {exterior s : Fin (word.length + 2)}
    (root : IsStation word exterior) : IsStation word s ↔ ∃ x, openStation word exterior s = some x := by
  obtain ⟨o, ho⟩ := stationOnBoundary_exists.mp root
  rw [stationOnBoundary_exists]
  unfold openStation
  cases e : stationOnBoundary word s <;> simp [ho]

/-- Opening the boundary at one station can encode another coordinate
only if both indices are stations of the word. -/
theorem openStation_isStation {word : List Junction} {exterior s : Fin (word.length + 2)} {x : Nat}
    (h : openStation word exterior s = some x) : IsStation word exterior ∧ IsStation word s := by
  cases root : stationOnBoundary word exterior with
  | none => simp [openStation, root] at h
  | some origin =>
    cases station : stationOnBoundary word s with
    | none => simp [openStation, root, station] at h
    | some p => exact ⟨stationOnBoundary_exists.mpr ⟨origin, root⟩, stationOnBoundary_exists.mpr ⟨p, station⟩⟩

/-- Each contact specifies a finite gap or the horizontal rank of its
station on the exterior boundary. Substituting a rank for a gap keeps the
number of choices per contact linear. -/
structure ExteriorCandidate (n : Nat) where
  station : Fin (n + 2)
  top : Fin ((n + 1) + (n + 2))
  bottom : Fin ((n + 1) + (n + 2))
  offset : Fin (2 * n + 1)
  deriving DecidableEq

namespace ExteriorCandidate

private def gapCode {n : Nat} (c : Fin ((n + 1) + (n + 2))) : Fin (n + 2) :=
  ⟨min c.val (n + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Forget the position on the exterior boundary for local strip checks. -/
def gluing {n : Nat} (g : ExteriorCandidate n) : GluingCandidate n :=
  ⟨g.station, gapCode g.top, gapCode g.bottom, g.offset⟩

private def encodeContact {n : Nat} (gap : Fin (n + 2)) (rank : Fin (n + 2)) :
    Fin ((n + 1) + (n + 2)) :=
  if gap.val < n + 1 then ⟨gap.val, by have := gap.isLt; omega⟩
  else ⟨n + 1 + rank.val, by have := rank.isLt; omega⟩

/-- Equip the unbounded contacts of a diagram station with its horizontal rank. -/
def ofGluing {n : Nat} (g : GluingCandidate n) (rank : Fin (n + 2)) : ExteriorCandidate n :=
  ⟨g.station, encodeContact g.top rank, encodeContact g.bottom rank, g.offset⟩

@[simp] theorem gluing_ofGluing {n : Nat} (g : GluingCandidate n) (rank : Fin (n + 2)) :
    (ofGluing g rank).gluing = g := by
  have gap (c : Fin (n + 2)) : gapCode (encodeContact c rank) = c := by
    apply Fin.ext
    have bound := c.isLt
    by_cases h : c.val < n + 1 <;> simp [gapCode, encodeContact, h, Nat.min_def] <;> omega
  cases g
  simp [ofGluing, gluing, gap]

def all (n : Nat) : List (ExteriorCandidate n) :=
  let stations := List.finRange (n + 2)
  let contacts := List.finRange ((n + 1) + (n + 2))
  stations.flatMap fun s => contacts.flatMap fun t => contacts.flatMap fun b =>
    (List.finRange (2 * n + 1)).map fun d => ⟨s, t, b, d⟩

@[simp] theorem mem_all {n : Nat} (g : ExteriorCandidate n) : g ∈ all n := by
  rcases g with ⟨s, t, b, d⟩
  simp [all, List.mem_flatMap, List.mem_map]

theorem length_all_bound (n : Nat) : (all n).length ≤ 36 * (n + 1) ^ 4 := by
  have s : n + 2 ≤ 2 * (n + 1) := by omega
  have c : (n + 1) + (n + 2) ≤ 3 * (n + 1) := by omega
  have d : 2 * n + 1 ≤ 2 * (n + 1) := by omega
  calc
    _ = (n + 2) * ((n + 1) + (n + 2)) ^ 2 * (2 * n + 1) := by
      simp [all, List.length_flatMap, List.map_const', Nat.pow_succ, Nat.mul_assoc]
    _ ≤ (2 * (n + 1)) * (3 * (n + 1)) ^ 2 * (2 * (n + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul s (Nat.pow_le_pow_left c 2)) d
    _ = (2 * 3 ^ 2 * 2) * (n + 1) ^ 4 := by
      simp only [Nat.pow_succ, Nat.pow_zero]
      ac_rfl
    _ = _ := rfl

private def exteriorRank {n : Nat} (c : Fin ((n + 1) + (n + 2))) : Nat :=
  c.val - (n + 1)

private theorem encodeContact_rank {n : Nat} (c r : Fin (n + 2)) (h : ¬ c.val < n + 1) :
    exteriorRank (encodeContact c r) = r.val := by
  simp [encodeContact, exteriorRank, h]

/-- The rank recorded by either unbounded contact. When both contacts are
unbounded, `openContacts` requires their two ranks to agree. -/
def rank? {n : Nat} (g : ExteriorCandidate n) : Option Nat :=
  if g.gluing.topGap.isNone then some (exteriorRank g.top)
  else if g.gluing.bottomGap.isNone then some (exteriorRank g.bottom)
  else none

theorem ofGluing_rank {n : Nat} (g : GluingCandidate n) (r : Fin (n + 2)) :
    (ofGluing g r).rank? = if g.topGap.isNone || g.bottomGap.isNone then some r.val else none := by
  unfold rank?
  rw [gluing_ofGluing]
  by_cases ht : g.top.val < n + 1 <;> by_cases hb : g.bottom.val < n + 1 <;>
    simp [GluingCandidate.topGap, GluingCandidate.bottomGap, ht, hb, ofGluing, encodeContact_rank]

/-- The exterior boundary follows the doubled centerline, then the bottom
edge from left to right, then the top edge from right to left. At the
opening the omitted lower contact sits just before the station on the
boundary. Its port contains no station. -/
def openContacts (word : List Junction) (exterior : Fin (word.length + 2))
    (g : ExteriorCandidate word.length) : Option OpenCut := do
  let origin ← stationOnBoundary word exterior
  let station ← openStation word exterior g.station
  let n := word.length
  let period := 4 * (n + 1)
  let upper := g.gluing.topGap.map fun p =>
    rotated period origin (onFace n (2 * p.val + 1) (!goingRight word p.val))
  let lower := g.gluing.bottomGap.map fun p =>
    rotated period origin (onFace n (2 * p.val + 1) (goingRight word p.val))
  let upperRank := exteriorRank g.top
  let lowerRank := exteriorRank g.bottom
  let upperExterior := period + 2 * (n + 2) - upperRank
  let lowerExterior := period + 1 + lowerRank
  if g.station = exterior then
    if upper.isNone && lower.isNone && upperRank == 0 && lowerRank == 0 then
      return ⟨station, upperExterior, 0⟩
    else none
  else if (upper.isNone && upperRank == 0) || (lower.isNone && lowerRank == 0) ||
      (upper.isNone && lower.isNone && upperRank != lowerRank) then none
  else return ⟨station, upper.getD upperExterior, lower.getD lowerExterior⟩

theorem openContacts_station_eq {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut}
    (h : openContacts word root g = some c) : openStation word root g.station = some c.station := by
  cases origin : stationOnBoundary word root with
  | none => simp [openContacts, origin] at h
  | some o =>
    cases hi : openStation word root g.station with
    | none => simp [openContacts, origin, hi] at h
    | some s =>
      simp [openContacts, origin, hi] at h
      split at h <;> split at h <;> first | contradiction | cases h; rfl

/-- Away from the opening, each coordinate is either a rotated marker gap
or a position on the exterior boundary. -/
theorem openContacts_coords_of_ne {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o)
    (other : g.station ≠ root) :
    c.upper = (g.gluing.topGap.map fun p =>
      rotated (4 * (word.length + 1)) o (onFace word.length (2 * p.val + 1) (!goingRight word p.val))).getD
        (4 * (word.length + 1) + 2 * (word.length + 2) - exteriorRank g.top) ∧
    c.lower = (g.gluing.bottomGap.map fun p =>
      rotated (4 * (word.length + 1)) o (onFace word.length (2 * p.val + 1) (goingRight word p.val))).getD
        (4 * (word.length + 1) + 1 + exteriorRank g.bottom) := by
  have station := openContacts_station_eq h
  simp [openContacts, origin, station, other] at h
  exact ⟨(congrArg OpenCut.upper h.2).symm, (congrArg OpenCut.lower h.2).symm⟩

theorem openContacts_opening_no_finite {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o)
    (atRoot : g.station = root) : g.gluing.topGap = none ∧ g.gluing.bottomGap = none := by
  simp [openContacts, atRoot, openStation, origin, rotated] at h
  exact h.1.1.1

/-- The finite coordinates of the opened cut are obtained by rotating
the appropriate face of the doubled centerline. -/
theorem openContacts_finite_coords {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o) :
    (∀ p, g.gluing.topGap = some p →
      c.upper = rotated (4 * (word.length + 1)) o (onFace word.length (2 * p.val + 1) (!goingRight word p.val))) ∧
    (∀ p, g.gluing.bottomGap = some p →
      c.lower = rotated (4 * (word.length + 1)) o (onFace word.length (2 * p.val + 1) (goingRight word p.val))) := by
  by_cases atRoot : g.station = root
  · have absent := openContacts_opening_no_finite h origin atRoot
    exact ⟨fun p hp => by simp [hp] at absent, fun p hp => by simp [hp] at absent⟩
  · obtain ⟨upper, lower⟩ := openContacts_coords_of_ne h origin atRoot
    exact ⟨fun p hp => by simpa [hp] using upper, fun p hp => by simpa [hp] using lower⟩

theorem openContacts_at_opening {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} (h : openContacts word root g = some c)
    (atRoot : g.station = root) :
    c = ⟨1, 4 * (word.length + 1) + 2 * (word.length + 2), 0⟩ := by
  cases origin : stationOnBoundary word root with
  | none => simp [openContacts, origin] at h
  | some o =>
    simp [openContacts, atRoot, openStation, origin, rotated] at h
    simpa [h.1.1.2] using h.2.symm

/-- Every coordinate of a nonopening cut lies strictly between the
opening station and its upper contact. -/
theorem openContacts_other_bounds {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut}
    (h : openContacts word root g = some c) (other : g.station ≠ root) :
    let endPoint := 4 * (word.length + 1) + 2 * (word.length + 2)
    (1 < c.station ∧ c.station < endPoint) ∧
      (1 < c.upper ∧ c.upper < endPoint) ∧ (1 < c.lower ∧ c.lower < endPoint) := by
  have station := openContacts_station_eq h
  cases ho : stationOnBoundary word root with
  | none => simp [openStation, ho] at station
  | some o =>
    cases hs : stationOnBoundary word g.station with
    | none => simp [openStation, ho, hs] at station
    | some s =>
      let period := 4 * (word.length + 1)
      let endPoint := period + 2 * (word.length + 2)
      have origin := stationOnBoundary_bounds ho
      have atStation := stationOnBoundary_bounds hs
      have rawDistinct : s ≠ o := by
        intro eq
        apply other
        obtain ⟨f, hf⟩ := stationOnBoundary_onFace hs
        obtain ⟨e, he⟩ := stationOnBoundary_onFace ho
        have sb := g.station.isLt
        have rb := root.isLt
        apply Fin.ext
        cases f <;> cases e <;> simp [onFace] at hf he <;> omega
      have stationCode : c.station = rotated period o s := by
        simpa [openStation, ho, hs, period] using station.symm
      have coords := openContacts_coords_of_ne h ho other
      have allowed := h
      simp [openContacts, ho, hs, openStation, other] at allowed
      have rankTop : exteriorRank g.top < word.length + 2 := by
        have bound := g.top.isLt
        unfold exteriorRank
        omega
      have rankBottom : exteriorRank g.bottom < word.length + 2 := by
        have bound := g.bottom.isLt
        unfold exteriorRank
        omega
      have inside (p : Nat) (bound : p < period) (ne : p ≠ o) :
          1 < rotated period o p ∧ rotated period o p < endPoint := by
        unfold rotated endPoint period at *
        split <;> omega
      have gap (p : Fin (word.length + 1)) (f : Bool) :
          1 < rotated period o (onFace word.length (2 * p.val + 1) f) ∧
            rotated period o (onFace word.length (2 * p.val + 1) f) < endPoint := by
        obtain ⟨bound, odd⟩ := gapOnFace_bounds p f
        exact inside _ bound (by have even := origin.2; omega)
      change (1 < c.station ∧ c.station < endPoint) ∧
        (1 < c.upper ∧ c.upper < endPoint) ∧ (1 < c.lower ∧ c.lower < endPoint)
      refine ⟨stationCode.symm ▸ inside s atStation.1 rawDistinct, ?_, ?_⟩
      · rw [coords.1]
        cases ht : g.gluing.topGap with
        | none =>
          have pos := allowed.1.1.1 ht
          simp [endPoint, period]
          omega
        | some p => simpa [ht, endPoint, period] using gap p (!goingRight word p.val)
      · rw [coords.2]
        cases hb : g.gluing.bottomGap with
        | none =>
          simp [endPoint, period]
          omega
        | some p => simpa [hb, endPoint, period] using gap p (goingRight word p.val)

/-- The exterior coordinate of an encoded contact uses the horizontal
rank supplied when the candidate was prepared. -/
theorem openContacts_ofGluing_exterior {word : List Junction} {root : Fin (word.length + 2)}
    {g : GluingCandidate word.length} {rank : Fin (word.length + 2)} {c : OpenCut} {o : Nat}
    (h : openContacts word root (ofGluing g rank) = some c)
    (origin : stationOnBoundary word root = some o) (other : g.station ≠ root) :
    (g.topGap = none → c.upper = 4 * (word.length + 1) + 2 * (word.length + 2) - rank.val) ∧
      (g.bottomGap = none → c.lower = 4 * (word.length + 1) + 1 + rank.val) := by
  obtain ⟨upper, lower⟩ := openContacts_coords_of_ne h origin other
  constructor
  · intro absent
    have noGap : ¬ g.top.val < word.length + 1 := by
      intro lt
      simp [topGap, lt] at absent
    rw [gluing_ofGluing, absent] at upper
    simpa [ofGluing, encodeContact_rank _ _ noGap] using upper
  · intro absent
    have noGap : ¬ g.bottom.val < word.length + 1 := by
      intro lt
      simp [bottomGap, lt] at absent
    rw [gluing_ofGluing, absent] at lower
    simpa [ofGluing, encodeContact_rank _ _ noGap] using lower

/-- Each unbounded contact reads the exterior rank of the prepared
candidate. A candidate with two unbounded contacts uses one rank. -/
theorem openContacts_exterior_rank {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o)
    (other : g.station ≠ root) (rank : Nat) (recorded : g.rank? = some rank) :
    rank < word.length + 2 ∧
      (g.gluing.topGap = none → c.upper = 4 * (word.length + 1) + 2 * (word.length + 2) - rank) ∧
      (g.gluing.bottomGap = none → c.lower = 4 * (word.length + 1) + 1 + rank) := by
  have bound (x : Fin ((word.length + 1) + (word.length + 2))) : exteriorRank x < word.length + 2 := by
    have := x.isLt
    unfold exteriorRank
    omega
  have ⟨upper, lower⟩ := openContacts_coords_of_ne h origin other
  cases top : g.gluing.topGap with
  | some p =>
    cases bot : g.gluing.bottomGap with
    | none =>
      have eq : exteriorRank g.bottom = rank := by simpa [rank?, top, bot] using recorded
      exact ⟨eq ▸ bound g.bottom, by simp, fun _ => by simpa [bot, eq] using lower⟩
    | some q => simp [rank?, top, bot] at recorded
  | none =>
    have eq : exteriorRank g.top = rank := by simpa [rank?, top] using recorded
    refine ⟨eq ▸ bound g.top, fun _ => by simpa [top, eq] using upper, ?_⟩
    intro bot
    have allowed := h
    have station := openContacts_station_eq h
    simp [openContacts, origin, station, other, top, bot] at allowed
    have agree : exteriorRank g.top = exteriorRank g.bottom := allowed.1.2
    simpa [bot, ← agree, eq] using lower

/-- An upper contact at infinity is the last coordinate of a cut
away from the opening. -/
theorem openContacts_upper_last {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o)
    (other : g.station ≠ root) (unbounded : g.gluing.topGap = none) :
    4 * (word.length + 1) < c.upper ∧ c.station < c.upper ∧ c.lower < c.upper := by
  let period := 4 * (word.length + 1)
  have originBound := (stationOnBoundary_bounds origin).1
  obtain ⟨upper, lower⟩ := openContacts_coords_of_ne h origin other
  have upperCode : c.upper = period + 2 * (word.length + 2) - exteriorRank g.top := by
    simpa [unbounded, period] using upper
  have topBound : exteriorRank g.top < word.length + 2 := by
    unfold exteriorRank
    have size := g.top.isLt
    omega
  have bottomBound : exteriorRank g.bottom < word.length + 2 := by
    unfold exteriorRank
    have size := g.bottom.isLt
    omega
  have up : period + (word.length + 2) < c.upper := by omega
  have station := (openStation_bounds (openContacts_station_eq h)).2
  refine ⟨by omega, by omega, ?_⟩
  cases b : g.gluing.bottomGap with
  | none =>
    simp [b] at lower
    omega
  | some p =>
    have finite := (rotated_bounds originBound (gapOnFace_bounds p (goingRight word p.val)).1).2
    simp [b] at lower
    omega

/-- A lower contact at infinity away from the opening lies after all
station coordinates. -/
theorem openContacts_lowerExterior {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {o : Nat}
    (h : openContacts word root g = some c) (origin : stationOnBoundary word root = some o)
    (other : g.station ≠ root) (unbounded : g.gluing.bottomGap = none) :
    4 * (word.length + 1) < c.lower := by
  have lower := (openContacts_coords_of_ne h origin other).2
  simp [unbounded] at lower
  omega

/-- The contacts of a cut never coincide with a station coordinate.
This holds even if several contacts share one marker gap. -/
theorem openContacts_ne_station {word : List Junction} {root s : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut} {x : Nat}
    (h : openContacts word root g = some c) (hs : openStation word root s = some x) :
    x ≠ c.upper ∧ x ≠ c.lower := by
  by_cases atRoot : g.station = root
  · have bounds := openStation_bounds hs
    rw [openContacts_at_opening h atRoot]
    dsimp
    exact ⟨by omega, by omega⟩
  cases origin : stationOnBoundary word root with
  | none => simp [openStation, origin] at hs
  | some o =>
    cases absolute : stationOnBoundary word s with
    | none => simp [openStation, origin, absolute] at hs
    | some y =>
      have bounds := openStation_bounds hs
      have ob := (stationOnBoundary_bounds origin).1
      obtain ⟨yb, even⟩ := stationOnBoundary_bounds absolute
      have code : rotated (4 * (word.length + 1)) o y = x := by
        simpa [openStation, origin, absolute] using hs
      have gapNe (p : Fin (word.length + 1)) (f : Bool) :
          x ≠ rotated (4 * (word.length + 1)) o (onFace word.length (2 * p.val + 1) f) := by
        intro eq
        obtain ⟨pc, odd⟩ := gapOnFace_bounds p f
        have same := rotated_injective ob yb pc (code.trans eq)
        omega
      obtain ⟨upper, lower⟩ := openContacts_coords_of_ne h origin atRoot
      constructor
      · rw [upper]
        cases top : g.gluing.topGap with
        | none =>
          have rank := g.top.isLt
          simp [exteriorRank] at *
          omega
        | some p => exact gapNe p _
      · rw [lower]
        cases bottom : g.gluing.bottomGap with
        | none => simp; omega
        | some p => exact gapNe p _

/-- Any station code read from a drawing has boundary coordinates once the
opening is designated by the rank-zero station. -/
theorem openContacts_ofGluing_exists {word : List Junction} {root : Fin (word.length + 2)}
    {g : GluingCandidate word.length} {r : Fin (word.length + 2)}
    (origin : IsStation word root) (originRank : g.station = root ↔ r.val = 0)
    (isStation : IsStation word g.station) (unbounded : g.station = root →
      ¬ g.top.val < word.length + 1 ∧ ¬ g.bottom.val < word.length + 1) :
    ∃ c, openContacts word root (ofGluing g r) = some c := by
  obtain ⟨a, ha⟩ := stationOnBoundary_exists.mp origin
  obtain ⟨s, hs⟩ := (openStation_exists origin).mp isStation
  simp only [openContacts, ha, gluing_ofGluing, show (ofGluing g r).station = g.station from rfl, hs]
  by_cases h : g.station = root
  · obtain ⟨top, bottom⟩ := unbounded h
    simp [h, GluingCandidate.topGap, GluingCandidate.bottomGap, top, bottom, ofGluing,
      encodeContact_rank, originRank.mp h]
  · have nonzero : r.val ≠ 0 := fun zero => h (originRank.mpr zero)
    by_cases top : g.top.val < word.length + 1 <;>
      by_cases bottom : g.bottom.val < word.length + 1 <;>
      simp [h, GluingCandidate.topGap, GluingCandidate.bottomGap, top, bottom, ofGluing,
        encodeContact_rank, nonzero]

/-- Boundary coordinates of a prepared cut are distinct whenever its two
finite contacts use different gaps. Exterior points lie beyond the finite
boundary, with the bottom edge before the top edge. -/
theorem openContacts_distinct {word : List Junction} {root : Fin (word.length + 2)}
    {g : ExteriorCandidate word.length} {c : OpenCut}
    (h : openContacts word root g = some c)
    (gaps : ∀ t b, g.gluing.topGap = some t → g.gluing.bottomGap = some b → t ≠ b) :
    c.station ≠ c.upper ∧ c.station ≠ c.lower ∧ c.upper ≠ c.lower := by
  cases ho : stationOnBoundary word root with
  | none => simp [openContacts, ho] at h
  | some o =>
    cases hs : stationOnBoundary word g.station with
    | none => simp [openContacts, openStation, ho, hs] at h
    | some s =>
      let n := word.length
      let period := 4 * (n + 1)
      let coords := fun (p : Fin (n + 1)) f => rotated period o (onFace n (2 * p.val + 1) f)
      let station := rotated period o s
      let up := period + 2 * (n + 2) - exteriorRank g.top
      let down := period + 1 + exteriorRank g.bottom
      have origin := (stationOnBoundary_bounds ho).1
      have atStation := stationOnBoundary_bounds hs
      have stationRange : 0 < station ∧ station ≤ period := rotated_bounds origin atStation.1
      have coordRange (p : Fin (n + 1)) (f : Bool) : coords p f ≤ period :=
        (rotated_bounds origin (gapOnFace_bounds p f).1).2
      have coordStation (p : Fin (n + 1)) (f : Bool) : station ≠ coords p f := by
        intro eq
        have same := rotated_injective origin atStation.1 (gapOnFace_bounds p f).1 eq
        have odd := (gapOnFace_bounds p f).2
        omega
      have downRange : period < down := by dsimp [down]; omega
      have upRange : down < up := by
        have t := g.top.isLt
        have b := g.bottom.isLt
        simp only [up, down, exteriorRank]
        omega
      have h' :
          (if g.station = root then
            if g.gluing.topGap.isNone && g.gluing.bottomGap.isNone &&
                exteriorRank g.top == 0 && exteriorRank g.bottom == 0 then
              some ⟨station, up, 0⟩
            else none
          else if (g.gluing.topGap.isNone && exteriorRank g.top == 0) ||
              (g.gluing.bottomGap.isNone && exteriorRank g.bottom == 0) ||
              (g.gluing.topGap.isNone && g.gluing.bottomGap.isNone &&
                exteriorRank g.top != exteriorRank g.bottom) then none
          else some ⟨station, (g.gluing.topGap.map fun p => coords p (!goingRight word p.val)).getD up,
            (g.gluing.bottomGap.map fun p => coords p (goingRight word p.val)).getD down⟩) = some c := by
        simpa [openContacts, openStation, ho, hs, station, up, down, coords, n, period] using h
      split at h'
      · split at h' <;> try contradiction
        cases h'
        exact ⟨by simp; omega, by simp; omega, by simp; omega⟩
      · split at h' <;> try contradiction
        cases h'
        cases ht : g.gluing.topGap with
        | none =>
          cases hb : g.gluing.bottomGap with
          | none => simp; omega
          | some b =>
            have hbRange := coordRange b (goingRight word b.val)
            simp [coordStation]
            omega
        | some t =>
          cases hb : g.gluing.bottomGap with
          | none =>
            have htRange := coordRange t (!goingRight word t.val)
            simp [coordStation]
            omega
          | some b =>
            simp [coordStation]
            intro eq
            exact gaps t b ht hb (gapOnFace_eq (rotated_injective origin
              (gapOnFace_bounds t _).1 (gapOnFace_bounds b _).1 eq))

end ExteriorCandidate

/-- Sort three distinct contacts into the cyclic order used by the separation oracle. -/
def OpenCut.boundaryCut (c : OpenCut) : Option BoundaryCut :=
  let first := min c.station (min c.upper c.lower)
  let middle := max (min c.station c.upper) (min (max c.station c.upper) c.lower)
  let last := max c.station (max c.upper c.lower)
  if h : first < middle ∧ middle < last then
    some ⟨first, middle, last, h.1, h.2⟩
  else none

theorem OpenCut.boundaryCut_exists (c : OpenCut) (tu : c.station ≠ c.upper)
    (tl : c.station ≠ c.lower) (ul : c.upper ≠ c.lower) :
    ∃ cut, c.boundaryCut = some cut := by
  dsimp only [OpenCut.boundaryCut]
  split
  · exact ⟨_, rfl⟩
  · rename_i order
    exfalso
    apply order
    simp only [Nat.min_def, Nat.max_def]
    repeat' first | split | omega

theorem OpenCut.station_on_cut {c : OpenCut} {cut : BoundaryCut}
    (h : c.boundaryCut = some cut) :
    c.station = cut.first ∨ c.station = cut.middle ∨ c.station = cut.last := by
  dsimp only [OpenCut.boundaryCut] at h
  split at h
  · cases h
    change c.station = min c.station (min c.upper c.lower) ∨
      c.station = max (min c.station c.upper) (min (max c.station c.upper) c.lower) ∨
      c.station = max c.station (max c.upper c.lower)
    by_cases hu : c.station ≤ c.upper <;> by_cases hl : c.station ≤ c.lower
    · exact Or.inl (Nat.min_eq_left (Nat.le_min.mpr ⟨hu, hl⟩)).symm
    · have order := Nat.le_of_lt (Nat.lt_of_not_ge hl)
      exact Or.inr (Or.inl (by simp [Nat.min_eq_left hu, Nat.max_eq_right hu,
        Nat.min_eq_right (Nat.le_trans order hu), Nat.max_eq_left order]))
    · have order := Nat.le_of_lt (Nat.lt_of_not_ge hu)
      exact Or.inr (Or.inl (by simp [Nat.min_eq_right order, Nat.max_eq_left order,
        Nat.min_eq_left hl, Nat.max_eq_right order]))
    · have order := Nat.max_le.mpr ⟨Nat.le_of_lt (Nat.lt_of_not_ge hu), Nat.le_of_lt (Nat.lt_of_not_ge hl)⟩
      exact Or.inr (Or.inr (Nat.max_eq_left order).symm)
  · contradiction

/-- Sorting preserves exactly the three points of a cut. -/
theorem OpenCut.endpoints {c : OpenCut} {cut : BoundaryCut}
    (h : c.boundaryCut = some cut) {x : Nat} :
    (x = cut.first ∨ x = cut.middle ∨ x = cut.last) ↔
      (x = c.station ∨ x = c.upper ∨ x = c.lower) := by
  dsimp only [OpenCut.boundaryCut] at h
  split at h
  · cases h
    simp only [Nat.min_def, Nat.max_def]
    repeat' first | split | omega
  · contradiction

/-- The station coordinate does not depend on the choice of contacts. -/
theorem openContacts_station {word : List Junction} {root : Fin (word.length + 2)}
    {g u : ExteriorCandidate word.length} {c d : OpenCut}
    (hg : ExteriorCandidate.openContacts word root g = some c)
    (hu : ExteriorCandidate.openContacts word root u = some d)
    (same : g.station = u.station) : c.station = d.station := by
  have hc := ExteriorCandidate.openContacts_station_eq hg
  rw [same, ExteriorCandidate.openContacts_station_eq hu] at hc
  exact (Option.some.inj hc).symm

/-- Boundary-cut encoding for both finite and infinite contacts. -/
def openBoundaryCut (word : List Junction) (exterior : Fin (word.length + 2))
    (g : ExteriorCandidate word.length) : Option BoundaryCut :=
  (ExteriorCandidate.openContacts word exterior g).bind OpenCut.boundaryCut

/-- Boundary coordinates of a gluing with two finite contacts. The upper contact
lies on the lower face of its run, and the lower contact lies on the upper face.
A turn uses its outer face. An endpoint joins the two faces. -/
def finiteBoundaryCut (word : List Junction) (g : GluingCandidate word.length) :
    Option BoundaryCut := do
  let station ← stationOnBoundary word g.station
  let top ← g.topGap
  let bottom ← g.bottomGap
  let a := onFace word.length (2 * top.val + 1) (!goingRight word top.val)
  let b := onFace word.length (2 * bottom.val + 1) (goingRight word bottom.val)
  OpenCut.boundaryCut ⟨station, a, b⟩

end GluingCandidate

/-- The two facing ray words of a finite strip, both in increasing x order.
The gluing imbalances account for portions of the bounding gaps outside the strip. -/
structure GluingStrip where
  leftDifference : Int
  rightDifference : Int
  top : List RayMatching.Ray
  bottom : List RayMatching.Ray

namespace GluingStrip

def check (s : GluingStrip) : Bool :=
  RayMatching.check (-s.leftDifference) s.rightDifference s.top s.bottom

theorem check_iff (s : GluingStrip) :
    s.check = true ↔ RayMatching.Arrangable (-s.leftDifference) s.rightDifference s.top s.bottom :=
  RayMatching.check_iff _ _ _ _

/-- A chain of locally valid strips along one upper run. The internal
cut is recorded with the same imbalance on both incident strips. -/
inductive Chain : Int → Int → List RayMatching.Ray → List RayMatching.Ray → Prop where
  | single (s : GluingStrip) (valid : s.check = true) :
      Chain s.leftDifference s.rightDifference s.top s.bottom
  | append {left cut right : Int} {top₁ bottom₁ top₂ bottom₂ : List RayMatching.Ray} :
      Chain left cut top₁ bottom₁ → Chain cut right top₂ bottom₂ →
      Chain left right (top₁ ++ top₂) (bottom₁ ++ bottom₂)

/-- Every chain of checks agrees with the strip check for the concatenated
ray words. In particular, all artificial cut imbalances cancel. -/
theorem Chain.check {left right : Int} {top bottom : List RayMatching.Ray}
    (chain : Chain left right top bottom) :
    (GluingStrip.mk left right top bottom).check = true := by
  induction chain with
  | single s valid => exact valid
  | append _ _ lhs rhs =>
    exact (check_iff _).mpr (((check_iff _).mp lhs).append ((check_iff _).mp rhs))

end GluingStrip
end MapFolding
