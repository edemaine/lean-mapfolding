import MapFolding.Complexity.Junctions

/-!
# Polynomial-time station coordinates and boundary helpers

In namespace `MapFolding.GluingCandidate`, this module proves polynomial-time computability
(under `Common.encJunction` and `encUnary`) of:
* `List.getD` on `List Junction` (with fixed or dynamic fallback);
* `goingRight`, `onFace`, and `rotated`;
* raw `Nat`-indexed versions `rawStationOnBoundary`, `rawOpenStation`, `rawStationEntries`, and
  `rawStationFacesRight`, avoiding `Fin` and `Option` in the computational interface;

together with correctness lemmas equating each raw function to its original `Fin`/`Option`
counterpart on all valid indices.
-/

namespace MapFolding.GluingCandidate

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Raw `Nat`-indexed definitions -/

/-- Raw boundary coordinate of station `s` on the doubled centerline before opening,
encoded as `(isSome, value)` with default `0`. -/
def rawStationOnBoundary (w : List Junction) (s : Nat) : Bool × Nat :=
  if s == 0 then (true, 0)
  else if s == w.length + 1 then (true, 2 * s)
  else
    let index := s - 1
    let j := w.getD index .north
    if j == .east then
      (true, onFace w.length (2 * s) (goingRight w index))
    else if j == .west then
      (true, onFace w.length (2 * s) (!goingRight w index))
    else
      (false, 0)

/-- Raw coordinate of station `s` on the boundary opened at exterior station `e`,
encoded as `(isSome, value)` with default `0`. -/
def rawOpenStation (w : List Junction) (e s : Nat) : Bool × Nat :=
  let orig := rawStationOnBoundary w e
  let pt := rawStationOnBoundary w s
  if orig.1 && pt.1 then
    (true, rotated (4 * (w.length + 1)) orig.2 pt.2)
  else
    (false, 0)

/-- Raw table of valid station numbers and their opened-boundary coordinates for exterior
station `e`. -/
def rawStationEntries (w : List Junction) (e : Nat) : List (Nat × Nat) :=
  ((List.range (w.length + 2)).filter fun s => (rawOpenStation w e s).1).map fun s =>
    (s, (rawOpenStation w e s).2)

/-- Raw test for whether station `s` is a valid station whose incident runs extend rightward. -/
def rawStationFacesRight (w : List Junction) (s : Nat) : Bool :=
  if s == 0 then true
  else if s == w.length + 1 then !goingRight w w.length
  else
    let index := s - 1
    let j := w.getD index .north
    if (j == .east) || (j == .west) then
      !goingRight w index
    else
      false

/-! ### 2. Correctness lemmas on valid indices -/

private theorem map_val_finRange (k : Nat) :
    (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem filter_map_eq_filterMap_map {α β γ : Type*} (l : List α)
    (f : α → Option β) (g : α → β → γ) (p : α → Bool) (h : α → γ)
    (hp : ∀ a ∈ l, p a = (f a).isSome)
    (hh : ∀ a ∈ l, ∀ b, f a = some b → h a = g a b) :
    (l.filter p).map h = l.filterMap fun a => (f a).map (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have htl := ih
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    cases hfa : f a with
    | none =>
      have hpa : p a = false := by
        simpa [hfa] using hp a (List.mem_cons_self ..)
      simp [hpa, hfa, htl]
    | some b =>
      have hpa : p a = true := by
        simpa [hfa] using hp a (List.mem_cons_self ..)
      have hha : h a = g a b := hh a (List.mem_cons_self ..) b hfa
      simp [hpa, hfa, hha, htl]

theorem rawStationOnBoundary_eq (w : List Junction) (s : Fin (w.length + 2)) :
    rawStationOnBoundary w s.val =
      ((stationOnBoundary w s).isSome, (stationOnBoundary w s).getD 0) := by
  unfold rawStationOnBoundary stationOnBoundary
  by_cases h0 : s = 0
  · subst h0
    simp
  · have h0val : s.val ≠ 0 := fun hv => h0 (Fin.ext hv)
    by_cases hlast : s.val = w.length + 1
    · simp [h0, hlast]
    · have hlt : s.val - 1 < w.length := by
        have := s.isLt
        omega
      have hget : w[s.val - 1]? = some (w[s.val - 1]'hlt) :=
        List.getElem?_eq_getElem hlt
      have hgetD : w.getD (s.val - 1) .north = w[s.val - 1]'hlt :=
        List.getD_eq_getElem w .north hlt
      simp only [h0, h0val, hlast, beq_iff_eq, ↓reduceIte, hget, hgetD]
      cases w[s.val - 1]'hlt <;> rfl

theorem rawStationOnBoundary_fst_eq (w : List Junction) (s : Fin (w.length + 2)) :
    (rawStationOnBoundary w s.val).1 = (stationOnBoundary w s).isSome :=
  congrArg Prod.fst (rawStationOnBoundary_eq w s)

theorem rawStationOnBoundary_snd_eq (w : List Junction) (s : Fin (w.length + 2)) :
    (rawStationOnBoundary w s.val).2 = (stationOnBoundary w s).getD 0 :=
  congrArg Prod.snd (rawStationOnBoundary_eq w s)

theorem rawStationOnBoundary_eq_of_some {w : List Junction} {s : Fin (w.length + 2)} {x : Nat}
    (h : stationOnBoundary w s = some x) :
    rawStationOnBoundary w s.val = (true, x) := by
  rw [rawStationOnBoundary_eq, h]
  rfl

theorem rawStationOnBoundary_eq_of_none {w : List Junction} {s : Fin (w.length + 2)}
    (h : stationOnBoundary w s = none) :
    rawStationOnBoundary w s.val = (false, 0) := by
  rw [rawStationOnBoundary_eq, h]
  rfl

theorem rawOpenStation_eq (w : List Junction) (e s : Fin (w.length + 2)) :
    rawOpenStation w e.val s.val =
      ((openStation w e s).isSome, (openStation w e s).getD 0) := by
  unfold rawOpenStation openStation
  rw [rawStationOnBoundary_eq w e, rawStationOnBoundary_eq w s]
  cases he : stationOnBoundary w e with
  | none => simp
  | some orig =>
    cases hs : stationOnBoundary w s with
    | none => simp
    | some pt => simp

theorem rawOpenStation_fst_eq (w : List Junction) (e s : Fin (w.length + 2)) :
    (rawOpenStation w e.val s.val).1 = (openStation w e s).isSome :=
  congrArg Prod.fst (rawOpenStation_eq w e s)

theorem rawOpenStation_snd_eq (w : List Junction) (e s : Fin (w.length + 2)) :
    (rawOpenStation w e.val s.val).2 = (openStation w e s).getD 0 :=
  congrArg Prod.snd (rawOpenStation_eq w e s)

theorem rawOpenStation_eq_of_some {w : List Junction} {e s : Fin (w.length + 2)} {x : Nat}
    (h : openStation w e s = some x) :
    rawOpenStation w e.val s.val = (true, x) := by
  rw [rawOpenStation_eq, h]
  rfl

theorem rawOpenStation_eq_of_none {w : List Junction} {e s : Fin (w.length + 2)}
    (h : openStation w e s = none) :
    rawOpenStation w e.val s.val = (false, 0) := by
  rw [rawOpenStation_eq, h]
  rfl

theorem rawStationEntries_eq (w : List Junction) (e : Fin (w.length + 2)) :
    rawStationEntries w e.val =
      (stationEntries w e).map fun p => (p.1.val, p.2) := by
  unfold rawStationEntries stationEntries
  rw [← map_val_finRange (w.length + 2), List.filter_map, List.map_map, List.map_filterMap]
  have hcomp :
      (fun a : Fin (w.length + 2) =>
        Option.map (fun p : Fin (w.length + 2) × Nat => (p.1.val, p.2))
          ((openStation w e a).map fun x => (a, x))) =
      (fun a : Fin (w.length + 2) => (openStation w e a).map fun x => (a.val, x)) := by
    funext a
    cases openStation w e a <;> rfl
  rw [hcomp]
  exact filter_map_eq_filterMap_map (List.finRange (w.length + 2))
    (openStation w e)
    (fun s x => (s.val, x))
    (fun s => (rawOpenStation w e.val s.val).1)
    (fun s => (s.val, (rawOpenStation w e.val s.val).2))
    (fun s _ => rawOpenStation_fst_eq w e s)
    (fun s _ x hx => by
      rw [rawOpenStation_eq_of_some hx])

theorem rawStationFacesRight_eq (w : List Junction) (q : Fin (w.length + 2)) :
    rawStationFacesRight w q.val = stationFacesRight w q := by
  unfold rawStationFacesRight stationFacesRight incidentGaps
  by_cases h0 : q.val = 0
  · simp [h0]
  · by_cases hlast : q.val = w.length + 1
    · simp [hlast]
    · have hlt : q.val - 1 < w.length := by
        have := q.isLt
        omega
      have hget : w[q.val - 1]? = some (w[q.val - 1]'hlt) :=
        List.getElem?_eq_getElem hlt
      have hgetD : w.getD (q.val - 1) .north = w[q.val - 1]'hlt :=
        List.getD_eq_getElem w .north hlt
      simp only [h0, hlast, beq_iff_eq, ↓reduceIte, hget, hgetD]
      cases w[q.val - 1]'hlt <;> rfl

/-! ### 3. Polynomial-time computability -/

/-- Reading a `Junction` from a list with a fixed default via `List.getD` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_junctionGetD (d : Junction) :
    ComputableInPolyTime (fun p : List Junction × Nat => p.1.getD p.2 d)
      (encProd (encList Common.encJunction) encUnary) Common.encJunction :=
  listGetD (encA := Common.encJunction) d

/-- Reading a `Junction` from a list with a computed default via `List.getD` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_junctionGetD_dyn :
    ComputableInPolyTime (fun p : List Junction × Nat × Junction => p.1.getD p.2.1 p.2.2)
      (encProd (encList Common.encJunction) (encProd encUnary Common.encJunction))
      Common.encJunction :=
  listGetD_dyn
    (fst (encList Common.encJunction) (encProd encUnary Common.encJunction))
    (snd (encList Common.encJunction) (encProd encUnary Common.encJunction)).fst'
    (snd (encList Common.encJunction) (encProd encUnary Common.encJunction)).snd'

private theorem computableInPolyTime_isTurn :
    ComputableInPolyTime (fun j : Junction => decide (j = .east ∨ j = .west))
      Common.encJunction encBool :=
  ((fst encBool encBool).comp Common.computableInPolyTime_junctionToPair).of_enc_eq fun j => by
    cases j <;> rfl

@[fun_prop]
theorem computableInPolyTime_goingRight :
    ComputableInPolyTime (fun p : List Junction × Nat => goingRight p.1 p.2)
      (encProd (encList Common.encJunction) encUnary) encBool := by
  unfold goingRight
  have htake : ComputableInPolyTime (fun p : List Junction × Nat => p.1.take p.2)
      (encProd (encList Common.encJunction) encUnary) (encList Common.encJunction) :=
    takeUnary Common.encJunction
  have hcount : ComputableInPolyTime
      (fun p : List Junction × Nat =>
        (p.1.take p.2).countP (fun j => decide (j = .east ∨ j = .west)))
      (encProd (encList Common.encJunction) encUnary) encUnary :=
    countPWithInput htake
      (computableInPolyTime_isTurn.comp
        (snd (encProd (encList Common.encJunction) encUnary) Common.encJunction))
  exact unary_beq (unary_mod' hcount (const 2)) (const 0)

@[fun_prop]
theorem computableInPolyTime_onFace :
    ComputableInPolyTime (fun p : Nat × Nat × Bool => onFace p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBool)) encUnary := by
  unfold onFace
  have hn := fst encUnary (encProd encUnary encBool)
  have hpos := (snd encUnary (encProd encUnary encBool)).fst'
  have hfwd := (snd encUnary (encProd encUnary encBool)).snd'
  exact ite' hfwd hpos
    (unary_sub' (unary_mul' (const 4) (unary_add' hn (const 1))) hpos)

@[fun_prop]
theorem computableInPolyTime_rotated :
    ComputableInPolyTime (fun p : Nat × Nat × Nat => rotated p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  have hper := fst encUnary (encProd encUnary encUnary)
  have horig := (snd encUnary (encProd encUnary encUnary)).fst'
  have hpt := (snd encUnary (encProd encUnary encUnary)).snd'
  have hlt := unary_lt' hpt horig
  have hbranch := ite' hlt (unary_add' (unary_sub' hper horig) hpt) (unary_sub' hpt horig)
  exact (unary_add' hbranch (const 1)).of_enc_eq fun p => by
    unfold rotated
    simp [decide_eq_true_eq]

@[fun_prop]
theorem computableInPolyTime_rawStationOnBoundary :
    ComputableInPolyTime (fun p : List Junction × Nat => rawStationOnBoundary p.1 p.2)
      (encProd (encList Common.encJunction) encUnary) (encProd encBool encUnary) := by
  unfold rawStationOnBoundary
  have hw := fst (encList Common.encJunction) encUnary
  have hs := snd (encList Common.encJunction) encUnary
  have hlen := length_list' hw
  have hidx := unary_sub' hs (const 1)
  have htwoS := unary_mul' (const 2) hs
  have hj := (computableInPolyTime_junctionGetD .north).comp (hw.prod hidx)
  have hgr := computableInPolyTime_goingRight.comp (hw.prod hidx)
  have hfaceEast := computableInPolyTime_onFace.comp (hlen.prod (htwoS.prod hgr))
  have hfaceWest :=
    computableInPolyTime_onFace.comp (hlen.prod (htwoS.prod (bool_not.comp hgr)))
  exact ite' (unary_beq hs (const 0))
    (const (true, 0))
    (ite' (unary_beq hs (unary_add' hlen (const 1)))
      ((const true).prod htwoS)
      (ite' (ComputableInPolyTime.beq hj (const Junction.east))
        ((const true).prod hfaceEast)
        (ite' (ComputableInPolyTime.beq hj (const Junction.west))
          ((const true).prod hfaceWest)
          (const (false, 0)))))

@[fun_prop]
theorem computableInPolyTime_rawOpenStation :
    ComputableInPolyTime (fun p : List Junction × Nat × Nat => rawOpenStation p.1 p.2.1 p.2.2)
      (encProd (encList Common.encJunction) (encProd encUnary encUnary))
      (encProd encBool encUnary) := by
  unfold rawOpenStation
  have hw := fst (encList Common.encJunction) (encProd encUnary encUnary)
  have he := (snd (encList Common.encJunction) (encProd encUnary encUnary)).fst'
  have hs := (snd (encList Common.encJunction) (encProd encUnary encUnary)).snd'
  have horig := computableInPolyTime_rawStationOnBoundary.comp (hw.prod he)
  have hpt := computableInPolyTime_rawStationOnBoundary.comp (hw.prod hs)
  have hper := unary_mul' (const 4) (unary_add' (length_list' hw) (const 1))
  have hrot := computableInPolyTime_rotated.comp (hper.prod (horig.snd'.prod hpt.snd'))
  exact ite' (bool_and.comp (horig.fst'.prod hpt.fst'))
    ((const true).prod hrot)
    (const (false, 0))

@[fun_prop]
theorem computableInPolyTime_rawStationEntries :
    ComputableInPolyTime (fun p : List Junction × Nat => rawStationEntries p.1 p.2)
      (encProd (encList Common.encJunction) encUnary)
      (encList (encProd encUnary encUnary)) := by
  unfold rawStationEntries
  have hw := fst (encList Common.encJunction) encUnary
  have hrange := range.comp (unary_add' (length_list' hw) (const 2))
  have hq := fst (encProd (encList Common.encJunction) encUnary) encUnary
  have hs := snd (encProd (encList Common.encJunction) encUnary) encUnary
  have hopen : ComputableInPolyTime
      (fun q : (List Junction × Nat) × Nat => rawOpenStation q.1.1 q.1.2 q.2)
      (encProd (encProd (encList Common.encJunction) encUnary) encUnary)
      (encProd encBool encUnary) :=
    computableInPolyTime_rawOpenStation.comp (hq.fst'.prod (hq.snd'.prod hs))
  have hpred : ComputableInPolyTime
      (fun q : (List Junction × Nat) × Nat => (rawOpenStation q.1.1 q.1.2 q.2).1)
      (encProd (encProd (encList Common.encJunction) encUnary) encUnary) encBool :=
    hopen.fst'
  have hpair : ComputableInPolyTime
      (fun q : (List Junction × Nat) × Nat => (q.2, (rawOpenStation q.1.1 q.1.2 q.2).2))
      (encProd (encProd (encList Common.encJunction) encUnary) encUnary)
      (encProd encUnary encUnary) :=
    hs.prod hopen.snd'
  have hfilt := filterWithInput (test := fun p s => (rawOpenStation p.1 p.2 s).1) hrange hpred
  exact mapWithInput (f := fun p s => (s, (rawOpenStation p.1 p.2 s).2)) hfilt hpair

@[fun_prop]
theorem computableInPolyTime_rawStationFacesRight :
    ComputableInPolyTime (fun p : List Junction × Nat => rawStationFacesRight p.1 p.2)
      (encProd (encList Common.encJunction) encUnary) encBool := by
  unfold rawStationFacesRight
  have hw := fst (encList Common.encJunction) encUnary
  have hs := snd (encList Common.encJunction) encUnary
  have hlen := length_list' hw
  have hidx := unary_sub' hs (const 1)
  have hj := (computableInPolyTime_junctionGetD .north).comp (hw.prod hidx)
  have hgrLast := bool_not.comp (computableInPolyTime_goingRight.comp (hw.prod hlen))
  have hgrIdx := bool_not.comp (computableInPolyTime_goingRight.comp (hw.prod hidx))
  have hturn := bool_or.comp
    ((ComputableInPolyTime.beq hj (const Junction.east)).prod
      (ComputableInPolyTime.beq hj (const Junction.west)))
  exact ite' (unary_beq hs (const 0))
    (const true)
    (ite' (unary_beq hs (unary_add' hlen (const 1)))
      hgrLast
      (ite' hturn hgrIdx (const false)))

end MapFolding.GluingCandidate
