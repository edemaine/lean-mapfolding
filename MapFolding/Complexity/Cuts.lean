import MapFolding.Complexity.Local

/-! Raw natural-coordinate operations on opened cuts and sorted boundary cuts:
sorting contacts, distinctness, arc and interior membership, separation port
computation, and mouth-port classification. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Triple := Nat × Nat × Nat

def encTriple : Triple ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

def rawContacts (c : OpenCut) : Triple :=
  (c.station, c.upper, c.lower)

def rawCut (c : BoundaryCut) : Triple :=
  (c.first, c.middle, c.last)

def sortContacts (t : Triple) : Triple :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

def distinctContacts (t : Triple) : Bool :=
  (t.1 != t.2.1) && (t.1 != t.2.2) && (t.2.1 != t.2.2)

def rawArc (v : Triple) (p x : Nat) : Bool :=
  if p == 0 then decide (v.1 ≤ x) && decide (x ≤ v.2.1)
  else if p == 1 then decide (v.2.1 ≤ x) && decide (x ≤ v.2.2)
  else decide (v.2.2 ≤ x) || decide (x ≤ v.1)

def rawInterior (v : Triple) (p x : Nat) : Bool :=
  if p == 0 then decide (v.1 < x) && decide (x < v.2.1)
  else if p == 1 then decide (v.2.1 < x) && decide (x < v.2.2)
  else decide (v.2.2 < x) || decide (x < v.1)

def rawInPort (v : Triple) (p : Nat) (u : Triple) : Bool :=
  rawArc v p u.1 && rawArc v p u.2.1 && rawArc v p u.2.2

def rawPortOf (v u : Triple) : Nat :=
  if rawInPort v 0 u then 0
  else if rawInPort v 1 u then 1
  else if rawInPort v 2 u then 2
  else 3

def rawSeparate (v u : Triple) (s : Nat) : Nat :=
  let p := rawPortOf v u
  if decide (p < 3) && rawInterior v p s then p else 3

def portCode : Port → Nat
  | .upper => 0
  | .lower => 1
  | .opposite => 2

def rawPort (c : Triple) (i : Nat) : Nat :=
  let cut := sortContacts c
  let a := if i == 0 then cut.1 else if i == 1 then cut.2.1 else cut.2.2
  let b := if i == 0 then cut.2.1 else if i == 1 then cut.2.2 else cut.1
  if a == c.1 || b == c.1 then
    if a == c.2.1 || b == c.2.1 then 0 else 1
  else 2

/-! ### Correctness -/

theorem sortContacts_eq {c : OpenCut} {cut : BoundaryCut} (h : c.boundaryCut = some cut) :
    sortContacts (rawContacts c) = rawCut cut := by
  dsimp only [OpenCut.boundaryCut] at h
  split at h
  · cases h
    rfl
  · contradiction

theorem distinctContacts_eq (c : OpenCut) :
    distinctContacts (rawContacts c) = c.boundaryCut.isSome := by
  apply Bool.eq_iff_iff.mpr
  unfold distinctContacts rawContacts OpenCut.boundaryCut
  simp only [Bool.and_eq_true, bne_iff_ne]
  split
  · rename_i h
    simp only [Option.isSome_some, iff_true]
    simp only [Nat.min_def, Nat.max_def] at h
    repeat' first | split at h | omega
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    rintro ⟨⟨h1, h2⟩, h3⟩
    apply h
    simp only [Nat.min_def, Nat.max_def]
    repeat' first | split | omega

theorem distinctContacts_iff (c : OpenCut) :
    distinctContacts (rawContacts c) = true ↔ c.boundaryCut.isSome = true := by
  rw [distinctContacts_eq]

theorem rawArc_eq (v : BoundaryCut) (p : Fin 3) (x : Nat) :
    rawArc (rawCut v) p.val x = decide (v.Arc p x) := by
  apply Bool.eq_iff_iff.mpr
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl
  · change (decide (v.first ≤ x) && decide (x ≤ v.middle)) = true ↔ _
    simp [BoundaryCut.Arc]
  · change (decide (v.middle ≤ x) && decide (x ≤ v.last)) = true ↔ _
    simp [BoundaryCut.Arc]
  · change (decide (v.last ≤ x) || decide (x ≤ v.first)) = true ↔ _
    simp [BoundaryCut.Arc]

theorem rawInterior_eq (v : BoundaryCut) (p : Fin 3) (x : Nat) :
    rawInterior (rawCut v) p.val x = decide (v.Interior p x) := by
  apply Bool.eq_iff_iff.mpr
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl
  · change (decide (v.first < x) && decide (x < v.middle)) = true ↔ _
    simp [BoundaryCut.Interior]
  · change (decide (v.middle < x) && decide (x < v.last)) = true ↔ _
    simp [BoundaryCut.Interior]
  · change (decide (v.last < x) || decide (x < v.first)) = true ↔ _
    simp [BoundaryCut.Interior]

theorem rawInPort_eq (v u : BoundaryCut) (p : Fin 3) :
    rawInPort (rawCut v) p.val (rawCut u) = decide (v.InPort p u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rawInPort, Bool.and_eq_true, rawArc_eq, decide_eq_true_eq, BoundaryCut.InPort,
    and_assoc]
  rfl

theorem rawPortOf_eq (v u : BoundaryCut) :
    rawPortOf (rawCut v) (rawCut u) = Rules.encodePort (v.portOf u) := by
  unfold rawPortOf BoundaryCut.portOf
  have h0eq : rawInPort (rawCut v) 0 (rawCut u) = decide (v.InPort 0 u) := rawInPort_eq v u 0
  have h1eq : rawInPort (rawCut v) 1 (rawCut u) = decide (v.InPort 1 u) := rawInPort_eq v u 1
  have h2eq : rawInPort (rawCut v) 2 (rawCut u) = decide (v.InPort 2 u) := rawInPort_eq v u 2
  rw [h0eq, h1eq, h2eq]
  by_cases h0 : v.InPort 0 u
  · simp [h0]
  · by_cases h1 : v.InPort 1 u
    · simp [h0, h1]
    · by_cases h2 : v.InPort 2 u <;> simp [h0, h1, h2]

theorem rawSeparate_eq (v u : BoundaryCut) (s : Nat) :
    rawSeparate (rawCut v) (rawCut u) s =
      Rules.encodePort ((v.portOf u).filter (fun p => decide (v.Interior p s))) := by
  unfold rawSeparate
  rw [rawPortOf_eq v u]
  cases hp : v.portOf u with
  | none => simp [Rules.encodePort]
  | some p =>
    simp only [Rules.encodePort, p.isLt, decide_true, Bool.true_and, rawInterior_eq,
      Option.filter_some]
    cases decide (v.Interior p s) <;> rfl

theorem rawSeparate_stationSeparation {vertices : Nat} (cut : Fin vertices → BoundaryCut)
    (station : Fin vertices → Nat) (v u : Fin vertices) :
    rawSeparate (rawCut (cut v)) (rawCut (cut u)) (station u) =
      Rules.encodePort ((BoundaryCut.stationSeparation cut station).portOf v u) :=
  rawSeparate_eq (cut v) (cut u) (station u)

theorem rawSeparate_prepared {w : List Junction} {e : Fin (w.length + 2)}
    {vertices : Nat} (cand : Fin vertices → Prepared w e) (v u : Fin vertices) :
    rawSeparate (rawCut (cand v).cut) (rawCut (cand u).cut) (cand u).contacts.station =
      Rules.encodePort ((separation cand).portOf v u) :=
  rawSeparate_eq (cand v).cut (cand u).cut (cand u).contacts.station

theorem rawPort_eq {w : List Junction} {e : Fin (w.length + 2)}
    (v : Prepared w e) (i : Fin 3) :
    rawPort (rawContacts v.contacts) i.val = portCode (v.port i) := by
  unfold rawPort Prepared.port
  rw [sortContacts_eq v.cut_eq]
  rcases BoundaryCut.cases_port i with rfl | rfl | rfl <;>
    simp only [rawCut, rawContacts, Fin.val_zero, Fin.val_one, Fin.val_two,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show ((1 : Nat) == 0) = false by decide,
      show ((2 : Nat) == 0) = false by decide,
      show ((2 : Nat) == 1) = false by decide,
      show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] <;>
    split_ifs <;> rfl

/-! ### Polynomial-time computability -/

private theorem unary_le_poly {X : Type} {ex : X ↪ List Bool} {a b : X → Nat}
    (ha : ComputableInPolyTime a ex encUnary) (hb : ComputableInPolyTime b ex encUnary) :
    ComputableInPolyTime (fun x => decide (a x ≤ b x)) ex encBool :=
  (bool_not.comp (unary_lt' hb ha)).of_enc_eq fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp

private theorem unary_min_poly {X : Type} {ex : X ↪ List Bool} {a b : X → Nat}
    (ha : ComputableInPolyTime a ex encUnary) (hb : ComputableInPolyTime b ex encUnary) :
    ComputableInPolyTime (fun x => min (a x) (b x)) ex encUnary :=
  (ite' (unary_le_poly ha hb) ha hb).of_enc_eq fun x => by
    congr 1
    simp [Nat.min_def]

private theorem unary_max_poly {X : Type} {ex : X ↪ List Bool} {a b : X → Nat}
    (ha : ComputableInPolyTime a ex encUnary) (hb : ComputableInPolyTime b ex encUnary) :
    ComputableInPolyTime (fun x => max (a x) (b x)) ex encUnary :=
  (ite' (unary_le_poly ha hb) hb ha).of_enc_eq fun x => by
    congr 1
    simp [Nat.max_def]

private theorem unary_bne_poly {X : Type} {ex : X ↪ List Bool} {a b : X → Nat}
    (ha : ComputableInPolyTime a ex encUnary) (hb : ComputableInPolyTime b ex encUnary) :
    ComputableInPolyTime (fun x => a x != b x) ex encBool :=
  (bool_not.comp (unary_beq ha hb)).of_enc_eq fun _ => rfl

theorem sortContacts_poly {X : Type} {ex : X ↪ List Bool} {t : X → Triple}
    (ht : ComputableInPolyTime t ex encTriple) :
    ComputableInPolyTime (fun x => sortContacts (t x)) ex encTriple := by
  have ha := ht.fst'
  have hb := ht.snd'.fst'
  have hc := ht.snd'.snd'
  have hfirst := unary_min_poly ha (unary_min_poly hb hc)
  have hmid := unary_max_poly (unary_min_poly ha hb) (unary_min_poly (unary_max_poly ha hb) hc)
  have hlast := unary_max_poly ha (unary_max_poly hb hc)
  exact hfirst.prod (hmid.prod hlast)

theorem distinctContacts_poly {X : Type} {ex : X ↪ List Bool} {t : X → Triple}
    (ht : ComputableInPolyTime t ex encTriple) :
    ComputableInPolyTime (fun x => distinctContacts (t x)) ex encBool :=
  bool_and.comp
    ((bool_and.comp
      ((unary_bne_poly ht.fst' ht.snd'.fst').prod (unary_bne_poly ht.fst' ht.snd'.snd'))).prod
      (unary_bne_poly ht.snd'.fst' ht.snd'.snd'))

theorem rawArc_poly {X : Type} {ex : X ↪ List Bool}
    {v : X → Triple} {p x : X → Nat}
    (hv : ComputableInPolyTime v ex encTriple)
    (hp : ComputableInPolyTime p ex encUnary)
    (hx : ComputableInPolyTime x ex encUnary) :
    ComputableInPolyTime (fun y => rawArc (v y) (p y) (x y)) ex encBool :=
  ite' (unary_beq hp (const 0))
    (bool_and.comp ((unary_le_poly hv.fst' hx).prod (unary_le_poly hx hv.snd'.fst')))
    (ite' (unary_beq hp (const 1))
      (bool_and.comp ((unary_le_poly hv.snd'.fst' hx).prod (unary_le_poly hx hv.snd'.snd')))
      (bool_or.comp ((unary_le_poly hv.snd'.snd' hx).prod (unary_le_poly hx hv.fst'))))

theorem rawInterior_poly {X : Type} {ex : X ↪ List Bool}
    {v : X → Triple} {p x : X → Nat}
    (hv : ComputableInPolyTime v ex encTriple)
    (hp : ComputableInPolyTime p ex encUnary)
    (hx : ComputableInPolyTime x ex encUnary) :
    ComputableInPolyTime (fun y => rawInterior (v y) (p y) (x y)) ex encBool :=
  ite' (unary_beq hp (const 0))
    (bool_and.comp ((unary_lt' hv.fst' hx).prod (unary_lt' hx hv.snd'.fst')))
    (ite' (unary_beq hp (const 1))
      (bool_and.comp ((unary_lt' hv.snd'.fst' hx).prod (unary_lt' hx hv.snd'.snd')))
      (bool_or.comp ((unary_lt' hv.snd'.snd' hx).prod (unary_lt' hx hv.fst'))))

theorem rawInPort_poly {X : Type} {ex : X ↪ List Bool}
    {v : X → Triple} {p : X → Nat} {u : X → Triple}
    (hv : ComputableInPolyTime v ex encTriple)
    (hp : ComputableInPolyTime p ex encUnary)
    (hu : ComputableInPolyTime u ex encTriple) :
    ComputableInPolyTime (fun y => rawInPort (v y) (p y) (u y)) ex encBool :=
  bool_and.comp
    ((bool_and.comp
      ((rawArc_poly hv hp hu.fst').prod (rawArc_poly hv hp hu.snd'.fst'))).prod
      (rawArc_poly hv hp hu.snd'.snd'))

theorem rawPortOf_poly {X : Type} {ex : X ↪ List Bool}
    {v u : X → Triple}
    (hv : ComputableInPolyTime v ex encTriple)
    (hu : ComputableInPolyTime u ex encTriple) :
    ComputableInPolyTime (fun y => rawPortOf (v y) (u y)) ex encUnary :=
  ite' (rawInPort_poly hv (const 0) hu) (const 0)
    (ite' (rawInPort_poly hv (const 1) hu) (const 1)
      (ite' (rawInPort_poly hv (const 2) hu) (const 2) (const 3)))

theorem rawSeparate_poly {X : Type} {ex : X ↪ List Bool}
    {v u : X → Triple} {s : X → Nat}
    (hv : ComputableInPolyTime v ex encTriple)
    (hu : ComputableInPolyTime u ex encTriple)
    (hs : ComputableInPolyTime s ex encUnary) :
    ComputableInPolyTime (fun y => rawSeparate (v y) (u y) (s y)) ex encUnary := by
  have hp := rawPortOf_poly hv hu
  exact ite' (bool_and.comp ((unary_lt' hp (const 3)).prod (rawInterior_poly hv hp hs)))
    hp (const 3)

theorem rawPort_poly {X : Type} {ex : X ↪ List Bool}
    {c : X → Triple} {i : X → Nat}
    (hc : ComputableInPolyTime c ex encTriple)
    (hi : ComputableInPolyTime i ex encUnary) :
    ComputableInPolyTime (fun x => rawPort (c x) (i x)) ex encUnary := by
  have hcut := sortContacts_poly hc
  have h0 := unary_beq hi (const 0)
  have h1 := unary_beq hi (const 1)
  have ha := ite' h0 hcut.fst' (ite' h1 hcut.snd'.fst' hcut.snd'.snd')
  have hb := ite' h0 hcut.snd'.fst' (ite' h1 hcut.snd'.snd' hcut.fst')
  have hst := bool_or.comp ((unary_beq ha hc.fst').prod (unary_beq hb hc.fst'))
  have hup := bool_or.comp ((unary_beq ha hc.snd'.fst').prod (unary_beq hb hc.snd'.fst'))
  exact ite' hst (ite' hup (const 0) (const 1)) (const 2)

end MapFolding.GluingCandidate
