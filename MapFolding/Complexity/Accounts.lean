import MapFolding.Complexity.Cuts
import MapFolding.Complexity.Local
import MapFolding.Complexity.Stations

/-! Raw station-coverage checks for roots and tree edges on opened boundary cuts,
together with their equivalences to `accountsFrom` and `edgeAccounts` and
polynomial-time computability certificates. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime

/-- Count opened-boundary station entries strictly inside port `p` of `cut`. -/
def rawInteriorCount (entries : List (Nat × Nat)) (cut : Triple) (p : Nat) : Nat :=
  entries.countP fun entry => rawInterior cut p entry.2

/-- Raw root station-coverage check corresponding to
`(stationEntries w e).all (accountsFrom v none)`. -/
def rawCovers (x : Opening) (s : RawState) (cut : Triple) : Bool :=
  (rawStationEntries x.1 x.2).all fun entry =>
    s.1.1 == entry.1 ||
      (List.finRange 3).any fun p =>
        maskBit s.2.2 p.val && rawInterior cut p.val entry.2

/-- Raw edge station-accounting check corresponding to `edgeAccounts`, where `p` and `q`
are the encoded separation ports (`3` for `none`) and `u` is the neighbour state. -/
def rawAccounts (x : Opening) (vcut ucut : Triple) (u : RawState) (p q : Nat) : Bool :=
  if decide (p < 3) && decide (q < 3) then
    let entries := rawStationEntries x.1 x.2
    rawInteriorCount entries vcut p ==
      1 + ((List.finRange 3).map fun r =>
        if r.val != q && maskBit u.2.2 r.val then
          rawInteriorCount entries ucut r.val
        else 0).sum
  else
    false

/-! ### Correctness -/

theorem rawInteriorCount_eq {w : List Junction} {e : Fin (w.length + 2)}
    (cut : BoundaryCut) (p : Fin 3) :
    rawInteriorCount (rawStationEntries w e.val) (rawCut cut) p.val =
      (BoundaryCut.StationCounts.build ((stationEntries w e).map Prod.snd)).interior cut p := by
  rw [BoundaryCut.StationCounts.interior_build]
  unfold rawInteriorCount
  rw [rawStationEntries_eq, List.countP_map, List.countP_map]
  congr 1
  funext entry
  exact rawInterior_eq cut p entry.2

theorem rawCovers_eq {w : List Junction} {e : Fin (w.length + 2)} (v : Prepared w e) :
    rawCovers (w, e.val) (rawState v) (rawCut v.cut) =
      (stationEntries w e).all (accountsFrom v none) := by
  unfold rawCovers
  dsimp only
  rw [rawStationEntries_eq, List.all_map]
  congr 1
  funext entry
  unfold accountsFrom
  dsimp only [Function.comp_def, rawState, rawCandidate]
  have hst : (v.candidate.station.val == entry.1.val) = (v.candidate.station == entry.1) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  have hany :
      ((List.finRange 3).any fun p =>
        maskBit v.mask.val p.val && rawInterior (rawCut v.cut) p.val entry.2) =
      ((List.finRange 3).any fun p =>
        some p != none && v.active p && decide (v.cut.Interior p entry.2)) := by
    congr 1
    funext p
    rw [maskBit_eq, rawInterior_eq]
    rfl
  rw [hst, hany]

theorem rawAccounts_eq {w : List Junction} {e : Fin (w.length + 2)}
    {vertices : Nat} (c : Fin vertices → Prepared w e) (i j : Fin vertices) :
    rawAccounts (w, e.val) (rawCut (c i).cut) (rawCut (c j).cut) (rawState (c j))
      (Rules.encodePort ((separation c).portOf i j))
      (Rules.encodePort ((separation c).portOf j i)) =
    edgeAccounts c
      (BoundaryCut.StationCounts.build ((stationEntries w e).map Prod.snd)) i j := by
  let counts := BoundaryCut.StationCounts.build ((stationEntries w e).map Prod.snd)
  change _ = edgeAccounts c counts i j
  unfold rawAccounts edgeAccounts
  cases hp : (separation c).portOf i j with
  | none =>
    simp [Rules.encodePort]
  | some p =>
    cases hq : (separation c).portOf j i with
    | none =>
      simp [Rules.encodePort]
    | some q =>
      dsimp only [Rules.encodePort, rawState]
      simp only [p.isLt, q.isLt, decide_true, Bool.true_and, ↓reduceIte]
      have hleft :
          rawInteriorCount (rawStationEntries w e.val) (rawCut (c i).cut) p.val =
            counts.interior (c i).cut p :=
        rawInteriorCount_eq (c i).cut p
      have hmap :
          ((List.finRange 3).map fun r =>
            if r.val != q.val && maskBit (c j).mask.val r.val then
              rawInteriorCount (rawStationEntries w e.val) (rawCut (c j).cut) r.val
            else 0) =
          ((List.finRange 3).map fun r =>
            if r != q && (c j).active r then
              counts.interior (c j).cut r
            else 0) := by
        apply List.map_congr_left
        intro r _
        have hne : (r.val != q.val) = (r != q) := by
          cases r; cases q; simp [_root_.bne]
        simp only [hne, maskBit_eq, rawInteriorCount_eq (c j).cut r]
        rfl
      exact congrArg₂ (fun a b => a == 1 + b.sum) hleft hmap

/-! ### Polynomial-time computability -/

private theorem sumConst_poly {X ι : Type} {ex : X ↪ List Bool} (l : List ι) {f : X → ι → Nat}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) ex encUnary) :
    ComputableInPolyTime (fun x => (l.map (f x)).sum) ex encUnary := by
  induction l with
  | nil => exact const 0
  | cons a l ih =>
    exact unary_add' (hf a (List.mem_cons_self ..))
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

theorem rawInteriorCount_poly {X : Type} {ex : X ↪ List Bool}
    {entries : X → List (Nat × Nat)} {cut : X → Triple} {p : X → Nat}
    (hentries : ComputableInPolyTime entries ex (encList (encProd encUnary encUnary)))
    (hcut : ComputableInPolyTime cut ex encTriple)
    (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun y => rawInteriorCount (entries y) (cut y) (p y)) ex encUnary := by
  unfold rawInteriorCount
  have hy := fst ex (encProd encUnary encUnary)
  have hentry := snd ex (encProd encUnary encUnary)
  exact countPWithInput hentries (rawInterior_poly (hcut.comp hy) (hp.comp hy) hentry.snd')

theorem rawCovers_poly {X : Type} {ex : X ↪ List Bool}
    {x : X → Opening} {s : X → RawState} {cut : X → Triple}
    (hx : ComputableInPolyTime x ex encOpening)
    (hs : ComputableInPolyTime s ex encState)
    (hcut : ComputableInPolyTime cut ex encTriple) :
    ComputableInPolyTime (fun y => rawCovers (x y) (s y) (cut y)) ex encBool := by
  unfold rawCovers
  have hentries : ComputableInPolyTime (fun y => rawStationEntries (x y).1 (x y).2)
      ex (encList (encProd encUnary encUnary)) :=
    computableInPolyTime_rawStationEntries.comp hx
  have hy := fst ex (encProd encUnary encUnary)
  have hentry := snd ex (encProd encUnary encUnary)
  have hs' := hs.comp hy
  have hcut' := hcut.comp hy
  have hown : ComputableInPolyTime (fun q : X × (Nat × Nat) => (s q.1).1.1 == q.2.1)
      (encProd ex (encProd encUnary encUnary)) encBool :=
    unary_beq hs'.fst'.fst' hentry.fst'
  have hports : ComputableInPolyTime
      (fun q : X × (Nat × Nat) =>
        (List.finRange 3).any fun p =>
          maskBit (s q.1).2.2 p.val && rawInterior (cut q.1) p.val q.2.2)
      (encProd ex (encProd encUnary encUnary)) encBool :=
    anyConst (List.finRange 3) fun p _ =>
      bool_and.comp
        ((maskBit_poly hs'.snd'.snd' (const p.val)).prod
          (rawInterior_poly hcut' (const p.val) hentry.snd'))
  exact allWith (bool_or.comp (hown.prod hports)) id' hentries

theorem rawAccounts_poly {X : Type} {ex : X ↪ List Bool}
    {x : X → Opening} {vcut ucut : X → Triple} {u : X → RawState} {p q : X → Nat}
    (hx : ComputableInPolyTime x ex encOpening)
    (hvcut : ComputableInPolyTime vcut ex encTriple)
    (hucut : ComputableInPolyTime ucut ex encTriple)
    (hu : ComputableInPolyTime u ex encState)
    (hp : ComputableInPolyTime p ex encUnary)
    (hq : ComputableInPolyTime q ex encUnary) :
    ComputableInPolyTime (fun y => rawAccounts (x y) (vcut y) (ucut y) (u y) (p y) (q y))
      ex encBool := by
  unfold rawAccounts
  have hentries : ComputableInPolyTime (fun y => rawStationEntries (x y).1 (x y).2)
      ex (encList (encProd encUnary encUnary)) :=
    computableInPolyTime_rawStationEntries.comp hx
  have hcond := bool_and.comp ((unary_lt' hp (const 3)).prod (unary_lt' hq (const 3)))
  have hleft := rawInteriorCount_poly hentries hvcut hp
  have hsum := sumConst_poly (List.finRange 3) fun r _ =>
    ite'
      (bool_and.comp
        ((ComputableInPolyTime.bne (const r.val) hq).prod
          (maskBit_poly hu.snd'.snd' (const r.val))))
      (rawInteriorCount_poly hentries hucut (const r.val))
      (const 0)
  have hright := unary_add' (const 1) hsum
  exact ite' hcond (unary_beq hleft hright) (const false)

end MapFolding.GluingCandidate
