import MapFolding.Complexity.Contacts
import MapFolding.Complexity.Cuts

/-! Recognize prepared candidates and compute their separation ports. -/

namespace MapFolding.GluingCandidate
open Turing.MultiTapeTM ComputableInPolyTime

def keepCut (x : Opening) (g : RawCandidate) :=
  let data := coordinates x g
  data.1 && distinctContacts data.2

def marks (x : Opening) (s : RawState) := (coordinates x s.1).2
def sorted (x : Opening) (s : RawState) := sortContacts (marks x s)
def sidePort (x : Opening) (s : RawState) (p : Nat) := rawPort (marks x s) p
def sideOf (x : Opening) (v u : RawState) :=
  rawSeparate (sorted x v) (sorted x u) (marks x u).1

variable {w : List Junction} {e : Fin (w.length+2)}

private theorem coords_of_some {g : ExteriorCandidate w.length} {c : OpenCut}
    (h : ExteriorCandidate.openContacts w e g = some c) :
    coordinates (w,e.val) (rawCandidate g) = (true, rawContacts c) := by
  rw [← coordinates_correct] at h
  generalize coordinates _ _ = z at h ⊢
  rcases z with ⟨_ | _,a,b,d⟩
  · contradiction
  · cases h; rfl

theorem keepCut_eq (g : ExteriorCandidate w.length) :
    keepCut (w,e.val) (rawCandidate g) = (Prepared.withMask w e g false 0).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists]
  constructor
  · intro ok
    have h := (Bool.and_eq_true _ _).mp ok
    let data := coordinates (w,e.val) (rawCandidate g)
    let c : OpenCut := ⟨data.2.1,data.2.2.1,data.2.2.2⟩
    have co : ExteriorCandidate.openContacts w e g = some c := by
      rw [← coordinates_correct, asContacts, ite_eq_left h.1]
    have distinct : distinctContacts (rawContacts c) = true := h.2
    rw [distinctContacts_eq, Option.isSome_iff_exists] at distinct
    obtain ⟨cut,hcut⟩ := distinct
    exact Prepared.withMask_exists co hcut false 0
  · rintro ⟨v,hv⟩
    have cg := (Prepared.withMask_fields hv).1
    subst g
    simp only [keepCut, coords_of_some v.contacts_eq, distinctContacts_eq, v.cut_eq]
    rfl

theorem marks_eq (v : Prepared w e) : marks (w,e.val) (rawState v) = rawContacts v.contacts :=
  congrArg Prod.snd (coords_of_some v.contacts_eq)

theorem sorted_eq (v : Prepared w e) : sorted (w,e.val) (rawState v) = rawCut v.cut := by
  rw [sorted, marks_eq, sortContacts_eq v.cut_eq]

theorem sidePort_eq (v : Prepared w e) (p : Fin 3) :
    sidePort (w,e.val) (rawState v) p.val = portCode (v.port p) := by
  rw [sidePort, marks_eq, rawPort_eq]

theorem sideOf_eq {n : Nat} (cand : Fin n → Prepared w e) (i j : Fin n) :
    sideOf (w,e.val) (rawState (cand i)) (rawState (cand j)) =
      Rules.encodePort ((separation cand).portOf i j) := by
  rw [sideOf, sorted_eq, sorted_eq, marks_eq]
  exact rawSeparate_prepared cand i j

theorem keepCut_poly :
    ComputableInPolyTime (fun p : Opening × RawCandidate => keepCut p.1 p.2)
      (encProd encOpening encCandidate) encBool :=
  bool_and.comp (coordinates_poly.fst'.prod (distinctContacts_poly coordinates_poly.snd'))

variable {X : Type} {ex : X ↪ List Bool} {x : X → Opening} {v u : X → RawState}

theorem marks_poly (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) :
    ComputableInPolyTime (fun y => marks (x y) (v y)) ex encTriple :=
  coordinates_poly.snd'.comp (hx.prod hv.fst')

theorem sorted_poly (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) :
    ComputableInPolyTime (fun y => sorted (x y) (v y)) ex encTriple :=
  sortContacts_poly (marks_poly hx hv)

theorem sidePort_poly {p : X → Nat} (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun y => sidePort (x y) (v y) (p y)) ex encUnary :=
  rawPort_poly (marks_poly hx hv) hp

theorem sideOf_poly (hx : ComputableInPolyTime x ex encOpening)
    (hv : ComputableInPolyTime v ex encState) (hu : ComputableInPolyTime u ex encState) :
    ComputableInPolyTime (fun y => sideOf (x y) (v y) (u y)) ex encUnary :=
  rawSeparate_poly (sorted_poly hx hv) (sorted_poly hx hu) (marks_poly hx hu).fst'

end MapFolding.GluingCandidate
