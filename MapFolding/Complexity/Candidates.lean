import MapFolding.Complexity.Junctions

/-! Enumerate cut candidates in exactly the order used by the semantic
oracles. The list stores six unary or Boolean fields per prepared state.
The coordinate test is supplied separately. -/

namespace MapFolding.GluingCandidate

open Common Turing.MultiTapeTM ComputableInPolyTime

abbrev Opening := List Junction × Nat
abbrev RawCandidate := Nat × Nat × Nat × Nat
abbrev RawState := RawCandidate × Bool × Nat

def encOpening := encProd (encList encJunction) encUnary
def encCandidate := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
def encState := encProd encCandidate (encProd encBool encUnary)

def rawCandidate {n : Nat} (g : ExteriorCandidate n) : RawCandidate :=
  (g.station.val, g.top.val, g.bottom.val, g.offset.val)

def rawState {w : List Junction} {e : Fin (w.length + 2)} (v : Prepared w e) : RawState :=
  (rawCandidate v.candidate, v.covered, v.mask.val)

private def crossList {A B : Type} (xs : List A) (ys : List B) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem crossList_poly {X A B : Type} {ex : X ↪ List Bool}
    {ea : A ↪ List Bool} {eb : B ↪ List Bool} {xs : X → List A} {ys : X → List B}
    (hx : ComputableInPolyTime xs ex (encList ea))
    (hy : ComputableInPolyTime ys ex (encList eb)) :
    ComputableInPolyTime (fun x => crossList (xs x) (ys x)) ex
      (encList (encProd ea eb)) := by
  unfold crossList
  exact flatMapWithInput hx (mapWith (id' (encIn := encProd ea eb))
    (snd ex ea) (hy.comp (fst ex ea)))

def enumerate (n : Nat) : List RawCandidate :=
  let contacts := List.range ((n+1)+(n+2))
  crossList (List.range (n+2))
    (crossList contacts (crossList contacts (List.range (2*n+1))))

theorem enumerate_poly : ComputableInPolyTime enumerate encUnary (encList encCandidate) := by
  have h := id' (encIn := encUnary)
  have ha := unary_add' h (const 1)
  have hb := unary_add' h (const 2)
  have hc := range.comp (unary_add' ha hb)
  exact crossList_poly (range.comp hb) (crossList_poly hc
    (crossList_poly hc (range.comp (unary_add' (unary_mul' (const 2) h) (const 1)))))

private theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

theorem enumerate_eq (n : Nat) :
    enumerate n = (ExteriorCandidate.all n).map rawCandidate := by
  simp only [enumerate, crossList, range_eq, ExteriorCandidate.all, List.flatMap_map,
    List.map_map, List.map_flatMap, Function.comp_def, rawCandidate]

def states (keep : Opening → RawCandidate → Bool) (x : Opening) : List RawState :=
  crossList ((enumerate x.1.length).filter (keep x))
    (crossList [false, true] (List.range 8))

theorem states_poly {keep : Opening → RawCandidate → Bool}
    (hk : ComputableInPolyTime (fun p : Opening × RawCandidate => keep p.1 p.2)
      (encProd encOpening encCandidate) encBool) :
    ComputableInPolyTime (states keep) encOpening (encList encState) := by
  have hl := (length_list encJunction).comp (fst (encList encJunction) encUnary)
  exact crossList_poly (filterWithInput (enumerate_poly.comp hl) hk)
    (const (crossList [false, true] (List.range 8)))

theorem states_eq {w : List Junction} {e : Fin (w.length + 2)}
    {keep : Opening → RawCandidate → Bool}
    (hk : ∀ g : ExteriorCandidate w.length,
      keep (w,e.val) (rawCandidate g) = (Prepared.withMask w e g false 0).isSome) :
    states keep (w,e.val) = (Prepared.all w e).map rawState := by
  have filt : ((enumerate w.length).filter (keep (w,e.val))) =
      ((ExteriorCandidate.all w.length).filterMap
        (fun g => Prepared.withMask w e g false 0)).map (fun v => rawCandidate v.candidate) := by
    rw [enumerate_eq]
    induction (ExteriorCandidate.all w.length) with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.filter_cons, hk, List.filterMap_cons]
      cases h : Prepared.withMask w e g false 0 with
      | none => simpa using ih
      | some v => simp [ih, (Prepared.withMask_fields h).1]
  unfold states
  rw [filt, Prepared.all_eq_withDefault]
  simp only [crossList, List.flatMap_map, List.map_flatMap, List.map_map,
    range_eq, Function.comp_def, rawState]

end MapFolding.GluingCandidate
