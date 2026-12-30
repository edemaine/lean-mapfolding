import MapFolding.Complexity.MouthData

namespace MapFolding.GluingCandidate
open RayMatching Turing.MultiTapeTM ComputableInPolyTime Common

abbrev Incident := Bool × Bool × Nat × Nat
def encIncident := encProd encBool (encProd encBool (encProd encUnary encUnary))

def incidentData {n : Nat} (a : Option (Bool × Fin (n+1) × Fin (n+1))) : Incident :=
  match a with
  | none => (false,false,0,0)
  | some (d,i,j) => (true,d,i.val,j.val)

def rawIncident (w : List Junction) (s : Nat) : Incident :=
  let d := rawStationFacesRight w s
  let i := s - 1
  let j := w.getD i .north
  if s == 0 then (true,d,0,0)
  else if s == w.length+1 then (true,d,w.length,w.length)
  else if j == .east then (true,d,i,s)
  else if j == .west then (true,d,s,i)
  else (false,false,0,0)

theorem rawIncident_eq (w : List Junction) (s : Fin (w.length+2)) :
    rawIncident w s.val = incidentData (incidentGaps w s) := by
  by_cases h : s.val = 0
  · simp [rawIncident, incidentData, incidentGaps, rawStationFacesRight, h]
  by_cases k : s.val = w.length+1
  · simp [rawIncident, incidentData, incidentGaps, rawStationFacesRight, k]
  simp only [rawIncident, rawStationFacesRight_eq, stationFacesRight, incidentGaps, h, k,
    ite_false, dite_false, List.getD_eq_getElem?_getD]
  cases w[s.val-1]? with
  | none => simp [incidentData, h, k]
  | some j => cases j <;> simp [incidentData, h, k]

def wallGap (n t : Nat) : Bool × Nat :=
  if decide (t < n+1) then (true,t) else (false,0)

theorem wallGap_top {n : Nat} (g : ExteriorCandidate n) :
    wallGap n g.top.val = gapData g.gluing.topGap := by
  have val : g.gluing.top.val = min g.top.val (n+1) := rfl
  unfold gapData topGap wallGap
  split <;> split <;> simp_all <;> omega

theorem wallGap_bottom {n : Nat} (g : ExteriorCandidate n) :
    wallGap n g.bottom.val = gapData g.gluing.bottomGap := by
  have val : g.gluing.bottom.val = min g.bottom.val (n+1) := rfl
  unfold gapData bottomGap wallGap
  split <;> split <;> simp_all <;> omega

variable {X : Type} {ex : X ↪ List Bool} {w : X → List Junction} {s : X → Nat}

theorem rawIncident_poly (hw : ComputableInPolyTime w ex (encList encJunction))
    (hs : ComputableInPolyTime s ex encUnary) :
    ComputableInPolyTime (fun x => rawIncident (w x) (s x)) ex encIncident := by
  have hn := length_list' hw
  have hi := unary_sub' hs (const 1)
  have hj := (computableInPolyTime_junctionGetD .north).comp (hw.prod hi)
  have hd := computableInPolyTime_rawStationFacesRight.comp (hw.prod hs)
  have yes := (const (encIn := ex) (encOut := encBool) true)
  have west := ite' (ComputableInPolyTime.beq hj (const Junction.west))
    (yes.prod (hd.prod (hs.prod hi))) (const (false,false,0,0))
  have east := ite' (ComputableInPolyTime.beq hj (const Junction.east))
    (yes.prod (hd.prod (hi.prod hs))) west
  have last := ite' (unary_beq hs (unary_add' hn (const 1)))
    (yes.prod (hd.prod (hn.prod hn))) east
  exact ite' (unary_beq hs (const 0)) (yes.prod (hd.prod (const (0,0)))) last

theorem wallGap_poly {n : X → Nat} (hn : ComputableInPolyTime n ex encUnary)
    (hs : ComputableInPolyTime s ex encUnary) :
    ComputableInPolyTime (fun x => wallGap (n x) (s x)) ex encGapData :=
  ite' (unary_lt' hs (unary_add' hn (const 1)))
    ((const (encOut := encBool) true).prod hs) (const (false,0))

end MapFolding.GluingCandidate
