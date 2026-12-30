import MapFolding.Complexity.Incident
import MapFolding.Complexity.Prepare

/-! The two boundary gaps, the carried balance and the relative order
of exterior contacts at a port. -/

namespace MapFolding.GluingCandidate
open RayMatching Turing.MultiTapeTM ComputableInPolyTime Common

def rawMouth (w : List Junction) (s : RawState) (p : Nat) : Bool × MouthData :=
  let a := rawIncident w s.1.1
  let t := wallGap w.length s.1.2.1
  let b := wallGap w.length s.1.2.2.1
  if a.1 then
    (true, if p == 0 then (a.2.1, t, (true,a.2.2.1))
           else if p == 1 then (a.2.1, (true,a.2.2.2), b)
           else (!a.2.1, t, b))
  else (false,false,(false,0),(false,0))

def rawEndpoint (w : List Junction) (s : RawState) (p : Nat) : Bool × GapState :=
  if p == 1 then (false, GapState.initial)
  else (true, ⟨s.2.1, signedOfPair (s.1.2.2.2,w.length)⟩)

def rawRank (w : List Junction) (s : RawState) : Bool × Nat :=
  let t := s.1.2.1
  let b := s.1.2.2.1
  if !(wallGap w.length t).1 then (true,t - (w.length+1))
  else if !(wallGap w.length b).1 then (true,b - (w.length+1))
  else (false,0)

variable {w : List Junction} {e : Fin (w.length+2)}

theorem rawMouth_eq (v : Prepared w e) (p : Port) :
    rawMouth w (rawState v) (portCode p) = optMouth (mouth w v.state.gluing p) := by
  simp only [rawMouth, rawState, rawCandidate, rawIncident_eq, wallGap_top, wallGap_bottom,
    Prepared.state, mouth, show v.candidate.gluing.station = v.candidate.station from rfl]
  cases incidentGaps w v.candidate.station with
  | none => rfl
  | some a => rcases a with ⟨dir,i,j⟩; cases p <;> rfl

theorem rawEndpoint_eq (v : Prepared w e) (p : Port) :
    rawEndpoint w (rawState v) (portCode p) = endData (endpointState v.state p) := by
  cases p <;> rfl

theorem rawRank_eq (v : Prepared w e) :
    rawRank w (rawState v) = (v.candidate.rank?.isSome, v.candidate.rank?.getD 0) := by
  simp only [rawRank, rawState, rawCandidate, wallGap_top, wallGap_bottom,
    ExteriorCandidate.rank?, gapData]
  cases v.candidate.gluing.topGap <;> cases v.candidate.gluing.bottomGap <;> rfl

variable {X : Type} {ex : X ↪ List Bool} {word : X → List Junction} {s : X → RawState}
  {p : X → Nat}

theorem rawMouth_poly (hw : ComputableInPolyTime word ex (encList encJunction))
    (hs : ComputableInPolyTime s ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun y => rawMouth (word y) (s y) (p y)) ex
      (encProd encBool encMouthData) := by
  have a := rawIncident_poly hw hs.fst'.fst'
  have t := wallGap_poly (length_list' hw) hs.fst'.snd'.fst'
  have b := wallGap_poly (length_list' hw) hs.fst'.snd'.snd'.fst'
  have yes := const (encIn := ex) (encOut := encBool) true
  have up := a.snd'.fst'.prod (t.prod (yes.prod a.snd'.snd'.fst'))
  have low := a.snd'.fst'.prod ((yes.prod a.snd'.snd'.snd').prod b)
  have opp := (bool_not.comp a.snd'.fst').prod (t.prod b)
  have m := ite' (unary_beq hp (const 0)) up (ite' (unary_beq hp (const 1)) low opp)
  exact ite' a.fst' (yes.prod m) (const (false,false,(false,0),(false,0)))

theorem rawEndpoint_poly (hw : ComputableInPolyTime word ex (encList encJunction))
    (hs : ComputableInPolyTime s ex encState) (hp : ComputableInPolyTime p ex encUnary) :
    ComputableInPolyTime (fun y => rawEndpoint (word y) (s y) (p y)) ex encEndData := by
  have net := computableInPolyTime_signedOfPair.comp
    (hs.fst'.snd'.snd'.snd'.prod (length_list' hw))
  have gap := computableInPolyTime_gapState_mk' hs.snd'.fst' net
  exact ite' (unary_beq hp (const 1)) (const (false, GapState.initial))
    ((const (encOut := encBool) true).prod gap)

theorem rawRank_poly (hw : ComputableInPolyTime word ex (encList encJunction))
    (hs : ComputableInPolyTime s ex encState) :
    ComputableInPolyTime (fun y => rawRank (word y) (s y)) ex encGapData := by
  have hn := length_list' hw
  have h := unary_add' hn (const 1)
  have ht := hs.fst'.snd'.fst'
  have hb := hs.fst'.snd'.snd'.fst'
  have yes := const (encIn := ex) (encOut := encBool) true
  have low := ite' (bool_not.comp (wallGap_poly hn hb).fst')
    (yes.prod (unary_sub' hb h)) (const (false,0))
  exact ite' (bool_not.comp (wallGap_poly hn ht).fst') (yes.prod (unary_sub' ht h)) low

end MapFolding.GluingCandidate
