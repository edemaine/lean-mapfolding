import MapFolding.NenwsGluing
import MapFolding.PackedLeaves

/-! Static layer order, packed leaf walk, and refined station coordinates for `NENWS`. -/

namespace MapFolding.NenwsGluing

open GluingCandidate RayDiagram.Sweep RayDiagram.Sweep.Packed TunnelWallOrder

/-- The tunnel wall order induced by `nenwsRanking`. -/
def nenwsStack : TunnelWallOrder false nenwsWord.get :=
  TunnelWallOrder.ofStack nenws_validStack

/-- The packed leaf-walk coordinates on points `0` through `6`. -/
def nenwsPacked (i : WordPoint nenwsWord) : Nat :=
  ([6, 7, 8, 7, 6, 8, 9] : List Nat).get i

theorem nenws_walk : Packed.walk nenwsStack = nenwsPacked := by
  have values : ∀ i : WordPoint nenwsWord, Packed.walk nenwsStack i = nenwsPacked i := by decide
  exact funext values

theorem nenws_spans : Packed.Spans nenwsStack (Packed.walk nenwsStack) := by
  rw [nenws_walk]
  constructor
  · decide
  · unfold RayDiagram.Sweep.Inner InsideTunnel GapOverlap; decide
  · unfold RayDiagram.Sweep.Inner InsideTunnel; decide
  · unfold Between BetweenTunnels InsideTunnel; decide
  · unfold RayDiagram.Sweep.Inner InsideTunnel IsStation; decide

/-- Explicit refined coordinates produced by `Packed.refineX` on `nenws_walk`. -/
def nenwsRefined (i : WordPoint nenwsWord) : Nat :=
  ([166, 187, 204, 187, 165, 212, 236] : List Nat).get i

/-- Horizontal point coordinates of the illustrated `NENWS` ray diagram. -/
def nenwsDiagramX (i : WordPoint nenwsWord) : Nat :=
  ([1, 2, 3, 2, 0, 4, 5] : List Nat).get i

def nenwsHeight (i : RunIndex nenwsWord) : Nat := ([1, 0, 2] : List Nat).get i

/-- These coordinates give exactly the run list used by the gluing example. -/
theorem nenws_draw : RayDiagram.drawWord nenwsDiagramX nenwsHeight = nenwsDiagram := by
  decide

/-- Every overlap in this drawing agrees with the original ranking. -/
theorem nenws_nesting : RespectsTunnelNesting nenwsStack nenwsDiagramX nenwsHeight := by
  unfold RespectsTunnelNesting GapOverlap InsideTunnel
  decide

private theorem refineX_station (p : WordPoint nenwsWord) (d : Bool) (c : Column nenwsWord)
    (hp : edge d c = p) (st : IsStation nenwsWord p)
    (uniq : ∀ g : Column nenwsWord, edge d g = p →
      depth nenwsStack g ≤ depth nenwsStack c → g = c)
    (val : (2 * radius nenwsWord + 1) * nenwsPacked p +
        (if d then radius nenwsWord - 1 - depth nenwsStack c
         else radius nenwsWord + 1 + depth nenwsStack c) = nenwsRefined p) :
    refineX nenwsStack (walk nenwsStack) p = nenwsRefined p := by
  subst hp
  have ha : anchor nenwsStack (edge d c) = c :=
    uniq _ (anchor_edge nenwsStack st) (anchor_min nenwsStack d c)
  unfold refineX
  rw [nenws_walk, offset_station nenwsStack st, ha]
  exact val

private theorem refineX_nonstation (p : WordPoint nenwsWord) (h : ¬ IsStation nenwsWord p)
    (val : (2 * radius nenwsWord + 1) * nenwsPacked p + radius nenwsWord = nenwsRefined p) :
    refineX nenwsStack (walk nenwsStack) p = nenwsRefined p := by
  unfold refineX
  rw [nenws_walk, show Packed.offset nenwsStack p = radius nenwsWord by simp [Packed.offset, h]]
  exact val

theorem nenws_refineX : Packed.refineX nenwsStack (Packed.walk nenwsStack) = nenwsRefined := by
  funext p
  match p with
  | ⟨0, _⟩ =>
    exact refineX_station ⟨0, by decide⟩ false 0 (by decide)
      (by unfold IsStation; decide) (by decide) (by decide)
  | ⟨1, _⟩ =>
    exact refineX_nonstation ⟨1, by decide⟩ (by unfold IsStation; decide) (by decide)
  | ⟨2, _⟩ =>
    exact refineX_station ⟨2, by decide⟩ true 1 (by decide)
      (by unfold IsStation; decide) (by decide) (by decide)
  | ⟨3, _⟩ =>
    exact refineX_nonstation ⟨3, by decide⟩ (by unfold IsStation; decide) (by decide)
  | ⟨4, _⟩ =>
    exact refineX_station ⟨4, by decide⟩ false 4 (by decide)
      (by unfold IsStation; decide) (by decide) (by decide)
  | ⟨5, _⟩ =>
    exact refineX_nonstation ⟨5, by decide⟩ (by unfold IsStation; decide) (by decide)
  | ⟨6, _⟩ =>
    exact refineX_station ⟨6, by decide⟩ true 5 (by decide)
      (by unfold IsStation; decide) (by decide) (by decide)

theorem nenws_refineX_lt (p q : WordPoint nenwsWord) :
    Packed.refineX nenwsStack (Packed.walk nenwsStack) p <
        Packed.refineX nenwsStack (Packed.walk nenwsStack) q ↔
      nenwsDiagramX p < nenwsDiagramX q := by
  rw [nenws_refineX]
  revert p q
  decide

theorem nenws_refineX_eq (p q : WordPoint nenwsWord) :
    Packed.refineX nenwsStack (Packed.walk nenwsStack) p =
        Packed.refineX nenwsStack (Packed.walk nenwsStack) q ↔
      nenwsDiagramX p = nenwsDiagramX q := by
  rw [nenws_refineX]
  revert p q
  decide

theorem nenws_refineX_le (p q : WordPoint nenwsWord) :
    Packed.refineX nenwsStack (Packed.walk nenwsStack) p ≤
        Packed.refineX nenwsStack (Packed.walk nenwsStack) q ↔
      nenwsDiagramX p ≤ nenwsDiagramX q := by
  rw [nenws_refineX]
  revert p q
  decide

end MapFolding.NenwsGluing
