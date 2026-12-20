import MapFolding.TerminalValleyCorrectness
import MapFolding.ValleyArrangement
import MapFolding.PeakStack

/-! Join opposite anchored valleys along their highest run. -/

namespace MapFolding.GluingCandidate

open List RayDiagram RayMatching

/-- Two anchored valleys can share their highest run, with their
matched arms pointing in opposite traversal directions. The connecting
word may contain rays and west turns followed by east turns. -/
theorem accepted_and_folded_of_opposite_anchored_valleys (first : Bool)
    {left leftMiddle right rightMiddle : List Ray} {leftTail rightTail : Int}
    (hasLeft : left ≠ []) (hasRight : right ≠ [])
    (leftFit : Arrangable 0 leftTail left.reverse leftMiddle)
    (rightFit : Arrangable 0 rightTail right.reverse rightMiddle) (middle : List Junction) (noValley : ¬ [.east,.west] <+ middle) :
    let u := valleyLabels left ++ [.east] ++ valleyLabels leftMiddle ++ [.west]
    let v := valleyLabels right ++ [.east] ++ valleyLabels rightMiddle ++ [.west]
    solveWordCached ((u ++ middle) ++ reverseWord v) = true ∧
      FlatFoldable (Assignment.fromJunctions first ((u ++ middle) ++ reverseWord v).get) := by
  intro u v
  obtain ⟨⟨pre,a,readA,checkA,highA⟩,stackA⟩ :=
    valley_arrangement_has_diagram_and_stack [] hasLeft leftFit
  obtain ⟨⟨past,c,readC,checkC,highC⟩,stackC⟩ :=
    valley_arrangement_has_diagram_and_stack [] hasRight rightFit
  have readA' : word (pre ++ [a]) = u := by simpa [u,valleyLabels] using readA
  have readC' : word (past ++ [c]) = v := by simpa [v,valleyLabels] using readC
  obtain ⟨up,down,shape,noEast,noWest⟩ := split_west_then_east noValley
  have backward : .east ∉ reverseWord down := by
    intro mem
    obtain ⟨j,placed,tag⟩ := List.mem_map.mp mem
    have eq : j = .west := by simpa only [Junction.reverseTurn_reverseTurn,show Junction.east.reverseTurn = .west from rfl] using congrArg Junction.reverseTurn tag
    exact noWest (eq ▸ List.mem_reverse.mp placed)
  obtain ⟨before,last,checkLeft,readLeft,highLeft⟩ :=
    check_append_no_east_of_highest_finish checkA highA up noEast
  obtain ⟨after,ending,checkRight,readRight,highRight⟩ :=
    check_append_no_east_of_highest_finish checkC highC (reverseWord down) backward
  obtain ⟨runs,checked,read⟩ := exists_check_splice_at_highest_finish checkLeft checkRight highLeft highRight
  refine ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,?_,checked⟩,?_⟩
  · simp only [read,readLeft,readA',readRight,readC',shape,reverseWord_append,
      reverseWord_reverseWord,List.append_assoc]
  · have ownLeft (seam : Bool) : ∃ layout : TunnelWallOrder seam u.get, ∀ i ≠ Fin.last u.length,
        InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last u.length)) := by
      rw [← List.append_nil u]
      obtain ⟨l,inside⟩ := stackA seam
      exact ⟨l,inside rfl⟩
    have ownRight (seam : Bool) : ∃ layout : TunnelWallOrder seam v.get, ∀ i ≠ Fin.last v.length,
        InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last v.length)) := by
      rw [← List.append_nil v]
      obtain ⟨r,inside⟩ := stackC seam
      exact ⟨r,inside rfl⟩
    obtain ⟨l,enclosing⟩ := ownLeft first
    exact flatFoldable_join_of_enclosing_tunnels l enclosing middle noValley ownRight

/-- A word formed by joining two oppositely oriented anchored valleys. -/
def ArrangedValleySplice (w : List Junction) : Prop :=
  ∃ (left leftMiddle right rightMiddle : List Ray) (middle : List Junction) (leftTail rightTail : Int),
    left ≠ [] ∧ right ≠ [] ∧ Arrangable 0 leftTail left.reverse leftMiddle ∧
    Arrangable 0 rightTail right.reverse rightMiddle ∧ (¬ [.east,.west] <+ middle) ∧
    w = ((valleyLabels left ++ [.east] ++ valleyLabels leftMiddle ++ [.west]) ++ middle) ++
      reverseWord (valleyLabels right ++ [.east] ++ valleyLabels rightMiddle ++ [.west])

theorem ArrangedValleySplice.accepted_and_folded {w : List Junction}
    (shape : ArrangedValleySplice w) (first : Bool) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨_,_,_,_,middle,_,_,hasLeft,hasRight,leftFit,rightFit,noValley,rfl⟩ := shape
  exact accepted_and_folded_of_opposite_anchored_valleys first hasLeft hasRight leftFit rightFit middle noValley

private theorem reverseWord_valleyLabels (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  cases r <;> rfl

/-- If the shared run cannot match either valley floor, both outside
runs must match their respective floors. These two matches decide
both static foldability and cached acceptance for the joined word. -/
theorem opposite_anchored_valleys_iff_matches (first : Bool)
    (left leftMiddle right rightMiddle middle : List Ray)
    (hasLeft : left ≠ []) (hasRight : right ≠ []) (hasMiddle : middle ≠ [])
    (middleLeft : ¬ ∃ v, Arrangable 0 v middle leftMiddle.reverse)
    (middleRight : ¬ ∃ v, Arrangable 0 v middle.reverse rightMiddle.reverse) :
    let u := valleyLabels left ++ [.east] ++ valleyLabels leftMiddle ++ [.west]
    let v := valleyLabels right ++ [.east] ++ valleyLabels rightMiddle ++ [.west]
    let w := (u ++ valleyLabels middle) ++ reverseWord v
    let fits := (∃ v, Arrangable 0 v left.reverse leftMiddle) ∧ (∃ v, Arrangable 0 v right.reverse rightMiddle)
    (solveWordCached w = true ↔ fits) ∧ (FlatFoldable (Assignment.fromJunctions first w.get) ↔ fits) := by
  intro u v w fits
  have leftFactor : (valleyLabels left ++ [.east] ++ valleyLabels leftMiddle ++ [.west] ++ valleyLabels middle)
      <:+: w := by
    simpa only [u,w,List.nil_append] using List.infix_append' [] (u ++ valleyLabels middle) (reverseWord v)
  have revMiddle : middle.reverse ≠ [] := by simpa using hasMiddle
  have rightFactor :
      (valleyLabels right ++ [.east] ++ valleyLabels rightMiddle ++ [.west] ++ valleyLabels middle.reverse)
        <:+: reverseWord w := by
    have shape : reverseWord w = (v ++ valleyLabels middle.reverse) ++ reverseWord u := by
      simp only [w,reverseWord_append,reverseWord_reverseWord,reverseWord_valleyLabels,List.append_assoc]
    rw [shape]
    simpa only [v,List.nil_append] using
      List.infix_append' [] (v ++ valleyLabels middle.reverse) (reverseWord u)
  have sufficient : fits → solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
    rintro ⟨⟨_,l⟩,⟨_,r⟩⟩
    refine accepted_and_folded_of_opposite_anchored_valleys first hasLeft hasRight l r (valleyLabels middle) ?_
    intro valley
    obtain ⟨ray,_,label⟩ := List.mem_map.mp (valley.subset List.mem_cons_self)
    cases ray <;> cases label
  refine ⟨⟨?_,fun fit => (sufficient fit).1⟩,⟨?_,fun fit => (sufficient fit).2⟩⟩
  · intro accepted
    have reverseAccepted : solveWordCached (reverseWord w) = true :=
      (solveWordCached_reverseWord w).trans accepted
    exact ⟨(arranged_valley_factor_of_solveWordCached accepted hasLeft hasMiddle leftFactor).resolve_right middleLeft,
      (arranged_valley_factor_of_solveWordCached reverseAccepted hasRight revMiddle rightFactor).resolve_right middleRight⟩
  · intro folded
    have reverseFold := (flatFoldable_iff_reverseWord first w).mp folded
    constructor
    · by_contra noLeft
      exact not_flatFoldable_of_unarranged_valley_factor first left leftMiddle middle hasLeft hasMiddle
        leftFactor noLeft middleLeft folded
    · by_contra noRight
      exact not_flatFoldable_of_unarranged_valley_factor first right rightMiddle middle.reverse hasRight revMiddle
        rightFactor noRight middleRight reverseFold

private theorem match_length_le {left right : Int} {top bottom : List Ray} (fit : Arrangable left right top bottom) :
    top.length ≤ bottom.length := by
  induction fit with
  | done => simp
  | matchRay _ _ ih =>
    simp only [List.length_cons,List.length_append]
    omega

/-- In particular, a shared run longer than both valley floors forces
both outside anchors, with no restriction on the compass ray labels. -/
theorem solveWordCached_iff_flatFoldable_of_long_shared_run (first : Bool)
    (left leftMiddle right rightMiddle middle : List Ray)
    (hasLeft : left ≠ []) (hasRight : right ≠ [])
    (longLeft : leftMiddle.length < middle.length) (longRight : rightMiddle.length < middle.length) :
    let u := valleyLabels left ++ [.east] ++ valleyLabels leftMiddle ++ [.west]
    let v := valleyLabels right ++ [.east] ++ valleyLabels rightMiddle ++ [.west]
    let w := (u ++ valleyLabels middle) ++ reverseWord v
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have hasMiddle : middle ≠ [] := by rintro rfl; simp at longLeft
  have noLeft : ¬ ∃ v, Arrangable 0 v middle leftMiddle.reverse := by
    rintro ⟨_,fit⟩
    have count := match_length_le fit
    simp only [List.length_reverse] at count
    omega
  have noRight : ¬ ∃ v, Arrangable 0 v middle.reverse rightMiddle.reverse := by
    rintro ⟨_,fit⟩
    have count := match_length_le fit
    simp only [List.length_reverse] at count
    omega
  have result := opposite_anchored_valleys_iff_matches first left leftMiddle right rightMiddle middle
    hasLeft hasRight hasMiddle noLeft noRight
  exact result.1.trans result.2.symm

end MapFolding.GluingCandidate
