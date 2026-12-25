import MapFolding.TerminalValleyCorrectness
import MapFolding.ValleyArrangement
import MapFolding.PeakStack
import MapFolding.SuffixWallOrder
import MapFolding.WordIntervalOrders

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
    (rightFit : Arrangable 0 rightTail right.reverse rightMiddle) (middle : List Junction) (noValley : ¬ [Junction.east,Junction.west] <+ middle) :
    let u := valleyLabels left ++ [Junction.east] ++ valleyLabels leftMiddle ++ [Junction.west]
    let v := valleyLabels right ++ [Junction.east] ++ valleyLabels rightMiddle ++ [Junction.west]
    solveWordCached ((u ++ middle) ++ reverseWord v) = true ∧
      FlatFoldable (Assignment.fromJunctions first ((u ++ middle) ++ reverseWord v).get) := by
  intro u v
  obtain ⟨⟨pre,a,readA,checkA,highA⟩,stackA⟩ :=
    valley_arrangement_has_diagram_and_stack [] hasLeft leftFit
  obtain ⟨⟨past,c,readC,checkC,highC⟩,stackC⟩ :=
    valley_arrangement_has_diagram_and_stack [] hasRight rightFit
  have readA' : word (pre ++ [a]) = u := by simpa [u,valleyLabels] using readA
  have readC' : word (past ++ [c]) = v := by simpa [v,valleyLabels] using readC
  obtain ⟨runs,checked,read⟩ := exists_check_splice_over_peak checkA checkC highA highC noValley
  refine ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,?_,checked⟩,?_⟩
  · rw [read,readA',readC']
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
    Arrangable 0 rightTail right.reverse rightMiddle ∧ (¬ [Junction.east,Junction.west] <+ middle) ∧
    w = ((valleyLabels left ++ [Junction.east] ++ valleyLabels leftMiddle ++ [Junction.west]) ++ middle) ++
      reverseWord (valleyLabels right ++ [Junction.east] ++ valleyLabels rightMiddle ++ [Junction.west])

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
    let u := valleyLabels left ++ [Junction.east] ++ valleyLabels leftMiddle ++ [Junction.west]
    let v := valleyLabels right ++ [Junction.east] ++ valleyLabels rightMiddle ++ [Junction.west]
    let w := (u ++ valleyLabels middle) ++ reverseWord v
    let fits := (∃ v, Arrangable 0 v left.reverse leftMiddle) ∧ (∃ v, Arrangable 0 v right.reverse rightMiddle)
    (solveWordCached w = true ↔ fits) ∧ (FlatFoldable (Assignment.fromJunctions first w.get) ↔ fits) := by
  intro u v w fits
  have leftFactor : (valleyLabels left ++ [Junction.east] ++ valleyLabels leftMiddle ++ [Junction.west] ++ valleyLabels middle)
      <:+: w := by
    simpa only [u,w,List.nil_append] using List.infix_append' [] (u ++ valleyLabels middle) (reverseWord v)
  have revMiddle : middle.reverse ≠ [] := by simpa using hasMiddle
  have rightFactor :
      (valleyLabels right ++ [Junction.east] ++ valleyLabels rightMiddle ++ [Junction.west] ++ valleyLabels middle.reverse)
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

private theorem left_valley_match_of_long_ray_suffix
    {left middle right : List Ray} (hasLeft : left ≠ [])
    (accepts : ∀ tail, middle.length < tail.length → solveWordCached
      ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) ++
        valleyLabels tail) = true) :
    ∃ v, Arrangable 0 v left.reverse middle := by
  let extra := List.replicate (middle.length + 1) Ray.north
  let longer := right ++ extra
  have long : middle.length < longer.length := by
    simp only [longer,extra,List.length_append,List.length_replicate]
    omega
  have hasRight : longer ≠ [] := fun empty => by rw [empty] at long; simp at long
  have accepted : solveWordCached
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels longer) = true := by
    simpa only [longer,valleyLabels,List.map_append,List.append_assoc] using accepts extra (by simp [extra])
  refine ((solveWordCached_iff_arrangable_valley left middle longer hasLeft hasRight).mp accepted).resolve_right ?_
  rintro ⟨_,fit⟩
  exact long.not_ge (by simpa only [List.length_reverse] using match_length_le fit)

/-- For a two-turn valley, exposure of the two terminal walls in a
static stack and existence of a highest final run in a checked
diagram are both equivalent to an anchored match on the left arm.
An arbitrarily long added ray suffix rules out a right-arm match. -/
theorem valley_terminal_exposure_iff_highest_finish (first : Bool)
    (left middle right : List Ray) (hasLeft : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) ↔
      ∃ (pre : List Run) (last : Run),
        check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧ ∀ s ∈ pre, s.height < last.height := by
  intro w
  have noEast (tail : List Ray) : Junction.east ∉ valleyLabels tail := by
    intro mem
    obtain ⟨ray,_,label⟩ := List.mem_map.mp mem
    cases ray <;> contradiction
  have staticOfMatch (fit : ∃ v, Arrangable 0 v left.reverse middle) :
      ∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed := by
    obtain ⟨v,matchLeft⟩ := fit
    obtain ⟨_,stack⟩ := valley_arrangement_has_diagram_and_stack [] hasLeft matchLeft
    obtain ⟨layout,encloses⟩ := stack first
    let seed := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels []
    have together (u : List Junction) (eq : u = w)
        (out : ∃ order : TunnelWallOrder first u.get, order.TerminalPageExposed) :
        ∃ order : TunnelWallOrder first w.get, order.TerminalPageExposed :=
      eq ▸ out
    exact together (seed ++ valleyLabels right)
      (by simp only [seed,w,valleyLabels,List.map_nil,List.append_nil])
      (exists_layout_append_no_east_with_terminal_page layout (encloses rfl) (noEast right))
  constructor
  · rintro ⟨layout,free⟩
    have fit := left_valley_match_of_long_ray_suffix (middle := middle) (right := right) hasLeft (fun tail length => by
      let longer := right ++ tail
      have nonempty : longer ≠ [] := by
        intro empty
        have size : right.length + tail.length = 0 := by
          simpa only [longer,List.length_append,List.length_nil] using congrArg List.length empty
        omega
      have folded := layout.flatFoldable_append_no_east_of_terminal_page free (noEast tail)
      have read : w ++ valleyLabels tail = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++
          [Junction.west] ++ valleyLabels longer := by simp only [w,longer,valleyLabels,List.map_append,List.append_assoc]
      rw [read] at folded ⊢
      exact solveWordCached_complete_of_valley first left middle longer hasLeft nonempty folded)
    obtain ⟨_,fit⟩ := fit
    obtain ⟨⟨pre,last,read,checked,highest⟩,_⟩ :=
      valley_arrangement_has_diagram_and_stack right hasLeft fit
    exact ⟨pre,last,checked,read,highest⟩
  · rintro ⟨pre,last,checked,read,highest⟩
    apply staticOfMatch
    exact left_valley_match_of_long_ray_suffix hasLeft (fun tail _ => by
      have accepted := solveWordCached_append_rays_of_highest_finish checked highest tail
      rwa [read] at accepted)

/-- For a two-turn valley, exposing the terminal walls on the next
folded side is equivalent to a checked drawing with a clear endpoint. -/
theorem valley_terminal_exposure_iff_clear_finish (first : Bool)
    (left middle right : List Ray) (hasLeft : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) ↔
      ∃ (pre : List Run) (last : Run),
        check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false := by
  intro w
  refine (valley_terminal_exposure_iff_highest_finish first left middle right hasLeft).trans ?_
  constructor
  · rintro ⟨pre,last,checked,reads,highest⟩
    exact ⟨pre,last,checked,reads,fun s mem above => ((highest s mem).not_gt above).elim⟩
  · rintro ⟨pre,last,checked,reads,clear⟩
    obtain ⟨_,fit⟩ := left_match_of_clear_valley_finish checked reads hasLeft clear
    obtain ⟨⟨before,ending,read,valid,highest⟩,_⟩ :=
      valley_arrangement_has_diagram_and_stack right hasLeft fit
    exact ⟨before,ending,valid,read,highest⟩

/-- Before a west turn has been added, the same anchored match
characterizes exposure and a clear finish for a single east turn. -/
theorem one_east_terminal_exposure_iff_clear_finish (first : Bool)
    (left middle : List Ray) (hasLeft : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) ↔
      ∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false := by
  intro w
  have fromFit (fit : ∃ v, Arrangable 0 v left.reverse middle) :
      (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) ∧
        (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false) := by
    obtain ⟨_,fit⟩ := fit
    obtain ⟨⟨pre,last,reads,valid,highest⟩,stack⟩ := valley_arrangement_has_diagram_and_stack [] hasLeft fit
    obtain ⟨layout,encloses⟩ := stack first
    have terminal : (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels []) =
        w ++ [Junction.west] := by simp [w, valleyLabels]
    have exposed : ∃ result : TunnelWallOrder first w.get, result.TerminalPageExposed := by
      have insert (u : List Junction) (eq : u = w ++ [Junction.west]) (layout : TunnelWallOrder first u.get)
          (encloses : ∀ i ≠ Fin.last u.length,
            InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last u.length))) :
          ∃ result : TunnelWallOrder first w.get, result.TerminalPageExposed := by
        subst u
        apply layout.exists_prefix_with_terminal_page (v := []) (j := Junction.west)
        intro q bound
        have final : (Fin.last (w ++ [Junction.west]).length) =
            (⟨w.length + 1, by simp⟩ : Fin ((w ++ [Junction.west]).length + 1)) :=
          Fin.ext (by simp)
        rw [← final]
        exact encloses q (fun atLast => by
          have pos := congrArg Fin.val atLast
          simp at pos
          omega)
      exact insert _ terminal layout (encloses rfl)
    exact ⟨exposed, (exists_check_highest_finish_west_iff w).mp ⟨pre,last,valid,reads.trans terminal,highest⟩⟩
  constructor
  · rintro ⟨layout,free⟩
    apply (fromFit ?_).2
    apply left_valley_match_of_long_ray_suffix (right := []) hasLeft
    intro tail length
    have hasTail : tail ≠ [] := by rintro rfl; simp at length
    have noEast : Junction.east ∉ Junction.west :: valleyLabels tail := by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      rintro mem
      obtain ⟨r,_,kind⟩ := List.mem_map.mp mem
      cases r <;> contradiction
    have folded := layout.flatFoldable_append_no_east_of_terminal_page free noEast
    have accepted := solveWordCached_complete_of_valley first left middle tail hasLeft hasTail (by
      change FlatFoldable (Assignment.fromJunctions first ((w ++ [Junction.west]) ++ valleyLabels tail).get)
      rw [List.append_assoc]
      exact folded)
    simpa only [valleyLabels,List.map_nil,List.append_nil] using accepted
  · intro clear
    apply (fromFit ?_).1
    obtain ⟨pre,last,valid,reads,highest⟩ := (exists_check_highest_finish_west_iff w).mpr clear
    exact left_valley_match_of_long_ray_suffix (right := []) hasLeft (fun tail _ => by
      have accepted := solveWordCached_append_rays_of_highest_finish valid highest tail
      simpa only [reads,w,valleyLabels,List.map_nil,List.append_nil] using accepted)

/-- Exposure of the terminal walls of a valley allows its
last run to end beyond the preceding runs. -/
theorem valley_extreme_finish_of_terminal_exposure (first : Bool)
    (left middle right : List Ray) (hasLeft : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
      ∃ (pre : List Run) (last : Run),
        check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left := by
  intro w exposed
  obtain ⟨pre,last,valid,read,clear⟩ :=
    (valley_terminal_exposure_iff_clear_finish first left middle right hasLeft).mp exposed
  obtain ⟨_,fit⟩ := left_match_of_clear_valley_finish valid read hasLeft clear
  obtain ⟨⟨before,ending,reads,checked,_,extreme⟩,_,_⟩ :=
    valley_arrangement_has_extreme_finishes right hasLeft fit
  exact ⟨before,ending,checked,reads,extreme⟩

/-- Exposure after a single east turn permits an extreme finish even
when the last run lies below the first. -/
theorem one_east_extreme_finish_of_terminal_exposure (first : Bool)
    (left middle : List Ray) (hasLeft : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
      ∃ (pre : List Run) (last : Run),
        check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left := by
  intro w exposed
  have clear := (one_east_terminal_exposure_iff_clear_finish first left middle hasLeft).mp exposed
  obtain ⟨pre,last,valid,reads,highest⟩ := (exists_check_highest_finish_west_iff w).mpr clear
  have read : word (pre ++ [last]) =
      valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels [] := by
    simpa only [w,valleyLabels,List.map_nil,List.append_nil] using reads
  obtain ⟨_,fit⟩ := left_match_of_clear_valley_finish valid read hasLeft
    (fun s mem above => ((highest s mem).not_gt above).elim)
  obtain ⟨_,⟨before,ending,reads,checked,extreme⟩,_⟩ :=
    valley_arrangement_has_extreme_finishes [] hasLeft fit
  exact ⟨before,ending,checked,reads,extreme⟩

/-- Two ray-bounded valleys on either side of an enclosing peak
supply checked factors with highest final runs. -/
theorem highest_finishes_of_enclosing_valleys (first : Bool)
    (outerLeft floorLeft innerLeft outerRight floorRight innerRight : List Ray)
    (hasLeft : outerLeft ≠ []) (hasRight : outerRight ≠ []) :
    let u := valleyLabels outerLeft ++ [Junction.east] ++ valleyLabels floorLeft ++ [Junction.west] ++ valleyLabels innerLeft
    let v := valleyLabels outerRight ++ [Junction.east] ++ valleyLabels floorRight ++ [Junction.west] ++ valleyLabels innerRight
    let w := u ++ Junction.west :: Junction.east :: reverseWord v
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q ≠ (⟨u.length + 1, by simp only [w, List.length_append, List.length_cons]; omega⟩ : Fin (w.length + 1)),
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp only [w, List.length_append, List.length_cons]; omega⟩)) →
      (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧ word (pre ++ [last]) = u ∧
        ∀ s ∈ pre, s.height < last.height) ∧
      (∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧ word (pre ++ [last]) = v ∧
        ∀ s ∈ pre, s.height < last.height) := by
  intro u v w layout encloses
  obtain ⟨left, phase, right⟩ := TunnelWallOrder.exists_exposed_prefixes_of_enclosing_peak (u := u) (v := v) layout encloses
  exact ⟨(valley_terminal_exposure_iff_highest_finish first outerLeft floorLeft innerLeft hasLeft).mp left,
    (valley_terminal_exposure_iff_highest_finish phase outerRight floorRight innerRight hasRight).mp right⟩

/-- In particular, a shared run longer than both valley floors forces
both outside anchors, with no restriction on the compass ray labels. -/
theorem solveWordCached_iff_flatFoldable_of_long_shared_run (first : Bool)
    (left leftMiddle right rightMiddle middle : List Ray)
    (hasLeft : left ≠ []) (hasRight : right ≠ [])
    (longLeft : leftMiddle.length < middle.length) (longRight : rightMiddle.length < middle.length) :
    let u := valleyLabels left ++ [Junction.east] ++ valleyLabels leftMiddle ++ [Junction.west]
    let v := valleyLabels right ++ [Junction.east] ++ valleyLabels rightMiddle ++ [Junction.west]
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
