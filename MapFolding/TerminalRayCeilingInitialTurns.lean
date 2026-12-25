import MapFolding.TerminalRayCeilingUncoveredTurns

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- An uncovered initial gap with aligned span endpoints and exposed
attaching walls. -/
structure UncoveredInitialGapWithEndpointSpan {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Prop where
  positive : 0 < word.length
  uncovered : ¬ GapCovered x height (0 : Gap word)
  leftEdge : (gapSegment order injective (0 : Gap word)).spanLeft = x (gapLeft word 0)
  rightEdge : (gapSegment order injective (0 : Gap word)).spanRight = x (gapRight word 0)
  attached : ∀ p q : Gap word, p.val = 1 →
    (gapSegment order injective p).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    AttachingGapCanBeExposed order injective p (gapSegment order injective q) 0

/-- The initial ceiling and its attaching gap bound the only lower
component of a covered ceiling. -/
structure CoveredInitialTurnWithOneChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Prop where
  positive : 0 < word.length
  covered : GapCovered x height (0 : Gap word)
  attached : ∀ p : Gap word, p.val = 1 →
    (gapSegment order injective p).height < (gapSegment order injective (0 : Gap word)).height ∧
    ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective (0 : Gap word)) →
      (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
      (gapSegment order injective q).Within (gapSegment order injective p)

theorem TerminalRayCeilingInternal.no_visible_ray_of_single_lower_component
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {p g : Gap word}
    (pLow : (gapSegment order injective p).height < (gapSegment order injective g).height)
    (below : ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      (gapSegment order injective q).height < (gapSegment order injective g).height →
      (gapSegment order injective q).Within (gapSegment order injective p)) :
    ∀ j, ¬ VisibleToGap x height j g := by
  intro j visible
  obtain ⟨lRun,rRun⟩ := adjacent_ray_runs j visible.1
  have lowLeft : (gapSegment order injective (leftTunnelColumn word j)).height <
      (gapSegment order injective g).height := by
    simpa only [Segment.height,gapSegment_height,lRun] using visible.2.2.1
  have lowRight : (gapSegment order injective (rightTunnelColumn word j)).height <
      (gapSegment order injective g).height := by
    simpa only [Segment.height,gapSegment_height,rRun] using visible.2.2.1
  obtain ⟨left,right,separated⟩ := visible_ceiling_joins_lower_components order injective checked visible
  have path := ConnectedBelow.trans (below _ left lowLeft) (below _ right lowRight).symm
  exact separated (path.mono (Nat.le_pred_of_lt pLow))

/-- A covered initial turn whose attaching gap can be exposed. -/
structure CoveredInitialTurnWithExposedChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  covered : GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  isTurn : (word.get turn).switchWalls = false
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    AttachingGapCanBeExposed order injective turn.succ (gapSegment order injective q) 0

/-- The initial attaching gap may use inherited overlap comparisons
with the exterior ports on its folded side. -/
def CoveredInitialTurnWithExposedChild.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : CoveredInitialTurnWithExposedChild order injective) (blocks : Blocks first x) : Prop :=
  ∀ q : Gap word,
    (gapSegment order injective shape.turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective shape.turn.succ = gapSegment order injective q ∨
      ∀ (k : Fin word.length) (p : Gap word),
        blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
        (gapSegment order injective p).Within (gapSegment order injective q) →
        k.val % 2 = 0 → p ≠ shape.turn.succ →
        GapOverlap x p shape.turn.succ ∧ height (gapRun word p) < height (gapRun word shape.turn.succ)

/-- A covered initial turn at a child root. -/
structure CoveredInitialTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  covered : GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  isTurn : (word.get turn).switchWalls = false
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective turn.succ = gapSegment order injective q

/-- An uncovered initial turn whose attaching gap is the root of
its lower component. -/
structure UncoveredInitialTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  head : Run
  tail : List Run
  drawing : drawWord x height = head :: tail
  unmarked : head.marks = []
  uncovered : ¬ GapCovered x height (0 : Gap word)
  turn : Fin word.length
  atStart : turn.castSucc = 0
  below : (gapSegment order injective turn.succ).height < (gapSegment order injective (0 : Gap word)).height
  inside : (gapSegment order injective turn.succ).Within (gapSegment order injective (0 : Gap word))
  attaches : ∀ q : Gap word,
    (gapSegment order injective turn.succ).Within (gapSegment order injective q) →
    (gapSegment order injective q).height < (gapSegment order injective (0 : Gap word)).height →
    gapSegment order injective turn.succ = gapSegment order injective q

set_option maxHeartbeats 1300000 in
/-- Transfer the order of an initial ceiling from the corresponding final ceiling. -/
private theorem Blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (shape : head.marks ≠ [] ∨ UncoveredInitialGapWithEndpointSpan order injective ∨
      CoveredInitialTurnWithOneChild order injective ∨
      (∃ shape : CoveredInitialTurnWithExposedChild order injective, shape.PortsCompatible blocks) ∨
      Nonempty (UncoveredInitialTurnAtChildRoot order injective))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,last,bound,mirror,xs,hs,ord,inj,e,points,valid,output,read,marks,idx,pointData,gapData⟩ :=
    exists_indexed_reversal_geometry order injective checked drawing
  let short := RayDiagram.word (pre ++ [last])
  let seg := gapSegment order injective
  let rev := gapSegment ord inj
  let phase := tunnelPhase first word.get (Fin.last word.length)
  have length : short.length = word.length := by
    rw [show short = reverseWord word from read,reverseWord_length]
  have eEq (q : Gap word) : e q = reverseIndex (congrArg (·+1) length) q := by
    apply Fin.ext
    rw [idx,reverseIndex_val]
    omega
  let rj (j : Fin word.length) := reverseIndex length j
  have letters (j : Fin word.length) : short.get (rj j) = (word.get j).reverseTurn := by
    let k := (rj j).val
    have kj : k = word.length - (j.val + 1) := reverseIndex_val length j
    have bound : k < word.length := (rj j).isLt.trans_eq length
    have reverseRead : short[k]? = some ((word.get j).reverseTurn) := by
      rw [show short = reverseWord word from read,reverseWord,List.getElem?_map,List.getElem?_reverse bound,kj]
      have jEq : word.length - 1 - (word.length - (j.val + 1)) = j.val := by have := j.isLt; omega
      rw [jEq,List.getElem?_eq_getElem j.isLt]
      rfl
    exact Option.some.inj ((List.getElem?_eq_getElem (rj j).isLt).symm.trans reverseRead)
  have leftCut (j : Fin word.length) : e j.castSucc = (rj j).succ :=
    (eEq _).trans (reverseIndex_castSucc length j)
  have rightCut (j : Fin word.length) : e j.succ = (rj j).castSucc :=
    (eEq _).trans (reverseIndex_succ length j)
  have atEnd : e 0 = Fin.last short.length := Fin.ext ((idx 0).trans (Nat.sub_zero _ |>.trans length.symm))
  obtain ⟨_,_,spanLeft,spanRight,geometry⟩ := reversed_gap_span_parity (order := order) (ord := ord) (injective := injective)
    (inj := inj) 0 e points bound mirror pointData gapData
  have atStations : ∀ {s t}, IsStation short s → xs s = xs t → s = t :=
    drawWord_stations_separate_of_check ord valid
  obtain ⟨small,shortTop⟩ := exists_blocks phase ord inj atStations valid
  let b := small.index (e 0)
  have blockEq (p q : Gap word) : blocks.index p = blocks.index q ↔ small.index (e p) = small.index (e q) := by
    rw [top,shortTop,topComponent_eq_iff_common_container checked,topComponent_eq_iff_common_container valid]
    constructor
    · rintro ⟨s,pIn,qIn⟩
      obtain ⟨v,rfl⟩ := (gapSegment_bijective order injective).2 s
      exact ⟨rev (e v),((geometry p v).2).mpr pIn,((geometry q v).2).mpr qIn⟩
    · rintro ⟨s,pIn,qIn⟩
      obtain ⟨v,rfl⟩ := (gapSegment_bijective ord inj).2 s
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨seg u,((geometry p u).2).mp pIn,((geometry q u).2).mp qIn⟩
  have member (p : Gap word) : p ∈ blocks.columns i ↔ e p ∈ small.columns b := by
    rw [blocks.mem_columns,small.mem_columns,blocks.mem_columns.mp gm]
    exact blockEq 0 p
  have image : (blocks.columns i).map (reverseIndex (congrArg (·+1) length)).toEmbedding = small.columns b := by
    ext q
    obtain ⟨p,rfl⟩ := e.surjective q
    rw [eEq p]
    exact Finset.mem_map' (reverseIndex (congrArg (·+1) length)).toEmbedding |>.trans (eEq p ▸ member p)
  have heightEq (p : Gap word) : hs (gapRun short (e p)) = height (gapRun word p) := by
    simpa only [Segment.height,gapSegment_height] using (gapData p).1
  have rootMem : Fin.last short.length ∈ small.columns b := atEnd ▸ (member 0).mp gm
  have rootMax {q : Gap short} (qm : q ∈ small.columns b) (ne : q ≠ Fin.last short.length) :
      hs (gapRun short q) < hs (gapRun short (Fin.last short.length)) := by
    obtain ⟨p,rfl⟩ := e.surjective q
    rw [← atEnd,heightEq,heightEq]
    exact highest ((member p).mpr qm) (fun eq => ne (eq ▸ atEnd))
  have shortOrders (w : List Junction) (len : w.length < short.length) := smaller w (len.trans_eq length)
  have shortSpans (w : List Junction) (len : w.length < short.length) := smallerParity w (len.trans_eq length)
  obtain ⟨reverseOrder,reverseEncloses,_⟩ : small.HasCheckedComponentOrder ord inj b := by
    by_cases marked : last.marks ≠ []
    · have lastMarks := (List.dropLast_append_getLast marked).symm
      exact small.hasCheckedComponentOrder_of_marked_final_gap atStations valid shortTop output lastMarks
        rootMem (@rootMax) shortOrders shortSpans
    · have unmarked := not_not.mp marked
      have initial := shape.resolve_left (not_not.mpr (marks.mp unmarked))
      have positive : 0 < word.length :=
        initial.elim UncoveredInitialGapWithEndpointSpan.positive (fun rest =>
          rest.elim CoveredInitialTurnWithOneChild.positive (fun anchored => anchored.elim
            (fun ⟨rooted,_⟩ => Nat.zero_lt_of_lt rooted.turn.isLt)
            (fun ⟨rooted⟩ => Nat.zero_lt_of_lt rooted.turn.isLt)))
      have nonempty : pre ≠ [] := by
        intro empty
        subst pre
        have zero : short.length = 0 := by simp [short,RayDiagram.word,unmarked]
        omega
      have shorter : (RayDiagram.word pre).length < short.length := by
        have reads := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) last unmarked
        rw [List.dropLast_append_getLast nonempty] at reads
        change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [last])).length
        rw [reads,List.length_append,List.length_singleton]
        exact Nat.lt_succ_self _
      rcases initial with ⟨_,uncovered,left,right,attach⟩ | covering | available | beforeRay
      · have revUncovered : ¬ GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact fun cov => uncovered ((gapCovered_iff_of_reversal_geometry order injective ord inj
            0 e bound mirror gapData).mp cov)
        have both : (rev (e 0)).spanLeft = (rev (e 0)).left ∧
            (rev (e 0)).spanRight = (rev (e 0)).right := by
          have edges : ((rev (e 0)).left,(rev (e 0)).right) =
              if mirror then (bound-(seg 0).right,bound-(seg 0).left) else ((seg 0).left,(seg 0).right) :=
            (gapData 0).2.2.2
          rw [left,right] at spanLeft spanRight
          cases mirror <;>
            simp only [ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq] at edges spanLeft spanRight
          all_goals exact ⟨spanLeft.trans edges.1.symm,spanRight.trans edges.2.symm⟩
        rw [atEnd] at both
        have attaching (p : Gap short) (lower : LowerComponent (rev (Fin.last short.length)))
            (before : p.val + 1 = short.length) (inside : (rev p).Within lower.val.ofBelowHeight) :
            AttachingGapCanBeExposed ord inj p lower.val.ofBelowHeight (p.val % 2) := by
          obtain ⟨q,rfl⟩ := e.surjective p
          obtain ⟨s,atS⟩ := (gapSegment_bijective ord inj).2 lower.val.ofBelowHeight
          obtain ⟨t,rfl⟩ := e.surjective s
          have qFirst : q.val = 1 := by
            rw [idx,length] at before
            have := q.isLt
            omega
          have under := (geometry q t).2.mp (atS.symm ▸ inside)
          have low : (gapSegment ord inj (e t)).height < (gapSegment ord inj (e 0)).height := by
            rw [atS,atEnd]
            exact (mem_belowHeight.mp lower.val.runMem).2
          rw [(gapData t).1,(gapData 0).1] at low
          rcases attach q t qFirst under low with atRoot | exposed
          · have qt : q = t := gapSegment_injective order injective atRoot
            exact Or.inl (qt.symm ▸ atS)
          · apply Or.inr
            intro j left right sameSide
            obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
            have atL : (rev (e k.castSucc)).Within (gapSegment ord inj (e t)) := by
              rw [leftCut,atS]
              exact right
            have atR : (rev (e k.succ)).Within (gapSegment ord inj (e t)) := by
              rw [rightCut,atS]
              exact left
            have pos := reverseIndex_val length k
            have bound := k.isLt
            have atLast := before.trans length
            change (reverseIndex length k).val % 2 = (e q).val % 2 at sameSide
            apply exposed k ((geometry _ _).2.mp atL) ((geometry _ _).2.mp atR)
            omega
        exact small.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
          atStations valid shortTop output nonempty unmarked rootMem (@rootMax) revUncovered both.1 both.2
          attaching (shortOrders _ shorter) (shortSpans _ shorter)
      · have revCovered : GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact (gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mpr
            covering.covered
        have transport (p : Gap short) (before : p.val + 1 = short.length) :
            (rev p).height < (rev (Fin.last short.length)).height ∧
            ∀ q : Gap short, (rev q).Within (rev (Fin.last short.length)) →
              (rev q).height < (rev (Fin.last short.length)).height → (rev q).Within (rev p) := by
          obtain ⟨q,rfl⟩ := e.surjective p
          have atOne : q.val = 1 := by
            rw [idx,length] at before
            have := q.isLt
            omega
          obtain ⟨low,inside⟩ := covering.attached q atOne
          have level (p : Gap word) : (rev (e p)).height = (seg p).height := (gapData p).1
          rw [← atEnd,level,level]
          refine ⟨low,?_⟩
          intro r under strictly
          obtain ⟨s,rfl⟩ := e.surjective r
          simp only [level] at strictly
          exact (geometry s q).2.mpr (inside s ((geometry s 0).2.mp under) strictly)
        let p : Gap short := ⟨short.length - 1, by have := positive; omega⟩
        have atPrefix : p.val + 1 = short.length := by
          change short.length - 1 + 1 = short.length
          omega
        obtain ⟨oneLow,oneChild⟩ := transport p atPrefix
        have noVisible := no_visible_ray_of_single_lower_component valid oneLow oneChild
        obtain ⟨n,⟨chain⟩⟩ := exists_covered_ceiling_chain ord inj atStations valid revCovered
        have zero : n = 0 := Nat.eq_zero_of_not_pos (fun pos => noVisible _ (chain.ray ⟨0,pos⟩).property)
        subst n
        have columns := small.columns_eq_insert_lowerColumns chain valid shortTop rootMem (@rootMax)
        have revTop := (small.highest_gap_eq_top_root valid shortTop rootMem (@rootMax)).symm ▸
          (topComponent valid (rev (Fin.last short.length))).property
        have span := spanSidesOpposite_of_covered_unmarked_final atStations valid output nonempty unmarked
          revTop revCovered shortSpans
        apply small.hasCheckedComponentOrder_of_covered_final_turn_with_one_child atStations valid shortTop
          output nonempty unmarked chain columns _ (shortOrders _ shorter) span
        intro q before r own ne
        obtain ⟨_,inside⟩ := transport q before
        have retained := (chain.mem_lowerColumns_iff_within valid).mp (chain.mem_lowerColumns.mpr ⟨0,own⟩)
        have within := inside r retained.2 retained.1
        have less := lt_of_le_of_ne within.height_le (fun eq =>
          ne (gapSegment_injective ord inj (within.eq_of_height_eq valid eq)))
        simpa only [rev,Segment.height,gapSegment_height] using less
      · obtain ⟨rooted,fits⟩ := available
        have covered : GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact (gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mpr
            rooted.covered
        let turn := rj rooted.turn
        have final : turn.succ = Fin.last short.length := by
          change (rj rooted.turn).succ = Fin.last short.length
          rw [← leftCut,rooted.atStart,atEnd]
        have isTurn : (short.get turn).switchWalls = false := by
          rw [show turn = rj rooted.turn from rfl,letters,Junction.switchWalls_reverseTurn]
          exact rooted.isTurn
        have under : (rev (e rooted.turn.succ)).Within (rev (Fin.last short.length)) :=
          atEnd ▸ (geometry _ _).2.mpr rooted.inside
        have low : (rev (e rooted.turn.succ)).height < (rev (Fin.last short.length)).height := by
          rw [← atEnd,(gapData _).1,(gapData 0).1]
          exact rooted.below
        obtain ⟨lower,attaches,hit⟩ := Segment.exists_lower_component_of_within valid under
          (fun eq => low.ne (congrArg Segment.height eq))
        have withinRoof : lower.val.ofBelowHeight.Within (rev (Fin.last short.length)) := by
          obtain ⟨s,mem,overlap⟩ := (contact_iff_span_overlap valid lower.val).mpr hit
          exact (connects_to_highest_iff_contact valid).mpr
            ⟨s,mem.symm.mono (Nat.le_pred_of_lt (mem_belowHeight.mp lower.val.runMem).2),overlap⟩
        obtain ⟨q,atQ⟩ := (gapSegment_bijective ord inj).2 lower.val.ofBelowHeight
        obtain ⟨t,rfl⟩ := e.surjective q
        have inChild : (seg rooted.turn.succ).Within (seg t) :=
          (geometry _ _).2.mp (atQ.symm ▸ attaches)
        have below : (seg t).height < (seg 0).height := by
          rw [← (gapData t).1,← (gapData 0).1,atQ,atEnd]
          exact (mem_belowHeight.mp lower.val.runMem).2
        have page (k : Fin word.length) :
            (rj k).val % 2 = turn.val % 2 ↔ k.val % 2 = 0 := by
          have start : rooted.turn.val = 0 := congrArg Fin.val rooted.atStart
          have p := reverseIndex_val length k
          have q := reverseIndex_val length rooted.turn
          have bound := k.isLt
          change (rj k).val % 2 = (rj rooted.turn).val % 2 ↔ _
          change (rj k).val = _ at p
          change (rj rooted.turn).val = _ at q
          omega
        have eqPort : e rooted.turn.succ = turn.castSucc := rightCut rooted.turn
        have rootEq (atRoot : seg rooted.turn.succ = seg t) : rev turn.castSucc = lower.val.ofBelowHeight := by
          rw [← eqPort,gapSegment_injective order injective atRoot]
          exact atQ
        have exposed : AttachingGapCanBeExposed ord inj turn.castSucc lower.val.ofBelowHeight (turn.val % 2) := by
          rcases rooted.attaches t inChild below with atRoot | unused
          · exact Or.inl (rootEq atRoot)
          · right
            intro j left right same
            obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
            rw [← atQ,← leftCut] at right
            rw [← atQ,← rightCut] at left
            exact unused k ((geometry _ _).2.mp right) ((geometry _ _).2.mp left) ((page k).mp same)
        let frame : CoveredFinalTurnWithExposedChild ord inj :=
          ⟨pre,last,output,nonempty,unmarked,covered,turn,final,isTurn,lower,withinRoof,
            eqPort ▸ attaches,exposed⟩
        apply frame.assemble atStations valid shortTop rootMem (@rootMax) _ shortOrders
        rcases fits t inChild below with atRoot | direct
        · exact Or.inl (rootEq atRoot)
        · right
          intro j p cross inc own same ne
          obtain ⟨k,rfl⟩ := (reverseIndex length).surjective j
          obtain ⟨q,rfl⟩ := e.surjective p
          have crossing : blocks.index k.castSucc ≠ blocks.index k.succ := by
            intro eq
            exact cross (by
              rw [← rightCut,← leftCut]
              exact (blockEq _ _).mp eq.symm)
          have incident : GapIncident q k := by
            rcases inc with l | r
            · exact Or.inr (e.injective (l.trans (rightCut k).symm))
            · exact Or.inl (e.injective (r.trans (leftCut k).symm))
          have within : (seg q).Within (seg t) := (geometry q t).2.mp (atQ.symm ▸ own)
          have different : q ≠ rooted.turn.succ := fun eq => ne (eq ▸ eqPort)
          obtain ⟨overlap,levels⟩ := direct k q crossing incident within ((page k).mp same) different
          rw [← eqPort,heightEq,heightEq]
          exact ⟨(geometry _ _).1.mpr overlap,levels⟩
      · obtain ⟨rooted⟩ := beforeRay
        have uncovered : ¬ GapCovered xs hs (Fin.last short.length) := by
          rw [← atEnd]
          exact fun covered => rooted.uncovered
            ((gapCovered_iff_of_reversal_geometry order injective ord inj 0 e bound mirror gapData).mp covered)
        obtain ⟨cut⟩ := small.exists_ceiling_cut_of_uncovered ord rootMem uncovered (fun _ => rootMax)
        have final : (rj rooted.turn).succ = Fin.last short.length := by
          rw [← leftCut,rooted.atStart,atEnd]
        have kind : (word.get rooted.turn).switchWalls = false := by
          cases ray : (word.get rooted.turn).switchWalls
          · rfl
          · have sameRun := ray_same_run rooted.turn ray
            have low := rooted.below
            rw [← rooted.atStart] at low
            simp only [Segment.height,gapSegment_height,← sameRun] at low
            exact (lt_irrefl _ low).elim
        have isTurn : (short.get (rj rooted.turn)).switchWalls = false := by
          rw [letters,Junction.switchWalls_reverseTurn,kind]
        obtain ⟨lower,root,inside⟩ := reversed_lower_component_at_root valid e atEnd
          (fun q => (gapData q).1) (fun a b => (geometry a b).2)
          rooted.below rooted.inside rooted.attaches
        rw [rightCut] at root
        let frame : UncoveredFinalTurnWithChild ord inj :=
          ⟨cut,rj rooted.turn,final,isTurn,lower,inside,root ▸ Within.refl _⟩
        let shape : FinalTurnWithExposedChildPhase ord inj :=
          ⟨frame,pre,last,output,nonempty,unmarked,Or.inl root⟩
        exact shape.assemble atStations valid shortTop rootMem (@rootMax) (Or.inr root) shortOrders
  obtain ⟨old,coordinates,exposure⟩ := PartialWallOrder.exists_of_reversed_read length letters image reverseOrder.order
  have coord (p : Wall word.length) : old.coord p = reverseOrder.order.coord (p.1,e p.2) := by
    rw [coordinates,eEq p.2]
  let result : blocks.LocalWallOrder height i := ⟨old,by
    intro p q pm qm ov low
    have inside := reverseOrder.contains ((member p).mp pm) ((member q).mp qm) ((geometry p q).1.mpr ov)
      (by rw [heightEq,heightEq]; exact low)
    simpa only [coordinateInterval,coord] using inside,by
    intro j cross p incident pm a
    have cut : small.index (rj j).castSucc ≠ small.index (rj j).succ := by
      intro eq
      apply cross
      apply (blockEq _ _).mpr
      rw [leftCut,rightCut]
      exact eq.symm
    have invIncident : e p = (rj j).castSucc ∨ e p = (rj j).succ := by
      rcases incident with rfl | rfl
      · exact Or.inr (leftCut j)
      · exact Or.inl (rightCut j)
    have wallFree := reverseOrder.exposed cut invIncident ((member p).mp pm) a
    exact exposure j (a,p) (eEq p ▸ wallFree)⟩
  have reversedTop := (small.highest_gap_eq_top_root valid shortTop rootMem (@rootMax)).symm ▸
    (topComponent valid (rev (Fin.last short.length))).property
  have enclosed (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ 0) :
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord 0) := by
    have inside := reverseEncloses ((member p).mp pm) rootMem (fun eq => ne (e.injective (eq.trans atEnd.symm)))
      reversedTop
    rw [← atEnd] at inside
    change InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord 0)
    simpa only [coordinateInterval,coord] using inside
  have span := spanSidesOpposite_of_check order injective checked (0 : Gap word)
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result enclosed
  intro j k cj ck entering exiting same
  have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) cj).1 entering
  have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) ck).2 exiting
  have parity := span (markerPoint j) (markerPoint k) lo.symm hi.symm
  change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at parity
  exact parity (by omega)

/-- A marked initial gap inherits the order of the reversed final gap. -/
theorem Blocks.hasCheckedComponentOrder_of_marked_initial_gap
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {head : Run} {tail : List Run} (drawing : drawWord x height = head :: tail)
    (marked : head.marks ≠ []) (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inl marked) smaller smallerParity

theorem UncoveredInitialGapWithEndpointSpan.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredInitialGapWithEndpointSpan order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inl shape)) smaller smallerParity

theorem CoveredInitialTurnWithOneChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnWithOneChild order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inr (Or.inl shape))) smaller smallerParity

theorem CoveredInitialTurnWithExposedChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnWithExposedChild order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (fits : shape.PortsCompatible blocks)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have nonempty : drawWord x height ≠ [] := by
    intro empty
    simp [empty,check,simpleCenterline] at checked
  obtain ⟨head,tail,drawing⟩ := List.exists_cons_of_ne_nil nonempty
  exact blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top drawing gm highest
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨shape,fits⟩)))) smaller smallerParity

theorem CoveredInitialTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredInitialTurnAtChildRoot order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let exposed : CoveredInitialTurnWithExposedChild order injective :=
    ⟨shape.covered,shape.turn,shape.atStart,shape.isTurn,shape.below,shape.inside,
      fun q own low => Or.inl (shape.attaches q own low)⟩
  exact exposed.assemble checked top gm highest
    (fun q own low => Or.inl (shape.attaches q own low)) smaller smallerParity

/-- Reverse the word to assemble an uncovered initial turn at its
child root. -/
theorem UncoveredInitialTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredInitialTurnAtChildRoot order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_initial_gap_from_reversal checked top shape.drawing gm (@highest)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨shape⟩)))) smaller smallerParity

/-- Reverse the word to assemble an uncovered initial turn at a ray-visible
child root. -/
theorem InitialTurnBeforeRay.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnBeforeRay order injective)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : (0 : Gap word) ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ 0 → height (gapRun word p) < height (gapRun word 0))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let rooted : UncoveredInitialTurnAtChildRoot order injective :=
    ⟨shape.head,shape.tail,shape.drawing,shape.unmarked,shape.uncovered,shape.turn,
      shape.atStart,shape.below,shape.inside,shape.attaches⟩
  exact rooted.assemble checked top gm (@highest) smaller smallerParity

/-- A covered gap after a marker of a maximal final run can use the
orders of the shorter prefix. Its incident cuts are rays and the
incoming turn to the final run attaches to a different component. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_later_gap_on_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawing : drawWord x height = pre ++ [r]) (nonempty : pre ≠ [])
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (covered : GapCovered x height g)
    (gm : g ∈ blocks.columns i)
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (atRun : (gapSegment order injective g).run = r)
    (late : (RayDiagram.word pre).length + 1 < g.val)
    (smaller : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (pre ++ [r])
  let seg := gapSegment order injective
  have whole : check (pre ++ [r]) = true := drawing ▸ checked
  have transported (p : Gap word) : cast (congrArg Segment drawing) (seg p) = Segment.ofColumn whole p := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawing p]
    congr 1
  have runCast {source target : List Run} (eq : source = target) (s : Segment source) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have run : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run (transported g)).symm.trans ((runCast drawing (seg g)).trans atRun)
  have roofTop : (seg g).IsTop := by
    have preserves {src dst : List Run} (eq : src = dst) (s : Segment src) :
        (cast (congrArg Segment eq) s).IsTop ↔ s.IsTop := by cases eq; rfl
    apply (preserves drawing _).mp
    exact maximal _ ((runCast drawing (seg g)).trans atRun)
  have highest {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have contains := within_topComponent checked (seg p)
    have roof : topComponent checked (seg g) = ⟨seg g,roofTop⟩ :=
      topComponent_eq_of_within checked (Within.refl _)
    rw [same,roof] at contains
    have low := lt_of_le_of_ne contains.height_le
      (fun eq => ne (gapSegment_injective order injective (contains.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using low
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm highest
  let firstCut : Fin word.length := ⟨(RayDiagram.word pre).length, by
    change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length
    have := g.isLt
    omega⟩
  have firstRun := (Segment.ofColumn_first_of_final_run nonempty whole firstCut.succ rfl).1
  have runFirst : (seg firstCut.succ).height = (seg g).height := by
    change (seg firstCut.succ).run.height = (seg g).run.height
    rw [atRun, ← runCast drawing (seg firstCut.succ), transported, firstRun]
  have noAttaching (t : Fin (m + 1)) (p : Gap word) (own : chain.Owns t p)
      (before : p.val = (RayDiagram.word pre).length) : False := by
    have eq : p = firstCut.castSucc := Fin.ext before
    subst p
    have pm := chain.mem_lowerColumns.mpr ⟨t,own⟩
    have inBlock : firstCut.castSucc ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem pm
    have low := ((chain.mem_lowerColumns_iff_within checked).mp pm).1
    have turn : (word.get firstCut).switchWalls = false := by
      apply Bool.eq_false_iff.mpr
      intro ray
      have equal := congrArg height (ray_same_run firstCut ray)
      have same : (seg firstCut.castSucc).height = (seg firstCut.succ).height := by
        simpa only [seg,Segment.height,gapSegment_height] using equal
      exact low.ne (same.trans runFirst)
    have atBlock := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turn)
    have other := blocks.mem_columns.mpr ((blocks.mem_columns.mp inBlock).trans atBlock)
    have distinct : firstCut.succ ≠ g := fun h => late.ne (congrArg Fin.val h)
    have lt := highest other distinct
    exact lt.ne (by simpa only [seg,Segment.height,gapSegment_height] using runFirst)
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run (first := first) stations checked drawing whole nonempty
    run maximal opposite (fun t p own before => (noAttaching t p own before).elim) smaller
  have read := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [List.dropLast_append_getLast nonempty] at read
  have rays (j : Fin word.length) (after : (RayDiagram.word pre).length < j.val) :
      (word.get j).switchWalls = true := by
    have enough : (RayDiagram.word pre ++ [if r.height < (pre.getLast nonempty).height then
      Junction.east else .west]).length ≤ j.val := by simp; omega
    have mem := (List.getElem?_eq_getElem j.isLt).symm
    change some (word.get j) = word[j.val]? at mem
    have item := congrArg (fun w : List Junction => w[j.val]?) read
    change word[j.val]? = _ at item
    rw [List.getElem?_append_right enough,List.getElem?_map] at item
    obtain ⟨mark,_,eq⟩ := Option.map_eq_some_iff.mp (item.symm.trans mem.symm)
    rw [← eq]
    split <;> rfl
  have noCut (j : Fin word.length) : ¬ IncidentCut chain.lowerColumns g j := by
    rintro (⟨atG,pm⟩ | ⟨atG,pm⟩)
    · have eq : j.val = g.val := congrArg Fin.val atG
      have equal := congrArg height (ray_same_run j (rays j (by omega)))
      rw [atG] at equal
      exact ((chain.mem_lowerColumns_iff_within checked).mp pm).1.ne
        (by simpa only [Segment.height,gapSegment_height] using equal.symm)
    · have eq : j.val + 1 = g.val := congrArg Fin.val atG
      have equal := congrArg height (ray_same_run j (rays j (by omega)))
      rw [atG] at equal
      exact ((chain.mem_lowerColumns_iff_within checked).mp pm).1.ne
        (by simpa only [Segment.height,gapSegment_height] using equal)
  obtain ⟨result,enclosed,exterior⟩ :=
    blocks.exists_local_order_of_covered_ceiling_with_span_parity chain stations checked covered
      top columns noCut parity children
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)) exterior

/-- A covered gap on the final run, strictly after its entering turn
and first marker, with every gap of that run maximal. -/
structure CoveredLaterGapOnMaximalFinalRun
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximal : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective g).run = last
  later : (RayDiagram.word prefixRuns).length + 1 < g.val
  covered : GapCovered x height g

theorem CoveredLaterGapOnMaximalFinalRun.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word}
    (shape : CoveredLaterGapOnMaximalFinalRun order injective g)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,last,drawing,nonempty,maximal,atRun,late,covered⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing)
  subst word
  obtain ⟨_,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  apply blocks.hasCheckedComponentOrder_of_covered_later_gap_on_maximal_final_run stations checked top
    drawing nonempty chain covered gm maximal atRun late
  apply smaller
  have split := word_snoc_run pre.dropLast (pre.getLast nonempty) last
  rw [List.dropLast_append_getLast nonempty] at split
  rw [split]
  simp

/-- A covered gap spanning its component, with no internal rays
within any of its lower children. -/
structure SpanningCoveredCeilingWithTurnChildren
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) : Prop where
  covered : GapCovered x height g
  spans : x (gapLeft word g) = (gapSegment order injective g).spanLeft ∧
    x (gapRight word g) = (gapSegment order injective g).spanRight
  children : ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m),
    ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false


end MapFolding.ComponentAssembly
