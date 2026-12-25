import MapFolding.ValleyThirdTurn
import MapFolding.CoveredCeilingTwoLevels
import MapFolding.SuffixWallOrder
import MapFolding.CeilingCutPorts

/-! A balanced floor suffix folds by ordering the covered central run,
then extending its exposed floor wall through the preceding junctions. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting RayMatching
  StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m start n : Nat}

private theorem four_run_gap_height (order : WordDrawingOrder x height)
    {a b c d : Run} (drawn : drawWord x height = [a,b,c,d]) (p : Gap word) :
    height (gapRun word p) =
      if p.val ≤ a.marks.length then a.height
      else if p.val ≤ a.marks.length + b.marks.length + 1 then b.height
      else if p.val ≤ a.marks.length + b.marks.length + c.marks.length + 2 then c.height
      else d.height := by
  have data := congrArg (List.map (Prod.fst : Nat × Nat × Nat → Nat)) (drawWord_traversalData order)
  have block (r : Run) :
      ((r.points.zip r.points.tail).map (r.height, ·)).map (Prod.fst : Nat × Nat × Nat → Nat) =
        List.replicate (r.marks.length+1) r.height := by
    rw [List.map_map]
    change List.map (Function.const (Nat × Nat) r.height) _ = _
    rw [List.map_const]
    simp [Run.points,List.length_zip]
  rw [drawn] at data
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,block,List.map_map,
    Function.comp_def] at data
  have read := congrArg (fun xs : List Nat => xs[p.val]?) data
  have index : p.val < (List.finRange (word.length+1)).length := by simpa using p.isLt
  have atP : (List.finRange (word.length+1))[p.val] = p := Fin.ext (by simp)
  simp only [List.getElem?_map,List.getElem?_eq_getElem index,Option.map_some,atP] at read
  by_cases inA : p.val ≤ a.marks.length
  · have mid : p.val < (List.replicate (a.marks.length+1) a.height).length := by simp; omega
    rw [List.getElem?_append_left mid,List.getElem?_eq_getElem mid,List.getElem_replicate] at read
    simpa [inA] using read.symm
  have pastA : (List.replicate (a.marks.length+1) a.height).length ≤ p.val := by simp; omega
  rw [List.getElem?_append_right pastA] at read
  simp only [List.length_replicate] at read
  by_cases inB : p.val ≤ a.marks.length+b.marks.length+1
  · have mid : p.val-(a.marks.length+1) < (List.replicate (b.marks.length+1) b.height).length := by simp; omega
    rw [List.getElem?_append_left mid,List.getElem?_eq_getElem mid,List.getElem_replicate] at read
    simpa [inA,inB] using read.symm
  have pastB : (List.replicate (b.marks.length+1) b.height).length ≤ p.val-(a.marks.length+1) := by simp; omega
  rw [List.getElem?_append_right pastB] at read
  simp only [List.length_replicate] at read
  by_cases inC : p.val ≤ a.marks.length+b.marks.length+c.marks.length+2
  · have mid : p.val-(a.marks.length+1)-(b.marks.length+1) <
        (List.replicate (c.marks.length+1) c.height).length := by simp; omega
    rw [List.getElem?_append_left mid,List.getElem?_eq_getElem mid,List.getElem_replicate] at read
    simpa [inA,inB,inC] using read.symm
  have pastC : (List.replicate (c.marks.length+1) c.height).length ≤
      p.val-(a.marks.length+1)-(b.marks.length+1) := by simp; omega
  rw [List.getElem?_append_right pastC] at read
  simp only [List.length_replicate,List.getElem?_replicate] at read
  split at read
  · simpa [inA,inB,inC] using read.symm
  · contradiction

private theorem last_run_shape (order : WordDrawingOrder x height)
    {a b c d : Run} (drawn : drawWord x height = [a,b,c,d])
    (joins : c.finish = d.start)
    {first last : Mark} (firstMark : d.marks.head? = some first)
    (lastMark : d.marks.getLast? = some last)
    (nearFirst : first.1 + 1 = d.start) (nearLast : d.finish + 1 = last.1)
    (heights : a.height = 3 ∧ b.height = 0 ∧ c.height = 2 ∧ d.height = 1)
    (q : Gap word) (atD : height (gapRun word q) = 1) :
    ((q.val = a.marks.length+b.marks.length+c.marks.length+3 ∨ q.val = word.length) →
      x (gapRight word q) = x (gapLeft word q)+1) ∧
    (x (gapRight word q) = x (gapLeft word q)+1 ∨
      ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
        height (gapRun word j.castSucc) = 1 ∧ height (gapRun word k.castSucc) = 1 ∧
        x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k)) := by
  let offset := a.marks.length+b.marks.length+c.marks.length+3
  have readWord := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  have size : word.length = offset+d.marks.length := by
    rw [readWord]
    simp [RayDiagram.word,offset]
    omega
  have lower : offset ≤ q.val := by
    have atQ := four_run_gap_height order drawn q
    simp only [heights.1,heights.2.1,heights.2.2.1,heights.2.2.2] at atQ
    rw [atD] at atQ
    dsimp [offset]
    split at atQ <;> (try split at atQ) <;> (try split at atQ) <;> omega
  have wordRay (j : Fin word.length) (late : offset ≤ j.val) : (word.get j).switchWalls = true := by
    change word[j.val].switchWalls = true
    have subset : word[j.val] ∈ ((RayDiagram.word [a,b,c,d]).drop offset) := by
      rw [← readWord]
      have bound : j.val-offset < (word.drop offset).length := by
        rw [List.length_drop]
        have := j.isLt
        omega
      have mem := List.getElem_mem (l := word.drop offset) bound
      simp only [List.getElem_drop,Nat.add_sub_of_le late] at mem
      exact mem
    have drop : (RayDiagram.word [a,b,c,d]).drop offset = d.marks.map
        (fun m => if m.2 = .north then Junction.north else .south) := by
      let front := a.marks.map (fun m : Mark => if m.2 = .north then Junction.north else .south) ++
        [if a.height > b.height then Junction.east else .west] ++
        b.marks.map (fun m : Mark => if m.2 = .north then Junction.north else .south) ++
        [if b.height > c.height then Junction.east else .west] ++
        c.marks.map (fun m : Mark => if m.2 = .north then Junction.north else .south) ++
        [if c.height > d.height then Junction.east else .west]
      have frontLen : front.length = offset := by simp [front,offset]; omega
      rw [← frontLen]
      simpa [RayDiagram.word,front,List.append_assoc] using (List.drop_left (l₁ := front) (l₂ := d.marks.map (fun m => if m.2 = .north then Junction.north else .south)))
    rw [drop] at subset
    obtain ⟨mark,_,eq⟩ := List.mem_map.mp subset
    rw [← eq]
    cases mark.2 <;> rfl
  have heightRay (j : Fin word.length) (late : offset ≤ j.val) :
      height (gapRun word j.castSucc) = 1 := by
    have h := four_run_gap_height order drawn j.castSucc
    change offset ≤ j.castSucc.val at late
    dsimp [offset] at late
    rw [h]
    change (if j.val ≤ _ then _ else if j.val ≤ _ then _ else if j.val ≤ _ then _ else _) = _
    simp [heights.2.2.2,show ¬ j.val ≤ a.marks.length by omega,
      show ¬ j.val ≤ a.marks.length+b.marks.length+1 by omega,
      show ¬ j.val ≤ a.marks.length+b.marks.length+c.marks.length+2 by omega]
  let coords := (a.marks.map Prod.fst ++ [a.finish] ++ b.marks.map Prod.fst ++ [b.finish] ++ c.marks.map Prod.fst ++ [c.finish])
  have coordsLen : coords.length = offset := by simp [coords,offset]; omega
  have readX (j : Fin word.length) : (coords ++ d.marks.map Prod.fst)[j.val]? = some (x (markerPoint j)) := by
    have all := (junctionAbscissas_drawWord x height).symm
    rw [drawn] at all
    have point := congrArg (fun xs : List Nat => xs[j.val]?) all
    have eq : (List.finRange word.length)[j.val] = j := Fin.ext (by simp)
    simp [eq,junctionAbscissas,List.append_assoc,Function.comp_def] at point
    simpa [coords,List.append_assoc] using point.symm
  have finalPoint : x (Fin.last (word.length+1)) = d.finish := by
    have ends := congrArg List.getLast? (drawWord_stations x height)
    rw [drawn] at ends
    have lastStation : (stationIndices word).getLast? = some (Fin.last (word.length+1)) := by
      rw [stationIndices,← List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [List.getLast?_map,lastStation] at ends
    simpa [stationAbscissas] using ends.symm
  have dNonempty : 0 < d.marks.length := by
    apply List.length_pos_iff.mpr
    intro nil
    rw [nil] at firstMark
    contradiction
  have gapWidth {p : Gap word} {left right : Nat} (a : x p.castSucc = right)
      (b : x p.succ = left) (ordered : left < right) :
      x (gapLeft word p) = left ∧ x (gapRight word p) = right := by
    have width := order.gaps p
    cases dir : goingRight word p.val
    · simpa [gapLeft,gapRight,dir] using And.intro b a
    · simp [gapLeft,gapRight,dir,a,b] at width
      exact (ordered.not_gt width).elim
  by_cases atStart : q.val = offset
  · suffices unit : x (gapRight word q) = x (gapLeft word q)+1 from ⟨fun _ => unit,Or.inl unit⟩
    let k : Fin word.length := ⟨offset-1,by omega⟩
    let j : Fin word.length := ⟨offset,by omega⟩
    have atK : markerPoint k = q.castSucc := Fin.ext (by change offset-1+1 = q.val; omega)
    have atJ : markerPoint j = q.succ := Fin.ext (by change offset+1 = q.val+1; omega)
    have xK := readX k
    change (coords ++ d.marks.map Prod.fst)[offset-1]? = _ at xK
    have cap : offset-1 < coords.length := by omega
    rw [List.getElem?_append_left cap] at xK
    have lastCoord : coords[offset-1]? = some c.finish := by
      rw [← coordsLen, ← List.getLast?_eq_getElem?]
      have append : coords = (a.marks.map Prod.fst ++ [a.finish] ++ b.marks.map Prod.fst ++ [b.finish] ++ c.marks.map Prod.fst) ++ [c.finish] := by
        simp [coords,List.append_assoc]
      rw [append,List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [lastCoord,atK,joins,Option.some.injEq] at xK
    have xJ := readX j
    change (coords ++ d.marks.map Prod.fst)[offset]? = _ at xJ
    rw [List.getElem?_append_right (by omega : coords.length ≤ offset),coordsLen,Nat.sub_self,
      List.getElem?_map,← List.head?_eq_getElem?,firstMark,Option.map_some,atJ,Option.some.injEq] at xJ
    obtain ⟨l,r⟩ := gapWidth xK.symm xJ.symm (by omega)
    exact r.trans (nearFirst.symm.trans (congrArg (·+1) l.symm))
  by_cases atEnd : q.val = word.length
  · suffices unit : x (gapRight word q) = x (gapLeft word q)+1 from ⟨fun _ => unit,Or.inl unit⟩
    let k : Fin word.length := ⟨q.val-1,by omega⟩
    have atK : markerPoint k = q.castSucc := Fin.ext (by change q.val-1+1 = q.val; omega)
    have endAt : q.succ = Fin.last (word.length+1) := Fin.ext (by simp [atEnd])
    have xK := readX k
    change (coords ++ d.marks.map Prod.fst)[q.val-1]? = _ at xK
    rw [List.getElem?_append_right (by omega : coords.length ≤ q.val-1),coordsLen] at xK
    have lastIdx : q.val-1-offset = d.marks.length-1 := by omega
    rw [lastIdx,List.getElem?_map,← List.getLast?_eq_getElem?,lastMark,Option.map_some,atK,Option.some.injEq] at xK
    obtain ⟨l,r⟩ := gapWidth xK.symm ((congrArg x endAt).trans finalPoint) (by omega)
    exact r.trans (nearLast.symm.trans (congrArg (·+1) l.symm))
  refine ⟨fun endAt => endAt.elim (fun eq => (atStart eq).elim) (fun eq => (atEnd eq).elim),Or.inr ?_⟩
  let j : Fin word.length := ⟨q.val-1,by omega⟩
  let k : Fin word.length := ⟨q.val,by omega⟩
  have atJ : markerPoint j = q.castSucc := Fin.ext (by change q.val-1+1 = q.val; omega)
  have atK : markerPoint k = q.succ := rfl
  have lateJ : offset ≤ j.val := by change offset ≤ q.val-1; omega
  have lateK : offset ≤ k.val := lower
  cases dir : goingRight word q.val
  · exact ⟨k,j,wordRay k lateK,wordRay j lateJ,heightRay k lateK,heightRay j lateJ,
      by rw [atK]; simp [gapLeft,dir],by rw [atJ]; simp [gapRight,dir]⟩
  · exact ⟨j,k,wordRay j lateJ,wordRay k lateK,heightRay j lateJ,heightRay k lateK,
      by rw [atJ]; simp [gapLeft,dir],by rw [atK]; simp [gapRight,dir]⟩

private theorem gap_at_unit_in_drawn_run (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {r : Run} (mem : r ∈ drawWord x height)
    {t : Nat} (lo : r.left ≤ t) (hi : t < r.right) :
    ∃ p : Gap word, height (gapRun word p) = r.height ∧
      x (gapLeft word p) ≤ t ∧ t < x (gapRight word p) := by
  obtain ⟨u,v,segment,left,right⟩ := r.segment_covering_unit lo hi
  let s : Segment (drawWord x height) := ⟨r,u,v,mem,segment⟩
  obtain ⟨p,read⟩ := (gapSegment_bijective order injective).surjective s
  exact ⟨p,(gapSegment_height order injective p).symm.trans (congrArg Segment.height read),
    (congrArg Segment.left read).trans_le left,right.trans_eq (congrArg Segment.right read).symm⟩

private theorem gap_covered_by_spanning_run (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {r : Run} (mem : r ∈ drawWord x height)
    {q : Gap word} (below : r.height < height (gapRun word q))
    (span : r.left ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ r.right) :
    GapCovered x height q ∧ ∃ p : Gap word, height (gapRun word p) = r.height ∧ GapOverlap x p q := by
  have before := drawWord_run_span_of_gaps order.gaps mem
  obtain ⟨p,atP,pLeft,pRight⟩ := before
  constructor
  · intro t lo hi
    exact ⟨p,atP ▸ below,pLeft.symm ▸ span.1.trans lo,pRight.symm ▸ hi.trans_le span.2⟩
  · let t := x (gapLeft word q)
    have high : t < r.right := (order.gaps q).trans_le span.2
    obtain ⟨j,rank,left,right⟩ := gap_at_unit_in_drawn_run order injective mem span.1 high
    exact ⟨j,rank,left.trans_lt (order.gaps q),right⟩

private theorem ray_of_mark_index {word front suffix : List Junction} {marks : List Mark}
    (shape : word = front ++ marks.map (fun mark => if mark.2 = .north then Junction.north else .south) ++ suffix)
    {j : Fin word.length} (lo : front.length ≤ j.val) (hi : j.val < front.length+marks.length) :
    (word.get j).switchWalls = true := by
  let i := j.val-front.length
  have bound : i < marks.length := by dsimp [i]; omega
  have read : word[j.val]? = some (if marks[i].2 = .north then Junction.north else .south) := by
    rw [congrArg (fun w : List Junction => w[j.val]?) shape, List.append_assoc, List.getElem?_append_right lo]
    change (_ ++ suffix)[i]? = _
    rw [List.getElem?_append_left (by simpa using bound),List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have eq : word.get j = (if marks[i].2 = .north then Junction.north else .south) :=
    Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans read)
  rw [eq]
  cases label : marks[i].2 <;> rfl

/-- If an empty cut through a maximal initial gap leaves all later gaps
on its right under that gap, the right side chain retains precisely the
suffix after it. -/
private theorem exists_suffix_chain_at_initial_gap
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (first : Bool) (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word}
    (cut : CeilingCut x g)
    (upper : ∀ p : Gap word, height (gapRun word p) ≤ height (gapRun word g))
    (below : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) ↔ g.val < p.val)
    (meets : ∀ p : Gap word, g.val < p.val → GapOverlap x p g ∧ cut.left < x (gapLeft word p))
    (nonterminal : g.val < word.length) :
    ∃ (m : Nat) (chain : CeilingSideChain order injective cut false m),
      chain.columns = suffixColumns word.length (g.val+1) := by
  let seg := gapSegment order injective
  have segHeight (p : Gap word) : (seg p).height = height (gapRun word p) := gapSegment_height order injective p
  have topOf (p : Gap word) (highest : height (gapRun word p) = height (gapRun word g)) : (seg p).IsTop := by
    intro q keep
    obtain ⟨i,eq⟩ := (gapSegment_bijective order injective).2 q
    apply keep.eq_of_height_eq checked
    change seg i = q at eq
    have hi := upper i
    rw [← segHeight i,eq,← highest,← segHeight p] at hi
    exact keep.height_le.antisymm hi
  obtain ⟨blocks,blockOf⟩ := exists_blocks first order injective stations checked
  have member : g ∈ blocks.columns (blocks.index g) := blocks.mem_columns.mpr rfl
  have highest (p : Gap word) (mem : p ∈ blocks.columns (blocks.index g)) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    apply lt_of_le_of_ne (upper p)
    intro eq
    have same := (blockOf p g).mp (blocks.mem_columns.mp mem).symm
    have pTop := topOf p eq _ (within_topComponent checked (seg p))
    have gTop := topOf g rfl _ (within_topComponent checked (seg g))
    exact ne ((gapSegment_bijective order injective).1 (pTop.trans ((congrArg Subtype.val same).trans gTop.symm)))
  have present : Nonempty (CeilingSide order injective cut false) := by
    let p : Gap word := ⟨g.val+1,by omega⟩
    have after : g.val < p.val := Nat.lt_succ_self _
    obtain ⟨overlap,right⟩ := meets p after
    have lower : (seg p).height < (seg g).height := by
      rw [segHeight,segHeight]
      exact (below p).mpr after
    obtain ⟨owner,_⟩ := cut.exists_side_owner (onLeft := false) checked lower (Within.of_overlap lower.le overlap) right
    exact ⟨owner⟩
  obtain ⟨m,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked
    member highest false present
  refine ⟨m,chain,?_⟩
  ext p
  rw [chain.mem_columns_iff_within_side checked,mem_suffixColumns]
  constructor
  · rintro ⟨lower,_,_⟩
    rw [segHeight,segHeight] at lower
    exact (below p).mp lower
  · intro after
    obtain ⟨overlap,right⟩ := meets p after
    have lower : (seg p).height < (seg g).height := by
      rw [segHeight,segHeight]
      exact (below p).mpr after
    exact ⟨lower,Within.of_overlap lower.le overlap,right⟩

private def sidePrefixRays {g : Gap word} {cut : CeilingCut x g} {n : Nat}
    (chain : CeilingSideChain order injective cut false n) (stop : Fin (n+1)) : List Ray :=
  List.ofFn fun k : Fin stop.val =>
    if word.get (chain.ray (Fin.castLE (Nat.le_of_lt_succ stop.isLt) k)).val = .north
      then .north else .south

private theorem sidePrefixRays_advance {g : Gap word} {cut : CeilingCut x g} {n : Nat}
    (chain : CeilingSideChain order injective cut false n) (stop : Fin (n+1)) (phase : Nat)
    (alternates : ∀ k : Fin n, k.val < stop.val → (chain.ray k).val.val % 2 = (phase+k.val)%2)
    (k : Fin stop.val) (first : Bool) :
    RayChain.direction (first ^^ decide (phase % 2 = 1)) (sidePrefixRays chain stop) k.val =
      RayStationStack.leftBelow first word (chain.ray (Fin.castLE (Nat.le_of_lt_succ stop.isLt) k)).val := by
  let i : Fin n := Fin.castLE (Nat.le_of_lt_succ stop.isLt) k
  have parity := alternates i k.isLt
  have even : decide ((chain.ray i).val.val % 2 = 0) =
      !(decide (phase % 2 = 1) ^^ decide (k.val % 2 = 1)) := by
    change (chain.ray i).val.val % 2 = (phase+k.val)%2 at parity
    by_cases p : phase % 2 = 1 <;> by_cases q : k.val % 2 = 1 <;>
      simp only [p,q,decide_true,decide_false,Bool.xor_true,Bool.xor_false,Bool.not_true,Bool.not_false] <;>
      first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  unfold RayChain.direction RayStationStack.leftBelow sidePrefixRays
  rw [List.getElem?_ofFn,dite_eq_left k.isLt]
  rw [even]
  have ray := (chain.ray i).property.1
  cases read : word.get (chain.ray i).val <;> simp only [read,Junction.switchWalls,Bool.false_eq_true] at ray
  all_goals cases first <;> cases decide (phase % 2 = 1) <;> cases decide (k.val % 2 = 1) <;> simp

/-- Keep the child intervals through a given contact of the open chain.
Only the retained contacts need alternating parity. -/
private noncomputable def sideChainPrefix
    {g : Gap word} {cut : CeilingCut x g} {n : Nat}
    (chain : CeilingSideChain order injective cut false n) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (stop : Fin (n+1)) (phase : Nat)
    (alternates : ∀ k : Fin n, k.val < stop.val →
      (chain.ray k).val.val % 2 = (phase + k.val) % 2) :
    RayChainPartition first x (chain.columns.filter fun p => chain.index p ≤ stop) stop.val := by
  classical
  let key (p : Gap word) : Fin (stop.val+1) :=
    if h : chain.index p ≤ stop then ⟨(chain.index p).val,Nat.lt_succ_of_le h⟩ else 0
  have keyVal {p : Gap word} (hp : p ∈ chain.columns.filter fun p => chain.index p ≤ stop) :
      (key p).val = (chain.index p).val := by simp [key,(Finset.mem_filter.mp hp).2]
  let castContact (k : Fin stop.val) : Fin n := Fin.castLE (Nat.le_of_lt_succ stop.isLt) k
  let direction := RayChain.direction (first ^^ decide (phase % 2 = 1)) (sidePrefixRays chain stop)
  refine ⟨key,fun k => x (markerPoint (chain.ray (castContact k)).val),phase,direction,?_,?_⟩
  · intro p q hp hq overlap
    have pMember := (Finset.mem_filter.mp hp).1
    have qMember := (Finset.mem_filter.mp hq).1
    have pOwn := (chain.index_eq_iff_owns checked pMember).mp rfl
    have qOwn := (chain.index_eq_iff_owns checked qMember).mp rfl
    apply Fin.ext
    rw [keyVal hp,keyVal hq,chain.owner_eq_of_overlap checked pOwn qOwn overlap]
  · intro j kept different
    have retained : RetainedCut chain.columns j :=
      ⟨(Finset.mem_filter.mp kept.1).1,(Finset.mem_filter.mp kept.2).1⟩
    have cross : chain.index j.castSucc ≠ chain.index j.succ := by
      intro eq
      exact different (Fin.ext ((keyVal kept.1).trans ((congrArg Fin.val eq).trans (keyVal kept.2).symm)))
    obtain ⟨k,ray,left,right,same⟩ := chain.contact_of_retained_cut checked retained cross
    have onRight : rightTunnelColumn word j ∈ chain.columns.filter (fun p => chain.index p ≤ stop) := by
      cases turn : goingRight word j.val
      · simpa [rightTunnelColumn,turn] using kept.1
      · simpa [rightTunnelColumn,turn] using kept.2
    have onLeft : leftTunnelColumn word j ∈ chain.columns.filter (fun p => chain.index p ≤ stop) := by
      cases turn : goingRight word j.val
      · simpa [leftTunnelColumn,turn] using kept.2
      · simpa [leftTunnelColumn,turn] using kept.1
    have prior : k.val < stop.val := by
      have h := (Finset.mem_filter.mp onRight).2
      rw [right] at h
      exact h
    let k' : Fin stop.val := ⟨k.val,prior⟩
    have sameK : castContact k' = k := Fin.ext rfl
    have ⟨label,parity⟩ := RayStationStack.aligned_agree order injective stations checked ray
      (chain.ray k).property.1 same
    refine ⟨k',ray,Fin.ext ((keyVal onLeft).trans (congrArg Fin.val left)),
      Fin.ext ((keyVal onRight).trans (congrArg Fin.val right)),?_,parity.trans (alternates k prior),?_⟩
    · rwa [sameK]
    · have step := sidePrefixRays_advance chain stop phase alternates k' first
      change direction k'.val = RayStationStack.leftBelow first word (chain.ray (castContact k')).val at step
      rw [sameK] at step
      rw [step]
      unfold RayStationStack.leftBelow
      rw [label,parity]

private theorem normalized_valley_suffix_chain
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (first : Bool) {floor foot entry far : Nat} {am bm cm dm : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    (aBounds : ∀ marker ∈ am, marker.1 < floor) :
    ∃ (g : Gap word) (cut : CeilingCut x g) (n : Nat) (chain : CeilingSideChain order injective cut false n),
      g.val = am.length ∧ chain.columns = suffixColumns word.length (g.val+1) ∧
      ∀ p : Gap word, g.val < p.val → height (gapRun word p) < 3 ∧
        floor ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ far := by
  let a : Run := ⟨0,far,3,am⟩
  let b : Run := ⟨far,floor,0,bm⟩
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  change drawWord x height = [a,b,c,d] at drawn
  have whole := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  have size : word.length = am.length + bm.length + cm.length + dm.length + 3 := by
    rw [whole]
    simp [RayDiagram.word,a,b,c,d]
    omega
  let j : Fin word.length := ⟨am.length,by omega⟩
  let g : Gap word := j.castSucc
  have hAt (p : Gap word) :
      height (gapRun word p) =
        if p.val ≤ am.length then 3 else if p.val ≤ am.length+bm.length+1 then 0
        else if p.val ≤ am.length+bm.length+cm.length+2 then 2 else 1 := by
    simpa only [a,b,c,d] using four_run_gap_height order drawn p
  have gHigh : height (gapRun word g) = 3 := by simp [hAt,g,j]
  let seg := gapSegment order injective
  have eqA : (seg g).run = a :=
    drawWord_run_eq_of_height injective (seg g).runMem (drawn.symm ▸ (by simp : a ∈ [a,b,c,d]))
      ((gapSegment_height order injective g).trans gHigh)
  have floorFar : floor < far := floorFoot.trans (footEntry.trans entryFar)
  have aDir : a.forward = true := decide_eq_true (floorPos.trans floorFar)
  have turnX : x (markerPoint j) = far := by
    have all := (junctionAbscissas_drawWord x height).symm
    rw [drawn] at all
    have same := congrArg (fun xs : List Nat => xs[j.val]?) all
    have atJ : (List.finRange word.length)[j.val] = j := Fin.ext (by simp)
    have pref : j.val = (am.map Prod.fst).length := by simp [j]
    simp only [List.getElem?_map,List.getElem?_eq_getElem (by simp :
      j.val < (List.finRange word.length).length),Option.map_some,atJ] at same
    have fromRuns : (junctionAbscissas [a,b,c,d])[j.val]? = some far := by
      simp only [junctionAbscissas,a,b,c,d,List.append_assoc]
      rw [List.getElem?_append_right (show (am.map Prod.fst).length ≤ j.val from pref.symm.le),
        pref,Nat.sub_self]
      rfl
    exact Option.some.inj (same.trans fromRuns)
  have endG : x (gapRight word g) = far := by
    have traversal := gapSegment_traversalEndpoints order injective checked g
    have right := congrArg Prod.snd traversal
    change ((seg g).traversalEndpoints).2 = x g.succ at right
    rw [Segment.traversalEndpoints,eqA,aDir] at right
    exact right.trans turnX
  have beginG : x (gapLeft word g) < floor := by
    have point := ((seg g).run.segment_endpoints_mem (seg g).segmentMem).1
    change (seg g).left ∈ (seg g).run.points at point
    rw [eqA] at point
    change x (gapLeft word g) ∈ 0 :: am.map Prod.fst ++ [far] at point
    rcases List.mem_cons.mp point with zero | other
    · exact zero.symm ▸ floorPos
    · rcases List.mem_append.mp other with marked | atFar
      · obtain ⟨p,pm,eq⟩ := List.mem_map.mp marked
        exact eq ▸ aBounds p pm
      · exact ((order.gaps g).ne ((List.mem_singleton.mp atFar).trans endG.symm)).elim
  have lowerBand (p : Gap word) (low : height (gapRun word p) < 3) :
      floor ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ far := by
    have mem : (seg p).run ∈ [a,b,c,d] :=
      (congrArg (fun runs => (seg p).run ∈ runs) drawn).mp (seg p).runMem
    have atH := gapSegment_height order injective p
    have bounds := (seg p).bounds checked
    change (seg p).run.height = height (gapRun word p) at atH
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h | h | h | h <;> rw [h] at atH bounds
    · have bad := low
      rw [← atH] at bad
      exact (Nat.lt_irrefl 3 bad).elim
    · rw [show b.left = floor from min_eq_right floorFar.le,show b.right = far from max_eq_left floorFar.le] at bounds
      exact bounds
    · rw [show c.left = floor from min_eq_left (floorFoot.trans footEntry).le,
        show c.right = entry from max_eq_right (floorFoot.trans footEntry).le] at bounds
      exact ⟨bounds.1,bounds.2.trans entryFar.le⟩
    · rw [show d.left = foot from min_eq_right footEntry.le,show d.right = entry from max_eq_left footEntry.le] at bounds
      exact ⟨floorFoot.le.trans bounds.1,bounds.2.trans entryFar.le⟩
  have lower (p : Gap word) : height (gapRun word p) < 3 ↔ g.val < p.val := by
    rw [hAt]
    dsimp only [g,j,Fin.val_castSucc]
    split_ifs <;> omega
  let cut : CeilingCut x g := ⟨x (gapLeft word g),⟨le_rfl,order.gaps g⟩,by
    intro p ne
    by_cases low : height (gapRun word p) < 3
    · exact Or.inr (beginG.trans_le (lowerBand p low).1)
    · by_contra! overlaps
      have sameHeight : height (gapRun word p) = height (gapRun word g) := by
        rw [gHigh,hAt] at *
        split_ifs at low ⊢ <;> omega
      have sameRun := injective sameHeight
      exact (DiagramCut.gap_run_ne_of_overlap order.gaps ne
        ⟨overlaps.2.trans_lt (order.gaps g),overlaps.1⟩) sameRun⟩
  have upper (p : Gap word) : height (gapRun word p) ≤ height (gapRun word g) := by
    rw [gHigh,hAt]
    split_ifs <;> omega
  have below (p : Gap word) : height (gapRun word p) < height (gapRun word g) ↔ g.val < p.val := gHigh.symm ▸ lower p
  have meets (p : Gap word) (after : g.val < p.val) : GapOverlap x p g ∧ cut.left < x (gapLeft word p) := by
    obtain ⟨lo,hi⟩ := lowerBand p ((lower p).mpr after)
    exact ⟨⟨(order.gaps p).trans_le (hi.trans_eq endG.symm),beginG.trans (lo.trans_lt (order.gaps p))⟩,
      beginG.trans_le lo⟩
  obtain ⟨n,chain,columns⟩ := exists_suffix_chain_at_initial_gap order injective first stations checked
    cut upper below meets j.isLt
  exact ⟨g,cut,n,chain,rfl,columns,fun p hp => ⟨(lower p).mpr hp,lowerBand p ((lower p).mpr hp)⟩⟩

/-- The root below the initial gap cannot lie on an intermediate run
if each gap of that run overlaps the next higher run. -/
private theorem side_chain_child_root
    {g : Gap word} {cut : CeilingCut x g} {n : Nat} (chain : CeilingSideChain order injective cut false n)
    (gHigh : height (gapRun word g) = 3)
    (armCovered : ∀ p : Gap word, height (gapRun word p) = 1 →
      ∃ q : Gap word, height (gapRun word q) = 2 ∧ GapOverlap x p q)
    (i : Fin (n + 1)) :
    ∃ p : Gap word, (gapSegment order injective p) = (chain.component i).lower.val.ofBelowHeight ∧
      (height (gapRun word p) = 0 ∨ height (gapRun word p) = 2) := by
  let seg := gapSegment order injective
  let root := (chain.component i).lower.val
  have mainHeight : (seg g).height = 3 := (gapSegment_height order injective g).trans gHigh
  obtain ⟨p,hp⟩ := (gapSegment_bijective order injective).2 root.ofBelowHeight
  change seg p = root.ofBelowHeight at hp
  have rootLow : (seg p).height < 3 := by
    rw [hp,← mainHeight]
    exact (mem_belowHeight.mp root.runMem).2
  have hP := gapSegment_height order injective p
  change (seg p).height = _ at hP
  have pHeight : height (gapRun word p) < 3 := hP ▸ rootLow
  refine ⟨p,hp,?_⟩
  have noArm : height (gapRun word p) ≠ 1 := by
    intro arm
    obtain ⟨q,qHigh,overlap⟩ := armCovered p arm
    have hQ := (gapSegment_height order injective q).trans qHigh
    change (seg q).height = 2 at hQ
    have qBelow : (seg q).height < (seg g).height := by rw [hQ,mainHeight]; omega
    let above := (seg q).toBelowHeight qBelow
    have same : above.ofBelowHeight = seg q := ofBelowHeight_toBelowHeight _ _
    have relation : root.Within above := within_ofBelowHeight_iff.mp (by
      rw [same,← hp]
      exact Within.of_overlap (by rw [hP,arm,hQ]; omega) overlap)
    have heights := congrArg Segment.height ((chain.component i).lower.property above relation)
    have qRank : above.height = 2 := by rw [← hQ,← same]; rfl
    have pRank : root.height = 1 := by rw [← arm,← hP,hp]; rfl
    change root.height = above.height at heights
    rw [pRank,qRank] at heights
    omega
  omega

private theorem side_chain_child_singleton_floor
    {g : Gap word} {cut : CeilingCut x g} {n : Nat} (chain : CeilingSideChain order injective cut false n)
    (checked : check (drawWord x height) = true) {i : Fin (n+1)} {p : Gap word}
    (root : gapSegment order injective p = (chain.component i).lower.val.ofBelowHeight)
    (floor : height (gapRun word p) = 0) :
    ∀ q, chain.Owns i q ↔ q = p := by
  intro q
  change (gapSegment order injective q).Within (chain.component i).lower.val.ofBelowHeight ↔ _
  rw [← root]
  constructor
  · intro own
    apply (gapSegment_bijective order injective).1
    apply own.eq_of_height_eq checked
    apply own.height_le.antisymm
    change (gapSegment order injective p).run.height ≤ _
    rw [gapSegment_height, floor]
    exact Nat.zero_le _
  · rintro rfl
    exact Within.refl _

/-- A marker at an endpoint of a gap also stops its overlap component
at that endpoint. No lower segment can carry the component past it. -/
private theorem component_ends_at_ray {runs : List Run} (checked : check runs = true)
    (s : Segment runs) {mark : Mark} (hm : mark ∈ s.run.marks) :
    (s.left = mark.1 → s.spanLeft = mark.1) ∧ (s.right = mark.1 → s.spanRight = mark.1) := by
  have barrier (p : Segment runs) (low : p.height ≤ s.height) :=
    p.no_cross_marker checked s.runMem hm low
  constructor
  · intro edge
    obtain ⟨p,own,atEnd⟩ := s.spanLeft_attained
    have stays : mark.1 ≤ p.left := by
      have path : Relation.ReflTransGen (OverlapsBelow s.height) s p := own.symm.2.2
      clear own atEnd
      induction path with
      | refl => exact edge.symm.le
      | tail _ overlap ih =>
        exact Nat.le_of_not_gt fun crosses => barrier _ overlap.2.1 ⟨crosses,ih.trans_lt overlap.2.2.1⟩
    exact ((span_bounds (Within.refl s)).1.trans_eq edge).antisymm (stays.trans_eq atEnd)
  · intro edge
    obtain ⟨p,own,atEnd⟩ := s.spanRight_attained
    exact (atEnd.symm.trans_le (own.symm.stays_left_of edge.le barrier)).antisymm
      (edge.symm.trans_le (span_bounds (Within.refl s)).2)

/-- In the nested branch, the floor covers the ascent and final descent,
and every gap of the final descent touches the ascent. -/
private theorem nested_valley_coverage
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {floor foot entry far : Nat} {am bm cm dm : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far) :
    (∀ p : Gap word, height (gapRun word p) = 2 → GapCovered x height p) ∧
    (∀ p : Gap word, height (gapRun word p) = 1 →
      GapCovered x height p ∧ ∃ q, height (gapRun word q) = 0 ∧ GapOverlap x q p) ∧
    (∀ p : Gap word, height (gapRun word p) = 1 →
      ∃ q, height (gapRun word q) = 2 ∧ GapOverlap x p q) := by
  let a : Run := ⟨0,far,3,am⟩
  let b : Run := ⟨far,floor,0,bm⟩
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  change drawWord x height = [a,b,c,d] at drawn
  have bm : b ∈ drawWord x height := drawn.symm ▸ (by simp : b ∈ [a,b,c,d])
  have cm : c ∈ drawWord x height := drawn.symm ▸ (by simp : c ∈ [a,b,c,d])
  have dm : d ∈ drawWord x height := drawn.symm ▸ (by simp : d ∈ [a,b,c,d])
  have within (p : Gap word) {r : Run} (rm : r ∈ drawWord x height) (rank : height (gapRun word p) = r.height) :
      r.left ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ r.right := by
    have same := drawWord_run_eq_of_height injective (gapSegment order injective p).runMem rm
      ((gapSegment_height order injective p).trans rank)
    have bounds := (gapSegment order injective p).bounds checked
    rwa [same] at bounds
  have floorFar := floorFoot.trans (footEntry.trans entryFar)
  have floorEntry := floorFoot.trans footEntry
  have spanB : b.left = floor ∧ b.right = far := ⟨min_eq_right floorFar.le,max_eq_left floorFar.le⟩
  have spanC : c.left = floor ∧ c.right = entry := ⟨min_eq_left floorEntry.le,max_eq_right floorEntry.le⟩
  have spanD : d.left = foot ∧ d.right = entry := ⟨min_eq_right footEntry.le,max_eq_left footEntry.le⟩
  refine ⟨?_,?_,?_⟩
  · intro p h
    have bounds := within p cm h
    have low : b.height < height (gapRun word p) := by rw [h]; change 0 < 2; decide
    apply (gap_covered_by_spanning_run order injective bm low ?_).1
    rw [spanB.1,spanB.2]
    exact ⟨spanC.1.symm.trans_le bounds.1,bounds.2.trans (spanC.2.trans_le entryFar.le)⟩
  · intro p h
    have bounds := within p dm h
    have low : b.height < height (gapRun word p) := by rw [h]; change 0 < 1; decide
    apply gap_covered_by_spanning_run order injective bm low
    rw [spanB.1,spanB.2]
    exact ⟨floorFoot.le.trans (spanD.1.symm.trans_le bounds.1),bounds.2.trans (spanD.2.trans_le entryFar.le)⟩
  · intro p h
    have bounds := within p dm h
    have lo : c.left ≤ x (gapLeft word p) := spanC.1.trans_le (floorFoot.le.trans (spanD.1.symm.trans_le bounds.1))
    have hi : x (gapLeft word p) < c.right := (order.gaps p).trans_le (bounds.2.trans_eq (spanD.2.trans spanC.2.symm))
    obtain ⟨q,rank,left,right⟩ := gap_at_unit_in_drawn_run order injective cm lo hi
    exact ⟨q,rank,right,left.trans_lt (order.gaps p)⟩

private theorem side_chain_owns_iff_covered_component
    {top : Gap word} {cut : CeilingCut x top} {n : Nat}
    (outer : CeilingSideChain order injective cut false n)
    (checked : check (drawWord x height) = true)
    (inner : CoveredCeilingChain order injective g m)
    {i : Fin (n+1)}
    (root : gapSegment order injective g = (outer.component i).lower.val.ofBelowHeight) (p : Gap word) :
    outer.Owns i p ↔ p ∈ insert g inner.lowerColumns := by
  change (gapSegment order injective p).Within (outer.component i).lower.val.ofBelowHeight ↔ _
  rw [← root,Finset.mem_insert,inner.mem_lowerColumns_iff_within checked]
  constructor
  · intro within
    rcases lt_or_eq_of_le within.height_le with less | equal
    · exact Or.inr ⟨less,within⟩
    · exact Or.inl ((gapSegment_bijective order injective).1 (within.eq_of_height_eq checked equal))
  · rintro (rfl | ⟨_,inside⟩)
    · exact Within.refl _
    · exact inside

/-- Assemble the order of a covered child while exposing every cut that
leaves it. A leaving lower port only needs the side and ownership of a
spanning port, along with compatibility with turns on that side. -/
private theorem covered_child_order_of_end_ports {first : Bool} {columns : Finset (Gap word)} {n : Nat}
    (outer : RayChainPartition first x columns n) {i : Fin (n+1)}
    (inner : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (eq : outer.part i = insert g inner.lowerColumns)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (inner.ray j).val.val % 2 ≠ (inner.ray k).val.val % 2)
    (children : ∀ k, (inner.partition first stations checked opposite).ChildOrder height k)
    (turns : ∀ j, IncidentCut inner.lowerColumns g j →
      (inner.Owns 0 (portColumn g j) ∧ j.val % 2 = (inner.phase + 1) % 2) ∨
      (inner.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (inner.phase + m) % 2))
    (outside : ∀ {j : Fin word.length} {p : Gap word}, ¬ RetainedCut (outer.part i) j →
      GapIncident p j → p ∈ inner.lowerColumns →
      (inner.Owns 0 p ∧ j.val % 2 = (inner.phase + 1) % 2) ∨
      (inner.Owns (Fin.last m) p ∧ j.val % 2 = (inner.phase + m) % 2))
    (sameSideTurn : ∀ {j k : Fin word.length} {p : Gap word}, ¬ RetainedCut (outer.part i) j →
      GapIncident p j → p ∈ inner.lowerColumns → IncidentCut inner.lowerColumns g k →
      j.val % 2 = k.val % 2 → GapOverlap x p (portColumn g k) ∧
        height (gapRun word p) < height (gapRun word (portColumn g k))) :
    Nonempty (outer.ChildOrder height i) := by
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    ¬ RetainedCut (outer.part i) j ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ outer.part i ∧ tag.1 = j.val % 2}
  have active {side p} (req : (side,p) ∈ ports) : p.2 ∈ insert g inner.lowerColumns := by
    obtain ⟨_,_,_,inPart,_⟩ := req
    exact eq ▸ inPart
  have portEnds {side p} (req : (side,p) ∈ ports) (under : p.2 ∈ inner.lowerColumns) :
      (inner.Owns 0 p.2 ∧ side = (inner.phase + 1) % 2 ∧ (children 0).order.Exposed side p) ∨
      (inner.Owns (Fin.last m) p.2 ∧ side = (inner.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed side p) := by
    obtain ⟨j,leaves,incident,_,rfl⟩ := req
    have visible {k} (own : inner.Owns k p.2) : (children k).order.Exposed (j.val % 2) p := by
      let part := (inner.partition first stations checked opposite).part k
      have notRetained : ¬ RetainedCut part j := by
        intro kept
        have includePart (q : Gap word) (qm : q ∈ part) : q ∈ outer.part i := eq.symm ▸
          Finset.mem_insert_of_mem ((inner.partition first stations checked opposite).mem_part.mp qm).1
        exact leaves ⟨includePart _ kept.1,includePart _ kept.2⟩
      exact (children k).exposed j notRetained
        ((inner.mem_partition_part stations checked opposite).mpr own) incident p.1
    exact (outside leaves incident under).imp (fun h => ⟨h.1,h.2,visible h.1⟩) (fun h => ⟨h.1,h.2,visible h.1⟩)
  have compatible {side p} (req : (side,p) ∈ ports) (under : p.2 ∈ inner.lowerColumns)
      (k : Fin word.length) (inc : IncidentCut inner.lowerColumns g k) (parity : k.val % 2 = side) :
      ∃ t, inner.Owns t p.2 ∧ inner.Owns t (portColumn g k) ∧
        (children t).order.coord (false,portColumn g k) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true,portColumn g k) := by
    obtain ⟨j,leaves,incident,_,rfl⟩ := req
    obtain ⟨overlap,low⟩ := sameSideTurn leaves incident under inc parity.symm
    have someOwner : ∃ t, inner.Owns t (portColumn g k) :=
      (turns k inc).elim (fun h => ⟨0,h.1⟩) (fun h => ⟨Fin.last m,h.1⟩)
    obtain ⟨t,ownsPort⟩ := someOwner
    have step : (gapSegment order injective p.2).Within (gapSegment order injective (portColumn g k)) :=
      Within.of_overlap (by simpa only [Segment.height,gapSegment_height] using low.le) overlap
    have ownsP : inner.Owns t p.2 := step.trans ownsPort
    have pm := (inner.mem_partition_part (first := first) stations checked opposite).mpr ownsP
    have qm := (inner.mem_partition_part (first := first) stations checked opposite).mpr ownsPort
    have nested := (children t).contains pm qm overlap low
    have endpoints := (children t).order.ordered _ pm
    refine ⟨t,ownsP,ownsPort,?_⟩
    obtain ⟨a,column⟩ := p
    cases a
    · exact ⟨nested.1.le,(endpoints.trans nested.2).le⟩
    · exact ⟨(nested.1.trans endpoints).le,nested.2.le⟩
  obtain ⟨result,nested,exposed,_⟩ := inner.exists_wall_order_with_outermost_ceiling stations checked
    covered opposite children turns ports (fun {_ _} => active) (fun {_ _} => portEnds) (fun {_ _} => compatible)
  have coord {C D : Finset (Gap word)} (q : PartialWallOrder first word.get C) (same : C = D) :
      (same ▸ q : PartialWallOrder first word.get D).coord = q.coord := by cases same; rfl
  have exposure {C D : Finset (Gap word)} (q : PartialWallOrder first word.get C) (same : C = D)
      (side : Nat) (p : Wall word.length) :
      (same ▸ q : PartialWallOrder first word.get D).Exposed side p ↔ q.Exposed side p := by cases same; rfl
  refine ⟨⟨eq.symm ▸ result,?_,?_⟩⟩
  · intro p q pm qm ov low
    rw [coord]
    exact nested (eq ▸ pm) (eq ▸ qm) ov low
  · intro j leaves p hm port a
    exact (exposure result eq.symm _ _).mpr (exposed (j.val % 2) (a,p) ⟨j,leaves,port,hm,rfl⟩)

private theorem side_prefix_phase {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count) (stop : Fin (count+1))
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (spans : ∀ i : Fin (count+1), 0 < i.val → i.val < stop.val → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component i).spanLeft ∧
      x (gapRight word p) = (chain.component i).spanRight) :
    ∃ phase, ∀ k : Fin count, k.val < stop.val →
      (chain.ray k).val.val % 2 = (phase+k.val)%2 := by
  by_cases nonempty : 0 < count
  · let phase := (chain.ray ⟨0,nonempty⟩).val.val % 2
    refine ⟨phase,fun k => ?_⟩
    have parity (j : Nat) (h : j < count) (within : j < stop.val) :
        (chain.ray ⟨j,h⟩).val.val % 2 = (phase+j)%2 := by
      induction j with
      | zero => simp [phase]
      | succ j ih =>
        let l : Fin count := ⟨j,Nat.lt_of_succ_lt h⟩
        let r : Fin count := ⟨j+1,h⟩
        obtain ⟨p,lo,hi⟩ := spans l.succ (Nat.succ_pos _) within
        have flip := chain.opposite_contacts_of_spanning_child stations checked
          (show l.val+1 = r.val from rfl) lo hi
        have prev := ih l.isLt (Nat.lt_of_succ_lt within)
        change (chain.ray l).val.val % 2 = (phase+j)%2 at prev
        change (chain.ray r).val.val % 2 = (phase+(j+1))%2
        omega
    exact parity k.val k.isLt
  · exact ⟨0,fun k _ => (nonempty (Nat.zero_lt_of_lt k.isLt)).elim⟩

private theorem assemble_exposed_suffix_from_side_prefix
    {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count) (stop : Fin (count+1))
    (first : Bool) (phase : Nat)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin count, k.val < stop.val →
      (chain.ray k).val.val % 2 = (phase+k.val)%2)
    {initial : Gap word}
    (columns : (chain.columns.filter fun p => chain.index p ≤ stop) = suffixColumns word.length initial.val)
    (parity : (initial.val+1)%2 = (phase+stop.val)%2)
    (children : ∀ i, (sideChainPrefix chain first stations checked stop phase alternates).ChildOrder height i)
    (atEnd : initial ∈ (sideChainPrefix chain first stations checked stop phase alternates).part (Fin.last stop.val))
    (exposed : ∀ a, (children (Fin.last stop.val)).order.Exposed ((phase+stop.val)%2) (a,initial)) :
    ∃ result : ExposedSuffixOrder first word.get, result.start = initial.val := by
  let partition := sideChainPrefix chain first stations checked stop phase alternates
  let rays := sidePrefixRays chain stop
  have length : rays.length = stop.val := List.length_ofFn
  obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed (first ^^ decide (phase % 2 = 1)) rays
  let rayOrder : RayChain.EndOrder stop.val partition.advance False True := by
    change RayChain.EndOrder stop.val (RayChain.direction (first ^^ decide (phase % 2 = 1)) rays) False True
    exact length ▸ strip
  obtain ⟨walls,_,_,_,finish⟩ := partition.assemble order injective children rayOrder
  have castExposure {A B : Finset (Gap word)} (ord : PartialWallOrder first word.get A) (eq : A = B)
      (side : Nat) (p : Wall word.length) :
      (eq ▸ ord : PartialWallOrder first word.get B).Exposed side p ↔ ord.Exposed side p := by cases eq; rfl
  refine ⟨⟨initial.val,Nat.le_of_lt_succ initial.isLt,columns ▸ walls,?_⟩,rfl⟩
  intro a
  have idx : (⟨initial.val,Nat.lt_succ_of_le (Nat.le_of_lt_succ initial.isLt)⟩ : Gap word) = initial := rfl
  rw [parity,idx]
  exact (castExposure walls columns _ _).mpr (finish atEnd trivial (exposed a))

/-- A gap on the ascent stops its lower component at a marked end.
At the valley floor, no retained gap extends farther left. -/
private theorem ascent_component_span
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {c : Run} {p : Gap word}
    (run : (gapSegment order injective p).run = c)
    (lowest : ∀ q : Gap word, height (gapRun word q) ≤ c.height → c.left ≤ x (gapLeft word q)) :
    let s := gapSegment order injective p
    s.spanLeft = s.left ∧ (s.right < c.right → s.spanRight = s.right) := by
  let s := gapSegment order injective p
  have bounds := s.bounds checked
  rw [run] at bounds
  have points := c.segment_endpoints_mem (run ▸ s.segmentMem)
  refine ⟨?_,?_⟩
  · rcases lt_or_eq_of_le bounds.1 with interior | edge
    · obtain ⟨marker,found,atMarker⟩ := c.marker_of_interior_point points.1 interior
        ((s.nonempty checked).trans_le bounds.2)
      refine ((component_ends_at_ray checked s (run.symm ▸ found)).1 atMarker.symm).trans atMarker
    · have atLeft := (span_bounds (Within.refl s)).1
      obtain ⟨t,within,atT⟩ := s.spanLeft_attained
      obtain ⟨q,read⟩ := (gapSegment_bijective order injective).2 t
      have th : height (gapRun word q) ≤ c.height := by
        rw [← gapSegment_height order injective q,read,← run]
        exact within.height_le
      have val : x (gapLeft word q) = s.spanLeft := (congrArg Segment.left read).trans atT
      exact atLeft.antisymm (edge.symm.trans_le ((lowest q th).trans_eq val))
  · intro interior
    obtain ⟨marker,found,atMarker⟩ :=
      c.marker_of_interior_point points.2 (bounds.1.trans_lt (s.nonempty checked)) interior
    exact ((component_ends_at_ray checked s (run.symm ▸ found)).2 atMarker.symm).trans atMarker

/-- In the chain below the initial run, the ascent's components form a
prefix. Any later component is a single floor gap beyond the ascent. -/
private theorem side_prefix_of_nested_ascent
    {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count)
    (checked : check (drawWord x height) = true)
    (gHigh : height (gapRun word top) = 3)
    (allBelow : ∀ p : Gap word, height (gapRun word p) < 3 → p ∈ chain.columns)
    {c : Run} (cm : c ∈ drawWord x height) (cHigh : c.height = 2)
    (lowest : ∀ p : Gap word, height (gapRun word p) < 3 → c.left ≤ x (gapLeft word p))
    (armCovered : ∀ p : Gap word, height (gapRun word p) = 1 →
      ∃ q, height (gapRun word q) = 2 ∧ GapOverlap x p q) :
    ∃ (stop : Fin (count+1)) (endGap : Gap word),
      gapSegment order injective endGap = (chain.component stop).lower.val.ofBelowHeight ∧
      height (gapRun word endGap) = 2 ∧ x (gapRight word endGap) = c.right ∧
      (∀ i : Fin (count+1), i ≤ stop →
        ∃ p, gapSegment order injective p = (chain.component i).lower.val.ofBelowHeight ∧
          height (gapRun word p) = 2 ∧ x (gapLeft word p) = (chain.component i).spanLeft ∧
          (i < stop → x (gapRight word p) = (chain.component i).spanRight)) ∧
      ∀ i : Fin (count+1), stop < i →
        ∃ p, gapSegment order injective p = (chain.component i).lower.val.ofBelowHeight ∧
          height (gapRun word p) = 0 ∧ c.right ≤ x (gapLeft word p) := by
  let seg := gapSegment order injective
  have runC (p : Gap word) (high : height (gapRun word p) = 2) : (seg p).run = c :=
    drawWord_run_eq_of_height injective (seg p).runMem cm
      ((gapSegment_height order injective p).trans (high.trans cHigh.symm))
  have relative (i : Fin (count+1)) (p : Gap word)
      (root : seg p = (chain.component i).lower.val.ofBelowHeight)
      (high : height (gapRun word p) = 2) :
      x (gapLeft word p) = (chain.component i).spanLeft ∧
      (x (gapRight word p) < c.right → x (gapRight word p) = (chain.component i).spanRight) := by
    have ⟨left,right⟩ := ascent_component_span order injective checked (runC p high)
      (fun q low => lowest q (low.trans_lt (by rw [cHigh]; decide)))
    have fullSpan := spans_ofBelowHeight (chain.component i).lower.val
    change (seg p).spanLeft = (seg p).left at left
    change (seg p).right < c.right → (seg p).spanRight = (seg p).right at right
    exact ⟨left.symm.trans ((congrArg Segment.spanLeft root).trans fullSpan.1),
      fun h => (right h).symm.trans ((congrArg Segment.spanRight root).trans fullSpan.2)⟩
  have floorBeyond (i : Fin (count+1)) (p : Gap word)
      (root : seg p = (chain.component i).lower.val.ofBelowHeight)
      (rank : height (gapRun word p) = 0) : c.right ≤ x (gapLeft word p) := by
    by_contra! within
    obtain ⟨q,high,left,right⟩ := gap_at_unit_in_drawn_run order injective cm
      (lowest p (rank.symm ▸ (by decide : 0 < 3))) within
    obtain ⟨j,own⟩ := chain.mem_columns.mp (allBelow q ((high.trans cHigh).symm ▸ (by decide : 2 < 3)))
    have here : chain.Owns i p := by
      rw [CeilingSideChain.Owns,← root]
      exact Within.refl _
    have agree := chain.owner_eq_of_overlap checked here own
      (show GapOverlap x p q from ⟨right,left.trans_lt (order.gaps p)⟩)
    subst j
    exact (by
      have unique := (side_chain_child_singleton_floor chain checked root rank q).mp own
      subst q
      rw [rank,cHigh] at high
      omega : False)
  have cBounds : c.left < c.right := by
    have ordered := List.all_eq_true.mp (ordered_of_check checked) c cm
    have different := c.start_ne_finish ordered
    unfold Run.left Run.right
    omega
  obtain ⟨endGap,heightEnd,leftEnd,rightEnd⟩ := gap_at_unit_in_drawn_run order injective cm
    (t := c.right-1) (by omega) (by omega)
  rw [cHigh] at heightEnd
  have endUpper := (seg endGap).bounds checked
  rw [runC endGap heightEnd] at endUpper
  have edge : x (gapRight word endGap) = c.right := by
    have bound : x (gapRight word endGap) ≤ c.right := endUpper.2
    omega
  obtain ⟨stop,ownStop⟩ := chain.mem_columns.mp (allBelow endGap (heightEnd.symm ▸ (by decide : 2 < 3)))
  obtain ⟨p,rootP,pLevel⟩ := side_chain_child_root chain gHigh armCovered stop
  change seg p = (chain.component stop).lower.val.ofBelowHeight at rootP
  have endEq : endGap = p := by
    apply (gapSegment_bijective order injective).1
    have own : (seg endGap).Within (seg p) := by rwa [rootP]
    apply own.eq_of_height_eq checked
    have lo := own.height_le
    rw [show (seg endGap).height = 2 from (gapSegment_height order injective _).trans heightEnd] at lo ⊢
    rcases pLevel with atFloor | ascend
    · have bad : (seg p).height = 0 := (gapSegment_height order injective _).trans atFloor
      omega
    · exact ((gapSegment_height order injective _).trans ascend).symm
  have rootEnd : seg endGap = (chain.component stop).lower.val.ofBelowHeight := endEq.symm ▸ rootP
  have leftStop := (relative stop endGap rootEnd heightEnd).1
  have stopWidth : (chain.component stop).spanLeft < c.right := leftStop.symm.trans_lt ((order.gaps endGap).trans_eq edge)
  refine ⟨stop,endGap,rootEnd,heightEnd,edge,?_,?_⟩
  · intro i before
    obtain ⟨q,rootQ,level⟩ := side_chain_child_root chain gHigh armCovered i
    have asc : height (gapRun word q) = 2 := by
      rcases level with low | high
      · have owns : chain.Owns i q := by rw [CeilingSideChain.Owns,← rootQ]; exact Within.refl _
        have reaches := floorBeyond i q rootQ low
        have full : x (gapLeft word q) = (chain.component i).spanLeft := by
          obtain ⟨other,inside,hit⟩ := (seg q).spanLeft_attained
          have heightZero : (seg q).height = 0 := (gapSegment_height order injective _).trans low
          have same : other = seg q := inside.eq_of_height_eq checked (by
            have lo := inside.height_le
            rw [heightZero] at lo ⊢
            exact Nat.eq_zero_of_le_zero lo)
          have cap := (spans_ofBelowHeight (chain.component i).lower.val).1
          rw [same] at hit
          exact hit.trans ((congrArg Segment.spanLeft rootQ).trans cap)
        exact (reaches.not_gt (full.trans_lt ((chain.ordered.monotone before).trans_lt stopWidth))).elim
      · exact high
    have ends := relative i q rootQ asc
    refine ⟨q,rootQ,asc,ends.1,fun earlier => ends.2 ?_⟩
    have left := chain.ordered earlier
    change (chain.component i).spanLeft < (chain.component stop).spanLeft at left
    rw [← leftStop,← ends.1] at left
    by_contra! notBefore
    have overlap : GapOverlap x q endGap :=
      ⟨left.trans (order.gaps endGap), (leftStop.trans_lt stopWidth).trans_le notBefore⟩
    exact (DiagramCut.gap_run_ne_of_overlap order.gaps
      (fun eq => left.ne (congrArg (fun t => x (gapLeft word t)) eq)) overlap)
      (injective (asc.trans heightEnd.symm))
  · intro i after
    obtain ⟨q,rootQ,level⟩ := side_chain_child_root chain gHigh armCovered i
    rcases level with low | high
    · exact ⟨q,rootQ,low,floorBeyond i q rootQ low⟩
    · have left := chain.ordered after
      change (chain.component stop).spanLeft < (chain.component i).spanLeft at left
      rw [← leftStop,← (relative i q rootQ high).1] at left
      have bounds := (seg q).bounds checked
      rw [runC q high] at bounds
      have overlap : GapOverlap x endGap q :=
        ⟨left.trans (order.gaps q), (order.gaps q).trans_le (bounds.2.trans_eq edge.symm)⟩
      exact ((DiagramCut.gap_run_ne_of_overlap order.gaps
        (fun eq => left.ne (congrArg (fun t => x (gapLeft word t)) eq)) overlap)
        (injective (heightEnd.trans high.symm))).elim

/-- The first ray of a tight final descent marks the left endpoint of
the floor gap that extends past the last east turn. -/
private theorem floor_gap_at_tight_descent
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {floor foot entry far : Nat} {am bm cm dm : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    {head : Mark} (firstMark : dm.head? = some head) (nearHead : head.1+1 = entry) :
    ∃ p : Gap word, height (gapRun word p) = 0 ∧
      x (gapLeft word p) = head.1 ∧ entry < x (gapRight word p) := by
  let a : Run := ⟨0,far,3,am⟩
  let b : Run := ⟨far,floor,0,bm⟩
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  change drawWord x height = [a,b,c,d] at drawn
  have bMem : b ∈ drawWord x height := drawn.symm ▸ (by simp : b ∈ [a,b,c,d])
  have dMem : d ∈ drawWord x height := drawn.symm ▸ (by simp : d ∈ [a,b,c,d])
  have bOrdered : b.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) b bMem
  have bLeft : b.left = floor := min_eq_right (floorFoot.trans (footEntry.trans entryFar)).le
  have bRight : b.right = far := max_eq_left (floorFoot.trans (footEntry.trans entryFar)).le
  have headInD : head ∈ d.marks := List.mem_of_head? firstMark
  have onB : head ∈ b.marks :=
    match_of_check checked dMem bMem headInD (by change 0 < 1; decide)
      (by simp [Run.covers,bLeft,bRight,show floor ≤ head.1 by omega,show head.1 ≤ far by omega])
  obtain ⟨p,rank,leHead,headLt⟩ := gap_at_unit_in_drawn_run order injective bMem
    (bLeft.symm ▸ (show floor ≤ head.1 by omega)) (bRight.symm ▸ (show head.1 < far by omega))
  let s := gapSegment order injective p
  have atB : s.run = b :=
    drawWord_run_eq_of_height injective s.runMem bMem ((gapSegment_height order injective p).trans rank)
  have headAt : x (gapLeft word p) = head.1 := leHead.antisymm (by
    apply Nat.le_of_not_gt
    intro strict
    exact s.no_cross_marker checked bMem onB (by rw [Segment.height,atB])
      ⟨strict,headLt⟩)
  have atLeast : entry ≤ x (gapRight word p) := by omega
  have distinct : x (gapRight word p) ≠ entry := by
    intro same
    have endpoint := (s.run.segment_endpoints_mem s.segmentMem).2
    change s.right ∈ s.run.points at endpoint
    rw [atB] at endpoint
    change x (gapRight word p) ∈ far :: bm.map Prod.fst ++ [floor] at endpoint
    rw [same] at endpoint
    rcases List.mem_cons.mp endpoint with farEq | later
    · exact entryFar.ne farEq
    · rcases List.mem_append.mp later with marked | floorEq
      · obtain ⟨marker,hm,eq⟩ := List.mem_map.mp marked
        have station : entry ∈ stationAbscissas (drawWord x height) := by rw [drawn]; simp [stationAbscissas,a,b,c,d]
        exact (RunConnections.of_check checked).marks b bMem marker hm (eq.symm ▸ station)
      · exact (floorFoot.trans footEntry).ne (List.mem_singleton.mp floorEq).symm
  exact ⟨p,rank,headAt,lt_of_le_of_ne atLeast distinct.symm⟩

private theorem ascent_prefix_columns
    {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count) (stop : Fin (count+1))
    (checked : check (drawWord x height) = true)
    {initial : Gap word} {entry : Nat} (initialHeight : height (gapRun word initial) = 0)
    (isOverhang : x (gapLeft word initial) < entry ∧ entry < x (gapRight word initial))
    (ascentRoot : ∀ i, i ≤ stop → ∃ p : Gap word,
      gapSegment order injective p = (chain.component i).lower.val.ofBelowHeight ∧
      x (gapRight word p) ≤ entry)
    (floorRoot : ∀ i, stop < i → ∃ p : Gap word,
      (∀ q, chain.Owns i q ↔ q = p) ∧ height (gapRun word p) = 0 ∧ entry ≤ x (gapLeft word p))
    (floorOrder : ∀ {p q : Gap word}, height (gapRun word p) = 0 → height (gapRun word q) = 0 →
      p < q → x (gapRight word q) ≤ x (gapLeft word p))
    (before : ∀ q : Gap word, q ∈ chain.columns → q < initial → height (gapRun word q) = 0)
    (after : ∀ q : Gap word, initial ≤ q → q ∈ chain.columns)
    (barrier : ∀ s : Segment (drawWord x height), s.height < (gapSegment order injective top).height →
      ¬ (s.left < x (gapRight word initial) ∧ x (gapRight word initial) < s.right)) :
    (chain.columns.filter fun p => chain.index p ≤ stop) = suffixColumns word.length initial.val := by
  ext q
  rw [Finset.mem_filter,mem_suffixColumns]
  constructor
  · rintro ⟨kept,atPrefix⟩
    by_contra! prior
    have lowQ := before q kept prior
    obtain ⟨p,root,right⟩ := ascentRoot (chain.index q) atPrefix
    have own := (chain.index_eq_iff_owns checked kept).mp rfl
    have rel : (gapSegment order injective q).Within (gapSegment order injective p) := by
      rwa [root]
    have rootLow : (gapSegment order injective p).height < (gapSegment order injective top).height := by
      rw [root]
      exact (mem_belowHeight.mp (chain.component (chain.index q)).lower.val.runMem).2
    have limit := rel.symm.stays_left_of (right.trans isOverhang.2.le)
      (fun s low => barrier s (low.trans_lt rootLow))
    exact (limit.not_gt ((floorOrder lowQ initialHeight prior).trans_lt (order.gaps q))).elim
  · intro later
    have qKeep := after q later
    refine ⟨qKeep,?_⟩
    by_contra! outside
    obtain ⟨p,members,low,beyond⟩ := floorRoot (chain.index q) outside
    have same := (members q).mp ((chain.index_eq_iff_owns checked qKeep).mp rfl)
    subst p
    rcases eq_or_lt_of_le later with same | strict
    · have eq : initial = q := Fin.ext same
      exact isOverhang.1.not_ge (eq.symm ▸ beyond)
    · exact isOverhang.1.not_ge (beyond.trans ((order.gaps q).le.trans (floorOrder initialHeight low strict)))

/-- A ray aligned with the end of a ceiling gap is on the opposite
folded side from a turn incident to that gap. -/
private theorem ceiling_end_ray_opposite_turn
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {p : Gap word} {j k : Fin word.length} (ray : (word.get j).switchWalls = true)
    (turn : (word.get k).switchWalls = false) (incident : GapIncident p k)
    (atEnd : x (markerPoint j) = x (gapLeft word p) ∨ x (markerPoint j) = x (gapRight word p)) :
    j.val % 2 ≠ k.val % 2 := by
  intro side
  have station : IsStation word (markerPoint k) := by
    have idx : (markerPoint k).val-1 = k.val := by simp [markerPoint]
    rw [IsStation,idx,List.getElem?_eq_getElem k.isLt]
    change word[k.val].switchWalls = false at turn
    cases read : word[k.val] <;> simp_all [Junction.switchWalls]
  have apart : x (markerPoint k) ≠ x (markerPoint j) := by
    intro same
    have eq := stations station same
    have kj : k = j := Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
    exact Bool.false_ne_true (turn.symm.trans (kj.symm ▸ ray))
  have kEnd : x (markerPoint k) = x p.castSucc ∨ x (markerPoint k) = x p.succ := by
    rcases incident with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have jEnd : x (markerPoint j) = x p.castSucc ∨ x (markerPoint j) = x p.succ := by
    cases travel : goingRight word p.val <;>
      simpa [gapLeft,gapRight,travel,or_comm] using atEnd
  have sameParity (s : WordPoint word) (atS : x (markerPoint j) = x s) :
      (markerPoint k).val % 2 = s.val % 2 := by
    have eq := RayStationStack.coincident_point_parity order injective stations checked atS
    change (j.val+1)%2 = _ at eq
    change (k.val+1)%2 = _
    omega
  rcases kEnd with kStart | kFinish <;> rcases jEnd with jStart | jFinish
  · exact apart (kStart.trans jStart.symm)
  · have pK : k.val+1 = p.val := by
      rcases incident with h | h
      · have same : x p.succ = x p.castSucc := by simpa [h,markerPoint] using kStart
        cases dir : goingRight word p.val <;>
          simpa [gapLeft,gapRight,dir,same] using order.gaps p
      · exact (congrArg Fin.val h).symm
    have eq := sameParity p.succ jFinish
    change (k.val+1)%2 = (p.val+1)%2 at eq
    omega
  · have pK : k.val = p.val := by
      rcases incident with h | h
      · exact (congrArg Fin.val h).symm
      · have same : x p.castSucc = x p.succ := by simpa [h,markerPoint] using kFinish
        cases dir : goingRight word p.val <;>
          simpa [gapLeft,gapRight,dir,same] using order.gaps p
    have eq := sameParity p.castSucc jStart
    change (k.val+1)%2 = p.val%2 at eq
    omega
  · exact apart (kFinish.trans jFinish.symm)

private theorem sideChainPrefix_mem_part
    {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count) (stop : Fin (count+1))
    (first : Bool) (phase : Nat) (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin count, k.val < stop.val →
      (chain.ray k).val.val % 2 = (phase+k.val)%2)
    {i : Fin (stop.val+1)} {p : Gap word} :
    p ∈ (sideChainPrefix chain first stations checked stop phase alternates).part i ↔
      chain.Owns (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i) p := by
  classical
  rw [RayChainPartition.mem_part]
  let lifted : Fin (count+1) := Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i
  change (p ∈ chain.columns.filter (fun q => chain.index q ≤ stop) ∧
    (if h : chain.index p ≤ stop then (⟨(chain.index p).val,Nat.lt_succ_of_le h⟩ : Fin (stop.val+1)) else 0) = i)
    ↔ chain.Owns lifted p
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨⟨mem,kept⟩,key⟩
    rw [dite_eq_left kept] at key
    apply (chain.index_eq_iff_owns checked mem).mp
    exact Fin.ext (congrArg (fun k : Fin (stop.val+1) => k.val) key)
  · intro own
    have mem := chain.mem_columns.mpr ⟨lifted,own⟩
    have atKey := (chain.index_eq_iff_owns checked mem).mpr own
    have h : chain.index p ≤ stop := by rw [atKey]; exact Nat.le_of_lt_succ i.isLt
    exact ⟨⟨mem,h⟩,by rw [dite_eq_left h]; exact Fin.ext (congrArg (fun k : Fin (count+1) => k.val) atKey)⟩

/-- The cuts leaving a retained child, except for the cut immediately
before the suffix, lie on its boundary in the open chain. -/
private theorem side_prefix_exterior_cut
    {top : Gap word} {cut : CeilingCut x top} {count : Nat}
    (chain : CeilingSideChain order injective cut false count) (stop : Fin (count+1))
    (first : Bool) (phase : Nat) (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin count, k.val < stop.val →
      (chain.ray k).val.val % 2 = (phase+k.val)%2)
    {initial : Gap word}
    (columns : (chain.columns.filter fun p => chain.index p ≤ stop) = suffixColumns word.length initial.val)
    {i : Fin (stop.val+1)} {p : Gap word} {j : Fin word.length}
    (inPart : p ∈ (sideChainPrefix chain first stations checked stop phase alternates).part i)
    (port : GapIncident p j)
    (leaves : ¬ RetainedCut ((sideChainPrefix chain first stations checked stop phase alternates).part i) j) :
    (p = initial ∧ j.succ = initial) ∨
    ((word.get j).switchWalls = true ∧
      ((x (gapLeft word p) = x (markerPoint j) ∧
        x (markerPoint j) = (chain.component (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i)).spanLeft) ∨
       (i.val < stop.val ∧ x (gapRight word p) = x (markerPoint j) ∧
        x (markerPoint j) = (chain.component (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i)).spanRight))) := by
  let partialChain := sideChainPrefix chain first stations checked stop phase alternates
  let lifted : Fin (count+1) := Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i
  have pKeep := (partialChain.mem_part.mp inPart).1
  change p ∈ chain.columns.filter (fun q => chain.index q ≤ stop) at pKeep
  have pIndex := (chain.index_eq_iff_owns checked (Finset.mem_filter.mp pKeep).1).mpr
    ((sideChainPrefix_mem_part chain stop first phase stations checked alternates).mp inPart)
  by_cases remains : RetainedCut (chain.columns.filter fun q => chain.index q ≤ stop) j
  · have retained : RetainedCut chain.columns j :=
      ⟨(Finset.mem_filter.mp remains.1).1,(Finset.mem_filter.mp remains.2).1⟩
    have cross : chain.index j.castSucc ≠ chain.index j.succ := by
      intro same
      have equal : partialChain.index j.castSucc = partialChain.index j.succ := by
        change (if h : chain.index j.castSucc ≤ stop then _ else _) =
          (if h : chain.index j.succ ≤ stop then _ else _)
        rw [dite_eq_left (Finset.mem_filter.mp remains.1).2,dite_eq_left (Finset.mem_filter.mp remains.2).2]
        exact Fin.ext (congrArg (fun k : Fin (count+1) => k.val) same)
      have key := (partialChain.mem_part.mp inPart).2
      exact leaves ⟨partialChain.mem_part.mpr ⟨remains.1,port.elim (fun h => h ▸ key)
          (fun h => equal.trans (h ▸ key))⟩,
        partialChain.mem_part.mpr ⟨remains.2,port.elim (fun h => equal.symm.trans (h ▸ key)) (fun h => h ▸ key)⟩⟩
    obtain ⟨k,ray,idxL,idxR,aligned⟩ := chain.contact_of_retained_cut checked retained cross
    obtain ⟨atLeft,atRight⟩ := adjacent_ray_gaps j ray
    have on : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
      cases turn : goingRight word j.val <;> simpa [leftTunnelColumn,rightTunnelColumn,turn,or_comm,GapIncident] using port
    have keptRight : rightTunnelColumn word j ∈ chain.columns.filter (fun q => chain.index q ≤ stop) := by
      cases h : goingRight word j.val
      · simpa [rightTunnelColumn,h] using remains.1
      · simpa [rightTunnelColumn,h] using remains.2
    have before : k.val < stop.val := by
      have h := (Finset.mem_filter.mp keptRight).2
      rw [idxR] at h
      exact h
    refine Or.inr ⟨ray,?_⟩
    rcases on with rfl | rfl
    · have same : k.castSucc = lifted := idxL.symm.trans pIndex
      have idx : k.val = i.val := congrArg (fun t : Fin (count+1) => t.val) same
      exact Or.inr ⟨by omega, congrArg x atLeft,
        aligned.trans ((chain.leftEnd k).symm.trans (congrArg (fun q => (chain.component q).spanRight) same))⟩
    · have same : k.succ = lifted := idxR.symm.trans pIndex
      exact Or.inl ⟨congrArg x atRight,
        aligned.trans ((chain.rightStart k).symm.trans (congrArg (fun q => (chain.component q).spanLeft) same))⟩
  · have full : initial.val ≤ p.val := mem_suffixColumns.mp (columns ▸ pKeep)
    rcases port with rfl | rfl
    · exact False.elim (remains ⟨pKeep, columns.symm ▸ mem_suffixColumns.mpr (full.trans (Nat.le_succ _))⟩)
    · have eq : j.succ = initial := Fin.ext (by
        by_contra neq
        change j.val+1 ≠ initial.val at neq
        have h : initial.val ≤ j.val := by change initial.val ≤ j.val+1 at full; omega
        exact remains ⟨columns.symm ▸ mem_suffixColumns.mpr h,pKeep⟩)
      exact Or.inl ⟨eq,eq⟩

private theorem word_gap_forward (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (p : Gap word) :
    goingRight word p.val = (gapSegment order injective p).run.forward := by
  have ordered := order.gaps p
  have ends := gapSegment_traversalEndpoints order injective checked p
  have shape := (gapSegment order injective p).nonempty checked
  cases wordDir : goingRight word p.val <;> cases runDir : (gapSegment order injective p).run.forward <;>
    simp only [Segment.traversalEndpoints,wordDir,runDir,gapLeft,gapRight,Bool.false_eq_true,
      ↓reduceIte,Prod.mk.injEq] at ordered ends shape ⊢ <;> omega

private theorem floor_gaps_follow_descending_order (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {b : Run} (bMem : b ∈ drawWord x height) (direction : b.forward = false)
    {p q : Gap word} (atP : height (gapRun word p) = b.height) (atQ : height (gapRun word q) = b.height)
    (pq : p < q) : x (gapRight word q) ≤ x (gapLeft word p) := by
  have runP := drawWord_run_eq_of_height injective (gapSegment order injective p).runMem bMem
    ((gapSegment_height order injective p).trans atP)
  have runQ := drawWord_run_eq_of_height injective (gapSegment order injective q).runMem bMem
    ((gapSegment_height order injective q).trans atQ)
  have pDir := (word_gap_forward order injective checked p).trans ((congrArg Run.forward runP).trans direction)
  have qDir := (word_gap_forward order injective checked q).trans ((congrArg Run.forward runQ).trans direction)
  have same := injective (atP.trans atQ.symm)
  have coord := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
    (s := p.succ) (u := q.castSucc) (Nat.le_succ _) (Nat.le_succ _) pq
  simpa [gapLeft,gapRight,pDir,qDir] using coord

private structure NestedAscentSuffix (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (entry : Nat) (head : Mark) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  count : Nat
  chain : CeilingSideChain order injective cut false count
  stop : Fin (count+1)
  initial : Gap word
  lastAscent : Gap word
  columns : (chain.columns.filter fun p => chain.index p ≤ stop) = suffixColumns word.length initial.val
  initialOwn : chain.Owns stop initial
  initialBounds : x (gapLeft word initial) = head.1 ∧ entry < x (gapRight word initial)
  initialHeight : height (gapRun word initial) = 0
  lastRoot : gapSegment order injective lastAscent = (chain.component stop).lower.val.ofBelowHeight
  lastHeight : height (gapRun word lastAscent) = 2
  lastRight : x (gapRight word lastAscent) = entry
  ascentRoots : ∀ i : Fin (count+1), i ≤ stop →
    ∃ p, gapSegment order injective p = (chain.component i).lower.val.ofBelowHeight ∧
      height (gapRun word p) = 2 ∧ x (gapLeft word p) = (chain.component i).spanLeft ∧
      (i < stop → x (gapRight word p) = (chain.component i).spanRight)

private theorem nested_ascent_suffix
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (first : Bool) {floor foot entry far : Nat} {am bm cm dm : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    (aBounds : ∀ marker ∈ am, marker.1 < floor) {head : Mark} (firstMark : dm.head? = some head)
    (nearHead : head.1+1 = entry) :
    Nonempty (NestedAscentSuffix order injective entry head) := by
  let a : Run := ⟨0,far,3,am⟩
  let b : Run := ⟨far,floor,0,bm⟩
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  change drawWord x height = [a,b,c,d] at drawn
  have bMem : b ∈ drawWord x height := drawn.symm ▸ (by simp : b ∈ [a,b,c,d])
  have cMem : c ∈ drawWord x height := drawn.symm ▸ (by simp : c ∈ [a,b,c,d])
  have bDir : b.forward = false := decide_eq_false (floorFoot.trans (footEntry.trans entryFar)).not_gt
  have cLeft : c.left = floor := min_eq_left (floorFoot.trans footEntry).le
  have cRight : c.right = entry := max_eq_right (floorFoot.trans footEntry).le
  have dRight : d.right = entry := max_eq_left footEntry.le
  let seg := gapSegment order injective
  have hAt (p : Gap word) :
      height (gapRun word p) =
        if p.val ≤ am.length then 3 else if p.val ≤ am.length+bm.length+1 then 0
        else if p.val ≤ am.length+bm.length+cm.length+2 then 2 else 1 := by
    simpa only [a,b,c,d] using four_run_gap_height order drawn p
  obtain ⟨top,cut,count,chain,atTop,columns,band⟩ := normalized_valley_suffix_chain order injective stations
    checked first drawn floorPos floorFoot footEntry entryFar aBounds
  have gHigh : height (gapRun word top) = 3 := by simp [hAt,atTop]
  have afterTop (p : Gap word) : height (gapRun word p) < 3 ↔ top.val < p.val := by
    rw [hAt,atTop]
    split_ifs <;> omega
  have allBelow (p : Gap word) (low : height (gapRun word p) < 3) : p ∈ chain.columns :=
    columns.symm ▸ mem_suffixColumns.mpr ((afterTop p).mp low)
  obtain ⟨_,_,armCovered⟩ := nested_valley_coverage order injective checked drawn floorFoot footEntry entryFar
  obtain ⟨stop,lastAscent,lastRoot,lastHeight,lastRight,ascentRoots,floorRoots⟩ :=
    side_prefix_of_nested_ascent chain checked gHigh allBelow cMem (by rfl)
      (fun p low => cLeft.trans_le (band p ((afterTop p).mp low)).2.1) armCovered
  obtain ⟨initial,initialHeight,initialLeft,initialRight⟩ :=
    floor_gap_at_tight_descent order injective checked drawn floorFoot footEntry entryFar firstMark nearHead
  have lastEnd : x (gapRight word lastAscent) = entry := lastRight.trans cRight
  have initialEdge : x (gapLeft word initial) < entry := by omega
  have overlap : GapOverlap x initial lastAscent := ⟨initialEdge.trans_eq lastEnd.symm,
    (order.gaps lastAscent).trans (lastEnd.trans_lt initialRight)⟩
  have lastOwn : chain.Owns stop lastAscent := by rw [CeilingSideChain.Owns,← lastRoot]; exact Within.refl _
  obtain ⟨i,own⟩ := chain.mem_columns.mp (allBelow initial (initialHeight.symm ▸ (by decide : 0 < 3)))
  have same := chain.owner_eq_of_overlap checked own lastOwn overlap
  have initialOwn : chain.Owns stop initial := same ▸ own
  have cols := ascent_prefix_columns chain stop checked initialHeight ⟨initialEdge,initialRight⟩
    (fun i hi => by
      obtain ⟨p,root,high,_,_⟩ := ascentRoots i hi
      have run := drawWord_run_eq_of_height injective (seg p).runMem cMem
        ((gapSegment_height order injective p).trans high)
      refine ⟨p,root,?_⟩
      have bounds := (seg p).bounds checked
      rw [show (seg p).run = c from run,cRight] at bounds
      exact bounds.2)
    (fun i hi => by
      obtain ⟨p,root,low,left⟩ := floorRoots i hi
      exact ⟨p,side_chain_child_singleton_floor chain checked root low,low,cRight.symm.trans_le left⟩)
    (fun hp hq pq => floor_gaps_follow_descending_order order injective checked bMem bDir hp hq pq)
    ?_ ?_ ?_
  · exact ⟨⟨top,cut,count,chain,stop,initial,lastAscent,cols,initialOwn,⟨initialLeft,initialRight⟩,
      initialHeight,lastRoot,lastHeight,lastEnd,ascentRoots⟩⟩
  · intro q mem before
    have after := mem_suffixColumns.mp (columns ▸ mem)
    have initialFloor := initialHeight
    rw [hAt] at initialFloor ⊢
    rw [atTop] at after
    change q.val < initial.val at before
    split_ifs at initialFloor ⊢ <;> omega
  · intro q late
    apply allBelow
    exact (afterTop q).mpr (((afterTop initial).mp (initialHeight.symm ▸ (by decide : 0 < 3))).trans_le late)
  · intro s low hit
    have mem : s.run ∈ [a,b,c,d] := (congrArg (fun runs => s.run ∈ runs) drawn).mp s.runMem
    have bounds := s.bounds checked
    change s.run.height < (gapSegment order injective top).run.height at low
    rw [gapSegment_height,gHigh] at low
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq | eq | eq | eq <;> rw [eq] at low bounds
    · exact (Nat.lt_irrefl 3 low).elim
    · have root : (seg initial).run = b :=
        drawWord_run_eq_of_height injective (seg initial).runMem bMem
          ((gapSegment_height order injective _).trans initialHeight)
      have point := b.segment_endpoints_mem (root ▸ (seg initial).segmentMem)
      exact b.no_point_inside_segment (List.all_eq_true.mp (ordered_of_check checked) b bMem)
        (eq ▸ s.segmentMem) point.2 hit
    · exact initialRight.not_ge (hit.2.le.trans (bounds.2.trans_eq cRight))
    · exact initialRight.not_ge (hit.2.le.trans (bounds.2.trans_eq dRight))

/-- A lower port at a ray boundary can use the end parity certified by
another spanning gap of the same child. -/
private theorem covered_ray_port_side
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    {j : Fin word.length} {p : Gap word} (lower : p ∈ chain.lowerColumns)
    (atLeft : x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) = x (gapLeft word g) ∨
      x (gapRight word p) = x (markerPoint j) ∧ x (markerPoint j) = x (gapRight word g))
    (spanWitness : ∀ i : Fin (m+1), ∃ q, chain.Spans i q)
    (barrier : ∀ s : Segment (drawWord x height), s.height ≤ height (gapRun word g) →
      ¬ (s.left < x (markerPoint j) ∧ x (markerPoint j) < s.right)) :
    (chain.Owns 0 p ∧ j.val % 2 = (chain.phase+1)%2) ∨
      (chain.Owns (Fin.last m) p ∧ j.val % 2 = (chain.phase+m)%2) := by
  let seg := gapSegment order injective
  obtain ⟨i,own⟩ := chain.mem_lowerColumns.mp lower
  obtain ⟨q,span⟩ := spanWitness i
  let root := (chain.component i).val.val.ofBelowHeight
  have spanEq := spans_ofBelowHeight (chain.component i).val.val
  have pWithin : (seg p).Within root := own
  have pLeft (left : x (gapLeft word p) = x (markerPoint j)) :
      root.spanLeft = x (markerPoint j) := by
    have rootLow : root.height < (seg g).height := (mem_belowHeight.mp (chain.component i).val.val.runMem).2
    have gRank : (seg g).height = height (gapRun word g) := gapSegment_height order injective g
    have stays {s : Segment (drawWord x height)} (inside : s.Within root) :
        x (markerPoint j) ≤ s.left := by
      have path : ConnectedBelow root.height (seg p) s := ConnectedBelow.trans pWithin inside.symm
      have chain := path.2.2
      clear path inside
      induction chain with
      | refl => exact left.symm.le
      | tail _ edge ih =>
        have ne := barrier _ (edge.2.1.trans (rootLow.le.trans_eq gRank))
        exact Nat.le_of_not_gt fun before => ne ⟨before,ih.trans_lt edge.2.2.1⟩
    obtain ⟨s,inside,hs⟩ := root.spanLeft_attained
    exact ((span_bounds pWithin).1.trans_eq left).antisymm ((stays inside).trans_eq hs)
  have pRight (right : x (gapRight word p) = x (markerPoint j)) :
      root.spanRight = x (markerPoint j) := by
    have rootLow : root.height < (seg g).height := (mem_belowHeight.mp (chain.component i).val.val.runMem).2
    have gRank : (seg g).height = height (gapRun word g) := gapSegment_height order injective g
    have stays {s : Segment (drawWord x height)} (inside : s.Within root) :
        s.right ≤ x (markerPoint j) := (ConnectedBelow.trans pWithin inside.symm).stays_left_of right.le
      (fun r low => barrier r (low.trans (rootLow.le.trans_eq gRank)))
    obtain ⟨s,inside,hs⟩ := root.spanRight_attained
    exact (hs.symm.trans_le (stays inside)).antisymm (right.symm.trans_le (span_bounds pWithin).2)
  have exterior :
      (x (gapLeft word q) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (x (gapRight word q) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j)) := by
    rcases atLeft with ⟨position,hg⟩ | ⟨position,hg⟩
    · exact Or.inl ⟨span.2.1.trans (spanEq.1.symm.trans (pLeft position)),hg.le⟩
    · exact Or.inr ⟨span.2.2.trans (spanEq.2.symm.trans (pRight position)),hg.symm.le⟩
  have parity := chain.spanning_ray_port_uses_exposed_end stations checked opposite span exterior
  rcases parity with ⟨endSpan,endSide⟩ | ⟨endSpan,endSide⟩
  · exact Or.inl ⟨(chain.owns_unique checked span.1 endSpan.1) ▸ own,endSide⟩
  · exact Or.inr ⟨(chain.owns_unique checked span.1 endSpan.1) ▸ own,endSide⟩

/-- A unit gap on the intermediate run overlaps at most one floor
gap, and that floor gap spans the intermediate gap's entire child. -/
private theorem unit_upper_child_spanned_by_floor
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = 0 ∨ height (gapRun word p) = 1)
    {i : Fin (m+1)} {p q : Gap word}
    (ownsQ : chain.Owns i q) (qLevel : height (gapRun word q) = 1)
    (pLevel : height (gapRun word p) = 0) (touch : GapOverlap x p q)
    (unit : x (gapRight word q) = x (gapLeft word q)+1) :
    chain.Spans i p := by
  obtain ⟨cap,capMem,shape⟩ := chain.two_level_child checked levels (by decide : 0 < 1) i
  rcases shape with ⟨low,alone⟩ | ⟨high,owns⟩
  · have same := (alone q).mp ownsQ
    rw [same,low] at qLevel
    omega
  · have atCap := ((owns q).mp ownsQ).resolve_right (fun h => by omega)
    subst cap
    have same (r : Gap word) (low : height (gapRun word r) = 0) (near : GapOverlap x r q) : r = p := by
      by_contra ne
      have overlap : GapOverlap x r p := by
        unfold GapOverlap at touch near ⊢
        omega
      exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective (low.trans pLevel.symm))
    apply chain.spans_of_contains_ends checked ((owns p).mpr (Or.inr ⟨pLevel,touch⟩))
    intro r belongs
    rcases (owns r).mp belongs with rfl | ⟨low,near⟩
    · unfold GapOverlap at touch
      omega
    · rw [same r low near]
      exact ⟨le_rfl,le_rfl⟩

private theorem left_turn_floor_port_spans
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    (levels : ∀ p : Gap word, height (gapRun word p) < height (gapRun word g) →
      height (gapRun word p) = 0 ∨ height (gapRun word p) = 1)
    {i : Fin (m+1)} {p : Gap word} (pOwn : chain.Owns i p) (pLevel : height (gapRun word p) = 0)
    (unitUnder : ∀ q, height (gapRun word q) = 1 → GapOverlap x p q →
      x (gapRight word q) = x (gapLeft word q)+1) :
    chain.Spans i p := by
  obtain ⟨q,qOwn,shape⟩ := chain.two_level_child checked levels (by decide : 0 < 1) i
  rcases shape with ⟨_,one⟩ | ⟨high,owns⟩
  · have h := (one p).mp pOwn
    subst q
    apply chain.spans_of_contains_ends checked pOwn
    intro r rOwn
    rw [(one r).mp rOwn]
    exact ⟨le_rfl,le_rfl⟩
  · rcases (owns p).mp pOwn with eq | ⟨_,overlap⟩
    · rw [eq,high] at pLevel
      omega
    · exact unit_upper_child_spanned_by_floor chain checked levels qOwn high pLevel overlap (unitUnder q high overlap)

/-- Read the two stations at either end of the ascent from the drawn
four-run valley. -/
private theorem valley_ascent_turn_coordinates
    {am bm cm dm : List Mark} {floor foot entry far : Nat}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (j : Fin word.length) :
    (j.val = am.length+bm.length+1 → x (markerPoint j) = floor) ∧
    (j.val = am.length+bm.length+cm.length+2 → x (markerPoint j) = entry) := by
  have all := (junctionAbscissas_drawWord x height).symm
  rw [drawn] at all
  have read := congrArg (fun marks : List Nat => marks[j.val]?) all
  have atJ : (List.finRange word.length)[j.val] = j := Fin.ext (by simp)
  simp only [List.getElem?_map,List.getElem?_eq_getElem (by simp : j.val < (List.finRange word.length).length),
    Option.map_some,atJ,junctionAbscissas,List.append_assoc,List.append_nil,Function.comp_apply] at read
  constructor
  · intro idx
    let pre := am.map Prod.fst ++ [far] ++ bm.map Prod.fst
    have len : pre.length = j.val := by rw [idx]; simp [pre]; omega
    have readFloor : (pre ++ (floor :: (cm.map Prod.fst ++ (entry :: dm.map Prod.fst))))[j.val]? = some floor := by
      rw [List.getElem?_append_right len.le,← len,Nat.sub_self]
      rfl
    have eq := read.symm
    simp only [pre,List.append_assoc,List.singleton_append] at readFloor
    exact Option.some.inj (eq.symm.trans readFloor)
  · intro idx
    let pre := am.map Prod.fst ++ [far] ++ bm.map Prod.fst ++ [floor] ++ cm.map Prod.fst
    have len : pre.length = j.val := by rw [idx]; simp [pre]; omega
    have readEntry : (pre ++ (entry :: dm.map Prod.fst))[j.val]? = some entry := by
      rw [List.getElem?_append_right len.le,← len,Nat.sub_self]
      rfl
    have eq := read.symm
    simp only [pre,List.append_assoc,List.singleton_append] at readEntry
    exact Option.some.inj (eq.symm.trans readEntry)

/-- A turn retained by a covered ascent gap uses the floor at the west
station or the final descent at the east station. -/
private theorem nested_ascent_incident_turn
    (order : WordDrawingOrder x height) (checked : check (drawWord x height) = true)
    {am bm cm dm : List Mark} {floor foot entry far : Nat}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (inner : CoveredCeilingChain order injective g m) (high : height (gapRun word g) = 2)
    {j : Fin word.length} (incident : IncidentCut inner.lowerColumns g j) :
    (j.val = am.length+bm.length+1 ∧ x (markerPoint j) = floor ∧
      height (gapRun word (portColumn g j)) = 0) ∨
    (j.val = am.length+bm.length+cm.length+2 ∧ x (markerPoint j) = entry ∧
      height (gapRun word (portColumn g j)) = 1) := by
  have range (p : Gap word) :
      height (gapRun word p) =
        if p.val ≤ am.length then 3 else if p.val ≤ am.length+bm.length+1 then 0
        else if p.val ≤ am.length+bm.length+cm.length+2 then 2 else 1 :=
    four_run_gap_height order drawn p
  have ends := valley_ascent_turn_coordinates drawn j
  have lowOf {p : Gap word} (mem : p ∈ inner.lowerColumns) :
      height (gapRun word p) < height (gapRun word g) := by
    simpa only [Segment.height,gapSegment_height] using ((inner.mem_lowerColumns_iff_within checked).mp mem).1
  have notLower : g ∉ inner.lowerColumns := fun h => (lt_irrefl _) (lowOf h)
  rcases incident with ⟨same,port⟩ | ⟨same,port⟩
  · have low := lowOf port
    have heightG := high
    rw [← same,range] at heightG
    rw [← same,range,range] at low
    change (if j.val ≤ _ then _ else if j.val ≤ _ then _ else if j.val ≤ _ then _ else _) = _ at heightG
    have idx : j.val = am.length+bm.length+cm.length+2 := by
      change (if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else _) <
        (if j.val ≤ _ then _ else if j.val ≤ _ then _ else if j.val ≤ _ then _ else _) at low
      split_ifs at heightG low <;> omega
    right
    refine ⟨idx,ends.2 idx,?_⟩
    rw [portColumn,ite_eq_left same,range]
    change (if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else _) = _
    split_ifs <;> omega
  · have low := lowOf port
    have heightG := high
    have other : j.castSucc ≠ g := fun eq => notLower (eq ▸ port)
    rw [← same,range] at heightG
    rw [← same,range,range] at low
    change (if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else _) = _ at heightG
    have idx : j.val = am.length+bm.length+1 := by
      change (if j.val ≤ _ then _ else if j.val ≤ _ then _ else if j.val ≤ _ then _ else _) <
        (if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else if j.val+1 ≤ _ then _ else _) at low
      split_ifs at heightG low <;> omega
    left
    refine ⟨idx,ends.1 idx,?_⟩
    rw [portColumn,ite_eq_right other,range]
    change (if j.val ≤ _ then _ else if j.val ≤ _ then _ else if j.val ≤ _ then _ else _) = _
    split_ifs <;> omega

/-- The east turn and the first cut beyond it bound the unit gap at the
start of the final descent. -/
private theorem nested_right_port
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {am bm cm dm : List Mark} {floor foot entry far : Nat}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorEntry : floor < entry) (footEntry : foot < entry)
    {head tail : Mark} (hd : dm.head? = some head) (tl : dm.getLast? = some tail)
    (nearHead : head.1+1 = entry) (nearTail : foot+1 = tail.1) :
    ∃ (east firstRay : Fin word.length), east.val = am.length+bm.length+cm.length+2 ∧
      firstRay.castSucc = east.succ ∧ x (markerPoint firstRay) = head.1 ∧
      height (gapRun word east.castSucc) = 2 ∧ height (gapRun word east.succ) = 1 ∧
      x (gapRight word east.castSucc) = entry ∧ x (gapRight word east.succ) = entry ∧
      x (gapLeft word east.succ) = head.1 := by
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  have words := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  have len : word.length = am.length+bm.length+cm.length+dm.length+3 := by
    rw [words]
    simp [RayDiagram.word]
    omega
  have nonempty : dm ≠ [] := by intro eq; rw [eq] at hd; contradiction
  have lenD := List.length_pos_iff.mpr nonempty
  let east : Fin word.length := ⟨am.length+bm.length+cm.length+2,by omega⟩
  let firstRay : Fin word.length := ⟨east.val+1,by dsimp [east]; omega⟩
  have heightsC : height (gapRun word east.castSucc) = 2 := by
    rw [four_run_gap_height order drawn]
    dsimp [east]
    split_ifs <;> omega
  have heightsD : height (gapRun word east.succ) = 1 := by
    rw [four_run_gap_height order drawn]
    dsimp [east]
    split_ifs <;> omega
  have cm : c ∈ drawWord x height := drawn.symm ▸ (by simp [c])
  have dm : d ∈ drawWord x height := drawn.symm ▸ (by simp [d])
  have cRun := drawWord_run_eq_of_height injective (gapSegment order injective east.castSucc).runMem cm
    ((gapSegment_height order injective east.castSucc).trans heightsC)
  have dRun := drawWord_run_eq_of_height injective (gapSegment order injective east.succ).runMem dm
    ((gapSegment_height order injective east.succ).trans heightsD)
  have cDir : goingRight word east.castSucc.val = true := by
    rw [word_gap_forward order injective checked,cRun]
    exact decide_eq_true floorEntry
  have dDir : goingRight word east.succ.val = false := by
    rw [word_gap_forward order injective checked,dRun]
    exact decide_eq_false footEntry.not_gt
  have eastX := (valley_ascent_turn_coordinates drawn east).2 rfl
  have cEnd : x (gapRight word east.castSucc) = entry := by
    simp only [gapRight,cDir,ite_true]
    exact eastX
  have dEnd : x (gapRight word east.succ) = entry := by
    simp only [gapRight,dDir,Bool.false_eq_true,ite_false]
    exact eastX
  have unit := (last_run_shape order drawn rfl hd tl nearHead nearTail ⟨rfl,rfl,rfl,rfl⟩
    east.succ heightsD).1 (Or.inl rfl)
  have left : x (gapLeft word east.succ) = head.1 := by omega
  have rayX : x (markerPoint firstRay) = head.1 := by
    have same : markerPoint firstRay = east.succ.succ := rfl
    rw [same]
    simpa only [gapLeft,dDir,Bool.false_eq_true,ite_false] using left
  exact ⟨east,firstRay,rfl,rfl,rayX,heightsC,heightsD,cEnd,dEnd,left⟩

private theorem nested_ascent_turn_ports
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {am bm cm dm : List Mark} {floor foot entry far : Nat}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorFoot : floor < foot) (footEntry : foot < entry)
    (inner : CoveredCeilingChain order injective g m) (high : height (gapRun word g) = 2)
    (shape : ∀ q : Gap word, height (gapRun word q) = 1 →
      x (gapRight word q) = x (gapLeft word q)+1 ∨
        ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
          height (gapRun word j.castSucc) = 1 ∧ height (gapRun word k.castSucc) = 1 ∧
          x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k))
    {initial : Gap word} (initialHeight : height (gapRun word initial) = 0)
    {head : Mark} (initialLeft : x (gapLeft word initial) = head.1)
    (_initialRight : entry < x (gapRight word initial)) (nearHead : head.1+1 = entry)
    {east : Fin word.length} (eastIndex : east.val = am.length+bm.length+cm.length+2)
    (eastC : height (gapRun word east.castSucc) = 2)
    (_eastD : height (gapRun word east.succ) = 1)
    (eastAtC : x (gapRight word east.castSucc) = entry) (eastAtD : x (gapRight word east.succ) = entry)
    (eastHead : x (gapLeft word east.succ) = head.1) :
    ∀ j, IncidentCut inner.lowerColumns g j →
      (j.val = am.length+bm.length+1 ∧ x (markerPoint j) = x (gapLeft word g) ∧
        inner.Spans 0 (portColumn g j)) ∨
      (j = east ∧ g = east.castSucc ∧ x (markerPoint j) = x (gapRight word g) ∧
        inner.Spans (Fin.last m) initial ∧
        x (gapLeft word (portColumn g j)) = x (gapLeft word initial) ∧
        GapOverlap x initial (portColumn g j) ∧
        height (gapRun word initial) < height (gapRun word (portColumn g j))) := by
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  have cMem : c ∈ drawWord x height := drawn.symm ▸ (by simp [c])
  have dMem : d ∈ drawWord x height := drawn.symm ▸ (by simp [d])
  let seg := gapSegment order injective
  have gRun := drawWord_run_eq_of_height injective (seg g).runMem cMem
    ((gapSegment_height order injective _).trans high)
  have cLeft : c.left = floor := min_eq_left (floorFoot.trans footEntry).le
  have cRight : c.right = entry := max_eq_right (floorFoot.trans footEntry).le
  have dLeft : d.left = foot := min_eq_right footEntry.le
  have gBounds := (seg g).bounds checked
  rw [show (seg g).run = c from gRun,cLeft,cRight] at gBounds
  have gLow : floor ≤ x (gapLeft word g) := gBounds.1
  have gHigh : x (gapRight word g) ≤ entry := gBounds.2
  have levels (p : Gap word) (low : height (gapRun word p) < height (gapRun word g)) :
      height (gapRun word p) = 0 ∨ height (gapRun word p) = 1 := by omega
  intro j inc
  have atEnd := inner.incident_turn_port_at_end stations checked inc
  rcases nested_ascent_incident_turn order checked drawn inner high inc with ⟨idx,xW,pLow⟩ | ⟨idx,xE,pHigh⟩
  · rcases atEnd with ⟨ownsW,atW,atPort⟩ | ⟨_,impossible,_⟩
    · refine Or.inl ⟨idx,atW,left_turn_floor_port_spans inner checked levels ownsW pLow ?_⟩
      intro q rank overlap
      rcases shape q rank with unit | ⟨l,r,lRay,_,lHigh,_,xL,_⟩
      · exact unit
      · have dRun := drawWord_run_eq_of_height injective (seg q).runMem dMem
          ((gapSegment_height order injective _).trans rank)
        have limits := (seg q).bounds checked
        rw [show (seg q).run = d from dRun,dLeft] at limits
        have lo : x (gapLeft word (portColumn g j)) < x (markerPoint l) :=
          (atPort.trans xW).trans_lt (floorFoot.trans_le (limits.1.trans_eq xL))
        have hi : x (markerPoint l) < x (gapRight word (portColumn g j)) :=
          xL.symm.trans_lt overlap.2
        have ray : ∃ color, toRay word[l.val] = some color := by
          cases label : word[l.val] <;> simp_all [Junction.switchWalls,toRay]
        obtain ⟨color,ray⟩ := ray
        obtain ⟨r,member,h,mark⟩ := drawWord_mark_of_order order ray
        have low : (seg (portColumn g j)).height ≤ r.height := by
          rw [Segment.height,gapSegment_height,pLow,h,lHigh]
          decide
        exact ((seg (portColumn g j)).no_cross_marker checked member mark low ⟨lo,hi⟩).elim
    · exact (gLow.not_gt ((order.gaps g).trans_eq (impossible.symm.trans xW))).elim
  · rcases atEnd with ⟨_,impossible,_⟩ | ⟨ownsE,atE,_⟩
    · exact (gHigh.not_gt ((xE.symm.trans impossible).trans_lt (order.gaps g))).elim
    · have jEast : j = east := Fin.ext (idx.trans eastIndex.symm)
      subst j
      have lastGap : g = east.castSucc := by
        by_contra ne
        have endEq := atE.symm.trans (xE.trans eastAtC.symm)
        have overlaps : GapOverlap x g east.castSucc := by
          refine ⟨(order.gaps g).trans_eq endEq, (order.gaps east.castSucc).trans_eq endEq.symm⟩
        exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlaps (injective (high.trans eastC.symm))
      have afterEast : portColumn g east = east.succ := by simp [portColumn,lastGap]
      have crossing : GapOverlap x initial (portColumn g east) := by
        rw [afterEast]
        exact ⟨(initialLeft.trans_lt (by omega : head.1 < entry)).trans_eq eastAtD.symm,
          eastHead.trans_lt (initialLeft.symm.trans_lt (order.gaps initial))⟩
      have unit : x (gapRight word (portColumn g east)) = x (gapLeft word (portColumn g east))+1 := by
        rw [afterEast,eastAtD,eastHead,nearHead]
      exact Or.inr ⟨rfl,lastGap,atE,
        unit_upper_child_spanned_by_floor inner checked levels ownsE pHigh initialHeight crossing unit,
        by rw [afterEast,eastHead,initialLeft],crossing,by omega⟩

private theorem ceiling_ray_at_end_is_barrier (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {p : Gap word} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (endpt : x (markerPoint j) = x (gapLeft word p) ∨ x (markerPoint j) = x (gapRight word p))
    (leftStation : (gapSegment order injective p).run.left ∈ stationAbscissas (drawWord x height))
    (rightStation : (gapSegment order injective p).run.right ∈ stationAbscissas (drawWord x height))
    (s : Segment (drawWord x height)) (low : s.height ≤ height (gapRun word p)) :
    ¬ (s.left < x (markerPoint j) ∧ x (markerPoint j) < s.right) := by
  let g := gapSegment order injective p
  have read : ∃ color, toRay word[j.val] = some color := by
    change word[j.val].switchWalls = true at ray
    cases label : word[j.val] <;> simp_all [Junction.switchWalls,toRay]
  obtain ⟨color,read⟩ := read
  obtain ⟨r,member,_,marked⟩ := drawWord_mark_of_order order read
  have noStation := (RunConnections.of_check checked).marks r member _ marked
  have lower : x (markerPoint j) ≠ g.run.left := fun eq => noStation (eq.symm ▸ leftStation)
  have upper : x (markerPoint j) ≠ g.run.right := fun eq => noStation (eq.symm ▸ rightStation)
  have bounds := g.bounds checked
  have width := g.nonempty checked
  have ⟨lo,hi⟩ : g.run.left ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ g.run.right := by
    change x (markerPoint j) = g.left ∨ x (markerPoint j) = g.right at endpt
    rcases endpt with eq | eq <;> rw [eq] <;> omega
  have onPoints : x (markerPoint j) ∈ g.run.points := by
    obtain ⟨first,last⟩ := g.run.segment_endpoints_mem g.segmentMem
    exact endpt.elim (fun h => h.symm ▸ first) (fun h => h.symm ▸ last)
  obtain ⟨tip,hm,eq⟩ := g.run.marker_of_interior_point onPoints (lt_of_le_of_ne lo lower.symm)
    (lt_of_le_of_ne hi upper)
  rw [← eq]
  exact s.no_cross_marker checked g.runMem hm (low.trans_eq (gapSegment_height order injective p).symm)

/-- An ascent cut into several marked gaps is assembled as an open
chain, with the falling floor exposed at its right overhang. -/
private theorem exposed_suffix_of_positioned_ascent (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {floor foot entry far : Nat} {am bm cm dm : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,am⟩,⟨far,floor,0,bm⟩,⟨floor,entry,2,cm⟩,⟨entry,foot,1,dm⟩])
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    (aBounds : ∀ marker ∈ am, marker.1 < floor)
    {head tail : Mark} (headMark : dm.head? = some head) (tailMark : dm.getLast? = some tail)
    (nearHead : head.1+1 = entry) (nearTail : foot+1 = tail.1) :
    ∃ result : ExposedSuffixOrder first word.get,
      ∀ j : Fin word.length, j.val < result.start → word.get j ≠ .west := by
  classical
  let a : Run := ⟨0,far,3,am⟩
  let b : Run := ⟨far,floor,0,bm⟩
  let c : Run := ⟨floor,entry,2,cm⟩
  let d : Run := ⟨entry,foot,1,dm⟩
  change drawWord x height = [a,b,c,d] at drawn
  let seg := gapSegment order injective
  have bMem : b ∈ drawWord x height := drawn.symm ▸ (by simp : b ∈ [a,b,c,d])
  have cMem : c ∈ drawWord x height := drawn.symm ▸ (by simp : c ∈ [a,b,c,d])
  have bDir : b.forward = false := decide_eq_false (floorFoot.trans (footEntry.trans entryFar)).not_gt
  have cLeft : c.left = floor := min_eq_left (floorFoot.trans footEntry).le
  have cRight : c.right = entry := max_eq_right (floorFoot.trans footEntry).le
  obtain ⟨data⟩ := nested_ascent_suffix order injective stations checked first drawn floorPos floorFoot footEntry
    entryFar aBounds headMark nearHead
  let chain := data.chain
  let stop := data.stop
  let initial := data.initial
  have hAt (p : Gap word) :
      height (gapRun word p) =
        if p.val ≤ am.length then 3 else if p.val ≤ am.length+bm.length+1 then 0
        else if p.val ≤ am.length+bm.length+cm.length+2 then 2 else 1 := by
    simpa only [a,b,c,d] using four_run_gap_height order drawn p
  have floorRange :
      am.length < initial.val ∧ initial.val ≤ am.length+bm.length+1 := by
    have h := data.initialHeight
    change height (gapRun word initial) = _ at h
    rw [hAt] at h
    split_ifs at h <;> omega
  let exit : Fin word.length := ⟨initial.val-1,by have := initial.isLt; omega⟩
  have exitAt : exit.succ = initial := Fin.ext (by change initial.val-1+1 = initial.val; omega)
  have exitCut : ¬ RetainedCut (suffixColumns word.length initial.val) exit := by
    intro kept
    have h := mem_suffixColumns.mp kept.1
    change initial.val ≤ initial.val-1 at h
    omega
  have initialDir : goingRight word initial.val = false := by
    rw [word_gap_forward order injective checked]
    have run := drawWord_run_eq_of_height injective (seg initial).runMem bMem
      ((gapSegment_height order injective initial).trans data.initialHeight)
    change (seg initial).run.forward = false
    rw [run,bDir]
  have exitX : x (gapRight word initial) = x (markerPoint exit) := by
    have point : initial.castSucc = markerPoint exit :=
      Fin.ext (by change initial.val = initial.val-1+1; omega)
    simp only [gapRight,initialDir,Bool.false_eq_true,ite_false,point]
  obtain ⟨east,firstRay,eastIndex,firstAfter,firstX,eastC,eastD,xEastC,xEastD,xHead⟩ :=
    nested_right_port order injective checked drawn (floorFoot.trans footEntry) footEntry
      headMark tailMark nearHead nearTail
  have exitParity : exit.val % 2 = east.val % 2 := by
    have next : firstRay.val = east.val+1 := congrArg Fin.val firstAfter
    have distinct := Blocks.opposite_sides_of_spanning_gap order injective stations checked
      (data.initialBounds.1.trans firstX.symm) exitX
    omega
  have lastIsEast : data.lastAscent = east.castSucc := by
    by_contra ne
    have ends : x (gapRight word data.lastAscent) = x (gapRight word east.castSucc) :=
      data.lastRight.trans xEastC.symm
    have ov : GapOverlap x data.lastAscent east.castSucc :=
      ⟨(order.gaps _).trans_eq ends,(order.gaps _).trans_eq ends.symm⟩
    exact DiagramCut.gap_run_ne_of_overlap order.gaps ne ov (injective (data.lastHeight.trans eastC.symm))
  obtain ⟨phase0,alt0⟩ := side_prefix_phase chain stop stations checked (fun i _ hi => by
    obtain ⟨p,_,_,left,right⟩ := data.ascentRoots i hi.le
    exact ⟨p,left,right hi⟩)
  let phase := if stop.val = 0 then exit.val else phase0
  have alternates (k : Fin data.count) (kept : k.val < stop.val) :
      (chain.ray k).val.val % 2 = (phase+k.val)%2 := by
    simpa [phase,Nat.ne_of_gt (Nat.zero_lt_of_lt kept)] using alt0 k kept
  have finalParity : (initial.val+1)%2 = (phase+stop.val)%2 := by
    by_cases none : stop.val = 0
    · have idx : initial.val = exit.val+1 := by dsimp [exit]; omega
      simp only [phase,none,ite_true,Nat.add_zero,idx]
      omega
    · let k : Fin data.count := ⟨stop.val-1,by have := stop.isLt; omega⟩
      have index : k.succ = stop := Fin.ext (by dsimp [k]; omega)
      have leftContact := chain.rightStart k
      rw [index] at leftContact
      obtain ⟨root,atRoot,_,left,_⟩ := data.ascentRoots stop le_rfl
      have rootEq : root = data.lastAscent :=
        (gapSegment_bijective order injective).1 (atRoot.trans data.lastRoot.symm)
      have contact : x (gapLeft word east.castSucc) = x (markerPoint (chain.ray k).val) := by
        rw [rootEq,lastIsEast] at left
        exact left.trans leftContact
      have past := Blocks.opposite_sides_of_spanning_gap order injective stations checked contact
        (xEastC.trans ((valley_ascent_turn_coordinates drawn east).2 eastIndex).symm)
      have prev : k.val < stop.val := by dsimp [k]; omega
      have alt := alternates k prev
      have start : exit.val+1 = initial.val := by dsimp [exit]; omega
      have stopAt : k.val+1 = stop.val := congrArg (fun t : Fin (data.count+1) => t.val) index
      omega
  let partition := sideChainPrefix chain first stations checked stop phase alternates
  have pInitial : initial ∈ partition.part (Fin.last stop.val) := by
    have idx : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) (Fin.last stop.val) = stop := Fin.ext rfl
    exact (sideChainPrefix_mem_part chain stop first phase stations checked alternates).mpr (idx.symm ▸ data.initialOwn)
  obtain ⟨coversC,coversD,_⟩ := nested_valley_coverage order injective checked drawn floorFoot footEntry entryFar
  have wordRead := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  let tag (mark : Mark) : Junction := if mark.2 = .north then .north else .south
  have form : word = (am.map tag ++ [Junction.east]) ++ bm.map tag ++ ([Junction.west] ++ cm.map tag ++ [Junction.east] ++ dm.map tag) := by
    simpa [RayDiagram.word,a,b,c,d,tag,List.append_assoc] using wordRead
  have floorRun : RayRun word (am.length+1) bm.length := ⟨by
    have size := congrArg List.length form
    simp [tag] at size
    omega,fun j lo hi => ray_of_mark_index form (by simpa using lo) (by simpa using hi)⟩
  have floorOnly (p : Gap word) : height (gapRun word p) = 0 ↔ p ∈ rayRunColumns word (am.length+1) bm.length := by
    rw [hAt,mem_rayRunColumns]
    by_cases left : p.val ≤ am.length
    · simp [left,show ¬ am.length+1 ≤ p.val by omega]
    by_cases middle : p.val ≤ am.length+bm.length+1
    · simp [left,middle,show am.length+1 ≤ p.val by omega,
        show p.val ≤ am.length+1+bm.length by omega]
    · have beyond : ¬ p.val ≤ am.length+1+bm.length := by omega
      by_cases ascent : p.val ≤ am.length+bm.length+cm.length+2 <;> simp [left,middle,ascent,beyond]
  have dShape p hp := (last_run_shape order drawn rfl headMark tailMark nearHead nearTail ⟨rfl,rfl,rfl,rfl⟩ p hp).2
  have children : ∀ i, Nonempty (partition.ChildOrder height i) := by
    intro i
    let lifted : Fin (data.count+1) := Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ stop.isLt)) i
    have before : lifted ≤ stop := Nat.le_of_lt_succ i.isLt
    obtain ⟨g,root,high,leftSpan,rightSpan⟩ := data.ascentRoots lifted before
    obtain ⟨m,⟨inner⟩⟩ := exists_covered_ceiling_chain order injective stations checked (coversC g high)
    have eq : partition.part i = insert g inner.lowerColumns := by
      ext p
      exact (sideChainPrefix_mem_part chain stop first phase stations checked alternates).trans
        (side_chain_owns_iff_covered_component chain checked inner root p)
    have levels (p : Gap word) (low : height (gapRun word p) < height (gapRun word g)) :
        height (gapRun word p) = 0 ∨ height (gapRun word p) = 1 := by omega
    obtain ⟨opposite,⟨under⟩⟩ := inner.two_level_orders first stations checked levels
      (by decide : 0 < 1) floorRun floorOnly (fun p h => (coversD p h).1) (fun p h => (coversD p h).2) dShape
    have spanWitness := inner.spans_of_unit_or_ray_endpoints checked levels (by decide : 0 < 1)
      (fun p h => (coversD p h).2) dShape
    have turnData := nested_ascent_turn_ports order injective stations checked drawn floorFoot footEntry
      inner high dShape data.initialHeight data.initialBounds.1 data.initialBounds.2 nearHead eastIndex
      eastC eastD xEastC xEastD xHead
    have turnSpans (j : Fin word.length) (inc : IncidentCut inner.lowerColumns g j) (_ : 0 < m) :
        (x (markerPoint j) = x (gapLeft word g) →
          x (gapRight word (portColumn g j)) = (inner.component 0).val.val.spanRight) ∧
        (x (markerPoint j) = x (gapRight word g) →
          x (gapLeft word (portColumn g j)) = (inner.component (Fin.last m)).val.val.spanLeft) := by
      rcases turnData j inc with ⟨_,left,span⟩ | ⟨_,_,right,span,align,_,_⟩
      · exact ⟨fun _ => span.2.2,fun wrong => (order.gaps g).ne (left.symm.trans wrong) |>.elim⟩
      · exact ⟨fun wrong => (order.gaps g).ne (wrong.symm.trans right) |>.elim,fun _ => align.trans span.2.1⟩
    have turns (j : Fin word.length) (inc : IncidentCut inner.lowerColumns g j) :=
      inner.turn_ports_use_exposed_ends stations checked opposite turnSpans inc
    have gRun : (seg g).run = c :=
      drawWord_run_eq_of_height injective (seg g).runMem cMem ((gapSegment_height order injective g).trans high)
    have gLeftStation : (seg g).run.left ∈ stationAbscissas (drawWord x height) := by
      rw [gRun,cLeft]
      exact (congrArg (fun rs => floor ∈ stationAbscissas rs) drawn).mpr (by simp [stationAbscissas,a,b,c,d])
    have gRightStation : (seg g).run.right ∈ stationAbscissas (drawWord x height) := by
      rw [gRun,cRight]
      exact (congrArg (fun rs => entry ∈ stationAbscissas rs) drawn).mpr (by simp [stationAbscissas,a,b,c,d])
    have exitData {j : Fin word.length} {p : Gap word} (leaves : ¬ RetainedCut (partition.part i) j)
        (port : GapIncident p j) (mem : p ∈ inner.lowerColumns) :
        (p = initial ∧ j = exit ∧ g = east.castSucc) ∨
          ((word.get j).switchWalls = true ∧
            (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) = x (gapLeft word g) ∨
             x (gapRight word p) = x (markerPoint j) ∧ x (markerPoint j) = x (gapRight word g))) := by
      have pm : p ∈ partition.part i := eq.symm ▸ Finset.mem_insert_of_mem mem
      rcases side_prefix_exterior_cut chain stop first phase stations checked alternates data.columns pm port leaves with
        ⟨rfl,atJ⟩ | ⟨ray,left | right⟩
      · have atExit : j = exit := Fin.ext (Nat.succ.inj (congrArg Fin.val (atJ.trans exitAt.symm)))
        have liftOwn := (sideChainPrefix_mem_part chain stop first phase stations checked alternates).mp pm
        have keep := chain.mem_columns.mpr ⟨stop,data.initialOwn⟩
        have same : lifted = stop := ((chain.index_eq_iff_owns checked keep).mpr liftOwn).symm.trans
          ((chain.index_eq_iff_owns checked keep).mpr data.initialOwn)
        rw [same] at root
        have rootEq := (gapSegment_bijective order injective).1 (root.trans data.lastRoot.symm)
        exact Or.inl ⟨rfl,atExit,rootEq.trans lastIsEast⟩
      · exact Or.inr ⟨ray,Or.inl ⟨left.1,left.2.trans leftSpan.symm⟩⟩
      · exact Or.inr ⟨ray,Or.inr ⟨right.2.1,right.2.2.trans (rightSpan right.1).symm⟩⟩
    have eastInc (same : g = east.castSucc) : IncidentCut inner.lowerColumns g east := by
      refine Or.inl ⟨same.symm,(inner.mem_lowerColumns_iff_within checked).mpr ?_⟩
      have low : (seg east.succ).height < (seg g).height := by
        rw [Segment.height,Segment.height,gapSegment_height,gapSegment_height,eastD,high]
        decide
      have ends := congrArg (fun gap => x (gapRight word gap)) same
      have overlap : GapOverlap x east.succ g :=
        ⟨(order.gaps _).trans_eq (xEastD.trans (xEastC.symm.trans ends.symm)),
          (order.gaps g).trans_eq (ends.trans (xEastC.trans xEastD.symm))⟩
      exact ⟨low,Within.of_overlap low.le overlap⟩
    have overhangAtEast (same : g = east.castSucc) :
        inner.Spans (Fin.last m) initial ∧ GapOverlap x initial (portColumn g east) ∧
          height (gapRun word initial) < height (gapRun word (portColumn g east)) := by
      rcases turnData east (eastInc same) with ⟨idx,_,_⟩ | ⟨_,_,_,span,_,ov,low⟩
      · omega
      · exact ⟨span,ov,low⟩
    apply covered_child_order_of_end_ports partition inner stations checked (coversC g high) eq opposite under turns
    · intro j p leaves port mem
      rcases exitData leaves port mem with ⟨rfl,rfl,atEast⟩ | ⟨ray,boundary⟩
      · have ⟨spans,_,_⟩ := overhangAtEast atEast
        have right : x (gapRight word g) ≤ x (markerPoint exit) :=
          (congrArg (fun q => x (gapRight word q)) atEast).trans_le
            (xEastC.trans_le (data.initialBounds.2.le.trans_eq exitX))
        have side := inner.spanning_ray_port_uses_exposed_end stations checked opposite spans (Or.inr ⟨exitX,right⟩)
        exact side.imp (fun ⟨h,s⟩ => ⟨h.1,s⟩) (fun ⟨h,s⟩ => ⟨h.1,s⟩)
      · exact covered_ray_port_side inner stations checked opposite mem boundary spanWitness
          (ceiling_ray_at_end_is_barrier order injective checked ray
            (boundary.imp (fun h => h.2) (fun h => h.2)) gLeftStation gRightStation)
    · intro j k p leaves port mem inc sameSide
      rcases exitData leaves port mem with ⟨rfl,rfl,atEast⟩ | ⟨ray,boundary⟩
      · have onEast : k = east := by
          have kInc : GapIncident g k := inc.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
          rw [atEast] at kInc
          rcases kInc with right | left
          · apply Fin.ext
            exact (congrArg (fun t : Gap word => t.val) right).symm
          · have v : east.val = k.val+1 := congrArg Fin.val left
            omega
        rw [onEast]
        exact (overhangAtEast atEast).2
      · have turn : (word.get k).switchWalls = false := by
          by_contra nonturn
          have rayK : (word.get k).switchWalls = true := by
            cases flag : (word.get k).switchWalls
            all_goals simp_all
          have same := congrArg height (ray_same_run k rayK)
          rcases inc with ⟨eq,mem⟩ | ⟨eq,mem⟩
          · have low := ((inner.mem_lowerColumns_iff_within checked).mp mem).1
            rw [← eq] at low
            simp only [Segment.height,gapSegment_height,same,lt_self_iff_false] at low
          · have low := ((inner.mem_lowerColumns_iff_within checked).mp mem).1
            rw [← eq] at low
            simp only [Segment.height,gapSegment_height,same,lt_self_iff_false] at low
        have kInc : GapIncident g k := inc.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
        exact (ceiling_end_ray_opposite_turn order injective stations checked ray turn kInc
          (boundary.imp (fun h => h.2) (fun h => h.2)) sameSide).elim
  let child i := Classical.choice (children i)
  have free (slot : Bool) : (child (Fin.last stop.val)).order.Exposed ((phase+stop.val)%2) (slot,initial) := by
    have leaf : ¬ RetainedCut (partition.part (Fin.last stop.val)) exit := by
      intro retained
      have subset {p} (pm : p ∈ partition.part (Fin.last stop.val)) : p ∈ suffixColumns word.length initial.val :=
        data.columns ▸ (partition.mem_part.mp pm).1
      exact exitCut ⟨subset retained.1,subset retained.2⟩
    have h := (child (Fin.last stop.val)).exposed exit leaf pInitial (Or.inr exitAt.symm) slot
    have side : exit.val % 2 = (phase+stop.val)%2 := by
      dsimp only [exit]
      omega
    exact side ▸ h
  obtain ⟨suffix,starts⟩ := assemble_exposed_suffix_from_side_prefix chain stop first phase stations checked alternates
    data.columns finalParity child pInitial free
  refine ⟨suffix,fun j earlier => ?_⟩
  change j.val < suffix.start at earlier
  rw [starts] at earlier
  let pre := am.map tag ++ [Junction.east] ++ bm.map tag
  have bound : j.val < pre.length := by
    have h := floorRange.2
    simp [pre]
    omega
  have read : word[j.val]? = some pre[j.val] := by
    have shape : word = pre ++ ([Junction.west] ++ cm.map tag ++ [Junction.east] ++ dm.map tag) := by
      simpa [pre,List.append_assoc] using form
    rw [congrArg (fun w : List Junction => w[j.val]?) shape,List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
  intro west
  have lab := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans read)
  have present : Junction.west ∈ pre := (lab.symm.trans west) ▸ List.getElem_mem bound
  simp only [pre,List.mem_append,List.mem_singleton] at present
  rcases present with (am | impossible) | bm
  · obtain ⟨mark,_,eq⟩ := List.mem_map.mp am
    cases ray : mark.2 <;> simp [tag,ray] at eq
  · exact Junction.noConfusion impossible
  · obtain ⟨mark,_,eq⟩ := List.mem_map.mp bm
    cases ray : mark.2 <;> simp [tag,ray] at eq

end MapFolding.ComponentAssembly

namespace MapFolding.GluingCandidate

open RayDiagram RayMatching

/-- A nested valley match supplies a suffix exposed on its initial folded
side. All preceding junctions are rays or east turns. -/
theorem exposed_suffix_of_three_turn_rays_nested_match (first : Bool)
    (left pre underLast beyondLast ascent right : List Ray) (marked : right ≠ [])
    (fitLast : Arrangable 0 0 right underLast) (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    ∃ ordered : TunnelInsertion.ExposedSuffixOrder first w.get,
      ∀ j : Fin w.length, j.val < ordered.start → w.get j ≠ .west := by
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,loc,pos,ff,fe,ef,head,tail,hd,tl,nh,nt⟩ :=
    exists_tight_three_turn_drawing left pre underLast beyondLast ascent right marked fitLast fitAscent
  dsimp only
  rw [← reads]
  obtain ⟨x,height,order,injective,stations,drawn⟩ := exists_indexed_drawing_of_check checked
  exact ComponentAssembly.exposed_suffix_of_positioned_ascent order injective first stations
    (drawn.symm ▸ checked) drawn pos ff fe ef
    (fun mark hm => by
      have bound := (ascendingValleyMarks_data 1 left).2.2 mark hm
      rw [loc]
      omega) hd tl nh nt

/-- The nested ray matching condition produces a static flat fold,
including when the central ascent has rays. -/
theorem flatFoldable_of_three_turn_rays_nested_match (first : Bool)
    (left pre underLast beyondLast ascent right : List Ray) (marked : right ≠ [])
    (fitLast : Arrangable 0 0 right underLast) (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right).get) := by
  obtain ⟨ordered,before⟩ := exposed_suffix_of_three_turn_rays_nested_match first
    left pre underLast beyondLast ascent right marked fitLast fitAscent
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr (ordered.complete before)

/-- Solver acceptance certifies a static fold for a three-turn valley
with marked first and final runs. -/
theorem solveWordCached_sound_of_three_turn_rays (first : Bool)
    (left middle ascent right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get) := by
  dsimp only
  intro accepted
  rcases three_turn_rays_matches_of_solveWordCached left middle ascent right firstMarked accepted with
    ⟨v,fit⟩ | ⟨pre,underLast,beyondLast,rfl,fitLast,fitAscent⟩
  · exact (accepted_and_folded_of_three_turn_rays_left_match first left middle ascent right firstMarked fit).2
  · exact flatFoldable_of_three_turn_rays_nested_match first left pre underLast beyondLast ascent right
      lastMarked fitLast fitAscent

/-- Three alternating turns framed by marked runs, in either traversal
direction. The two intermediate runs may also contain rays. -/
def ThreeTurnValleyWithMarkedEnds (w : List Junction) : Prop :=
  ∃ (left middle ascent right : List Ray), left ≠ [] ∧ right ≠ [] ∧
    let shape := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem ThreeTurnValleyWithMarkedEnds.sound {w : List Junction}
    (shape : ThreeTurnValleyWithMarkedEnds w) (first : Bool) :
    solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,ascent,right,firstMarked,lastMarked,reads | reads⟩ := shape
  · rw [reads]
    exact solveWordCached_sound_of_three_turn_rays first left middle ascent right firstMarked lastMarked
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact solveWordCached_sound_of_three_turn_rays first left middle ascent right firstMarked lastMarked

/-- A balanced right-arm match supplies an exposed suffix when the ascent
has no marks. -/
theorem exposed_suffix_of_three_turn_valley_right_match (first : Bool)
    (left pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    let w : List Junction :=
      valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right
    ∃ ordered : TunnelInsertion.ExposedSuffixOrder first w.get,
      ∀ j : Fin w.length, j.val < ordered.start → w.get j ≠ .west := by
  obtain ⟨floor,foot,entry,far,last,checked,reads,loc,pos,floorFoot,footEntry,entryFar,
    ⟨head,firstMark,nearHead,_⟩,tail,lastMark,nearTail,_⟩ :=
    exists_positioned_three_turn_valley_at_floor left pre suffix right marked zero fits
  dsimp only
  rw [← reads]
  obtain ⟨x,height,order,injective,stations,drawn⟩ := exists_indexed_drawing_of_check checked
  exact ComponentAssembly.exposed_suffix_of_positioned_ascent order injective first stations
    (drawn.symm ▸ checked) drawn pos floorFoot footEntry entryFar
    (fun mark hm => by
      have bound := (ascendingValleyMarks_data 1 left).2.2 mark hm
      rw [loc]
      omega) firstMark lastMark nearHead nearTail

/-- A balanced floor suffix with an anchored right-arm match yields a
static stack for the whole three-turn valley. -/
theorem flatFoldable_of_three_turn_valley_right_match (first : Bool)
    (left pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right).get) := by
  obtain ⟨ordered,before⟩ := exposed_suffix_of_three_turn_valley_right_match first left pre suffix right marked zero fits
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr (ordered.complete before)

private theorem accepted_and_folded_of_west_free_prefix
    (first : Bool) (leading core : List Junction) (noWest : .west ∉ leading)
    {head : Run} {tail : List Run} (checked : check (head :: tail) = true)
    (reads : word (head :: tail) = core)
    (highest : ∀ r ∈ tail, r.height < head.height)
    (orders : ∀ phase, ∃ suffix : TunnelInsertion.ExposedSuffixOrder phase core.get,
      ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west) :
    solveWordCached (leading ++ core) = true ∧ FlatFoldable (Assignment.fromJunctions first (leading ++ core).get) := by
  have clear : .east ∉ reverseWord leading := by
    intro mem
    obtain ⟨j,hj,tag⟩ := List.mem_map.mp mem
    have eq : j = .west := by
      simpa only [Junction.reverseTurn_reverseTurn,show Junction.east.reverseTurn = .west from rfl]
        using congrArg Junction.reverseTurn tag
    exact noWest (eq ▸ List.mem_reverse.mp hj)
  have folded := TunnelInsertion.ExposedSuffixOrder.foldable_of_prepend_no_west first leading core noWest orders
  obtain ⟨past,cap,valid,backwards,high⟩ := exists_check_reverseWord_of_highest_start checked highest
  obtain ⟨runs,last,good,wordRead,_⟩ := check_append_no_east_of_highest_finish valid high (reverseWord leading) clear
  have accepted : solveWordCached (reverseWord (leading ++ core)) = true :=
    (AcceptedGap.solveWordCached_iff_diagram _).mpr
      ⟨_,wordRead.trans ((congrArg (· ++ reverseWord leading)
        (backwards.trans (congrArg reverseWord reads))).trans (reverseWord_append leading core).symm),good⟩
  exact ⟨(solveWordCached_reverseWord (leading ++ core)).symm.trans accepted,folded⟩

/-- A nested match also accepts and folds after any prefix with east
turns and rays, even if the central ascent contains rays. -/
theorem accepted_and_folded_of_three_turn_rays_nested_prefix (first : Bool)
    (leading : List Junction) (clear : .west ∉ leading)
    (pre underLast beyondLast ascent right : List Ray) (marked : right ≠ [])
    (fitLast : Arrangable 0 0 right underLast) (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    let w := leading ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core := [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
    [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  let target := leading ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
    [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = leading ++ core by simp [target,core,List.append_assoc]]
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,_⟩ :=
    exists_positioned_three_turn_rays_of_nested_match [] pre underLast beyondLast ascent right fitLast fitAscent
  apply accepted_and_folded_of_west_free_prefix first leading core clear checked
    (by simpa [core,valleyLabels,List.append_assoc] using reads)
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (by decide : 0 < 3)
    · exact (by decide : 2 < 3)
    · exact (by decide : 1 < 3)
  · intro phase
    exact exposed_suffix_of_three_turn_rays_nested_match phase [] pre underLast beyondLast ascent right
      marked fitLast fitAscent

/-- The balanced right match tolerates any preceding sequence of
east turns and rays. -/
theorem accepted_and_folded_of_three_turn_valley_right_prefix (first : Bool)
    (leading : List Junction) (noWest : .west ∉ leading)
    (pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    let w := leading ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++
      [Junction.west,Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core : List Junction := [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right
  let target := leading ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = leading ++ core by simp [target,core,List.append_assoc]]
  obtain ⟨floor,foot,entry,far,last,checked,reads,_⟩ :=
    exists_positioned_three_turn_valley_of_balanced_suffix [] pre suffix right marked zero fits
  apply accepted_and_folded_of_west_free_prefix first leading core noWest checked reads
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (by decide : 0 < 3)
    · exact (by decide : 2 < 3)
    · exact (by decide : 1 < 3)
  · intro phase
    exact exposed_suffix_of_three_turn_valley_right_match phase [] pre suffix right marked zero fits

/-- A balanced right-arm match preceded by east turns and rays, in
either traversal direction. -/
def ArrangedRightValleyPrefix (w : List Junction) : Prop :=
  ∃ (leading : List Junction) (pre suffix right : List Ray) (v : Int),
    .west ∉ leading ∧ right ≠ [] ∧ balance suffix = 0 ∧ Arrangable 0 v right suffix ∧
    let shape := leading ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++
      [Junction.west,Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem ArrangedRightValleyPrefix.accepted_and_folded {w : List Junction}
    (shape : ArrangedRightValleyPrefix w) (first : Bool) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨leading,pre,suffix,right,v,clear,marked,zero,fit,reads | reads⟩ := shape
  · rw [reads]
    exact accepted_and_folded_of_three_turn_valley_right_prefix first leading clear pre suffix right marked zero fit
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact accepted_and_folded_of_three_turn_valley_right_prefix first leading clear pre suffix right marked zero fit

/-- A nested valley match preceded by east turns and rays, in either
traversal direction. -/
def ArrangedNestedValleyPrefix (w : List Junction) : Prop :=
  ∃ (leading : List Junction) (pre underLast beyondLast ascent right : List Ray),
    .west ∉ leading ∧ right ≠ [] ∧ Arrangable 0 0 right underLast ∧
    Arrangable 0 0 ascent.reverse (right ++ beyondLast) ∧
    let shape := leading ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem ArrangedNestedValleyPrefix.accepted_and_folded {w : List Junction}
    (shape : ArrangedNestedValleyPrefix w) (first : Bool) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨leading,pre,underLast,beyondLast,ascent,right,clear,marked,fitLast,fitAscent,reads | reads⟩ := shape
  · rw [reads]
    exact accepted_and_folded_of_three_turn_rays_nested_prefix first leading clear
      pre underLast beyondLast ascent right marked fitLast fitAscent
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact accepted_and_folded_of_three_turn_rays_nested_prefix first leading clear
      pre underLast beyondLast ascent right marked fitLast fitAscent

end MapFolding.GluingCandidate
