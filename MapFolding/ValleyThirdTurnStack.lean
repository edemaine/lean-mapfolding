import MapFolding.ValleyThirdTurn
import MapFolding.CoveredCeilingTwoLevels
import MapFolding.SuffixWallOrder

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
    (empty : c.marks = []) (joins : c.finish = d.start)
    {first last : Mark} (firstMark : d.marks.head? = some first)
    (lastMark : d.marks.getLast? = some last)
    (nearFirst : first.1 + 1 = d.start) (nearLast : d.finish + 1 = last.1)
    (heights : a.height = 3 ∧ b.height = 0 ∧ c.height = 2 ∧ d.height = 1)
    (q : Gap word) (atD : height (gapRun word q) = 1) :
    ((q.val = a.marks.length+b.marks.length+3 ∨ q.val = word.length) →
      x (gapRight word q) = x (gapLeft word q)+1) ∧
    (x (gapRight word q) = x (gapLeft word q)+1 ∨
      ∃ j k : Fin word.length, (word.get j).switchWalls = true ∧ (word.get k).switchWalls = true ∧
        height (gapRun word j.castSucc) = 1 ∧ height (gapRun word k.castSucc) = 1 ∧
        x (gapLeft word q) = x (markerPoint j) ∧ x (gapRight word q) = x (markerPoint k)) := by
  let offset := a.marks.length+b.marks.length+3
  have readWord := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  have size : word.length = offset+d.marks.length := by
    rw [readWord]
    simp [RayDiagram.word,empty,offset]
    omega
  have lower : offset ≤ q.val := by
    have atQ := four_run_gap_height order drawn q
    simp only [heights.1,heights.2.1,heights.2.2.1,heights.2.2.2,empty,List.length_nil, Nat.add_zero] at atQ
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
      simp only [RayDiagram.word,empty,List.map_nil,List.nil_append]
      let front := a.marks.map (fun m : Mark => if m.2 = .north then Junction.north else .south) ++
        [if a.height > b.height then Junction.east else .west] ++
        b.marks.map (fun m : Mark => if m.2 = .north then Junction.north else .south) ++
        [if b.height > c.height then Junction.east else .west,if c.height > d.height then Junction.east else .west]
      have frontLen : front.length = offset := by simp [front,offset]; omega
      rw [← frontLen]
      simpa [front,List.append_assoc] using (List.drop_left (l₁ := front) (l₂ := d.marks.map (fun m => if m.2 = .north then Junction.north else .south)))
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
    simp [heights.2.2.2,empty,show ¬ j.val ≤ a.marks.length by omega,
      show ¬ j.val ≤ a.marks.length+b.marks.length+1 by omega,
      show ¬ j.val ≤ a.marks.length+b.marks.length+2 by omega]
  let coords := (a.marks.map Prod.fst ++ [a.finish] ++ b.marks.map Prod.fst ++ [b.finish,c.finish])
  have coordsLen : coords.length = offset := by simp [coords,offset]; omega
  have readX (j : Fin word.length) : (coords ++ d.marks.map Prod.fst)[j.val]? = some (x (markerPoint j)) := by
    have all := (junctionAbscissas_drawWord x height).symm
    rw [drawn] at all
    have point := congrArg (fun xs : List Nat => xs[j.val]?) all
    have eq : (List.finRange word.length)[j.val] = j := Fin.ext (by simp)
    simp [eq,junctionAbscissas,empty,List.append_assoc,Function.comp_def] at point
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
      have append : coords = (a.marks.map Prod.fst ++ [a.finish] ++ b.marks.map Prod.fst ++ [b.finish]) ++ [c.finish] := by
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

private theorem point_in_adjacent_pair (middle : List Nat) {l r t : Nat} (lo : l ≤ t) (hi : t < r) :
    ∃ u v, (u,v) ∈ (l :: middle ++ [r]).zip (middle ++ [r]) ∧ u ≤ t ∧ t < v := by
  induction middle generalizing l with
  | nil => exact ⟨l,r,by simp,lo,hi⟩
  | cons head tail ih =>
    by_cases before : t < head
    · exact ⟨l,head,List.mem_cons_self,lo,before⟩
    · obtain ⟨u,v,mem,left,right⟩ := ih (Nat.le_of_not_gt before)
      exact ⟨u,v,List.mem_cons_of_mem _ mem,left,right⟩

private theorem gap_at_unit_in_drawn_run (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {r : Run} (mem : r ∈ drawWord x height)
    {t : Nat} (lo : r.left ≤ t) (hi : t < r.right) :
    ∃ p : Gap word, height (gapRun word p) = r.height ∧
      x (gapLeft word p) ≤ t ∧ t < x (gapRight word p) := by
  obtain ⟨u,v,edge,left,right⟩ := point_in_adjacent_pair (r.marksLeftToRight.map Prod.fst) lo hi
  have segment : (u,v) ∈ r.segments := by
    change (u,v) ∈ r.pointsLeftToRight.zip r.pointsLeftToRight.tail
    rw [Run.pointsLeftToRight_eq]
    exact edge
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

/-- A right overhang in the last child stays exposed when it lies
inside the lower port of the ceiling's right turn. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_order_with_right_overhang
    (chain : CoveredCeilingChain order injective g m) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (contacts : 0 < m)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    {j : Fin word.length} {p : Gap word} (span : chain.Spans (Fin.last m) p)
    (outside : ¬ RetainedCut (insert g chain.lowerColumns) j)
    (port : GapIncident p j) (atRight : x (gapRight word p) = x (markerPoint j))
    (belowTurn : ∀ k, IncidentCut chain.lowerColumns g k → x (markerPoint k) = x (gapRight word g) →
      height (gapRun word p) < height (gapRun word (portColumn g k)) ∧ GapOverlap x p (portColumn g k)) :
    ∃ walls : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q)) ∧
      (∀ a, walls.Exposed (j.val % 2) (a,p)) ∧
      ∀ p ∈ chain.lowerColumns, InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g) := by
  let i := Fin.last m
  let partition := chain.partition first stations checked opposite
  let ports : Set (Nat × Wall word.length) := {tag | tag.1 = j.val % 2 ∧ tag.2.2 = p}
  let last : Fin m := ⟨m-1,by omega⟩
  have lastIndex : last.succ = i := Fin.ext (by change m-1+1 = m; omega)
  have leftAt : x (gapLeft word p) = x (markerPoint (chain.ray last).val) :=
    by
      have start := chain.rightStart last
      rw [lastIndex] at start
      exact span.2.1.trans start
  have portSide := Blocks.opposite_sides_of_spanning_gap order injective stations checked leftAt atRight
  have contactSide := chain.contact_parity opposite last
  have side : j.val % 2 = (chain.phase + m) % 2 := by
    change (chain.ray last).val.val % 2 = (chain.phase+(m-1))%2 at contactSide
    omega
  have ownsP : chain.Owns i p := span.1
  have partP : p ∈ partition.part i := (chain.mem_partition_part stations checked opposite).mpr ownsP
  have subset {k : Gap word} (pm : k ∈ partition.part i) : k ∈ insert g chain.lowerColumns :=
    Finset.mem_insert_of_mem (partition.mem_part.mp pm).1
  have free (a : Bool) : (children i).order.Exposed (j.val % 2) (a,p) :=
    (children i).exposed j (fun kept => outside ⟨subset kept.1,subset kept.2⟩) partP port a
  have turnSides (k : Fin word.length) (incident : IncidentCut chain.lowerColumns g k) :=
    chain.turn_ports_use_exposed_ends stations checked opposite turnSpans incident
  have even := chain.even_contacts checked covered
  have compatible {parity : Nat} {w : Wall word.length} (active : (parity,w) ∈ ports)
      (k : Fin word.length) (incident : IncidentCut chain.lowerColumns g k) (onSide : k.val % 2 = parity) :
      ∃ t, chain.Owns t w.2 ∧ chain.Owns t (portColumn g k) ∧
        (children t).order.coord (false,portColumn g k) ≤ (children t).order.coord w ∧
        (children t).order.coord w ≤ (children t).order.coord (true,portColumn g k) := by
    obtain ⟨rfl,atW⟩ := active
    have right : chain.Owns i (portColumn g k) ∧ k.val % 2 = (chain.phase+m)%2 :=
      (turnSides k incident).resolve_left (fun left => by omega)
    have kAt := chain.incident_turn_port_at_end stations checked incident
    have marker : x (markerPoint k) = x (gapRight word g) := by
      rcases kAt with ⟨left,_,_⟩ | ⟨_,rightAt,_⟩
      · have same := chain.owns_unique checked left right.1
        exact (contacts.ne (congrArg Fin.val same)).elim
      · exact rightAt
    obtain ⟨low,ov⟩ := belowTurn k incident marker
    have nested := (children i).contains partP
      ((chain.mem_partition_part stations checked opposite).mpr right.1) ov low
    have ordered := (children i).order.ordered p partP
    refine ⟨i,atW.symm ▸ ownsP,right.1,?_⟩
    rcases w with ⟨slot,column⟩
    change column = p at atW
    subst column
    cases slot
    · exact ⟨nested.1.le,(ordered.trans nested.2).le⟩
    · exact ⟨(nested.1.trans ordered).le,nested.2.le⟩
  obtain ⟨walls,nested,exposed,enclosed⟩ := chain.exists_wall_order_with_outermost_ceiling
    stations checked covered opposite children turnSides ports
    (fun {_ w} request => show w.2 ∈ insert g chain.lowerColumns from request.2.symm ▸ subset partP)
    (fun {parity w} request _ => by
      obtain ⟨sideEq,portEq⟩ := request
      rcases w with ⟨a,column⟩
      change column = p at portEq
      subst column
      refine Or.inr ⟨ownsP,sideEq.trans side,?_⟩
      change (children i).order.Exposed _ (a,p)
      rw [show parity = j.val % 2 from sideEq]
      exact free a)
    (fun {_ _} request _ => compatible request)
  exact ⟨walls,nested,fun a => exposed _ _ ⟨rfl,rfl⟩,enclosed⟩

private theorem exposed_suffix_of_positioned_valley (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {floor foot entry far : Nat} {aMarks bMarks dMarks : List Mark}
    (drawn : drawWord x height =
      [⟨0,far,3,aMarks⟩,⟨far,floor,0,bMarks⟩,⟨floor,entry,2,[]⟩,⟨entry,foot,1,dMarks⟩])
    (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    {head tail : Mark} (firstMark : dMarks.head? = some head) (lastMark : dMarks.getLast? = some tail)
    (nearHead : head.1+1 = entry) (nearTail : foot+1 = tail.1) :
    ∃ openSuffix : ExposedSuffixOrder first word.get,
      ∀ j : Fin word.length, j.val < openSuffix.start → word.get j ≠ .west := by
  let a : Run := ⟨0,far,3,aMarks⟩
  let b : Run := ⟨far,floor,0,bMarks⟩
  let c : Run := ⟨floor,entry,2,[]⟩
  let d : Run := ⟨entry,foot,1,dMarks⟩
  change drawWord x height = [a,b,c,d] at drawn
  have words := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  have length : word.length = aMarks.length+bMarks.length+dMarks.length+3 := by
    rw [words]
    simp [RayDiagram.word,a,b,c,d]
    omega
  let g : Gap word := ⟨aMarks.length+bMarks.length+2,by omega⟩
  have heightAt (p : Gap word) :
      height (gapRun word p) =
        if p.val ≤ aMarks.length then 3
        else if p.val ≤ aMarks.length+bMarks.length+1 then 0
        else if p.val ≤ aMarks.length+bMarks.length+2 then 2
        else 1 := by
    simpa [a,b,c,d] using four_run_gap_height order drawn p
  have heightG : height (gapRun word g) = 2 := by
    rw [heightAt]
    simp only [g,show ¬ aMarks.length+bMarks.length+2 ≤ aMarks.length by omega,
      ite_false,show ¬ aMarks.length+bMarks.length+2 ≤ aMarks.length+bMarks.length+1 by omega,le_rfl,ite_true]
  have allHeights (p : Gap word) (low : height (gapRun word p) < height (gapRun word g)) :
      height (gapRun word p) = 0 ∨ height (gapRun word p) = 1 := by
    rw [heightG, heightAt] at low
    rw [heightAt]
    split_ifs at low ⊢ <;> omega
  have floorOnly (p : Gap word) :
      height (gapRun word p) = 0 ↔ p ∈ rayRunColumns word (aMarks.length+1) bMarks.length := by
    rw [heightAt,mem_rayRunColumns]
    split <;> (try split) <;> (try split) <;> omega
  let tag (mark : Mark) : Junction := if mark.2 = .north then .north else .south
  have read : word = (aMarks.map tag ++ [.east]) ++ bMarks.map tag ++ [.west,.east] ++ dMarks.map tag := by
    simpa [RayDiagram.word,a,b,c,d,tag,List.append_assoc] using words
  let floorRun : RayRun word (aMarks.length+1) bMarks.length := ⟨by omega,fun j lo hi =>
    ray_of_mark_index (front := aMarks.map tag ++ [.east]) (marks := bMarks)
      (suffix := [.west,.east] ++ dMarks.map tag) (by simpa [List.append_assoc,tag] using read) (by simpa using lo) (by simpa using hi)⟩
  have floorMem : b ∈ drawWord x height := drawn.symm ▸ (by simp : b ∈ [a,b,c,d])
  have cMem : c ∈ drawWord x height := drawn.symm ▸ (by simp : c ∈ [a,b,c,d])
  have dMem : d ∈ drawWord x height := drawn.symm ▸ (by simp : d ∈ [a,b,c,d])
  have span {p : Gap word} {r : Run} (mem : r ∈ drawWord x height) (same : height (gapRun word p) = r.height)
      (within : b.left ≤ r.left ∧ r.right ≤ b.right) :
      b.left ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ b.right := by
    let seg := gapSegment order injective p
    have runEq : seg.run = r := drawWord_run_eq_of_height injective seg.runMem mem
      ((gapSegment_height order injective p).trans same)
    have bounds := seg.bounds checked
    rw [runEq] at bounds
    exact ⟨within.1.trans bounds.1,bounds.2.trans within.2⟩
  have bLeft : b.left = floor := min_eq_right (floorFoot.le.trans (footEntry.le.trans entryFar.le))
  have bRight : b.right = far := max_eq_left (floorFoot.le.trans (footEntry.le.trans entryFar.le))
  have cSpan : b.left ≤ c.left ∧ c.right ≤ b.right := by
    rw [bLeft,bRight]
    change floor ≤ min floor entry ∧ max floor entry ≤ far
    rw [min_eq_left (floorFoot.le.trans footEntry.le),max_eq_right (floorFoot.le.trans footEntry.le)]
    exact ⟨le_rfl,entryFar.le⟩
  have dSpan : b.left ≤ d.left ∧ d.right ≤ b.right := by
    rw [bLeft,bRight]
    change floor ≤ min entry foot ∧ max entry foot ≤ far
    rw [min_eq_right footEntry.le,max_eq_left footEntry.le]
    exact ⟨floorFoot.le,entryFar.le⟩
  have coveredG := (gap_covered_by_spanning_run order injective floorMem (by change 0 < _; omega)
    (span cMem heightG cSpan)).1
  have upperData (p : Gap word) (high : height (gapRun word p) = 1) :
      GapCovered x height p ∧ ∃ q : Gap word, height (gapRun word q) = 0 ∧ GapOverlap x q p :=
    gap_covered_by_spanning_run order injective floorMem (by change 0 < _; omega)
      (span dMem high dSpan)
  obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked coveredG
  obtain ⟨opposite,⟨children⟩⟩ := chain.two_level_orders first stations checked allHeights (by decide : 0 < 1)
    floorRun floorOnly (fun p h => (upperData p h).1) (fun p h => (upperData p h).2)
    (fun p hp => (last_run_shape order drawn rfl rfl firstMark lastMark nearHead nearTail ⟨rfl,rfl,rfl,rfl⟩ p hp).2)
  let seg := gapSegment order injective
  have gRun : (seg g).run = c := drawWord_run_eq_of_height injective (seg g).runMem cMem
    ((gapSegment_height order injective g).trans heightG)
  have gCoordinates : x (gapLeft word g) = floor ∧ x (gapRight word g) = entry := by
    have endpoints := (seg g).segmentMem
    rw [gRun] at endpoints
    have direction : c.forward = true := decide_eq_true (floorFoot.trans footEntry)
    change (x (gapLeft word g),x (gapRight word g)) ∈ c.segments at endpoints
    simpa [Run.segments,Run.points,direction,c] using endpoints
  have gTraversal : x g.castSucc = floor ∧ x g.succ = entry := by
    have ep := gapSegment_traversalEndpoints order injective checked g
    change (seg g).traversalEndpoints = _ at ep
    have direction : c.forward = true := decide_eq_true (floorFoot.trans footEntry)
    simp only [Segment.traversalEndpoints,gRun,direction,ite_true] at ep
    change (x (gapLeft word g),x (gapRight word g)) = _ at ep
    exact ⟨(congrArg Prod.fst ep).symm.trans gCoordinates.1,
      (congrArg Prod.snd ep).symm.trans gCoordinates.2⟩
  let w : Fin word.length := ⟨g.val-1,by omega⟩
  let e : Fin word.length := ⟨g.val,by dsimp [g]; omega⟩
  let left := w.castSucc
  let right := e.succ
  have ge : e.castSucc = g := rfl
  have wg : w.succ = g := Fin.ext (by change g.val-1+1 = g.val; dsimp [g])
  have hLeft : height (gapRun word left) = 0 := by
    apply (floorOnly left).mpr
    rw [mem_rayRunColumns]
    change _ ≤ g.val-1 ∧ g.val-1 ≤ _
    dsimp [g]
    omega
  have hRight : height (gapRun word right) = 1 := by
    rw [heightAt]
    change (if g.val+1 ≤ _ then _ else if g.val+1 ≤ _ then _ else if g.val+1 ≤ _ then _ else _) = _
    dsimp [g]
    split_ifs <;> omega
  have isTurn {j : Fin word.length} (different : height (gapRun word j.castSucc) ≠ height (gapRun word j.succ)) :
      (word.get j).switchWalls = false :=
    Bool.eq_false_iff.mpr fun ray => different (congrArg height (ray_same_run j ray))
  have turnW := isTurn (j := w) (by rw [wg]; change height (gapRun word left) ≠ _; rw [hLeft,heightG]; decide)
  have turnE := isTurn (j := e) (by rw [ge]; change _ ≠ height (gapRun word right); rw [heightG,hRight]; decide)
  have leftTouch : GapOverlap x left g := by
    simpa only [wg] using RayStationStack.incident_gaps_overlap_of_turn order turnW
  have rightTouch : GapOverlap x right g := by
    simpa only [ge] using (RayStationStack.incident_gaps_overlap_of_turn order turnE).symm
  have lowerMem {p : Gap word} (low : height (gapRun word p) < height (gapRun word g))
      (ov : GapOverlap x p g) : p ∈ chain.lowerColumns := by
    have hp := (gapSegment_height order injective p).trans_lt
      (low.trans_eq (gapSegment_height order injective g).symm)
    exact (chain.mem_lowerColumns_iff_within checked).mpr ⟨hp,Within.of_overlap hp.le ov⟩
  have incW : IncidentCut chain.lowerColumns g w := Or.inr ⟨wg,lowerMem (by change height (gapRun word left) < _; rw [hLeft,heightG]; decide) leftTouch⟩
  have incE : IncidentCut chain.lowerColumns g e := Or.inl ⟨ge,lowerMem (by change height (gapRun word right) < _; rw [hRight,heightG]; decide) rightTouch⟩
  have stationW : x (markerPoint w) = floor := by
    have eq : markerPoint w = g.castSucc := Fin.ext (by change w.val+1 = g.val; exact congrArg Fin.val wg)
    rw [eq,gTraversal.1]
  have stationE : x (markerPoint e) = entry := by
    have eq : markerPoint e = g.succ := rfl
    rw [eq,gTraversal.2]
  have wRight : w.castSucc ≠ g := by
    intro eq
    have idx := congrArg Fin.val eq
    change g.val-1 = g.val at idx
    dsimp [g] at idx
    omega
  have pW : portColumn g w = left := by simp [portColumn,wRight,left]
  have pE : portColumn g e = right := by simp [portColumn,ge,right]
  obtain ⟨ownW,_,leftAt⟩ : chain.Owns 0 left ∧ x (markerPoint w) = x (gapLeft word g) ∧
    x (gapLeft word left) = x (markerPoint w) := by
    have atEnd := chain.incident_turn_port_at_end stations checked incW
    rw [pW] at atEnd
    exact atEnd.resolve_right (fun other => (floorFoot.trans footEntry).ne
      (stationW.symm.trans (other.2.1.trans gCoordinates.2)))
  obtain ⟨ownE,_,rightAt⟩ : chain.Owns (Fin.last m) right ∧ x (markerPoint e) = x (gapRight word g) ∧
    x (gapRight word right) = x (markerPoint e) := by
    have atEnd := chain.incident_turn_port_at_end stations checked incE
    rw [pE] at atEnd
    exact atEnd.resolve_left (fun other => (floorFoot.trans footEntry).ne
      (gCoordinates.1.symm.trans (other.2.1.symm.trans stationE)))
  have rightUnit := (last_run_shape order drawn rfl rfl firstMark lastMark nearHead nearTail ⟨rfl,rfl,rfl,rfl⟩ right hRight).1
    (Or.inl rfl)
  have rightRange : x (gapRight word right) = entry := rightAt.trans stationE
  have leftRange : x (gapLeft word left) = floor := leftAt.trans stationW
  have minUpper {p : Gap word} (high : height (gapRun word p) = 1) : foot ≤ x (gapLeft word p) := by
    have run := drawWord_run_eq_of_height injective (seg p).runMem dMem ((gapSegment_height order injective p).trans high)
    have bounds := (seg p).bounds checked
    change (seg p).run = d at run
    rw [run] at bounds
    exact (min_eq_right footEntry.le).symm ▸ bounds.1
  have unitEnd {i : Fin (m+1)} (endChild : i = 0 ∨ i = Fin.last m) {q : Gap word}
      (atQ : height (gapRun word q) = 1) (qOwn : chain.Owns i q) :
      x (gapRight word q) = x (gapLeft word q)+1 := by
    rcases endChild with rfl | rfl
    · obtain ⟨crown,ownCrown,kind⟩ := chain.two_level_child checked allHeights (by decide : 0 < 1) 0
      rcases kind with ⟨low,only⟩ | ⟨_,members⟩
      · have eq := (only _).mp qOwn
        exact (by decide : (1:Nat) ≠ 0) (atQ.symm.trans ((congrArg (height ∘ gapRun word) eq).trans low)) |>.elim
      · have atCrown : q = crown := ((members _).mp qOwn).resolve_right (fun low => by omega)
        have nearLeft := ((members left).mp ownW).resolve_left (fun eq => by
          have eqh := congrArg (height ∘ gapRun word) (eq.trans atCrown.symm)
          change height (gapRun word left) = height (gapRun word q) at eqh
          omega)
        have overlaps : GapOverlap x left q := atCrown.symm ▸ nearLeft.2
        rcases (last_run_shape order drawn rfl rfl firstMark lastMark nearHead nearTail ⟨rfl,rfl,rfl,rfl⟩ q atQ).2
          with width | ⟨j,_,ray,_,_,_,xJ,_⟩
        · exact width
        · obtain ⟨color,readColor⟩ : ∃ color, toRay (word.get j) = some color := by
            cases tag : word.get j
            · exact ⟨.north,rfl⟩
            · exact ⟨.south,rfl⟩
            · exact Bool.noConfusion ((congrArg Junction.switchWalls tag).symm.trans ray)
            · exact Bool.noConfusion ((congrArg Junction.switchWalls tag).symm.trans ray)
          obtain ⟨rr,rrMem,_,rrMark⟩ := drawWord_mark_of_order order readColor
          have noCross := (seg left).no_cross_marker checked rrMem rrMark (by
            exact (gapSegment_height order injective left).trans_le
              (hLeft.trans_le (Nat.zero_le _)))
          apply (noCross ?_).elim
          change x (gapLeft word left) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word left)
          rw [← xJ,leftRange]
          exact ⟨floorFoot.trans_le (minUpper atQ),overlaps.2⟩
    · obtain ⟨crown,_,kind⟩ := chain.two_level_child checked allHeights (by decide : 0 < 1) (Fin.last m)
      rcases kind with ⟨low,only⟩ | ⟨_,members⟩
      · have eq := (only _).mp qOwn
        exact (by decide : (1:Nat) ≠ 0) (atQ.symm.trans ((congrArg (height ∘ gapRun word) eq).trans low)) |>.elim
      · have qEq : q = crown := ((members _).mp qOwn).resolve_right (fun low => by omega)
        have eEq : right = crown := ((members _).mp ownE).resolve_right (fun low => by omega)
        rw [qEq.trans eEq.symm]
        exact rightUnit
  have noEndCuts (i : Fin (m+1)) (endChild : i = 0 ∨ i = Fin.last m) (j : Fin word.length) :
      ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ) := by
    intro kept
    obtain ⟨crown,member,kind⟩ := chain.two_level_child checked allHeights (by decide : 0 < 1) i
    rcases kind with ⟨_,only⟩ | ⟨high,members⟩
    · exact j.castSucc_lt_succ.ne (((only _).mp kept.1).trans ((only _).mp kept.2).symm)
    · have width := unitEnd endChild high member
      have separated {p q : Gap word} (lowP : height (gapRun word p) = 0) (lowQ : height (gapRun word q) = 0)
          (touchP : GapOverlap x p crown) (touchQ : GapOverlap x q crown) : p = q := by
        have overlaps : GapOverlap x p q := by
          unfold GapOverlap at touchP touchQ ⊢
          omega
        by_contra ne
        exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlaps (injective (lowP.trans lowQ.symm))
      have connects : ¬ ((height (gapRun word j.castSucc) = 0 ∧ height (gapRun word j.succ) = 1) ∨
        (height (gapRun word j.castSucc) = 1 ∧ height (gapRun word j.succ) = 0)) := by
        have dBound {p : Gap word} (level : height (gapRun word p) = 1) :
            aMarks.length+bMarks.length+3 ≤ p.val := by
          rw [heightAt] at level
          split_ifs at level <;> omega
        rintro (⟨lo,hi⟩ | ⟨hi,lo⟩)
        · have endFloor := (mem_rayRunColumns.mp ((floorOnly _).mp lo)).2
          have startUpper := dBound hi
          change j.val ≤ aMarks.length+1+bMarks.length at endFloor
          change aMarks.length+bMarks.length+3 ≤ j.val+1 at startUpper
          omega
        · have endFloor := (mem_rayRunColumns.mp ((floorOnly _).mp lo)).2
          have startUpper := dBound hi
          change j.val+1 ≤ aMarks.length+1+bMarks.length at endFloor
          change aMarks.length+bMarks.length+3 ≤ j.val at startUpper
          omega
      rcases (members _).mp kept.1 with eq | low <;> rcases (members _).mp kept.2 with eq' | low'
      · exact j.castSucc_lt_succ.ne (eq.trans eq'.symm)
      · exact connects (Or.inr ⟨(congrArg (height ∘ gapRun word) eq).trans high,low'.1⟩)
      · exact connects (Or.inl ⟨low.1,(congrArg (height ∘ gapRun word) eq').trans high⟩)
      · exact j.castSucc_lt_succ.ne (separated low.1 low'.1 low.2 low'.2)
  have incidentOnly {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) : j = w ∨ j = e :=
    incident.elim (fun h => Or.inr (Fin.ext (congrArg (fun p : Gap word => p.val) h.1)))
      (fun h => Or.inl (Fin.ext (by have eq := congrArg Fin.val h.1; change j.val+1 = g.val at eq; dsimp [w]; omega)))
  have turnSpans (j : Fin word.length) (incident : IncidentCut chain.lowerColumns g j) (contacts : 0 < m) :=
    chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts incident contacts
      (by
        rcases incidentOnly incident with rfl | rfl
        · rw [pW]; intro eq; have idx := congrArg Fin.val eq; change g.val-1=0 at idx; dsimp [g] at idx; omega
        · rw [pE]; intro eq; have idx := congrArg Fin.val eq; change g.val+1=0 at idx; omega)
      (by
        have nonempty : 0 < dMarks.length := List.length_pos_iff.mpr (fun eq => by rw [eq] at firstMark; contradiction)
        rcases incidentOnly incident with rfl | rfl
        · rw [pW]; intro eq; have idx := congrArg Fin.val eq; change g.val-1=word.length at idx; dsimp [g] at idx; omega
        · rw [pE]; intro eq; have idx := congrArg Fin.val eq; change g.val+1=word.length at idx; dsimp [g] at idx; omega)
  have dWithin {p : Gap word} (high : height (gapRun word p) = 1) :
      x (gapLeft word g) ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ x (gapRight word g) := by
    have run := drawWord_run_eq_of_height injective (seg p).runMem dMem ((gapSegment_height order injective p).trans high)
    have bounds := (seg p).bounds checked
    change (seg p).run = d at run
    rw [run] at bounds
    rw [gCoordinates.1,gCoordinates.2]
    have left : d.left = foot := min_eq_right footEntry.le
    have rightEnd : d.right = entry := max_eq_left footEntry.le
    exact ⟨floorFoot.le.trans (left ▸ bounds.1),rightEnd ▸ bounds.2⟩
  have lowerIff (p : Gap word) : p ∈ chain.lowerColumns ↔ height (gapRun word p) < 2 ∧ GapOverlap x p g := by
    constructor
    · intro pm
      obtain ⟨i,own⟩ := chain.mem_lowerColumns.mp pm
      have lowP := ((chain.owns_iff_span_overlap checked).mp own).1
      rw [heightG] at lowP
      refine ⟨lowP,?_⟩
      obtain ⟨crown,member,kind⟩ := chain.two_level_child checked allHeights (by decide : 0 < 1) i
      rcases kind with ⟨_,only⟩ | ⟨high,members⟩
      · have spans := chain.spans_of_contains_ends checked member (by
          intro q owned
          rw [(only _).mp owned]
          exact ⟨le_rfl,le_rfl⟩)
        have meet := (chain.component i).property
        change (chain.component i).val.val.spanLeft < x (gapRight word g) ∧
          x (gapLeft word g) < (chain.component i).val.val.spanRight at meet
        rw [← spans.2.1,← spans.2.2,← (only _).mp own] at meet
        exact meet
      · have bounds := dWithin high
        rcases (members _).mp own with rfl | ⟨_,ov⟩
        · exact ⟨(order.gaps _).trans_le bounds.2,bounds.1.trans_lt (order.gaps _)⟩
        · exact ⟨ov.1.trans_le bounds.2,bounds.1.trans_lt ov.2⟩
    · rintro ⟨low,ov⟩
      exact lowerMem (heightG.symm ▸ low) ov
  have dNonempty : 0 < dMarks.length := List.length_pos_iff.mpr (fun eq => by rw [eq] at firstMark; contradiction)
  let firstD : Fin word.length := ⟨right.val,by change g.val+1 < _; dsimp [g]; omega⟩
  have firstDRay : (word.get firstD).switchWalls = true := by
    apply ray_of_mark_index (front := aMarks.map tag ++ [.east] ++ bMarks.map tag ++ [.west,.east])
      (marks := dMarks) (suffix := []) (by simpa [List.append_assoc,tag] using read)
    · simp [firstD,right,e,g]; omega
    · simp [firstD,right,e,g]; omega
  have insideMarker : InGap x (markerPoint firstD) g := by
    have atStart : x right.castSucc = entry := gTraversal.2
    have atEnd : x right.succ = x (gapLeft word right) := by
      have width := order.gaps right
      cases dir : goingRight word right.val
      · simp [gapLeft,dir]
      · simp only [gapLeft,gapRight,dir,ite_true] at width ⊢
        have atRight := rightRange
        simp only [gapRight,dir,ite_true] at atRight
        exact (width.ne (atStart.trans atRight.symm)).elim
    change x (gapLeft word g) < x right.succ ∧ x right.succ < x (gapRight word g)
    rw [atEnd,gCoordinates.1,gCoordinates.2]
    exact ⟨floorFoot.trans_le (minUpper hRight),(order.gaps right).trans_eq rightRange⟩
  have sees : VisibleToGap x height firstD g := by
    have eq : firstD.castSucc = right := rfl
    refine ⟨firstDRay,insideMarker,by rw [eq,hRight,heightG]; decide,?_⟩
    rw [eq,hRight,heightG]
    rintro ⟨_,lo,hi,_,_⟩
    omega
  have contacts : 0 < m := Nat.zero_lt_of_lt ((chain.ray.symm ⟨firstD,sees⟩).isLt)
  obtain ⟨p,lowP,pLeft,pRight⟩ := gap_at_unit_in_drawn_run order injective floorMem (bLeft.symm ▸ floorFoot.le.trans (minUpper hRight))
    ((order.gaps right).trans (rightRange.symm ▸ (entryFar.trans_eq bRight.symm)))
  have atEStation : IsStation word (markerPoint e) := by
    have offset : (markerPoint e).val-1 = e.val := by simp [markerPoint]
    rw [IsStation,offset,List.getElem?_eq_getElem e.isLt]
    change word[e.val].switchWalls = false at turnE
    cases kind : word[e.val]
    · rw [kind] at turnE
      contradiction
    · rw [kind] at turnE
      contradiction
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have overhang : entry < x (gapRight word p) := by
    have reaches : entry ≤ x (gapRight word p) := rightRange ▸ rightUnit ▸ Nat.succ_le_of_lt pRight
    by_contra! stops
    have same := stations atEStation (stationE.trans (le_antisymm stops reaches).symm)
    change markerPoint e = gapRight word p at same
    have pHeight : height (gapRun word p) = 0 := lowP
    cases dir : goingRight word p.val
    · have point := congrArg Fin.val same
      simp only [gapRight,dir,Bool.false_eq_true,ite_false,markerPoint,Fin.val_castSucc,Fin.val_succ] at point
      have eq : p = right := Fin.ext point.symm
      exact (by decide : (0 : Nat) ≠ 1) (pHeight.symm.trans ((congrArg (height ∘ gapRun word) eq).trans hRight))
    · have point := congrArg Fin.val same
      simp only [gapRight,dir,ite_true,markerPoint,Fin.val_succ,Fin.val_castSucc] at point
      have eq : p = g := Fin.ext (Nat.add_right_cancel point.symm)
      exact (by decide : (0 : Nat) ≠ 2) (pHeight.symm.trans ((congrArg (height ∘ gapRun word) eq).trans heightG))
  have touches : GapOverlap x p right :=
    ⟨pLeft.trans_lt (order.gaps right),pRight⟩
  have pOwn : chain.Owns (Fin.last m) p := by
    have below : (seg right).height < (seg g).height :=
      (gapSegment_height order injective right).trans_lt
        (hRight.trans_lt ((by decide : 1 < 2).trans_eq
          (heightG.symm.trans (gapSegment_height order injective g).symm)))
    have rightData := ((chain.component (Fin.last m)).val.contains_iff_span checked below).mp ownE
    exact (chain.owns_iff_span_overlap checked).mpr
      ⟨by rw [heightG,lowP]; exact (by decide : 0 < 2),rightData.1.trans_lt touches.2,touches.1.trans_le rightData.2⟩
  have pSpan : chain.Spans (Fin.last m) p := by
    apply chain.spans_of_contains_ends checked pOwn
    intro q own
    obtain ⟨crown,_,kind⟩ := chain.two_level_child checked allHeights (by decide : 0 < 1) (Fin.last m)
    rcases kind with ⟨low,only⟩ | ⟨_,members⟩
    · have eq := (only _).mp ownE
      have level := (congrArg (height ∘ gapRun word) eq).trans low
      change height (gapRun word right) = 0 at level
      omega
    · have crownEq : crown = right := (((members _).mp ownE).resolve_right (fun low => by omega)).symm
      rcases (members _).mp own with rfl | ⟨lowQ,near⟩
      · rw [crownEq]
        exact ⟨pLeft,rightRange.trans_le overhang.le⟩
      · rw [crownEq] at near
        have overlap : GapOverlap x p q := by
          unfold GapOverlap at touches near ⊢
          omega
        have eq : p = q := by
          by_contra ne
          exact DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective (lowP.trans lowQ.symm))
        rw [eq]
        exact ⟨le_rfl,le_rfl⟩
  have floorDirection {q : Gap word} (level : height (gapRun word q) = 0) : goingRight word q.val = false := by
    have run := drawWord_run_eq_of_height injective (seg q).runMem floorMem ((gapSegment_height order injective q).trans level)
    have traverse := gapSegment_traversalEndpoints order injective checked q
    have backward : b.forward = false := decide_eq_false (floorFoot.trans (footEntry.trans entryFar)).not_gt
    change (seg q).traversalEndpoints = _ at traverse
    change (seg q).run = b at run
    simp only [Segment.traversalEndpoints,run,backward,Bool.false_eq_true,ite_false] at traverse
    by_cases dir : goingRight word q.val = true
    · have eq := congrArg Prod.fst traverse
      change x (gapRight word q) = x q.castSucc at eq
      have contradiction := order.gaps q
      simp only [gapLeft,gapRight,dir,ite_true] at contradiction eq
      exact (contradiction.ne eq.symm).elim
    · exact Bool.eq_false_iff.mpr dir
  have pStart := ((floorOnly _).mp lowP |> mem_rayRunColumns.mp).1
  let out : Fin word.length := ⟨p.val-1,by have := p.isLt; omega⟩
  have outP : out.succ = p := Fin.ext (by change p.val-1+1 = p.val; omega)
  have atOut : x (gapRight word p) = x (markerPoint out) := by
    have point : p.castSucc = markerPoint out := Fin.ext (by change p.val = p.val-1+1; omega)
    simp only [gapRight,floorDirection lowP,Bool.false_eq_true,ite_false,point]
  have outCut : ¬ RetainedCut (insert g chain.lowerColumns) out := by
    intro kept
    have qm := Finset.mem_insert.mp kept.1
    rcases qm with eq | qm
    · have idx := congrArg Fin.val eq
      change p.val-1 = g.val at idx
      have highIdx := ((floorOnly _).mp lowP |> mem_rayRunColumns.mp).2
      dsimp [g] at idx
      omega
    · have ⟨low,overlap⟩ := (lowerIff _).mp qm
      have atBefore : height (gapRun word out.castSucc) = 0 := by
        rw [heightAt] at low ⊢
        have hi := ((floorOnly _).mp lowP |> mem_rayRunColumns.mp).2
        simp only [out,Fin.val_castSucc]
        simp only [out,Fin.val_castSucc] at low
        split_ifs at low ⊢ <;> omega
      have atLeft : x (gapLeft word out.castSucc) = x (markerPoint out) := by
        simp only [gapLeft,floorDirection atBefore,Bool.false_eq_true,ite_false]
        rfl
      exact (overlap.1.not_ge (gCoordinates.2.trans_le (overhang.le.trans_eq (atOut.trans atLeft.symm))))
  have samePort (k : Fin word.length) (incident : IncidentCut chain.lowerColumns g k)
      (atRight : x (markerPoint k) = x (gapRight word g)) :
      height (gapRun word p) < height (gapRun word (portColumn g k)) ∧ GapOverlap x p (portColumn g k) := by
    rcases incidentOnly incident with rfl | rfl
    · exact ((floorFoot.trans footEntry).ne (stationW.symm.trans (atRight.trans gCoordinates.2))).elim
    · rw [pE,lowP,hRight]
      exact ⟨(by decide : 0 < 1),touches⟩
  obtain ⟨walls,_,free,_⟩ := chain.exists_order_with_right_overhang first stations checked coveredG
    contacts opposite children turnSpans pSpan outCut (Or.inr outP.symm) atOut samePort
  have pEnd := (mem_rayRunColumns.mp ((floorOnly _).mp lowP)).2
  have height2 (q : Gap word) (hq : height (gapRun word q) = 2) : q = g := by
    rw [heightAt] at hq
    apply Fin.ext
    change q.val = aMarks.length+bMarks.length+2
    split_ifs at hq <;> omega
  have height1 (q : Gap word) (hq : height (gapRun word q) = 1) : g.val+1 ≤ q.val := by
    rw [heightAt] at hq
    dsimp [g]
    split_ifs at hq <;> omega
  have onlyLower {q : Gap word} (past : p.val ≤ q.val) (ne : q ≠ g) :
      height (gapRun word q) = 0 ∨ height (gapRun word q) = 1 := by
    rw [heightAt]
    have bound := pStart.trans past
    split_ifs with h1 h2 h3
    · omega
    · exact Or.inl rfl
    · exact (ne (Fin.ext (by change q.val = aMarks.length+bMarks.length+2; omega))).elim
    · exact Or.inr rfl
  have floorOrdered {q r : Gap word} (lowQ : height (gapRun word q) = 0) (lowR : height (gapRun word r) = 0)
      (before : q < r) : x (gapRight word r) ≤ x (gapLeft word q) := by
    have same := injective (lowQ.trans lowR.symm)
    have coord := Horizontal.weak_order_on_run_of_gaps order.gaps (congrArg Fin.val same)
      (s := q.succ) (u := r.castSucc) (Nat.le_succ _) (Nat.le_succ _) before
    simpa [gapLeft,gapRight,floorDirection lowQ,floorDirection lowR] using coord
  have floorBound {q : Gap word} (low : height (gapRun word q) = 0) : floor ≤ x (gapLeft word q) := by
    have run := drawWord_run_eq_of_height injective (seg q).runMem floorMem ((gapSegment_height order injective q).trans low)
    have extents := (seg q).bounds checked
    change (seg q).run = b at run
    rw [run,bLeft] at extents
    exact extents.1
  have allSuffix : insert g chain.lowerColumns = suffixColumns word.length p.val := by
    ext q
    rw [Finset.mem_insert,lowerIff,mem_suffixColumns]
    constructor
    · rintro (rfl | ⟨low,ov⟩)
      · dsimp [g]; omega
      · have levels := allHeights q (heightG.symm ▸ low)
        rcases levels with floor | crest
        · by_contra! earlier
          have before : q < p := earlier
          have after := floorOrdered floor lowP before
          exact (ov.1.not_ge (gCoordinates.2.trans_le (overhang.le.trans after)))
        · have late := height1 q crest; dsimp [g] at late; omega
    · intro later
      by_cases eq : q = g
      · exact Or.inl eq
      · right
        rcases onlyLower later eq with floor | crest
        · by_cases same : q = p
          · exact same.symm ▸ (lowerIff p).mp (chain.mem_lowerColumns.mpr ⟨_,pOwn⟩)
          · have before : p < q := lt_of_le_of_ne later (Ne.symm same)
            have after := floorOrdered lowP floor before
            refine ⟨floor.trans_lt (by decide : 0 < 2),?_⟩
            rw [GapOverlap,gCoordinates.1,gCoordinates.2]
            exact ⟨(order.gaps q).trans_le
              (after.trans (pLeft.trans_lt ((order.gaps right).trans_eq rightRange)).le),
              (floorBound floor).trans_lt (order.gaps q)⟩
        · have bounds := dWithin crest
          exact ⟨crest.trans_lt (by decide : 1 < 2),
            (order.gaps q).trans_le bounds.2,bounds.1.trans_lt (order.gaps q)⟩
  have noWest (j : Fin word.length) (before : j.val < p.val) : word.get j ≠ .west := by
    let pre := aMarks.map tag ++ [.east] ++ bMarks.map tag
    have preLen : pre.length = aMarks.length+1+bMarks.length := by simp [pre]; omega
    have inside : j.val < pre.length := before.trans_le (preLen.symm ▸ pEnd)
    have readJ : word[j.val]? = some pre[j.val] := by
      have shape : word = pre ++ ([.west,.east] ++ dMarks.map tag) := by simpa [pre,List.append_assoc] using read
      rw [congrArg (fun w : List Junction => w[j.val]?) shape,List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
    intro west
    have label := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans readJ)
    have isWest := label.symm.trans west
    have belongs : Junction.west ∈ pre := isWest ▸ List.getElem_mem inside
    simp only [pre,List.mem_append,List.mem_singleton] at belongs
    rcases belongs with (left | impossible) | mid
    · obtain ⟨m,_,eq⟩ := List.mem_map.mp left
      cases color : m.2 <;> simp [tag,color] at eq
    · contradiction
    · obtain ⟨m,_,eq⟩ := List.mem_map.mp mid
      cases color : m.2 <;> simp [tag,color] at eq
  have exposeAfter {C D : Finset (Gap word)} (eq : C = D)
      (walls : PartialWallOrder first word.get C) (side : Nat) (a : Bool) (q : Gap word) :
      (eq ▸ walls : PartialWallOrder first word.get D).Exposed side (a,q) ↔ walls.Exposed side (a,q) := by
    cases eq
    rfl
  refine ⟨⟨p.val,Nat.le_of_lt_succ p.isLt,allSuffix ▸ walls,?_⟩,noWest⟩
  intro a
  have side : (p.val+1)%2 = out.val%2 := by change (p.val+1)%2 = (p.val-1)%2; omega
  have eq : (⟨p.val,Nat.lt_succ_of_le (Nat.le_of_lt_succ p.isLt)⟩ : Gap word) = p := Fin.ext rfl
  rw [side,eq]
  exact (exposeAfter allSuffix walls _ a p).mpr (free a)

end MapFolding.ComponentAssembly

namespace MapFolding.GluingCandidate

open RayDiagram RayMatching

private theorem exposed_suffix_of_three_turn_valley_right_match (first : Bool)
    (left pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    let w : List Junction :=
      valleyLabels left ++ [.east] ++ valleyLabels (pre ++ suffix) ++ [.west,.east] ++ valleyLabels right
    ∃ ordered : TunnelInsertion.ExposedSuffixOrder first w.get,
      ∀ j : Fin w.length, j.val < ordered.start → w.get j ≠ .west := by
  obtain ⟨floor,foot,entry,far,last,checked,reads,_,floorFoot,footEntry,entryFar,
    ⟨head,firstMark,nearHead,_⟩,tail,lastMark,nearTail,_⟩ :=
    exists_positioned_three_turn_valley_of_balanced_suffix left pre suffix right marked zero fits
  dsimp only
  rw [← reads]
  obtain ⟨x,height,order,injective,stations,drawn⟩ := exists_indexed_drawing_of_check checked
  exact ComponentAssembly.exposed_suffix_of_positioned_valley order injective first stations
    (drawn.symm ▸ checked) drawn floorFoot footEntry entryFar firstMark lastMark nearHead nearTail

/-- A balanced floor suffix with an anchored right-arm match yields a
static stack for the whole three-turn valley. -/
theorem flatFoldable_of_three_turn_valley_right_match (first : Bool)
    (left pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right).get) := by
  obtain ⟨ordered,before⟩ := exposed_suffix_of_three_turn_valley_right_match first left pre suffix right marked zero fits
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr (ordered.complete before)

/-- The balanced right match tolerates any preceding sequence of
east turns and rays. -/
theorem accepted_and_folded_of_three_turn_valley_right_prefix (first : Bool)
    (leading : List Junction) (noWest : .west ∉ leading)
    (pre suffix right : List Ray) (marked : right ≠ [])
    (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    let w := leading ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++
      [Junction.west,Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core : List Junction := [.east] ++ valleyLabels (pre ++ suffix) ++ [.west,.east] ++ valleyLabels right
  have clear : .east ∉ reverseWord leading := by
    intro mem
    obtain ⟨j,hj,tag⟩ := List.mem_map.mp mem
    have eq : j = .west := by
      simpa only [Junction.reverseTurn_reverseTurn,show Junction.east.reverseTurn = .west from rfl]
        using congrArg Junction.reverseTurn tag
    exact noWest (eq ▸ List.mem_reverse.mp hj)
  have static : FlatFoldable (Assignment.fromJunctions first (leading ++ core).get) :=
    TunnelInsertion.ExposedSuffixOrder.foldable_of_prepend_no_west first leading core noWest
      (fun phase => exposed_suffix_of_three_turn_valley_right_match phase [] pre suffix right marked zero fits)
  obtain ⟨floor,foot,entry,far,last,checked,reads,_⟩ :=
    exists_positioned_three_turn_valley_of_balanced_suffix [] pre suffix right marked zero fits
  have readCore : _ = core := reads
  obtain ⟨past,cap,valid,backwards,highest⟩ := exists_check_reverseWord_of_highest_start checked
    (by intro r mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact (by decide : 0 < 3)
        · exact (by decide : 2 < 3)
        · exact (by decide : 1 < 3))
  obtain ⟨runs,last,good,wordRead,_⟩ := check_append_no_east_of_highest_finish valid highest (reverseWord leading) clear
  have reverseAccepted : solveWordCached (reverseWord (leading ++ core)) = true :=
    (AcceptedGap.solveWordCached_iff_diagram _).mpr
      ⟨_,wordRead.trans ((congrArg (· ++ reverseWord leading)
        (backwards.trans (congrArg reverseWord readCore))).trans (reverseWord_append leading core).symm),good⟩
  have accepted : solveWordCached (leading ++ core) = true :=
    (solveWordCached_reverseWord (leading ++ core)).symm.trans reverseAccepted
  have associates : leading ++ core =
      leading ++ [.east] ++ valleyLabels (pre ++ suffix) ++ [.west,.east] ++ valleyLabels right := by
    simp only [core,List.append_assoc]
  exact associates ▸ ⟨accepted,static⟩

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

end MapFolding.GluingCandidate
