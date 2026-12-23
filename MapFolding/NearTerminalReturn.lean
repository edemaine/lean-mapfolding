import MapFolding.NearTerminalShortcut
import MapFolding.TerminalPromotionGeometry
import MapFolding.TerminalExcursionStep

/-! Extract a signed ray shortcut at the near endpoint of the descent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

theorem UnmarkedAscentExteriorData.four_turn_word {w : List Junction} (d : UnmarkedAscentExteriorData w) :
    w.filter (fun j => !j.switchWalls) = [.east,.west,.east,.east] := by
  have noTurns (rays : List Ray) : (valleyLabels rays).filter (fun j => !j.switchWalls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    obtain ⟨ray,_,rfl⟩ := List.mem_map.mp mem
    cases ray <;> decide
  simp only [d.read,List.filter_append,noTurns,List.nil_append,List.append_nil]
  decide

/-- The open block of a near terminal return stays inside the ascent. -/
def NearTerminalInterior {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  ∀ col : Fin (w.length+1), reentry.val < col.val → col.val ≤ anchor.val →
    InsideTunnel (wallInterval d.layout.wallRank col) (wallInterval d.layout.wallRank d.pos.v.castSucc)

/-- The signed junction of a near return has its original two tunnel
ports and folded side, even before its crossing test. -/
structure NearTerminalShortcutStep {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) (label : Ray) : Prop where
  ordered : reentry < anchor
  entryPage : reentry.val%2 = d.pos.v.val%2
  exitPage : anchor.val%2 = d.pos.v.val%2
  entryRay : (w.get reentry).switchWalls = true
  exitRay : (w.get anchor).switchWalls = true
  phase : (tunnelPhase d.first w.get reentry.castSucc ^^ label.junction.switchWalls) =
    tunnelPhase d.first w.get anchor.succ
  step : TunnelStep label.junction (tunnelPhase d.first w.get reentry.castSucc)
    (wallInterval d.layout.wallRank reentry.castSucc) (wallInterval d.layout.wallRank anchor.succ)

/-- A near terminal return supplies a shorter word and a balanced
expansion. The retained walls either fit its shortcut or obstruct it. -/
def NearTerminalReturn {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
    (wallInterval d.layout.wallRank d.pos.v.castSucc) ∧
  ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
    (wallInterval d.layout.wallRank d.pos.v.castSucc) ∧
  NearTerminalInterior d reentry anchor ∧
  ∃ label : Ray, TerminalShortcutExpansion reentry anchor label ∧ NearTerminalShortcutStep d reentry anchor label ∧
    NearTerminalShortcutOutcome d reentry anchor label

/-- Two near returns either share both boundary rays or are disjoint.
An exterior boundary tunnel of one return cannot belong to the interior
of the other. -/
theorem NearTerminalReturn.same_bounds_or_disjoint
    {w : List Junction} {d : UnmarkedAscentExteriorData w}
    {p q u v : Fin w.length} (first : NearTerminalReturn d p q) (second : NearTerminalReturn d u v)
    (pq : p ≤ q) (uv : u ≤ v) :
    (p = u ∧ q = v) ∨ q < u ∨ v < p := by
  obtain ⟨beforeP,afterQ,betweenPQ,_⟩ := first
  obtain ⟨beforeU,afterV,betweenUV,_⟩ := second
  rcases lt_trichotomy p u with early | rfl | late
  · refine Or.inr (Or.inl (lt_of_not_ge fun inside => beforeU ?_))
    exact betweenPQ u.castSucc early inside
  · refine Or.inl ⟨rfl,?_⟩
    rcases lt_trichotomy q v with before | same | after
    · exact (afterQ (betweenUV q.succ (by
        change p.val ≤ q.val at pq
        change p.val < q.val+1
        omega) (by exact before))).elim
    · exact same
    · exact (afterV (betweenPQ v.succ (by
        change p.val ≤ v.val at uv
        change p.val < v.val+1
        omega) (by exact after))).elim
  · refine Or.inr (Or.inr (lt_of_not_ge fun inside => beforeP ?_))
    exact betweenUV p.castSucc late inside

/-- The shorter-word induction accepts an unobstructed terminal shortcut.
Its balanced expansion is at one specified cut of the shorter word. -/
theorem NearTerminalReturn.shorter_accepted_or_crossing
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {reentry anchor : Fin w.length}
    (found : NearTerminalReturn d reentry anchor) (ordered : reentry < anchor)
    (smaller : ∀ v : List Junction, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true) :
    ∃ label, TerminalShortcutExpansion reentry anchor label ∧
      ((let reduced := w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)
        reduced.length < w.length ∧ solveWordCached reduced = true ∧ ClearsEarlierAscentReturns d reentry anchor) ∨
        RetainedNearTerminalCrossing d reentry anchor) := by
  obtain ⟨_,_,_,label,expands,_,⟨⟨layout,_⟩,clear,_⟩ | crosses⟩ := found
  · let reduced := w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)
    have short : reduced.length < w.length := by
      have enterBound := reentry.isLt
      have leaveBound := anchor.isLt
      have order : reentry.val < anchor.val := ordered
      simp only [reduced,List.length_append,List.length_cons,List.length_take_of_le enterBound.le,List.length_drop]
      omega
    have folded := (flatFoldable_iff_tunnelWallOrder d.first reduced.get).mpr ⟨layout⟩
    have foldedFalse := (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode false reduced.get)).mpr
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode d.first reduced.get)).mp folded)
    exact ⟨label,expands,Or.inl ⟨short,smaller reduced short foldedFalse,clear⟩⟩
  · exact ⟨label,expands,Or.inr crosses⟩

/-- A rejected word with a clear near shortcut has a concrete balance
obstruction at the cut in a checked drawing of the shorter word. -/
theorem NearTerminalReturn.blocked_promotion_or_crossing
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {reentry anchor : Fin w.length}
    (found : NearTerminalReturn d reentry anchor) (ordered : reentry < anchor)
    (smaller : ∀ v : List Junction, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (rejected : solveWordCached w ≠ true) :
    (∃ label : Ray,
      let reduced := w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)
      reduced.length < w.length ∧ BlockedFourTurnTerminalPromotion w reduced ∧
        ClearsEarlierAscentReturns d reentry anchor) ∨ RetainedNearTerminalCrossing d reentry anchor := by
  obtain ⟨label,expands,⟨short,accepted,clear⟩ | crossing⟩ := found.shorter_accepted_or_crossing ordered smaller
  · exact Or.inl ⟨label,short,
      (TerminalWordExpansion.blocked_promotion_of_shorter_accepted expands rejected accepted).with_four_turn_geometry d.four_turn_word,clear⟩
  · exact Or.inr crossing

private theorem UnmarkedAscentExteriorData.terminal_shortcut_expansion
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor)
    {enterRay leaveRay label : Ray} (enterKind : w.get reentry = enterRay.junction)
    (leaveKind : w.get anchor = leaveRay.junction)
    (balanced : let block := d.backwardTerminalSlice anchor reentry
      (enterRay = label ∧ balance (leaveRay :: block) = 0) ∨
        (leaveRay = label ∧ balance (block ++ [enterRay]) = 0)) :
    TerminalShortcutExpansion reentry anchor label := by
  let block := d.backwardTerminalSlice anchor reentry
  have segment : valleyLabels block.reverse = (w.take anchor.val).drop (reentry.val+1) :=
    d.backwardTerminalSlice_word later before
  have split : w = w.take reentry.val ++ [enterRay.junction] ++ valleyLabels block.reverse ++
      [leaveRay.junction] ++ w.drop (anchor.val+1) := by
    have prefixRead : w.take anchor.val = w.take reentry.val ++ [enterRay.junction] ++ valleyLabels block.reverse := by
      have cut := (List.take_append_drop (reentry.val+1) (w.take anchor.val)).symm
      have takeCut : (w.take anchor.val).take (reentry.val+1) = w.take (reentry.val+1) := by
        rw [List.take_take,Nat.min_eq_left (Nat.succ_le_of_lt before)]
      rwa [takeCut,List.take_succ_eq_append_getElem reentry.isLt,← List.get_eq_getElem,enterKind,← segment] at cut
    have splitAt := (List.take_append_drop (anchor.val+1) w).symm
    rwa [List.take_succ_eq_append_getElem anchor.isLt,← List.get_eq_getElem,leaveKind,prefixRead] at splitAt
  have terminal (j : Junction) (mem : j ∈ w.drop (anchor.val+1)) : j.switchWalls = true := by
    obtain ⟨i,within,atJ⟩ := List.mem_iff_getElem.mp mem
    have fits : anchor.val+1+i < w.length := by
      simp only [List.length_drop] at within
      omega
    let k : Fin w.length := ⟨anchor.val+1+i,fits⟩
    have labelAt : w.get k = j := by simpa only [k,List.get_eq_getElem,List.getElem_drop] using atJ
    have begins : d.terminal.start ≤ anchor.val := (Nat.le_add_right _ _).trans ((later.trans before).le)
    have atK : d.terminal.start ≤ k.val := begins.trans (by dsimp only [k]; omega)
    rw [← labelAt]
    exact ray_at_between d.terminal d.terminalReads k atK (by rw [d.terminal_finishes_word]; exact fits)
  dsimp only at balanced
  change (enterRay = label ∧ balance (leaveRay :: block) = 0) ∨
    (leaveRay = label ∧ balance (block ++ [enterRay]) = 0) at balanced
  have prefixLen : (w.take reentry.val).length = reentry.val :=
    List.length_take_of_le reentry.isLt.le
  rcases balanced with ⟨rfl,zero⟩ | ⟨rfl,zero⟩
  · refine ⟨w.take reentry.val ++ [enterRay.junction],w.drop (anchor.val+1),
      block.reverse ++ [leaveRay],by simp [prefixLen],by simp,?_,?_,by simp only [List.append_assoc,List.singleton_append],terminal⟩
    · simpa only [List.reverse_cons,balance_reverse] using (balance_reverse (leaveRay :: block)).trans zero
    · simpa only [valleyLabels,List.map_append,List.map_cons,List.map_nil,Ray.junction,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using split
  · refine ⟨w.take reentry.val,leaveRay.junction :: w.drop (anchor.val+1),
      enterRay :: block.reverse,prefixLen.ge,List.cons_ne_nil _ _,?_,?_,rfl,?_⟩
    · simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using
        (balance_reverse (block ++ [enterRay])).trans zero
    · simpa only [valleyLabels,List.map_append,List.map_cons,List.map_nil,Ray.junction,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using split
    · intro j member
      rcases List.mem_cons.mp member with rfl | later
      · cases leaveRay <;> rfl
      · exact terminal j later


theorem UnmarkedAscentExteriorData.shortcut_of_near_descent_reentry
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor)
    (anchorPage : anchor.val%2 = d.pos.v.val%2) (reentryPage : reentry.val%2 = d.pos.v.val%2)
    (outsideAnchor : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (outsideReentry : ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (middle : JunctionInterval w.length (anchor.val-reentry.val-1))
    (starts : middle.start = anchor.rev.val+1)
    (route : (reverseRayRun (d.before ++ [d.last]) d.pos.d).RayProjection middle d.layout.reverse)
    (start : route.host 0 = Fin.last (d.before ++ [d.last]).reverse.length)
    (finish : route.host (Fin.last (anchor.val-reentry.val-1)) =
      Fin.last (d.before ++ [d.last]).reverse.length)
    (insideAscent : ∀ i : Fin ((d.before ++ [d.last]).reverse.length+1),
      InsideTunnel (wallInterval d.layout.wallRank ((reverseRayRun (d.before ++ [d.last]) d.pos.d).gap i).rev)
        (wallInterval d.layout.wallRank d.pos.v.castSucc)) :
    NearTerminalReturn d reentry anchor := by
  let right := d.before ++ [d.last]
  let outer := reverseRayRun right d.pos.d
  let block := d.backwardTerminalSlice anchor reentry
  let word := fun j : Fin w.length => (w.get j.rev).reverseTurn
  let first := tunnelPhase d.first w.get (Fin.last w.length)
  have len : block.length = anchor.val-reentry.val-1 := d.backwardTerminalSlice_length later before
  let part : JunctionInterval w.length block.length := ⟨middle.start,by rw [len]; exact middle.fits⟩
  let trace : outer.RayProjection part d.layout.reverse := route.reindex rfl len.symm rfl rfl
  have hostRead (i : Fin (block.length+1)) :
      (trace.host i).val = (route.host (i.cast (congrArg (·+1) len))).val :=
    route.reindex_host_val rfl len.symm rfl rfl i
  have startHere : trace.host 0 = Fin.last right.reverse.length :=
    Fin.ext (by rw [hostRead,Fin.cast_zero,start])
  have finishHere : trace.host (Fin.last block.length) = Fin.last right.reverse.length :=
    Fin.ext (by rw [hostRead,Fin.cast_last,finish])
  have lastAt : part.start+block.length = reentry.rev.val := by
    change middle.start+block.length = _
    have := anchor.isLt
    have := reentry.isLt
    have order : reentry.val < anchor.val := before
    rw [starts,len]
    simp only [Fin.val_rev]
    omega
  have gapStart : part.gap 0 = anchor.rev.succ := Fin.ext starts
  have gapEnd : part.gap (Fin.last block.length) = reentry.rev.castSucc := Fin.ext lastAt
  have outerEnd : outer.start+right.reverse.length = d.pos.v.rev.val := by
    have fits := d.pos.d.fits
    change d.pos.d.start+right.length ≤ w.length at fits
    have beginAt := d.pos.dBeg
    have eastFits := d.pos.v.isLt
    change w.length-(d.pos.d.start+right.length)+right.reverse.length = _
    simp only [List.length_reverse,Fin.val_rev]
    change d.pos.d.start = d.pos.v.val+1 at beginAt
    omega
  have hostAt : outer.gap (Fin.last right.reverse.length) = d.pos.v.rev.castSucc := Fin.ext outerEnd
  have inTerminal : d.terminal.start ≤ reentry.val := (Nat.le_add_right _ _).trans later.le
  have readAt (j : Fin w.length) (past : d.terminal.start ≤ j.val) : ∃ r : Ray, w.get j = r.junction := by
    let k : Fin d.ending.length := ⟨j.val-d.terminal.start,by
      have endAt := d.terminal_finishes_word
      have := j.isLt
      omega⟩
    have atJ : d.terminal.junction k = j := Fin.ext (by
      change d.terminal.start+(j.val-d.terminal.start) = j.val
      omega)
    exact ⟨d.ending.get k,atJ ▸ d.terminalReads k⟩
  obtain ⟨enterRay,enterKind⟩ := readAt reentry inTerminal
  obtain ⟨leaveRay,leaveKind⟩ := readAt anchor (inTerminal.trans before.le)
  have enterMark : (w.get reentry).switchWalls = true := by rw [enterKind]; cases enterRay <;> rfl
  have leaveMark : (w.get anchor).switchWalls = true := by rw [leaveKind]; cases leaveRay <;> rfl
  have revKind {j : Fin w.length} {r : Ray} (kind : w.get j = r.junction) :
      word j.rev = r.junction := by
    change (w.get j.rev.rev).reverseTurn = _
    rw [Fin.rev_rev,kind]
    cases r <;> rfl
  have revPage {j : Fin w.length} (page : j.val%2 = d.pos.v.val%2) :
      (outer.start+right.reverse.length)%2 = j.rev.val%2 := by
    rw [outerEnd]
    have := j.isLt
    have := d.pos.v.isLt
    simp only [Fin.val_rev]
    omega
  have anchorPhase := d.phase_at_terminal_cut_on_ascent_page (inTerminal.trans before.le) anchorPage
  have enterPhase := d.phase_at_terminal_cut_on_ascent_page inTerminal reentryPage
  have startPhase : tunnelPhase first word (part.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last right.reverse.length)) := by
    simpa only [first,word,gapStart,hostAt,phase_reverse,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev]
      using anchorPhase
  have inNear {p : Fin (w.length+1)}
      (held : InsideTunnel (wallInterval d.layout.wallRank p)
        (wallInterval d.layout.wallRank d.pos.v.succ)) :
      InsideTunnel (wallInterval d.layout.wallRank p) (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
    have east := d.layout.step d.pos.v
    rw [d.pos.vKind] at east
    exact ⟨east.1.trans held.1,held.2.trans east.2⟩
  have atAnchor := trace.contains 0
  rw [startHere,gapStart,ContainsGap,hostAt] at atAnchor
  have anchorInNear : InsideTunnel (wallInterval d.layout.wallRank anchor.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.succ) := by
    simpa only [wallInterval,reverse,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using atAnchor
  have atReentry := trace.contains (Fin.last block.length)
  rw [finishHere,gapEnd,ContainsGap,hostAt] at atReentry
  have reentryInNear : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank d.pos.v.succ) := by
    simpa only [wallInterval,reverse,Fin.rev_castSucc,Fin.rev_rev] using atReentry
  have frontApart := disjoint_of_leaving_host d.layout anchorInNear (fun h => outsideAnchor (inNear h))
    (ray_tunnels_disjoint d.layout leaveMark)
  have backApart := disjoint_of_leaving_host d.layout reentryInNear (fun h => outsideReentry (inNear h))
    ((ray_tunnels_disjoint d.layout enterMark).symm)
  have front : BelowTunnel (wallInterval d.layout.reverse.wallRank anchor.rev.castSucc)
        (wallInterval d.layout.reverse.wallRank (outer.gap (Fin.last right.reverse.length))) ∨
      BelowTunnel (wallInterval d.layout.reverse.wallRank (outer.gap (Fin.last right.reverse.length)))
        (wallInterval d.layout.reverse.wallRank anchor.rev.castSucc) := by
    simpa only [hostAt,wallInterval,reverse,Fin.rev_castSucc,Fin.rev_rev] using frontApart
  have back : BelowTunnel (wallInterval d.layout.reverse.wallRank reentry.rev.succ)
        (wallInterval d.layout.reverse.wallRank (outer.gap (Fin.last right.reverse.length))) ∨
      BelowTunnel (wallInterval d.layout.reverse.wallRank (outer.gap (Fin.last right.reverse.length)))
        (wallInterval d.layout.reverse.wallRank reentry.rev.succ) := by
    simpa only [hostAt,wallInterval,reverse,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using backApart
  obtain ⟨label,balanced,step⟩ := ray_block_step_of_exterior_return outer part d.layout.reverse
    (reverseRayRun_read right d.pos.d d.pos.readD) (d.backwardTerminalSlice_reads later before part starts)
    starts lastAt (revPage anchorPage) (revPage reentryPage) (revKind leaveKind) (revKind enterKind)
    startPhase trace startHere finishHere front back
  have turnPhase : tunnelPhase first word anchor.rev.castSucc =
      !(tunnelPhase d.first w.get reentry.castSucc) := by
    simp only [first,word,phase_reverse,Fin.rev_castSucc,Fin.rev_rev,tunnelPhase_succ,leaveMark,
      Bool.xor_true,anchorPhase,enterPhase]
  rw [turnPhase] at step
  change TunnelStep label.junction (!(tunnelPhase d.first w.get reentry.castSucc))
    (wallInterval d.layout.wallRank anchor.rev.castSucc.rev)
    (wallInterval d.layout.wallRank reentry.rev.succ.rev) at step
  rw [Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev,Fin.rev_rev] at step
  have forward : TunnelStep label.junction (tunnelPhase d.first w.get reentry.castSucc)
      (wallInterval d.layout.wallRank reentry.castSucc) (wallInterval d.layout.wallRank anchor.succ) := by
    cases label <;> cases side : tunnelPhase d.first w.get reentry.castSucc <;> rw [side] at step <;> exact step
  have interior : NearTerminalInterior d reentry anchor := by
    intro col lower upper
    let i : Fin (block.length+1) := ⟨anchor.val-col.val,by rw [len]; omega⟩
    have atCol : (part.gap i).rev = col := Fin.ext (by
      simp only [Fin.val_rev,JunctionInterval.gap,part,i]
      rw [starts,Fin.val_rev]
      have := anchor.isLt
      omega)
    have inside := trace.contains i
    change InsideTunnel (wallInterval d.layout.wallRank (part.gap i).rev)
      (wallInterval d.layout.wallRank (outer.gap (trace.host i)).rev) at inside
    rw [atCol] at inside
    have host := insideAscent (trace.host i)
    exact ⟨host.1.trans inside.1,inside.2.trans host.2⟩
  have phase : (tunnelPhase d.first w.get reentry.castSucc ^^ label.junction.switchWalls) =
      tunnelPhase d.first w.get anchor.succ := by
    have labelRay : label.junction.switchWalls = true := by cases label <;> rfl
    rw [tunnelPhase_succ,enterPhase,anchorPhase,labelRay,leaveMark]
  exact ⟨outsideReentry,outsideAnchor,interior,label,d.terminal_shortcut_expansion later before enterKind leaveKind balanced.symm,
    ⟨before,reentryPage,anchorPage,enterMark,leaveMark,phase,forward⟩,
    d.near_terminal_shortcut_or_crossing before reentryPage anchorPage enterMark leaveMark
      (enterPhase.trans anchorPhase.symm) reentryInNear anchorInNear outsideReentry outsideAnchor forward⟩

end MapFolding.GluingCandidate
