import MapFolding.ExteriorFloorReturn
import MapFolding.NearTerminalReturn
import MapFolding.ShortcutComposition

/-! A later near terminal shortcut can remove the bridge blocking an exterior floor return. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A crossing of the floor shortcut that survives contraction of the
terminal return must be witnessed by a bridge outside that return. -/
def RetainedExteriorFloorCrossing {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut reentry anchor : Fin w.length) : Prop :=
  ∃ k : Fin w.length, (k < cut ∨ d.suffix.entry < k) ∧ (k < reentry ∨ anchor < k) ∧
    k.val%2 = d.suffix.entry.val%2 ∧
    d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge) ∧
    ∃ a b, let e := link w.get k a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,cut.castSucc)).val (d.layout.wallRank (!b,d.suffix.entry.succ)).val

/-- An exterior floor shortcut removes only rays, so the turn word is unchanged. -/
theorem ExteriorFloorReturnStep.filter_turns {w : List Junction} {first : Bool}
    {layout : TunnelWallOrder first w.get} {cut entry border : Fin w.length} {r : Ray}
    (floorStep : ExteriorFloorReturnStep layout cut entry border r) :
    (w.take cut.val ++ r.junction :: w.drop (entry.val+1)).filter (fun j => !j.switchWalls) =
      w.filter (fun j => !j.switchWalls) := by
  let block := (w.drop cut.val).take (entry.val+1-cut.val)
  have noTurns : block.filter (fun j => !j.switchWalls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro junction member
    obtain ⟨i,within,reads⟩ := List.mem_iff_getElem.mp member
    have lo : cut.val ≤ entry.val := floorStep.ordered.le
    have atEntry := entry.isLt
    have bound : i < entry.val+1-cut.val := by
      exact within.trans_le (by dsimp only [block]; rw [List.length_take]; exact Nat.min_le_left _ _)
    let k : Fin w.length := ⟨cut.val+i,by omega⟩
    have readAt : w.get k = junction := by
      simpa only [block,List.getElem_take,List.getElem_drop,List.get_eq_getElem,k] using reads
    have ray := floorStep.rays k (by change cut.val ≤ cut.val+i; omega)
      (by change cut.val+i ≤ entry.val; omega)
    rw [readAt] at ray
    simpa only [ray,Bool.not_true] using Bool.false_ne_true
  have split : w = w.take cut.val ++ (block ++ w.drop (entry.val+1)) := by
    have length : cut.val+(entry.val+1-cut.val) = entry.val+1 := by
      have : cut.val < entry.val := floorStep.ordered
      omega
    have suffix := List.take_append_drop (entry.val+1-cut.val) (w.drop cut.val)
    rw [List.drop_drop,length] at suffix
    rw [show block ++ w.drop (entry.val+1) = _ from suffix, List.take_append_drop]
  have ray : r.junction.switchWalls = true := by cases r <;> rfl
  conv_rhs => rw [split]
  simp only [List.filter_append,noTurns,List.nil_append,List.filter_cons,ray,Bool.not_true,Bool.false_eq_true,
    ite_false]

/-- The word after contracting both the floor return and the near terminal return. -/
def exteriorFloorTerminalWord (w : List Junction) (cut entry reentry anchor : Fin w.length)
    (floorLabel terminalLabel : Ray) : List Junction :=
  let terminalShortened := w.take reentry.val ++ terminalLabel.junction :: w.drop (anchor.val+1)
  terminalShortened.take cut.val ++ floorLabel.junction :: terminalShortened.drop (entry.val+1)

/-- The two shortcuts either give a smaller fold or leave a crossing on
at least one of their two seams. -/
def ExteriorFloorTerminalOutcome {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut reentry anchor : Fin w.length) (r : Ray) : Prop :=
  RetainedNearTerminalCrossing d reentry anchor ∨ RetainedExteriorFloorCrossing d cut reentry anchor ∨
    ∃ label, TerminalShortcutExpansion reentry anchor label ∧
      let reduced := exteriorFloorTerminalWord w cut d.suffix.entry reentry anchor r label
      let floorShortened := w.take cut.val ++ r.junction :: w.drop (d.suffix.entry.val+1)
      reduced.length < w.length ∧ solveWordCached reduced = true ∧
        (solveWordCached floorShortened = true ∨ BlockedFourTurnTerminalPromotion floorShortened reduced)

/-- If the near terminal return is clear, its replacement ray cannot
obstruct the floor shortcut: the former has both ends outside the ascent
and the latter has both ends strictly inside it. Contract both blocks
unless a surviving original link crosses the floor shortcut. -/
theorem NearTerminalReturn.compose_exterior_floor_return
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry anchor : Fin w.length}
    {r : Ray} (found : NearTerminalReturn d reentry anchor) (ordered : reentry < anchor)
    (reentryPage : reentry.val%2 = d.pos.v.val%2) (anchorPage : anchor.val%2 = d.pos.v.val%2)
    (later : d.terminal.junction d.departure.edge < reentry)
    (floorStep : ExteriorFloorReturnStep d.layout cut d.suffix.entry
      (d.terminal.junction d.departure.edge) r)
    (inner : InsideTunnel (wallInterval d.layout.wallRank cut.castSucc)
      (wallInterval d.layout.wallRank (d.terminal.junction d.departure.edge).castSucc))
    (smaller : ∀ v : List Junction, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true) :
    ExteriorFloorTerminalOutcome d cut reentry anchor r := by
  have entryBefore : d.suffix.entry < d.terminal.junction d.departure.edge := by
    change d.suffix.entry.val < d.terminal.start+d.departure.edge.val
    have ends := d.suffix.finish
    have enters := d.suffix.entryAt
    have ascentEnd := d.pos.cEnd
    have ascentBeg := d.pos.cBeg
    simp only [List.length_nil,Nat.add_zero] at ascentEnd
    have descentBeg := d.pos.dBeg
    have final := d.outerEnd
    have terminal := d.terminalStart
    omega
  have before := entryBefore.trans later
  obtain ⟨leftOutside,rightOutside,label,expands,outcome⟩ := found
  rcases outcome with ⟨⟨lateOrder,col,location,compare⟩,_⟩ | crossing
  · classical
    by_cases blocked : RetainedExteriorFloorCrossing d cut reentry anchor
    · exact Or.inr (Or.inl blocked)
    have rRay : r.junction.switchWalls = true := by cases r <;> rfl
    have departureInside := d.departure.before_inside_ascent d.pos.vKind d.pos.dBeg
    have cutInside : InsideTunnel (wallInterval d.layout.wallRank cut.castSucc)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) :=
      ⟨departureInside.1.trans inner.1,inner.2.trans departureInside.2⟩
    have entryInside : InsideTunnel (wallInterval d.layout.wallRank d.suffix.entry.succ)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
      simpa only [show d.suffix.floor.gap 0 = d.suffix.entry.succ from Fin.ext d.suffix.entryAt]
        using d.suffix.inside 0
    obtain ⟨shorter,_,_,_⟩ := exists_order_after_later_shortcut d.layout floorStep.ordered before ordered
      floorStep.page (reentryPage.trans anchorPage.symm) r.junction label.junction floorStep.phase floorStep.step
      (by
        intro k retained survives page a b
        dsimp only
        intro crosses
        have samePage := page.trans floorStep.page
        have oldCross : let e := link w.get k a
            Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
              (d.layout.wallRank (b,cut.castSucc)).val (d.layout.wallRank (!b,d.suffix.entry.succ)).val := by
          simpa only [rRay,Bool.xor_true] using crosses
        exact blocked ⟨k,retained,survives,samePage,
          floorStep.bridge_of_crossing k retained samePage a b oldCross,a,b,oldCross⟩)
      (fun _ a b => exterior_chord_clear_of_interior_chord d.layout leftOutside rightOutside
        cutInside entryInside a (a ^^ label.junction.switchWalls) b (b ^^ r.junction.switchWalls))
      lateOrder col location compare
    let reduced := exteriorFloorTerminalWord w cut d.suffix.entry reentry anchor r label
    have short : reduced.length < w.length := by
      have early : cut.val < d.suffix.entry.val := floorStep.ordered
      have earlyLate : d.suffix.entry.val < reentry.val := before
      have late : reentry.val < anchor.val := ordered
      have := anchor.isLt
      have := reentry.isLt
      simp only [reduced,exteriorFloorTerminalWord,List.length_append,List.length_cons,List.length_take,List.length_drop]
      omega
    have fold : FlatFoldable (Assignment.fromJunctions d.first reduced.get) := ⟨shorter.toRank,shorter.toRank_valid⟩
    have normalized := (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode d.first reduced.get)).mp fold
    have accepted := smaller reduced short
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode false reduced.get)).mpr normalized)
    let floorShortened := w.take cut.val ++ r.junction :: w.drop (d.suffix.entry.val+1)
    refine Or.inr (Or.inr ⟨label,expands,short,accepted,?_⟩)
    by_cases restored : solveWordCached floorShortened = true
    · exact Or.inl restored
    · have shifted : TerminalWordExpansion floorShortened reduced
          (reentry.val-(d.suffix.entry.val-cut.val)) :=
        TerminalWordExpansion.shorten_prefix expands floorStep.ordered before r.junction
      have noTurns (rays : List Ray) : (valleyLabels rays).filter (fun j => !j.switchWalls) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j mem
        obtain ⟨ray,_,rfl⟩ := List.mem_map.mp mem
        cases ray <;> decide
      have turns : floorShortened.filter (fun j => !j.switchWalls) =
          [Junction.east,Junction.west,Junction.east,Junction.east] := by
        rw [show floorShortened.filter (fun j => !j.switchWalls) = _ from floorStep.filter_turns]
        simp only [d.read,List.filter_append,noTurns,List.nil_append,List.append_nil]
        decide
      exact Or.inr ((shifted.blocked_promotion_of_shorter_accepted restored accepted).with_four_turn_geometry turns)
  · exact Or.inl crossing

end MapFolding.GluingCandidate
