import MapFolding.ExteriorFloorReturn
import MapFolding.FloorPromotionGeometry
import MapFolding.TerminalDescentReentry
import MapFolding.NearTerminalComposition
import MapFolding.ShortcutComposition

/-! A later near terminal shortcut can remove the bridge blocking an exterior floor return. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A bridge at the floor shortcut must touch the exterior tunnel at
the original departure. A cut strictly inside a near return has both
tunnels inside the ascent, so it cannot be such a bridge. -/
theorem NearTerminalInterior.floor_crossings_within_are_ends
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry anchor k : Fin w.length}
    {r : Ray} (interior : NearTerminalInterior d reentry anchor)
    (floorStep : ExteriorFloorReturnStep d.layout cut d.suffix.entry
      (d.terminal.junction d.departure.edge) r)
    (atK : ExteriorFloorCrossingAt d.layout cut d.suffix.entry k)
    (after : reentry ≤ k) (before : k ≤ anchor) :
    k = reentry ∨ k = anchor := by
  rcases after.lt_or_eq with after | rfl
  · rcases before.lt_or_eq with before | rfl
    · exfalso
      obtain ⟨kept,page,a,b,crosses⟩ := atK
      have bridge := floorStep.bridge_of_crossing k kept page a b crosses
      let border := d.terminal.junction d.departure.edge
      have borderRay : (w.get border).switchWalls = true := by
        rw [show border = d.terminal.junction d.departure.edge from rfl,d.terminalReads]
        cases d.ending.get d.departure.edge <;> rfl
      have beforeDeparture := d.departure.before_inside_ascent d.pos.vKind d.pos.dBeg
      have disjoint := disjoint_of_leaving_host d.layout beforeDeparture d.departure.outside
        (ray_tunnels_disjoint d.layout borderRay)
      change BelowTunnel (wallInterval d.layout.wallRank border.succ)
          (wallInterval d.layout.wallRank d.pos.v.castSucc) ∨
        BelowTunnel (wallInterval d.layout.wallRank d.pos.v.castSucc)
          (wallInterval d.layout.wallRank border.succ) at disjoint
      have excludes {p : Fin (w.length+1)}
          (held : InsideTunnel (wallInterval d.layout.wallRank p)
            (wallInterval d.layout.wallRank d.pos.v.castSucc))
          (outside : InsideTunnel (wallInterval d.layout.wallRank p)
            (wallInterval d.layout.wallRank border.succ)) : False := by
        have width := d.layout.ordered p
        rcases disjoint with lo | hi <;>
          simp only [InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at * <;> omega
      have castInside := interior k.castSucc after before.le
      have afterVal : reentry.val < k.val := after
      have succInside := interior k.succ (afterVal.trans_le (Nat.le_succ _)) (by exact before)
      exact bridge.elim (fun h => excludes succInside h.2) (fun h => excludes castInside h.1)
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- After contracting a near return at the last floor crossing, any
surviving floor crossing lies strictly before the entry to that return. -/
def RetainedExteriorFloorCrossing {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut reentry : Fin w.length) : Prop :=
  ∃ k : Fin w.length, k < reentry ∧ ExteriorFloorCrossingAt d.layout cut d.suffix.entry k ∧
    d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge) ∧
    (k < cut ∨ (d.terminal.junction d.departure.edge < k ∧ TerminalDescentReentryAtBridge d k))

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
  RetainedNearTerminalCrossing d reentry anchor ∨
    (RetainedExteriorFloorCrossing d cut reentry ∧
      ∀ p q : Fin w.length, q < reentry → NearTerminalReturn d p q → NearTerminalCompositionOutcome d p q reentry anchor) ∨
    ∃ label, TerminalShortcutExpansion reentry anchor label ∧
      (∀ k, ExteriorFloorCrossingAt d.layout cut d.suffix.entry k → k = reentry ∨ k = anchor) ∧
      let reduced := exteriorFloorTerminalWord w cut d.suffix.entry reentry anchor r label
      let floorShortened := w.take cut.val ++ r.junction :: w.drop (d.suffix.entry.val+1)
      reduced.length < w.length ∧ solveWordCached reduced = true ∧
        ((solveWordCached floorShortened = true ∧
            (solveWordCached w ≠ true → BlockedFourTurnFloorPromotion w floorShortened)) ∨
          BlockedFourTurnTerminalPromotion floorShortened reduced)

/-- If the near terminal return is clear, its replacement ray cannot
obstruct the floor shortcut: the former has both ends outside the ascent
and the latter has both ends strictly inside it. Contract both blocks
unless a surviving original link crosses the floor shortcut. -/
theorem NearTerminalReturn.compose_exterior_floor_return
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry anchor : Fin w.length}
    {r : Ray} (found : NearTerminalReturn d reentry anchor) (ordered : reentry < anchor)
    (reentryPage : reentry.val%2 = d.pos.v.val%2) (anchorPage : anchor.val%2 = d.pos.v.val%2)
    (later : d.terminal.junction d.departure.edge < reentry)
    (lastCrossing : ∀ k, ExteriorFloorCrossingAt d.layout cut d.suffix.entry k → k ≤ anchor)
    (floorStep : ExteriorFloorReturnStep d.layout cut d.suffix.entry
      (d.terminal.junction d.departure.edge) r)
    (floorExpansion : FloorShortcutExpansion w (w.take cut.val ++ r.junction :: w.drop (d.suffix.entry.val+1)))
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
  have laterReturn := found
  obtain ⟨leftOutside,rightOutside,interior,label,expands,_,outcome⟩ := found
  rcases outcome with ⟨⟨lateOrder,col,location,compare⟩,_,_⟩ | crossing
  · classical
    by_cases blocked : RetainedExteriorFloorCrossing d cut reentry
    · refine Or.inr (Or.inl ⟨blocked,?_⟩)
      intro p q earlier other
      have starts : p < q := by
        obtain ⟨_,_,_,_,_,step,_⟩ := other
        exact step.ordered
      exact other.compose_earlier_return laterReturn (starts.trans earlier)
    have surviving (k : Fin w.length) (earlier : k < reentry)
        (atK : ExteriorFloorCrossingAt d.layout cut d.suffix.entry k) :
        RetainedExteriorFloorCrossing d cut reentry := by
      obtain ⟨retained,samePage,a,b,crosses⟩ := atK
      have bridge := floorStep.bridge_of_crossing k retained samePage a b crosses
      refine ⟨k,earlier,⟨retained,samePage,a,b,crosses⟩,bridge,?_⟩
      rcases retained with early | late
      · exact Or.inl early
      · have afterDeparture := cut_entering_departure_tunnel_is_after_departure d.pos d.suffix d.terminal
          d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure late
          (bridge.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
        have aligned := terminal_departure_aligns_floor_entry d.layout d.pos d.suffix d.terminal d.finalKind
          d.outerEnd d.terminalStart d.terminalReads d.departure
        exact Or.inr ⟨afterDeparture,d.reentry_by_terminal_bridge afterDeparture
          (aligned.page.trans samePage.symm) bridge⟩
    have onlyEnds (k : Fin w.length) (atK : ExteriorFloorCrossingAt d.layout cut d.suffix.entry k) :
        k = reentry ∨ k = anchor :=
      interior.floor_crossings_within_are_ends floorStep atK
        (le_of_not_gt (fun earlier => blocked (surviving k earlier atK))) (lastCrossing k atK)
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
        have atK : ExteriorFloorCrossingAt d.layout cut d.suffix.entry k :=
          ⟨retained,samePage,a,b,oldCross⟩
        have earlier := survives.resolve_right (not_lt_of_ge (lastCrossing k atK))
        exact blocked (surviving k earlier atK))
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
    refine Or.inr (Or.inr ⟨label,expands,onlyEnds,short,accepted,?_⟩)
    have turns : floorShortened.filter (fun j => !j.switchWalls) =
        [Junction.east,Junction.west,Junction.east,Junction.east] :=
      floorStep.filter_turns.trans d.four_turn_word
    by_cases restored : solveWordCached floorShortened = true
    · exact Or.inl ⟨restored,fun rejected =>
        (floorExpansion.blocked_promotion_of_shorter_accepted rejected restored).with_four_turn_geometry turns⟩
    · have shifted : TerminalWordExpansion floorShortened reduced
          (reentry.val-(d.suffix.entry.val-cut.val)) :=
        TerminalWordExpansion.shorten_prefix expands floorStep.ordered before r.junction
      exact Or.inr ((shifted.blocked_promotion_of_shorter_accepted restored accepted).with_four_turn_geometry turns)
  · exact Or.inl crossing

end MapFolding.GluingCandidate
