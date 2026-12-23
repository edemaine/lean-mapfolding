import MapFolding.ClippedExteriorPrefix
import MapFolding.ExteriorTurnCover

/-! Reassemble a terminal exterior whose two blocks have enclosing tunnels. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder DiagramSeparator

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private def restrictPartialOrder {first : Bool} {columns kept : Finset (Gap w)}
    (old : PartialWallOrder first w.get columns) (subset : kept ⊆ columns) :
    PartialWallOrder first w.get kept where
  coord := old.coord
  distinct := old.distinct.mono (fun _ mem => subset mem)
  ordered p mem := old.ordered p (subset mem)
  laminar p q ne := old.laminar (subset p) (subset q) ne
  step k mem := old.step k ⟨subset mem.1, subset mem.2⟩
  links j k hj hk := old.links j k ⟨subset hj.1, subset hj.2⟩ ⟨subset hk.1, subset hk.2⟩

private theorem coordinate_between_enclosing_walls {first : Bool} {columns : Finset (Gap w)}
    (old : PartialWallOrder first w.get columns) {p q : Gap w}
    (pm : p ∈ columns) (a : Bool)
    (contains : p = q ∨ InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q)) :
    old.coord (false, q) ≤ old.coord (a, p) ∧ old.coord (a, p) ≤ old.coord (true, q) := by
  have ordered := old.ordered p pm
  rcases contains with rfl | inside
  · cases a <;> omega
  · rcases inside with ⟨left, right⟩
    change old.coord (false, q) < old.coord (false, p) at left
    change old.coord (true, p) < old.coord (true, q) at right
    cases a <;> omega

/-- Two exterior blocks joined by one ray, with the ceilings in the
block next to the interior. -/
structure ExteriorRayPartition (exterior : Finset (Gap w))
    (inner outer : Gap w) where
  near : Finset (Gap w)
  far : Finset (Gap w)
  ray : Fin w.length
  nearPort : Gap w
  farPort : Gap w
  nearMem : nearPort ∈ near
  farMem : farPort ∈ far
  innerMem : inner ∈ near
  portDifferent : nearPort ≠ inner
  outerAbsent : outer ∉ near ∪ far
  apart : Disjoint near far
  partition : insert outer near ∪ far = exterior
  rayKind : (w.get ray).switchWalls = true
  ports : (ray.castSucc = nearPort ∧ ray.succ = farPort) ∨
    (ray.castSucc = farPort ∧ ray.succ = nearPort)
  classify : ∀ k, RetainedCut exterior k → k = ray ∨ RetainedCut (insert outer near) k ∨ RetainedCut far k

/-- An existing exterior order can be reassembled across a separating
ray if the near block lies inside the lower ceiling and the farther
block lies inside its own port. This allows rays in both blocks. -/
theorem exists_enclosed_order_of_rooted_exterior_partition {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRayPartition (w := w) exterior inner outer) {first : Bool}
    (old : PartialWallOrder first w.get exterior) (bound : ∀ p : Wall w.length, old.coord p < 2 * (w.length + 1))
    (nests : ∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
      GapOverlap x p q → InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (ceilings : GapOverlap x inner outer)
    (nearRoot : ∀ p ∈ split.near, p ≠ inner →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord inner))
    (farRoot : ∀ p ∈ split.far, p ≠ split.farPort →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord split.farPort))
    (cross : ∀ p ∈ split.near, p ≠ inner → ∀ s ∈ split.far, GapOverlap x p s →
      h (gapRun w s) < h (gapRun w p) ∧
        InsideTunnel (coordinateInterval old.coord split.nearPort) (coordinateInterval old.coord p)) :
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  classical
  let primary := insert outer split.near
  let interval := coordinateInterval old.coord
  let j := split.ray
  have inPrimary : primary ⊆ exterior := fun _ pm => split.partition ▸ Finset.mem_union.mpr (Or.inl pm)
  have inFar : split.far ⊆ exterior := fun _ pm => split.partition ▸ Finset.mem_union.mpr (Or.inr pm)
  have innerMem : inner ∈ primary := Finset.mem_insert_of_mem split.innerMem
  have outerMem : outer ∈ primary := Finset.mem_insert_self _ _
  have nearPortMem : split.nearPort ∈ primary := Finset.mem_insert_of_mem split.nearMem
  have nearPortInside := nearRoot _ split.nearMem split.portDifferent
  have innerInside := nests inner outer (inPrimary innerMem) (inPrimary outerMem) low ceilings
  have awayFromInner {p} (mem : p ∈ split.far) : p ≠ inner := fun eq =>
    Finset.disjoint_left.mp split.apart split.innerMem (eq ▸ mem)
  have awayFromOuter {p} (mem : p ∈ split.near ∪ split.far) : p ≠ outer := fun eq =>
    split.outerAbsent (eq ▸ mem)
  have parts {p} (mem : p ∈ exterior) (po : p ≠ outer) : p ∈ split.near ∨ p ∈ split.far :=
    (Finset.mem_union.mp (split.partition.symm ▸ mem)).imp_left (fun kept => (Finset.mem_insert.mp kept).resolve_left po)
  by_cases inside : InsideTunnel (interval split.farPort) (interval inner)
  · refine ⟨old, bound, nests, ?_⟩
    intro p pm po pi
    rcases parts pm po with near | far
    · exact nearRoot p near pi
    · rcases eq_or_ne p split.farPort with rfl | ne
      · exact inside
      · have contained := farRoot p far ne
        exact ⟨inside.1.trans contained.1, contained.2.trans inside.2⟩
  let base := restrictPartialOrder old inPrimary
  let extra := restrictPartialOrder old inFar
  have disjoint : Disjoint primary split.far := Finset.disjoint_left.mpr (fun _ pm fm =>
    (Finset.mem_insert.mp pm).elim (awayFromOuter (Finset.mem_union.mpr (Or.inr fm)))
      (fun nm => Finset.disjoint_left.mp split.apart nm fm))
  have farOutside (a : Bool) : old.coord (a, split.farPort) < (interval inner).1 ∨
      (interval inner).2 < old.coord (a, split.farPort) := by
    have farMem := inFar split.farMem
    have sorted := old.ordered _ farMem
    have laminar := old.laminar farMem (inPrimary innerMem) (awayFromInner split.farMem)
    rcases laminar with below | above | within | around
    · unfold BelowTunnel at below
      change old.coord (true, split.farPort) < (interval inner).1 at below
      cases a <;> omega
    · unfold BelowTunnel at above
      change (interval inner).2 < old.coord (false, split.farPort) at above
      cases a <;> omega
    · exact (inside within).elim
    · rcases around with ⟨lo, hi⟩
      cases a
      · exact Or.inl lo
      · exact Or.inr hi
  have rayKept : RetainedCut exterior j := by
    rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
    · exact ⟨left.symm ▸ inPrimary nearPortMem, right.symm ▸ inFar split.farMem⟩
    · exact ⟨left.symm ▸ inFar split.farMem, right.symm ▸ inPrimary nearPortMem⟩
  have baseTogether (k : Fin w.length) (kept : RetainedCut primary k) (page : k.val % 2 = j.val % 2) (b : Bool) :
      let e := link w.get k b
      BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (false, split.nearPort)) ↔
        BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (true, split.nearPort)) := by
    dsimp only
    have notRay : k ≠ j := by
      rintro rfl
      have farNear := split.ports.elim (fun ports => ports.2 ▸ kept.2) (fun ports => ports.1 ▸ kept.1)
      exact Finset.disjoint_left.mp disjoint farNear split.farMem
    have keptOld : RetainedCut exterior k := ⟨inPrimary kept.1, inPrimary kept.2⟩
    have nearInOuter : InsideTunnel (interval split.nearPort) (interval outer) :=
      ⟨innerInside.1.trans nearPortInside.1, nearPortInside.2.trans innerInside.2⟩
    have onOuter (child : Gap w) (mem : child ∈ split.near)
        (ports : (k.castSucc = outer ∧ k.succ = child) ∨ (k.castSucc = child ∧ k.succ = outer)) :
        let e := link w.get k b
        BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (false, split.nearPort)) ↔
          BetweenWalls (base.coord e.1) (base.coord e.2) (base.coord (true, split.nearPort)) := by
      have nested : InsideTunnel (interval child) (interval outer) := by
        by_cases eq : child = inner
        · exact eq.symm ▸ innerInside
        · have sub := nearRoot child mem eq
          exact ⟨innerInside.1.trans sub.1, sub.2.trans innerInside.2⟩
      exact old.same_cover_of_enclosing_turn rayKept keptOld notRay page split.rayKind
        split.ports ports nearInOuter nested b
    have distinct : k.castSucc ≠ k.succ := k.castSucc_lt_succ.ne
    by_cases leftOuter : k.castSucc = outer
    · exact onOuter k.succ ((Finset.mem_insert.mp kept.2).resolve_left (fun eq => distinct (leftOuter.trans eq.symm)))
        (Or.inl ⟨leftOuter, rfl⟩)
    by_cases rightOuter : k.succ = outer
    · exact onOuter k.castSucc ((Finset.mem_insert.mp kept.1).resolve_left leftOuter) (Or.inr ⟨rfl, rightOuter⟩)
    have clear (a : Bool) : ¬ BetweenWalls (old.coord (b, k.castSucc))
        (old.coord (b ^^ (w.get k).switchWalls, k.succ)) (old.coord (a, split.nearPort)) := by
      intro covered
      have within (a : Bool) {p : Gap w} (pm : p ∈ split.near) :=
        coordinate_between_enclosing_walls old (inPrimary (Finset.mem_insert_of_mem pm)) a
          ((eq_or_ne p inner).imp_right (nearRoot p pm))
      have left := within b ((Finset.mem_insert.mp kept.1).resolve_left leftOuter)
      have right := within (b ^^ (w.get k).switchWalls) ((Finset.mem_insert.mp kept.2).resolve_left rightOuter)
      have noncrossing := old.links k j keptOld rayKept notRay page b
      change old.coord (false, inner) ≤ _ ∧ _ ≤ old.coord (true, inner) at left right
      rcases split.ports with ⟨near, far⟩ | ⟨far, near⟩
      · have no := noncrossing a
        have outside := farOutside (a ^^ true)
        simp only [linkCrosses, link, j, near, far, split.rayKind] at no
        unfold BetweenWalls at covered
        unfold Alternates at no
        change old.coord _ < old.coord (false, inner) ∨ old.coord (true, inner) < old.coord _ at outside
        omega
      · have no := noncrossing (!a)
        have outside := farOutside (!a)
        simp only [linkCrosses, link, j, near, far, split.rayKind, Bool.xor_true, Bool.not_not] at no
        unfold BetweenWalls at covered
        unfold Alternates at no
        change old.coord _ < old.coord (false, inner) ∨ old.coord (true, inner) < old.coord _ at outside
        omega
    exact ⟨fun between => (clear false between).elim, fun between => (clear true between).elim⟩
  have farFree (a : Bool) : extra.Exposed (j.val % 2) (a, split.farPort) := by
    intro k kept _ b
    change ¬ BetweenWalls (old.coord (b, k.castSucc)) (old.coord (b ^^ (w.get k).switchWalls, k.succ))
      (old.coord (a, split.farPort))
    intro covered
    have within (a : Bool) {p : Gap w} (pm : p ∈ split.far) :=
      coordinate_between_enclosing_walls old (inFar pm) a ((eq_or_ne p split.farPort).imp_right (farRoot p pm))
    have left := within b kept.1
    have right := within (b ^^ (w.get k).switchWalls) kept.2
    unfold BetweenWalls at covered
    cases a <;> omega
  obtain ⟨joined, joinedBound, keepBase, keepFar, attachFar, _⟩ := exists_order_of_one_ray_of_same_cover
    base extra disjoint nearPortMem split.farMem split.ports split.rayKind
    (fun k hm => split.classify k (split.partition ▸ hm)) baseTogether farFree
  have enclosed {p : Gap w} (pm : p ∈ primary ∪ split.far) (po : p ≠ outer) (pi : p ≠ inner) :
      InsideTunnel (coordinateInterval joined.coord p) (coordinateInterval joined.coord inner) := by
    rcases Finset.mem_union.mp pm with here | there
    · exact keepBase here innerMem (nearRoot p ((Finset.mem_insert.mp here).resolve_left po) pi)
    · exact attachFar there innerMem nearPortInside
  have joinedNests {p q : Gap w} (pm : p ∈ primary ∪ split.far) (qm : q ∈ primary ∪ split.far)
      (lt : h (gapRun w p) < h (gapRun w q)) (ov : GapOverlap x p q) :
      InsideTunnel (coordinateInterval joined.coord p) (coordinateInterval joined.coord q) := by
    rcases Finset.mem_union.mp pm with baseP | farP <;> rcases Finset.mem_union.mp qm with baseQ | farQ
    · exact keepBase baseP baseQ (nests p q (inPrimary baseP) (inPrimary baseQ) lt ov)
    · have pNotInner : p ≠ inner := fun eq =>
        (below q (awayFromOuter (Finset.mem_union.mpr (Or.inr farQ))) (awayFromInner farQ)).not_gt (eq ▸ lt)
      have pNotOuter : p ≠ outer := by
        intro eq
        rw [eq] at lt
        exact (lt.trans ((below q (awayFromOuter (Finset.mem_union.mpr (Or.inr farQ))) (awayFromInner farQ)).trans low)).false
      exact (lt_asymm lt (cross p ((Finset.mem_insert.mp baseP).resolve_left pNotOuter) pNotInner q farQ ov).1).elim
    · rcases eq_or_ne q outer with rfl | qo
      · exact attachFar farP outerMem ⟨innerInside.1.trans nearPortInside.1, nearPortInside.2.trans innerInside.2⟩
      · rcases eq_or_ne q inner with rfl | qi
        · exact attachFar farP innerMem nearPortInside
        · exact attachFar farP baseQ
            (cross q ((Finset.mem_insert.mp baseQ).resolve_left qo) qi p farP ov.symm).2
    · exact keepFar farP farQ (nests p q (inFar farP) (inFar farQ) lt ov)
  have equal := split.partition
  let out : PartialWallOrder first w.get exterior := equal ▸ joined
  have reads : out.coord = joined.coord := by
    generalize insert outer split.near ∪ split.far = cols at equal joined out
    cases equal
    rfl
  exact ⟨out, fun p => by rw [reads]; exact joinedBound p, fun p q pm qm lt ov => by
    rw [reads]
    exact joinedNests (equal.symm ▸ pm) (equal.symm ▸ qm) lt ov, fun p pm po pi => by
    rw [reads]
    exact enclosed (equal.symm ▸ pm) po pi⟩

private def ExteriorRaySplit.toExteriorRayPartition {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRaySplit x exterior inner outer) : ExteriorRayPartition (w := w) exterior inner outer where
  near := split.near
  far := split.far
  ray := split.ray
  nearPort := split.nearPort
  farPort := split.farPort
  nearMem := split.nearMem
  farMem := split.farMem
  innerMem := split.innerMem
  portDifferent := split.portDifferent
  outerAbsent := split.outerAbsent
  apart := split.apart
  partition := split.partition
  rayKind := split.rayKind
  ports := split.ports
  classify k kept := (split.classify k kept).imp_right (Or.imp_left (fun nk =>
    ⟨Finset.mem_insert_of_mem nk.1, Finset.mem_insert_of_mem nk.2⟩))

theorem exists_enclosed_order_of_rooted_exterior_split {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRaySplit x exterior inner outer) {first : Bool}
    (old : PartialWallOrder first w.get exterior) (bound : ∀ p : Wall w.length, old.coord p < 2 * (w.length + 1))
    (nests : ∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
      GapOverlap x p q → InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q))
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (ceilings : GapOverlap x inner outer)
    (nearRoot : ∀ p ∈ split.near, p ≠ inner →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord inner))
    (farRoot : ∀ p ∈ split.far, p ≠ split.farPort →
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord split.farPort)) :
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) :=
  exists_enclosed_order_of_rooted_exterior_partition split.toExteriorRayPartition old bound nests low below ceilings
    nearRoot farRoot (fun _ pm pq _ sm ov => (split.separated pm pq sm ov).elim)

/-- A partition with rising paths to its two roots supplies the
enclosed exterior order of the shorter shortcut. -/
theorem enclosed_exterior_of_rooted_partition (cut : TwoCeilingCut x g q)
    (split : ExteriorRayPartition (w := w) (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)) q g)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (nearPaths : ∀ p ∈ split.near, p ≠ q → Rising x h p q)
    (farPaths : ∀ p ∈ split.far, p ≠ split.farPort → Rising x h p split.farPort)
    (crossPaths : ∀ p ∈ split.near, p ≠ q → ∀ s ∈ split.far, GapOverlap x p s → Rising x h split.nearPort p)
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (fits : HasExteriorWallOrder e x h g q short) (heading : goingRight w q.val = e.entering.forward) :
    cut.HasEnclosedExteriorWallOrder h e := by
  obtain ⟨words, _, _, _, _, _, _, _, _, _, _, ext, _, _, oldOrders, _⟩ := fits
  unfold HasEnclosedExteriorWallOrder
  dsimp only
  rw [← heading]
  intro phase
  obtain ⟨old, _, bound, nests⟩ := oldOrders phase
  let outside := DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) (!goingRight w q.val)
  have cols : words.exteriorColumns = outside := by simpa only [outside, ← heading] using ext
  let base : PartialWallOrder phase w.get outside := restrictPartialOrder old (fun _ pm => cols.symm ▸ pm)
  have oldNests (p s : Gap w) (pm : p ∈ outside) (sm : s ∈ outside)
      (lt : h (gapRun w p) < h (gapRun w s)) (ov : GapOverlap x p s) :
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord s) :=
    nests p s (words.mem_exteriorColumns.mp (cols.symm ▸ pm)) (words.mem_exteriorColumns.mp (cols.symm ▸ sm)) lt ov
  have lift (p s : Gap w) (pm : DiagramCut.HasGap (fun p => 2 * x p) (2 * cut.left + 1) (!goingRight w q.val) p)
      (sm : DiagramCut.HasGap (fun p => 2 * x p) (2 * cut.left + 1) (!goingRight w q.val) s) :=
    oldNests p s (DiagramCut.mem_pieceColumns.mpr pm) (DiagramCut.mem_pieceColumns.mpr sm)
  have pieces : insert g split.near ∪ split.far = outside := split.partition
  have fromNear {p : Gap w} (mem : p ∈ split.near) : p ∈ outside :=
    pieces ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem mem))
  have fromFar {p : Gap w} (mem : p ∈ split.far) : p ∈ outside :=
    pieces ▸ Finset.mem_union.mpr (Or.inr mem)
  have notInOuter {p : Gap w} (mem : p ∈ split.near ∪ split.far) : p ≠ g := fun eq => split.outerAbsent
    (Eq.mp (congrArg (fun p => p ∈ split.near ∪ split.far) eq) mem)
  refine exists_enclosed_order_of_rooted_exterior_partition split base bound oldNests low below cut.overlap.symm ?_ ?_ ?_
  · intro p mem ne
    exact cut.nested_of_rising_in_piece low.le below lift (nearPaths p mem ne)
      (DiagramCut.mem_pieceColumns.mp (fromNear mem))
  · intro p mem ne
    have noInner : split.farPort ≠ q := fun eq =>
      Finset.disjoint_left.mp split.apart split.innerMem
        (Eq.mp (congrArg (fun p => p ∈ split.far) eq) split.farMem)
    have high := below split.farPort (notInOuter (Finset.mem_union.mpr (Or.inr split.farMem))) noInner
    exact cut.nested_of_rising_in_piece (high.trans low).le below lift (farPaths p mem ne)
      (DiagramCut.mem_pieceColumns.mp (fromFar mem))
  · intro p pm pq s sm overlaps
    have path := crossPaths p pm pq s sm overlaps
    have same : gapRun w split.farPort = gapRun w split.nearPort := by
      have run := ray_same_run split.ray split.rayKind
      rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right] at run
      · exact run.symm
      · exact run
    have lower : h (gapRun w s) ≤ h (gapRun w split.farPort) := by
      rcases eq_or_ne s split.farPort with rfl | ne
      · exact le_rfl
      · exact (farPaths s sm ne).height_lt.le
    have high := below p (notInOuter (Finset.mem_union.mpr (Or.inl pm))) pq
    refine ⟨lower.trans_lt (same.symm ▸ path.height_lt), ?_⟩
    exact cut.nested_of_rising_in_piece (high.trans low).le below lift path
      (DiagramCut.mem_pieceColumns.mp (fromNear split.nearMem))

/-- A separating exterior ray of a final ceiling has a rising path
from each near gap to the lower ceiling and from each farther gap to
the far port. Neither block needs to be turn-only. -/
def HasRootedExteriorPrefix (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  g.val = w.length ∧ ∃ j : Fin w.length,
    j.val + 1 < q.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j)) ∧
    (∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p) ∧
    (∀ p : Gap w, j.succ ≤ p → p < q → Rising x h p q) ∧
    (∀ p : Gap w, p < j.castSucc → Rising x h p j.castSucc)

/-- The shorter exterior order for a rooted separating ray can be
used with the single cap on the rising interior. -/
theorem exists_layout_of_final_ceiling_with_rooted_shortcut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (shape : HasRootedExteriorPrefix x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨terminal, j, before, ray, distinct, noThrough, nearPaths, farPaths⟩ := shape
  have enoughPrefix : 2 ≤ q.val := by omega
  have qb := q.isLt
  have different : q.val ≠ g.val := Fin.val_injective.ne cut.different.symm
  have space : q.val + 1 < g.val := by
    have nonAdjacent := fun same => separated (Or.inr same)
    omega
  have endMin : min g.val q.val = q.val := min_eq_right (by omega)
  have endMax : max g.val q.val = w.length := (max_eq_left (by omega)).trans terminal
  have extJ : j.val < min g.val q.val ∨ max g.val q.val ≤ j.val := Or.inl (endMin.symm ▸ (Nat.lt_of_succ_lt before))
  have noIncident : ¬ GapIncident q j := by
    rintro (same | same)
    · have eq : q.val = j.val := congrArg Fin.val same
      omega
    · have eq : q.val = j.val + 1 := congrArg Fin.val same
      omega
  have jBefore : ¬ q.val ≤ j.val := by omega
  obtain ⟨split, atRay⟩ := cut.swap.exists_exterior_ray_split_at order space (Or.inl ⟨rfl, rfl⟩)
    (Or.inr terminal) extJ ray noIncident
    (fun k outside ne => by
      rw [endMin, endMax] at outside
      exact distinct k (outside.resolve_right k.isLt.not_ge) ne)
    (fun p outside => by
      rw [endMin, endMax] at outside
      exact noThrough p (outside.resolve_right (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt))))
  have farIndex (p : Gap w) (mem : p ∈ split.far) : p ≤ j.castSucc := by
    change p.val ≤ j.val
    simpa only [atRay, jBefore, ite_false, Fin.val_castSucc] using (split.farIndices p).mp mem
  have farPort : split.farPort = j.castSucc := by
    have p := farIndex _ split.farMem
    rcases split.ports with ⟨_, far⟩ | ⟨far, _⟩
    · rw [← far, atRay] at p
      exact ((Nat.lt_succ_self _).not_ge p).elim
    · exact far.symm.trans (congrArg Fin.castSucc atRay)
  apply cut.exists_layout_of_final_ceiling_with_enclosed_exterior order injective low below
    exterior terminal enoughPrefix space _ first
  intro e short fits heading
  apply cut.enclosed_exterior_of_rooted_partition split.toExteriorRayPartition low below _ _ _ fits heading
  · intro p mem ne
    have idx := (split.nearIndices p).mp mem
    rw [atRay] at idx
    simp only [jBefore, ite_false] at idx
    exact nearPaths p (show j.val + 1 ≤ p.val by omega)
      (lt_of_le_of_ne (show p ≤ q from idx.2) ne)
  · intro p mem ne
    change p ≠ split.farPort at ne
    change Rising x h p split.farPort
    rw [farPort]
    exact farPaths p (lt_of_le_of_ne (farIndex p mem) (farPort ▸ ne))
  · exact fun _ pm pq _ sm ov => (split.separated pm pq sm ov).elim

theorem exists_layout_of_final_ceiling_with_rooted_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (clipped : cut.HasClippedOrders h)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (shape : HasRootedExteriorPrefix x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  cut.exists_layout_of_final_ceiling_with_rooted_shortcut order injective low below
    (clipped.exists_exterior separated) separated shape first

end MapFolding.ComponentAssembly.TwoCeilingCut
