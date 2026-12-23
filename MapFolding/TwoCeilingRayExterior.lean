import MapFolding.ExteriorRaySplit
import MapFolding.RaySlotAssembly

/-! Place a terminal exterior with a separating ray under the lower port. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity StackAssembly TunnelInsertion TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

private theorem cast_coord {first : Bool} {a b : Finset (Gap w)} (eq : a = b)
    (out : PartialWallOrder first w.get a) :
    (eq ▸ out : PartialWallOrder first w.get b).coord = out.coord := by
  cases eq
  rfl

/-- Two exterior orders with exposed ray ports can be joined beneath the
ceilings when private gaps from different blocks are horizontally disjoint. -/
theorem exists_enclosed_order_of_separated_ray_partition {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRayPartition (w := w) exterior inner outer) {first : Bool}
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (base : PartialWallOrder first w.get (insert outer split.near))
    (farOrder : PartialWallOrder first w.get split.far)
    (baseNests : ∀ {p q}, p ∈ insert outer split.near → q ∈ insert outer split.near → GapOverlap x p q →
      h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord q))
    (farNests : ∀ {p q}, p ∈ split.far → q ∈ split.far → GapOverlap x p q →
      h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval farOrder.coord p) (coordinateInterval farOrder.coord q))
    (baseInsideInner : ∀ p ∈ split.near, p ≠ inner →
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord inner))
    (baseInsideOuter : ∀ p ∈ split.near,
      InsideTunnel (coordinateInterval base.coord p) (coordinateInterval base.coord outer))
    (baseFree : ∀ a, base.Exposed (split.ray.val % 2) (a, split.nearPort))
    (farFree : ∀ a, farOrder.Exposed (split.ray.val % 2) (a, split.farPort))
    (separated : ∀ {p q}, p ∈ split.near → p ≠ inner → q ∈ split.far → ¬ GapOverlap x p q) :
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  let primary := insert outer split.near
  have nearIn : split.nearPort ∈ primary := Finset.mem_insert_of_mem split.nearMem
  have innerIn : inner ∈ primary := Finset.mem_insert_of_mem split.innerMem
  have outerIn : outer ∈ primary := Finset.mem_insert_self _ _
  have notOuter {p : Gap w} (pm : p ∈ split.far) : p ≠ outer :=
    fun eq => split.outerAbsent (Eq.subst (motive := fun c => c ∈ split.near ∪ split.far) eq
      (Finset.mem_union.mpr (Or.inr pm)))
  have disjoint : Disjoint primary split.far := Finset.disjoint_left.mpr fun _ hp hq =>
    (Finset.mem_insert.mp hp).elim (notOuter hq) (fun hn => Finset.disjoint_left.mp split.apart hn hq)
  obtain ⟨joined, bounded, keepsBase, keepsFar, insideOfPort, _⟩ := exists_order_of_one_ray
    base farOrder disjoint nearIn split.farMem split.ports split.rayKind
    (fun k hm => split.classify k (split.partition ▸ hm)) baseFree farFree
  have insideInner {p : Gap w} (pm : p ∈ primary ∪ split.far) (po : p ≠ outer) (pi : p ≠ inner) :
      InsideTunnel (coordinateInterval joined.coord p) (coordinateInterval joined.coord inner) := by
    rcases Finset.mem_union.mp pm with bp | fp
    · exact keepsBase bp innerIn (baseInsideInner p ((Finset.mem_insert.mp bp).resolve_left po) pi)
    · exact insideOfPort fp innerIn (baseInsideInner _ split.nearMem split.portDifferent)
  have belowOuter {p : Gap w} (pm : p ∈ primary ∪ split.far) (po : p ≠ outer) :
      InsideTunnel (coordinateInterval joined.coord p) (coordinateInterval joined.coord outer) := by
    rcases Finset.mem_union.mp pm with bp | fp
    · exact keepsBase bp outerIn (baseInsideOuter p ((Finset.mem_insert.mp bp).resolve_left po))
    · exact insideOfPort fp outerIn (baseInsideOuter _ split.nearMem)
  have outerHigh {p : Gap w} (ne : p ≠ outer) : h (gapRun w p) < h (gapRun w outer) := by
    by_cases eq : p = inner
    · exact eq ▸ low
    · exact (below p ne eq).trans low
  have joinedNests {p q : Gap w} (pm : p ∈ primary ∪ split.far) (qm : q ∈ primary ∪ split.far)
      (lt : h (gapRun w p) < h (gapRun w q)) (ov : GapOverlap x p q) :
      InsideTunnel (coordinateInterval joined.coord p) (coordinateInterval joined.coord q) := by
    have po : p ≠ outer := fun eq => by
      subst p
      exact (lt.trans (outerHigh (fun eq => lt.ne (congrArg (h ∘ gapRun w) eq.symm)))).false
    by_cases qo : q = outer
    · subst q
      exact belowOuter pm po
    by_cases qi : q = inner
    · subst q
      exact insideInner pm po (fun eq => lt.ne (congrArg (h ∘ gapRun w) eq))
    rcases Finset.mem_union.mp pm with bp | fp <;> rcases Finset.mem_union.mp qm with bq | fq
    · exact keepsBase bp bq (baseNests bp bq ov lt)
    · have pi : p ≠ inner := fun eq => (below q qo qi).not_gt (eq ▸ lt)
      exact (separated ((Finset.mem_insert.mp bp).resolve_left po) pi fq ov).elim
    · exact (separated ((Finset.mem_insert.mp bq).resolve_left qo) qi fp ov.symm).elim
    · exact keepsFar fp fq (farNests fp fq ov lt)
  have eq := split.partition
  refine ⟨eq ▸ joined, ?_, ?_, ?_⟩
  · intro p
    rw [cast_coord eq joined]
    exact bounded p
  · intro p q pm qm lt ov
    rw [cast_coord eq joined]
    exact joinedNests (eq.symm ▸ pm) (eq.symm ▸ qm) lt ov
  · intro p pm po pi
    rw [cast_coord eq joined]
    exact insideInner (eq.symm ▸ pm) po pi

/-- Join the sweep of the near columns to an exposed order of the
farther columns, placing both inside the lower ceiling. -/
theorem exists_enclosed_order_of_exterior_ray_split {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRaySplit x exterior inner outer)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (nearTurns : ∀ k, RetainedCut split.near k → (w.get k).switchWalls = false)
    {first : Bool} (farOrder : PartialWallOrder first w.get split.far)
    (farNests : ∀ {p q}, p ∈ split.far → q ∈ split.far → GapOverlap x p q →
      h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (coordinateInterval farOrder.coord p) (coordinateInterval farOrder.coord q))
    (farFree : ∀ a, farOrder.Exposed (split.ray.val % 2) (a, split.farPort)) :
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  classical
  let j := split.ray
  let leaves (k : Fin w.length) := k = j
  let primary := insert outer split.near
  have notOuterMem {p : Gap w} (hp : p ∈ split.near ∪ split.far) : p ≠ outer := fun eq =>
    split.outerAbsent (Eq.subst (motive := fun c => c ∈ split.near ∪ split.far) eq hp)
  have noNear {p : Gap w} (hp : p ∈ split.near) : p ≠ outer :=
    notOuterMem (Finset.mem_union.mpr (Or.inl hp))
  have noFar {p : Gap w} (hp : p ∈ split.far) : p ≠ outer :=
    notOuterMem (Finset.mem_union.mpr (Or.inr hp))
  have nearPort {p : Gap w} (hp : p ∈ split.near) (port : GapIncident p j) : p = split.nearPort := by
    have avoid : p ≠ split.farPort := fun eq => Finset.disjoint_left.mp split.apart (eq ▸ hp) split.farMem
    rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
    · exact ((port.imp (·.trans left) (·.trans right))).resolve_right avoid
    · exact ((port.imp (·.trans left) (·.trans right))).resolve_left avoid
  have notOuter {p : Gap w} (port : GapIncident p j) : p ≠ outer := by
    have endpoints : p ∈ split.near ∪ split.far := by
      rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
      · exact port.elim (fun eq => Finset.mem_union.mpr (Or.inl (eq.trans left ▸ split.nearMem)))
          (fun eq => Finset.mem_union.mpr (Or.inr (eq.trans right ▸ split.farMem)))
      · exact port.elim (fun eq => Finset.mem_union.mpr (Or.inr (eq.trans left ▸ split.farMem)))
          (fun eq => Finset.mem_union.mpr (Or.inl (eq.trans right ▸ split.nearMem)))
    exact notOuterMem endpoints
  have outerHigh {p : Gap w} (ne : p ≠ outer) : h (gapRun w p) < h (gapRun w outer) := by
    by_cases eq : p = inner
    · exact eq ▸ low
    · exact (below p ne eq).trans low
  have innerHigh {p : Gap w} (hp : p ∈ split.near) (ne : p ≠ inner) := below p (noNear hp) ne
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  obtain ⟨nearForest, nearContains, nearEnclosed⟩ := exists_turn_forest_of_ports_clear_of_same_page_turns
    (leaves := leaves) order injective (fun {_ _} => stations) checked nearTurns
    (fun k eq kept => by subst k; exact Bool.noConfusion (split.rayKind.symm.trans (nearTurns j kept)))
    (split.nearPhase nearTurns) (some inner)
    (fun eq _ hp ne => (Option.some.inj eq) ▸
      innerHigh hp (fun same => ne (same.trans (Option.some.inj eq))))
    (by
      intro k p l eq mem port kept _
      subst k
      rw [nearPort mem port]
      exact split.nearClear kept)
  let full := add_outer_tunnel nearForest outer
  have inFull {p q} (hp : p ∈ split.near) (hq : q ∈ split.near) :
      full.inside p q ↔ nearForest.inside p q := by
    change p ≠ outer ∧ (q = outer ∨ nearForest.inside p q) ↔ nearForest.inside p q
    exact ⟨fun hh => hh.2.resolve_left (noNear hq), fun hh => ⟨noNear hp, Or.inr hh⟩⟩
  have nearEnd {k : Fin w.length} (kept : RetainedCut split.near k) :
      turnInner w.get k ∈ split.near ∧ turnOuter w.get k ∈ split.near :=
    ⟨(turnInner_mem w.get k).elim (fun eq => eq ▸ kept.1) (fun eq => eq ▸ kept.2),
      (turnOuter_mem w.get k).elim (fun eq => eq ▸ kept.1) (fun eq => eq ▸ kept.2)⟩
  have primaryContains : TurnContainments x h primary leaves full.inside := by
    constructor
    · intro p q hp hq overlap lt
      have pNot : p ≠ outer := by
        intro eq
        rw [eq] at lt
        have qNot : q ≠ outer := fun eq => lt.ne (congrArg (h ∘ gapRun w) eq.symm)
        exact (lt.trans (outerHigh qNot)).false
      refine ⟨pNot, ?_⟩
      rcases Finset.mem_insert.mp hq with eq | kept
      · exact Or.inl eq
      · exact Or.inr (nearContains.overlaps ((Finset.mem_insert.mp hp).resolve_left pNot) kept overlap lt)
    · intro k hk
      have mem := split.retainedNear k hk
      exact (inFull (nearEnd mem).1 (nearEnd mem).2).mpr (nearContains.turns mem)
    · intro k l hk hl ne page h1 h2
      have nk := split.retainedNear k hk
      have nl := split.retainedNear l hl
      obtain ⟨ki, ko⟩ := nearEnd nk
      obtain ⟨li, lo⟩ := nearEnd nl
      exact (inFull ki li).mpr (nearContains.sameSide nk nl ne page ((inFull lo ko).mp h1) ((inFull ki lo).mp h2))
    · intro k p hk pm face inside
      obtain ⟨l, eq, port, page⟩ := face
      change l = j at eq
      subst l
      have kept := (Finset.mem_insert.mp pm).resolve_left (notOuter port)
      have turn := split.retainedNear k hk
      obtain ⟨ti, tout⟩ := nearEnd turn
      exact (inFull kept ti).mpr (nearContains.ports turn kept ⟨j, rfl, port, page⟩ ((inFull kept tout).mp inside))
  obtain ⟨base, baseNests, baseFree, baseInside⟩ :=
    primaryContains.exists_wall_order_preserving_forest (first := first)
      (fun k hk => nearTurns k (split.retainedNear k hk))
      (fun k eq kept => by
        change k = j at eq
        subst k
        exact Bool.noConfusion (split.rayKind.symm.trans (nearTurns j (split.retainedNear j kept))))
  have nearIn : split.nearPort ∈ primary := Finset.mem_insert_of_mem split.nearMem
  have innerIn : inner ∈ primary := Finset.mem_insert_of_mem split.innerMem
  have nearIncident : GapIncident split.nearPort j :=
    split.ports.elim (fun p => Or.inl p.1.symm) (fun p => Or.inr p.2.symm)
  exact exists_enclosed_order_of_separated_ray_partition split.toExteriorRayPartition low below
    base farOrder baseNests farNests
    (fun p pm ne => baseInside ((inFull pm split.innerMem).mpr (nearEnclosed rfl split.innerMem pm ne)))
    (fun p pm => baseInside (show full.inside p outer from ⟨noNear pm, Or.inl rfl⟩))
    (baseFree j rfl nearIncident nearIn) farFree split.separated

/-- Enclose the exterior of a terminal cut when its only ray separates the
private columns into two turn intervals. -/
theorem enclosed_exterior_order_of_one_ray {a b inner outer : Gap w}
    (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (before : a.val + 1 < b.val)
    (ports : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (terminal : outer.val = 0 ∨ outer.val = w.length)
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (shape : ExteriorSingleSeparatingRay x outer inner) (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  obtain ⟨j, outside, ray, noIncident, onlyTurns, noThrough⟩ := shape
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  obtain ⟨split, splitRay⟩ := cut.exists_exterior_ray_split_at order before ports terminal outside ray noIncident
    (fun k out ne => marker_ne_of_turn_ray (fun {_ _} => stations) (onlyTurns k out ne) ray) noThrough
  have farTurns (k : Fin w.length) (kept : RetainedCut split.far k) : (w.get k).switchWalls = false :=
    onlyTurns k (split.farRetained k kept).1 (splitRay ▸ (split.farRetained k kept).2)
  have nearTurns (k : Fin w.length) (kept : RetainedCut split.near k) : (w.get k).switchWalls = false :=
    onlyTurns k (split.nearRetained k kept).1 (splitRay ▸ (split.nearRetained k kept).2.1)
  let leaves (k : Fin w.length) := k = split.ray
  have notRetained (k : Fin w.length) (eq : leaves k) (kept : RetainedCut split.far k) : False :=
    (split.farRetained k kept).2 eq
  have farPort {p : Gap w} (hp : p ∈ split.far) (port : GapIncident p split.ray) : p = split.farPort := by
    have avoid : p ≠ split.nearPort := fun eq => Finset.disjoint_left.mp split.apart split.nearMem (eq ▸ hp)
    rcases split.ports with ⟨left, right⟩ | ⟨left, right⟩
    · exact (port.imp (·.trans left) (·.trans right)).resolve_left avoid
    · exact (port.imp (·.trans left) (·.trans right)).resolve_right avoid
  obtain ⟨forest, contains, _⟩ := exists_turn_forest_of_ports_clear_of_same_page_turns
    (leaves := leaves) order injective (fun {_ _} => stations) checked farTurns notRetained
    (split.farPhase farTurns) none (by intro g eq; contradiction)
    (by
      intro k p l eq hp port kept _
      change k = split.ray at eq
      subst k
      rw [farPort hp port]
      exact split.farClear kept)
  obtain ⟨farOrder, farNests, farFree⟩ := contains.exists_wall_order (first := first) farTurns notRetained
  have farIncident : GapIncident split.farPort split.ray :=
    split.ports.elim (fun p => Or.inr p.2.symm) (fun p => Or.inl p.1.symm)
  exact exists_enclosed_order_of_exterior_ray_split split order injective checked low below nearTurns farOrder farNests
    (farFree split.ray rfl farIncident split.farMem)

end MapFolding.ComponentAssembly.TwoCeilingCut
