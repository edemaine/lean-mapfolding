import MapFolding.RayFaceAccounting
import Mathlib.Tactic.FinCases

/-! A face can have zero signed total even when its ceiling gaps
individually fail Morgan's balance check. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity RayGeometry RayFaces Cslib.Complexity Graph

private def fixtureWord : List Junction := [.south, .north, .west, .east, .south]
private def fixtureX (p : WordPoint fixtureWord) : Nat :=
  ([1, 7, 8, 13, 4, 7, 10] : List Nat).get p
private def fixtureHeight (i : RunIndex fixtureWord) : Nat := ([0, 2, 1] : List Nat).get i

private theorem fixtureOrder : RayDiagram.WordDrawingOrder fixtureX fixtureHeight :=
  ⟨by decide, by decide, by decide⟩

private theorem fixtureInjective : Function.Injective fixtureHeight := by
  unfold Function.Injective
  decide

private theorem fixtureStations {a b : WordPoint fixtureWord}
    (isStation : IsStation fixtureWord a) (eq : fixtureX a = fixtureX b) : a = b := by
  have dec : ∀ a b : WordPoint fixtureWord, IsStation fixtureWord a → fixtureX a = fixtureX b → a = b := by
    unfold IsStation
    decide
  exact dec a b isStation eq

private theorem fixtureGeometry : RayDiagram.GeometryValid (RayDiagram.drawWord fixtureX fixtureHeight) :=
  ⟨by decide, by decide⟩

private abbrev fixtureGraph := graph fixtureX fixtureHeight
private abbrev fixtureDrawing := drawing fixtureX fixtureHeight
private theorem fixturePlanar : IsPlanarOrthogonalDrawing fixtureGraph fixtureDrawing :=
  isPlanarDrawing_of_geometry fixtureOrder fixtureInjective fixtureStations fixtureGeometry
private noncomputable abbrev fixtureRotation := fixturePlanar.isEmbedding_polygonalDrawing.rotation

private theorem fixtureEdgeCount : fixtureGraph.edges.length = 7 := by decide

private def fixtureDart (i : Fin 14) : Dart fixtureGraph :=
  (Dart.indexEquiv fixtureGraph).symm ⟨i.val, by rw [fixtureEdgeCount]; exact i.isLt⟩

private noncomputable def fixtureFace (i : Fin 14) : fixtureRotation.Face :=
  Quotient.mk _ (fixtureDart i)

private theorem next_fixtureDart (a b : Fin 14)
    (scan : OrthogonalDrawing.clockwiseSuccessor fixtureGraph fixtureDrawing (fixtureDart b).index =
      (fixtureDart a).reverse.index) :
    fixtureRotation.faceNext (fixtureDart a) = fixtureDart b := by
  apply fixtureRotation.rotate.injective
  change fixtureRotation.rotate (fixtureRotation.rotate.symm (fixtureDart a).reverse) =
    fixtureRotation.rotate (fixtureDart b)
  rw [fixtureRotation.rotate.apply_symm_apply]
  apply (Dart.indexEquiv fixtureGraph).injective
  apply Fin.ext
  exact (scan.symm.trans (OrthogonalDrawing.clockwiseSuccessor_eq_rotate fixturePlanar (fixtureDart b)))

private theorem face_step (a b : Fin 14)
    (scan : OrthogonalDrawing.clockwiseSuccessor fixtureGraph fixtureDrawing (fixtureDart b).index =
      (fixtureDart a).reverse.index) : fixtureFace a = fixtureFace b := by
  unfold fixtureFace
  apply Quotient.sound
  rw [← next_fixtureDart a b scan]
  exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)

private theorem fixture_same_face :
    (Quotient.mk _ (ceilingDart fixtureX fixtureHeight 3) : fixtureRotation.Face) =
      Quotient.mk _ (ceilingDart fixtureX fixtureHeight 5) := by
  have left : ceilingDart fixtureX fixtureHeight 3 = fixtureDart 7 := by
    apply (Dart.indexEquiv fixtureGraph).injective
    apply Fin.ext
    decide
  have right : ceilingDart fixtureX fixtureHeight 5 = fixtureDart 10 := by
    apply (Dart.indexEquiv fixtureGraph).injective
    apply Fin.ext
    decide
  rw [left, right]
  exact (face_step 7 5 (by decide)).trans ((face_step 5 3 (by decide)).trans
    ((face_step 3 13 (by decide)).trans (face_step 13 10 (by decide))))

private def fixtureRuns : List RayDiagram.Run :=
  [⟨1, 13, 0, [(7, .south), (8, .north)]⟩, ⟨13, 4, 2, []⟩, ⟨4, 10, 1, [(7, .south)]⟩]

private theorem fixture_draw : RayDiagram.drawWord fixtureX fixtureHeight = fixtureRuns := by decide

private theorem fixture_gap_run (g : Fin (fixtureWord.length + 1)) :
    (gapSegment fixtureOrder fixtureInjective g).run = fixtureRuns.get (gapRun fixtureWord g) := by
  have origin : fixtureRuns.get (gapRun fixtureWord g) ∈ RayDiagram.drawWord fixtureX fixtureHeight := by
    rw [fixture_draw]
    exact List.get_mem _ _
  have height : (fixtureRuns.get (gapRun fixtureWord g)).height = fixtureHeight (gapRun fixtureWord g) := by
    fin_cases g <;> decide
  exact RayDiagram.drawWord_run_eq_of_height fixtureInjective
    (gapSegment fixtureOrder fixtureInjective g).runMem origin
    ((gapSegment_height fixtureOrder fixtureInjective g).trans height.symm)

private theorem fixture_gap_balance (g : Fin (fixtureWord.length + 1)) :
    (let s := gapSegment fixtureOrder fixtureInjective g;
      RayDiagram.visibleBalance (RayDiagram.drawWord fixtureX fixtureHeight) s.run s.left s.right) =
      (if g = 3 then -1 else 0) + (if g = 5 then 1 else 0) := by
  change RayDiagram.visibleBalance (RayDiagram.drawWord fixtureX fixtureHeight)
    (gapSegment fixtureOrder fixtureInjective g).run (fixtureX (gapLeft fixtureWord g))
    (fixtureX (gapRight fixtureWord g)) = _
  rw [fixture_gap_run, fixture_draw]
  fin_cases g <;> decide

private theorem fixture_ceilingSum (f : fixtureRotation.Face) :
    ((ceilingGaps fixtureRotation f).map fun g =>
      let s := gapSegment fixtureOrder fixtureInjective g
      RayDiagram.visibleBalance (RayDiagram.drawWord fixtureX fixtureHeight) s.run s.left s.right).sum = 0 := by
  classical
  have nd : (ceilingGaps fixtureRotation f).Nodup := (List.nodup_finRange _).filter _
  have terms :
      (ceilingGaps fixtureRotation f).map (fun g =>
        let s := gapSegment fixtureOrder fixtureInjective g
        RayDiagram.visibleBalance (RayDiagram.drawWord fixtureX fixtureHeight) s.run s.left s.right) =
      (ceilingGaps fixtureRotation f).map (fun g =>
        (if g = 3 then (-1 : Int) else 0) + (if g = 5 then 1 else 0)) :=
    List.map_congr_left (fun g _ => fixture_gap_balance g)
  rw [terms, ← List.sum_toFinset _ nd]
  have membership :
      (3 : Fin (fixtureWord.length + 1)) ∈ ceilingGaps fixtureRotation f ↔ (5 : Fin (fixtureWord.length + 1)) ∈ ceilingGaps fixtureRotation f := by
    constructor <;> intro h
    · have eq := (mem_ceilingGaps fixtureRotation).mp h
      exact (mem_ceilingGaps fixtureRotation).mpr (fixture_same_face.symm.trans eq)
    · have eq := (mem_ceilingGaps fixtureRotation).mp h
      exact (mem_ceilingGaps fixtureRotation).mpr (fixture_same_face.trans eq)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', List.mem_toFinset]
  have cancel {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) :
      (if p then (-1 : Int) else 0) + (if q then 1 else 0) = 0 := by
    by_cases yes : q
    · simp [yes, same.mpr yes]
    · simp [yes, mt same.mp yes]
  exact cancel membership

private def fixtureNext (i : Fin 14) : Fin 14 :=
  ([2, 0, 4, 13, 6, 3, 8, 5, 12, 7, 11, 9, 1, 10] : List (Fin 14)).get i

private def fixtureInside (d : Dart fixtureGraph) : Bool :=
  [3, 5, 7, 9, 10, 11, 13].contains d.index

private theorem fixtureInside_next (d : Dart fixtureGraph) :
    fixtureInside (fixtureRotation.faceNext d) = fixtureInside d := by
  let i : Fin 14 := ⟨d.index, by
    have bound := ((Dart.indexEquiv fixtureGraph) d).isLt
    change d.index < 2 * fixtureGraph.edges.length at bound
    simpa only [fixtureEdgeCount] using bound⟩
  have deq : d = fixtureDart i := by
    apply (Dart.indexEquiv fixtureGraph).injective
    apply Fin.ext
    change d.index = (Dart.indexEquiv fixtureGraph (fixtureDart i)).val
    rw [fixtureDart, Equiv.apply_symm_apply]
  have scan : ∀ i, OrthogonalDrawing.clockwiseSuccessor fixtureGraph fixtureDrawing
      (fixtureDart (fixtureNext i)).index = (fixtureDart i).reverse.index := by decide
  have classes : ∀ i, fixtureInside (fixtureDart (fixtureNext i)) = fixtureInside (fixtureDart i) := by decide
  rw [deq, next_fixtureDart i (fixtureNext i) (scan i)]
  exact classes i

private theorem fixtureInside_sameFace {a b : Dart fixtureGraph}
    (eq : (Quotient.mk _ a : fixtureRotation.Face) = Quotient.mk _ b) :
    fixtureInside a = fixtureInside b := by
  obtain ⟨k, rfl⟩ := (Quotient.exact eq : fixtureRotation.faceNext.SameCycle a b).exists_nat_pow_eq
  clear eq
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, fixtureInside_next, ← ih]

private theorem fixture_bounded :
    (Quotient.mk _ (ceilingDart fixtureX fixtureHeight 3) : fixtureRotation.Face) ≠
      exteriorFace fixtureOrder fixtureInjective fixtureStations fixtureGeometry := by
  have outside : (Quotient.mk _ (ceilingDart fixtureX fixtureHeight 0) : fixtureRotation.Face) =
      exteriorFace fixtureOrder fixtureInjective fixtureStations fixtureGeometry := by
    by_contra bounded
    have missing := ceiling_constrained fixtureOrder fixtureInjective fixtureStations fixtureGeometry bounded
      (gapSegment_height fixtureOrder fixtureInjective 0)
    change RayDiagram.constrained (RayDiagram.drawWord fixtureX fixtureHeight)
      (gapSegment fixtureOrder fixtureInjective 0).run (fixtureX (gapLeft fixtureWord 0))
      (fixtureX (gapRight fixtureWord 0)) = true at missing
    rw [fixture_gap_run (0 : Fin (fixtureWord.length + 1)), fixture_draw] at missing
    have no : RayDiagram.constrained fixtureRuns (fixtureRuns.get (gapRun fixtureWord 0))
        (fixtureX (gapLeft fixtureWord 0)) (fixtureX (gapRight fixtureWord 0)) = false := by decide
    rw [no] at missing
    cases missing
  intro eq
  have dyes := fixtureInside_sameFace (eq.trans outside.symm)
  have differs : fixtureInside (ceilingDart fixtureX fixtureHeight 3) ≠
    fixtureInside (ceilingDart fixtureX fixtureHeight 0) := by decide
  exact differs dyes

/-- The SNWES drawing has zero signed balance on every bounded face.
One bounded face has two ceiling gaps with balances −1 and +1, so the
diagram fails the segment balance check. -/
theorem faceBalanceInsufficient :
    ∃ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
      (stations : ∀ {a b}, IsStation w a → x a = x b → a = b)
      (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height)),
      RayDiagram.check (RayDiagram.drawWord x height) = false ∧
      let rotation := (isPlanarDrawing_of_geometry order injective stations geometry).isEmbedding_polygonalDrawing.rotation
      (∀ f : rotation.Face, f ≠ exteriorFace order injective stations geometry →
        faceStraightWeight rotation f (fun ray => (ray.map RayMatching.Ray.turn).getD 0) = 0) ∧
      ∃ f : rotation.Face, f ≠ exteriorFace order injective stations geometry ∧
        ∃ g h : Fin (w.length + 1), g ∈ ceilingGaps rotation f ∧ h ∈ ceilingGaps rotation f ∧
          (let s := gapSegment order injective g;
            RayDiagram.visibleBalance (RayDiagram.drawWord x height) s.run s.left s.right) = -1 ∧
          (let s := gapSegment order injective h;
            RayDiagram.visibleBalance (RayDiagram.drawWord x height) s.run s.left s.right) = 1 := by
  refine ⟨fixtureWord, fixtureX, fixtureHeight, fixtureOrder, fixtureInjective, fixtureStations,
    fixtureGeometry, by decide, ?_, ?_⟩
  · intro f bounded
    rw [straightBalance_eq_visible _ _ _ _ f bounded]
    exact fixture_ceilingSum f
  · exact ⟨Quotient.mk _ (ceilingDart fixtureX fixtureHeight 3), fixture_bounded, 3, 5,
      (mem_ceilingGaps fixtureRotation).mpr rfl,
      (mem_ceilingGaps fixtureRotation).mpr fixture_same_face.symm, fixture_gap_balance 3,
      fixture_gap_balance 5⟩

private def fixtureRepairedX (p : WordPoint fixtureWord) : Nat :=
  ([1, 7, 9, 13, 4, 7, 8] : List Nat).get p

/-- Even for a fixed word and a fixed vertical order, the ray-contact
graph and its clockwise successor table do not determine segment balance. -/
theorem rayRotationBalanceInsufficient :
    ∃ (w : List Junction) (x y : WordPoint w → Nat) (height : RunIndex w → Nat),
      RayDiagram.WordDrawingOrder x height ∧ RayDiagram.WordDrawingOrder y height ∧
      Function.Injective height ∧
      RayDiagram.GeometryValid (RayDiagram.drawWord x height) ∧
      RayDiagram.check (RayDiagram.drawWord x height) = false ∧
      RayDiagram.check (RayDiagram.drawWord y height) = true ∧
      graph x height = graph y height ∧
      (OrthogonalDrawing.rotationCertificate (graph x height) (drawing x height)).successor =
        (OrthogonalDrawing.rotationCertificate (graph y height) (drawing y height)).successor := by
  exact ⟨fixtureWord, fixtureX, fixtureRepairedX, fixtureHeight, fixtureOrder,
    ⟨by decide, by decide, by decide⟩, fixtureInjective, fixtureGeometry, by decide, by decide, rfl, by decide⟩

end MapFolding.RayFaceAccounting
