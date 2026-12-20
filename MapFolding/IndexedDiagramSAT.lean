import MapFolding.Exact
import MapFolding.ValleyObstruction
import MapFolding.RayFaceAccounting
import CslibFrontier.Logics.Propositional.CNF.Dimacs
import CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF.Numbered

/-! Propositional constraints for the existence of an indexed ray diagram. -/

namespace MapFolding.RayDiagram

open GluingCandidate RayFaceAccounting

variable {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}

/-- A connector misses every horizontal run at an intermediate level. -/
def IndexedConnectorsClear (x : WordPoint w → Nat) (height : RunIndex w → Nat) : Prop :=
  ∀ (j : Fin w.length), (w.get j).switchWalls = false →
    ∀ k : Fin (w.length+1),
      min (height (gapRun w j.castSucc)) (height (gapRun w j.succ)) < height (gapRun w k) →
      height (gapRun w k) < max (height (gapRun w j.castSucc)) (height (gapRun w j.succ)) →
      ¬ (x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val)

/-- Rays meet a matching marker on every lower run they reach. -/
def IndexedRaysMatch (x : WordPoint w → Nat) (height : RunIndex w → Nat) : Prop :=
  ∀ (j : Fin w.length), (w.get j).switchWalls = true →
    ∀ k : Fin (w.length+1), height (gapRun w k) < height (gapRun w j.castSucc) →
      x (runLeftPoint k).val ≤ x (markerPoint j) → x (markerPoint j) ≤ x (runRightPoint k).val →
      ∃ i : Fin w.length,
        w.get i = w.get j ∧ height (gapRun w i.castSucc) = height (gapRun w k) ∧
          x (markerPoint i) = x (markerPoint j)

theorem indexedConnectorsClear_iff (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {a b}, IsStation w a → x a = x b → a = b) :
    IndexedConnectorsClear x height ↔ simpleCenterline (drawWord x height) = true := by
  rw [simpleCenterline_drawWord_iff_of_order order injective stations]
  constructor
  · intro clear pair pm r rm low high
    obtain ⟨j,jTurn,finish,left,right⟩ := drawn_connector_turn order stations pm
    obtain ⟨k,level,lo,hi⟩ := drawWord_run_span_of_gaps order.gaps rm
    rw [← Bool.not_eq_true]
    intro covers
    have bounds : x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val := by
      simpa [Run.covers,lo,hi,finish] using covers
    exact clear j jTurn k (by simpa only [← left,← right,← level] using low)
      (by simpa only [← left,← right,← level] using high) bounds
  · intro clear j turn k low high covers
    obtain ⟨pair,pm,a,b,atX⟩ := turn_pair_at_station order stations j turn
    obtain ⟨r,rm,level,left,right⟩ := drawWord_run_of_gap_of_order order.gaps injective k
    have blocked := clear pair pm r rm (by simpa only [a,b,level] using low) (by simpa only [a,b,level] using high)
    simp [Run.covers,left,right,atX,covers.1,covers.2] at blocked

theorem indexedRaysMatch_iff (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    IndexedRaysMatch x height ↔ matchingRays (drawWord x height) = true := by
  have label {a b : Junction} {r : RayMatching.Ray} (first : toRay a = some r) (second : toRay b = some r) :
      a = b := by cases a <;> cases b <;> cases r <;> simp_all [toRay]
  constructor
  · intro matchIndexed
    apply List.all_eq_true.mpr
    intro top topMem
    apply List.all_eq_true.mpr
    intro mark marked
    apply List.all_eq_true.mpr
    intro bottom bottomMem
    obtain ⟨j,r,ray,level,rfl⟩ := drawWord_mark_origin_of_order order topMem marked
    obtain ⟨k,atHeight,left,right⟩ := drawWord_run_span_of_gaps order.gaps bottomMem
    by_cases under : bottom.height < top.height ∧ bottom.covers (x (markerPoint j)) = true
    · have b : (w.get j).switchWalls = true := (switchWalls_eq_isRay j).trans (by simp [ray])
      have bounds : x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val := by
        simpa [Run.covers,left,right] using under.2
      obtain ⟨i,tag,levelI,same⟩ := matchIndexed j b k (by simpa only [← atHeight,← level] using under.1) bounds.1 bounds.2
      have rI : toRay w[i.val] = some r := by
        change toRay (w.get i) = some r
        rw [tag]
        exact ray
      have inside := marked_on_run order injective bottomMem i rI (atHeight.trans levelI.symm)
      have mem : (x (markerPoint j),r) ∈ bottom.marks := same ▸ inside
      simpa [under.1,under.2,List.contains_iff_mem] using mem
    · have below : (decide (bottom.height < top.height) && bottom.covers (x (markerPoint j))) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hit => under ((Bool.and_eq_true_iff.mp hit).imp decide_eq_true_eq.mp id)
      simp [below]
  · intro matched j jRay k lower lo hi
    obtain ⟨r,read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans jRay)
    obtain ⟨top,tm,topLevel,mark⟩ := drawWord_mark_of_order order read
    obtain ⟨bottom,bm,bottomLevel,left,right⟩ := drawWord_run_of_gap_of_order order.gaps injective k
    have marked := match_of_matchingRays matched tm bm mark (by rwa [bottomLevel,topLevel])
      (by simp [Run.covers,left,right,lo,hi])
    obtain ⟨i,s,tag,markLevel,point⟩ := drawWord_mark_origin_of_order order bm marked
    obtain ⟨same, rfl⟩ := Prod.mk.inj point
    exact ⟨i,label tag read,markLevel.symm.trans bottomLevel,same.symm⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate.DiagramSAT

open Cslib.Logic.PL RayDiagram RayFaceAccounting

/-- The atoms are strict comparisons of word-point abscissas and run heights. -/
abbrev Comparison (w : List Junction) :=
  (WordPoint w × WordPoint w) ⊕ (RunIndex w × RunIndex w)

private abbrev Formula (w : List Junction) := Proposition (Comparison w)

variable {w : List Junction}

private theorem evalBot (v : Comparison w → Prop) : (⊥ : Formula w).eval v = False := rfl
private theorem evalTop (v : Comparison w → Prop) : (⊤ : Formula w).eval v = True := by simp [Proposition.eval]
private theorem evalNot (v : Comparison w → Prop) (p : Formula w) : p.neg.eval v = ¬ p.eval v := rfl

private def xLt (p q : WordPoint w) : Formula w := .atom (.inl (p,q))
private def xLe (p q : WordPoint w) : Formula w := .neg (xLt q p)
private def xEq (p q : WordPoint w) : Formula w := .and (xLe p q) (xLe q p)
private def yLt (p q : RunIndex w) : Formula w := .atom (.inr (p,q))
private def yEq (p q : RunIndex w) : Formula w := .and (.neg (yLt p q)) (.neg (yLt q p))

private def valuation (x : WordPoint w → Nat) (height : RunIndex w → Nat) : Comparison w → Prop
  | .inl (p,q) => x p < x q
  | .inr (p,q) => height p < height q

private theorem xLt_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (p q : WordPoint w) :
    (xLt p q).eval (valuation x h) ↔ x p < x q := Iff.rfl
private theorem xLe_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (p q : WordPoint w) :
    (xLe p q).eval (valuation x h) ↔ x p ≤ x q := Nat.not_lt
private theorem xEq_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (p q : WordPoint w) :
    (xEq p q).eval (valuation x h) ↔ x p = x q := by
  simp only [xEq,Proposition.eval_and_prop,xLe_eval]
  exact ⟨fun a => le_antisymm a.1 a.2,fun a => ⟨a.le,a.ge⟩⟩
private theorem yLt_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (p q : RunIndex w) :
    (yLt p q).eval (valuation x h) ↔ h p < h q := Iff.rfl
private theorem yEq_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (p q : RunIndex w) :
    (yEq p q).eval (valuation x h) ↔ h p = h q := by
  simp only [yEq,Proposition.eval_and_prop,evalNot,yLt_eval]
  omega

private def all (xs : List (Formula w)) : Formula w := xs.foldr Proposition.and ⊤
private def any (xs : List (Formula w)) : Formula w := xs.foldr Proposition.or ⊥

private theorem all_eval (v : Comparison w → Prop) (xs : List (Formula w)) :
    (all xs).eval v ↔ ∀ p ∈ xs, p.eval v := by
  induction xs with
  | nil => simp [all,Proposition.eval]
  | cons p rest ih =>
    change p.eval v ∧ (all rest).eval v ↔ _
    simp only [ih,List.forall_mem_cons]

private theorem any_eval (v : Comparison w → Prop) (xs : List (Formula w)) :
    (any xs).eval v ↔ ∃ p ∈ xs, p.eval v := by
  induction xs with
  | nil => simp [any,Proposition.eval]
  | cons p rest ih =>
    change p.eval v ∨ (any rest).eval v ↔ _
    simp only [ih,List.exists_mem_cons_iff]

private def forallF {α : Type} (xs : List α) (f : α → Formula w) : Formula w := all (xs.map f)
private def existsF {α : Type} (xs : List α) (f : α → Formula w) : Formula w := any (xs.map f)

private theorem forallF_eval {α : Type} (v : Comparison w → Prop) (xs : List α) (f : α → Formula w) :
    (forallF xs f).eval v ↔ ∀ a ∈ xs, (f a).eval v := by
  simp only [forallF,all_eval,List.forall_mem_map]

private theorem existsF_eval {α : Type} (v : Comparison w → Prop) (xs : List α) (f : α → Formula w) :
    (existsF xs f).eval v ↔ ∃ a ∈ xs, (f a).eval v := by
  simp only [existsF,any_eval,List.mem_map]
  exact ⟨fun ⟨_,⟨a,am,rfl⟩,holds⟩ => ⟨a,am,holds⟩,
    fun ⟨a,am,holds⟩ => ⟨f a,⟨a,am,rfl⟩,holds⟩⟩

private def covers (k : Fin (w.length+1)) (p : WordPoint w) : Formula w :=
  .and (xLe (runLeftPoint k).val p) (xLe p (runRightPoint k).val)

private def containsUnit (k : Fin (w.length+1)) (p : WordPoint w) : Formula w :=
  .and (xLe (runLeftPoint k).val p) (xLt p (runRightPoint k).val)

private def lower (k g : Fin (w.length+1)) : Formula w :=
  yLt (gapRun w k) (gapRun w g)

private def gapInterior (k : Fin (w.length+1)) (p : WordPoint w) : Formula w :=
  .and (xLt (gapLeft w k) p) (xLt p (gapRight w k))

private def visible (j : Fin w.length) (g : Fin (w.length+1)) : Formula w :=
  if (w.get j).switchWalls then
    .and (gapInterior g (markerPoint j)) (.and (lower j.castSucc g)
      (.neg (existsF (List.finRange (w.length+1)) fun k =>
        .and (lower j.castSucc k) (.and (lower k g) (covers k (markerPoint j))))))
  else ⊥

private def covered (g : Fin (w.length+1)) : Formula w :=
  forallF (List.finRange (w.length+2)) fun p =>
    .imp (.and (xLe (gapLeft w g) p) (xLt p (gapRight w g)))
      (existsF (List.finRange (w.length+1)) fun k => .and (lower k g) (containsUnit k p))

private theorem visible_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (j : Fin w.length) (g : Fin (w.length+1)) :
    (visible j g).eval (valuation x h) ↔ VisibleToGap x h j g := by
  cases ray : (w.get j).switchWalls <;>
    simp only [visible,ray,Bool.false_eq_true,ite_false,ite_true,evalBot,VisibleToGap,false_and,
      true_and,Proposition.eval_and_prop,evalNot,existsF_eval,List.mem_finRange,true_and,
      gapInterior,lower,covers,xLt_eval,xLe_eval,yLt_eval,InGap,and_assoc]

private theorem covered_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Fin (w.length+1)) :
    (covered g).eval (valuation x h) ↔ GapCovered x h g := by
  simp only [covered,forallF_eval,existsF_eval,List.mem_finRange,true_implies,true_and,Proposition.eval_imp_prop,
    Proposition.eval_and_prop,xLe_eval,xLt_eval,yLt_eval,lower,containsUnit,GapCovered,and_imp]


private def balanceIs (target : Int) : List (Formula w × Int) → Formula w
  | [] => if target = 0 then ⊤ else ⊥
  | (on,weight) :: rest => .or
      (.and on (balanceIs (target-weight) rest))
      (.and (.neg on) (balanceIs target rest))

private theorem balanceIs_eval (v : Comparison w → Prop) (target : Int) (entries : List (Formula w × Int)) :
    letI := Classical.propDecidable
    (balanceIs target entries).eval v ↔
      (entries.map fun (on,weight) => if on.eval v then weight else 0).sum = target := by
  classical
  induction entries generalizing target with
  | nil => by_cases zero : target = 0 <;> simp [balanceIs,zero,eq_comm,evalBot,evalTop]
  | cons entry rest ih =>
    obtain ⟨on,weight⟩ := entry
    by_cases ok : on.eval v
    · simp only [balanceIs,Proposition.eval_or_prop,Proposition.eval_and_prop,evalNot,ok,not_true_eq_false,
        true_and,false_and,or_false,List.map_cons,ite_true,List.sum_cons,ih]
      omega
    · simp [balanceIs,ok,ih]

private def rays (w : List Junction) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => (w.get j).switchWalls

private def balances (g : Fin (w.length+1)) : Formula w :=
  .imp (covered g) (balanceIs 0 ((rays w).map fun j => (visible j g,signedRay (w.get j))))

private theorem balances_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Fin (w.length+1)) :
    (balances g).eval (valuation x h) ↔ GapCovered x h g → indexedVisibleBalance x h g = 0 := by
  classical
  simp only [balances,Proposition.eval_imp_prop,covered_eval,balanceIs_eval,List.map_map,Function.comp_def,
    visible_eval,indexedVisibleBalance,Finset.sum_filter]
  have nodup : (rays w).Nodup := (List.nodup_finRange w.length).filter fun j => (w.get j).switchWalls
  rw [← List.sum_toFinset (fun j => if VisibleToGap x h j g then signedRay (w.get j) else 0) nodup]
  have same : (∑ j ∈ (rays w).toFinset, if VisibleToGap x h j g then signedRay (w.get j) else 0) =
      ∑ j, if VisibleToGap x h j g then signedRay (w.get j) else 0 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ outside
    have hidden : ¬ VisibleToGap x h j g := fun seen => outside (by simpa [rays,List.mem_filter] using seen.1)
    simp [hidden]
  rw [same]

private def connectors (j : Fin w.length) : Formula w :=
  if (w.get j).switchWalls then ⊤
  else forallF (List.finRange (w.length+1)) fun k =>
    .imp (.or (.and (lower j.castSucc k) (lower k j.succ))
      (.and (lower j.succ k) (lower k j.castSucc))) (.neg (covers k (markerPoint j)))

private theorem minMaxBetween (a b c : Nat) : min a b < c ∧ c < max a b ↔
    a < c ∧ c < b ∨ b < c ∧ c < a := by
  rcases le_total a b with ab | ba
  · simp only [min_eq_left ab,max_eq_right ab]
    exact ⟨Or.inl,fun h => h.resolve_right (by omega)⟩
  · simp only [min_eq_right ba,max_eq_left ba]
    exact ⟨Or.inr,fun h => h.resolve_left (by omega)⟩

private theorem connectors_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) :
    (forallF (List.finRange w.length) connectors).eval (valuation x h) ↔ IndexedConnectorsClear x h := by
  simp only [forallF_eval,List.mem_finRange,true_implies,IndexedConnectorsClear]
  apply forall_congr'
  intro j
  cases ray : (w.get j).switchWalls
  · simp only [connectors,ray,Bool.false_eq_true,ite_false,forallF_eval,List.mem_finRange,true_implies,
      Proposition.eval_imp_prop,Proposition.eval_or_prop,Proposition.eval_and_prop,evalBot,
      covers,lower,yLt_eval,xLe_eval]
    apply forall_congr'
    intro k
    rw [← minMaxBetween, and_imp]
  · simp only [connectors,ray,ite_true,Bool.true_eq_false,false_implies,evalTop]

private def matching (j : Fin w.length) : Formula w :=
  if (w.get j).switchWalls then
    forallF (List.finRange (w.length+1)) fun k =>
      .imp (.and (lower k j.castSucc) (covers k (markerPoint j)))
        (existsF ((List.finRange w.length).filter fun i => w.get i == w.get j) fun i =>
          .and (yEq (gapRun w i.castSucc) (gapRun w k)) (xEq (markerPoint i) (markerPoint j)))
  else ⊤

private theorem matching_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) :
    (forallF (List.finRange w.length) matching).eval (valuation x h) ↔ IndexedRaysMatch x h := by
  simp only [forallF_eval,List.mem_finRange,true_implies,IndexedRaysMatch]
  apply forall_congr'
  intro j
  cases ray : (w.get j).switchWalls
  · simp only [matching,ray,Bool.false_eq_true,ite_false,false_implies,evalTop]
  · simp only [matching,ray,ite_true,forallF_eval,List.mem_finRange,true_implies,
      Proposition.eval_imp_prop,Proposition.eval_and_prop,existsF_eval,List.mem_filter,true_and,
      beq_iff_eq,lower,covers,xLe_eval,yLt_eval,yEq_eval,xEq_eval,and_imp]


private def strictWeakOrder {α : Type} (points : List α) (lt : α → α → Formula w) : Formula w :=
  .and (forallF points fun a => .neg (lt a a)) (forallF points fun a =>
    forallF points fun b => forallF points fun c =>
      .and (.imp (.and (lt a b) (lt b c)) (lt a c))
        (.imp (.and (.neg (lt a b)) (.neg (lt b c))) (.neg (lt a c))))

private def stationSeparation (w : List Junction) : Formula w :=
  forallF (RayDiagram.stationIndices w) fun p =>
    forallF ((List.finRange (w.length+2)).filter (· != p)) fun q => .neg (xEq p q)

private def heightSeparation (w : List Junction) : Formula w :=
  forallF (List.finRange (runNumber w w.length+1)) fun p =>
    forallF ((List.finRange (runNumber w w.length+1)).filter (· != p)) fun q => .neg (yEq p q)

private def turnOrder (j : Fin w.length) : Formula w :=
  match w.get j with
  | .east => lower j.succ j.castSucc
  | .west => lower j.castSucc j.succ
  | _ => ⊤

/-- The order of coordinates, connector clearance, ray matches, and
covered-gap balances, expressed as a propositional formula. -/
def constraints (w : List Junction) : Formula w := all [
  strictWeakOrder (List.finRange (w.length+2)) xLt,
  strictWeakOrder (List.finRange (runNumber w w.length+1)) yLt,
  forallF (List.finRange (w.length+1)) (fun g => xLt (gapLeft w g) (gapRight w g)),
  forallF (List.finRange w.length) turnOrder,
  stationSeparation w,
  heightSeparation w,
  forallF (List.finRange w.length) connectors,
  forallF (List.finRange w.length) matching,
  forallF (List.finRange (w.length+1)) balances]

private theorem strictWeakOrder_eval {α : Type} (v : Comparison w → Prop)
    (pts : List α) (lt : α → α → Formula w) (coord : α → Nat)
    (reads : ∀ a b, (lt a b).eval v ↔ coord a < coord b) :
    (strictWeakOrder pts lt).eval v := by
  simp only [strictWeakOrder,Proposition.eval_and_prop,forallF_eval,reads,
    Proposition.eval_imp_prop,evalBot]
  exact ⟨fun a _ => Nat.lt_irrefl _,fun a _ b _ c _ => ⟨fun h => h.1.trans h.2, by rintro ⟨ab,bc⟩ ac; exact bc ((Nat.le_of_not_gt ab).trans_lt ac)⟩⟩

private theorem stationSeparation_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) :
    (stationSeparation w).eval (valuation x h) ↔ ∀ p q, IsStation w p → x p = x q → p = q := by
  simp only [stationSeparation,forallF_eval,List.mem_filter,List.mem_finRange,true_and,mem_stationIndices_iff,
    bne_iff_ne,evalNot,xEq_eval]
  exact ⟨fun sep p q station equal => (not_ne_iff.mp fun ne => sep p station q (Ne.symm ne) equal),
    fun sep p station q ne eq => ne (sep p q station eq).symm⟩

private theorem heightSeparation_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) :
    (heightSeparation w).eval (valuation x h) ↔ Function.Injective h := by
  simp only [heightSeparation,forallF_eval,List.mem_filter,List.mem_finRange,true_and,true_implies,
    bne_iff_ne,evalNot,yEq_eval,Function.Injective]
  exact ⟨fun sep _ _ eq => (not_ne_iff.mp fun ne => sep _ _ (Ne.symm ne) eq),
    fun sep p q ne eq => ne (sep eq).symm⟩

private theorem turnOrder_eval (x : WordPoint w → Nat) (h : RunIndex w → Nat) :
    (forallF (List.finRange w.length) turnOrder).eval (valuation x h) ↔
      (∀ j : Fin w.length, w.get j = .east → h (gapRun w j.succ) < h (gapRun w j.castSucc)) ∧
      (∀ j : Fin w.length, w.get j = .west → h (gapRun w j.castSucc) < h (gapRun w j.succ)) := by
  simp only [forallF_eval,List.mem_finRange,true_implies]
  constructor
  · intro tests
    exact ⟨fun j tag => by simpa only [turnOrder,tag,lower,yLt_eval] using tests j,
      fun j tag => by simpa only [turnOrder,tag,lower,yLt_eval] using tests j⟩
  · rintro ⟨east,west⟩ j
    cases kind : w.get j
    · simp only [turnOrder,kind,evalTop]
    · simp only [turnOrder,kind,evalTop]
    · simpa only [turnOrder,kind,lower,yLt_eval] using east j kind
    · simpa only [turnOrder,kind,lower,yLt_eval] using west j kind

theorem constraints_of_check (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {p q}, IsStation w p → x p = x q → p = q)
    (checkDraw : check (drawWord x h) = true) : (constraints w).eval (valuation x h) := by
  obtain ⟨⟨simple,matchRay⟩,balanced⟩ := (check_iff_indexed_balance order injective).mp checkDraw
  simp only [constraints,all,List.foldr_cons,List.foldr_nil,Proposition.eval_and_prop,evalTop,and_true]
  refine ⟨strictWeakOrder_eval _ _ xLt x (xLt_eval x h),
    strictWeakOrder_eval _ _ yLt h (yLt_eval x h),?_,?_,
    (stationSeparation_eval x h).mpr (fun _ _ => stations), (heightSeparation_eval x h).mpr injective,
    (connectors_eval x h).mpr ((indexedConnectorsClear_iff order injective stations).mpr simple),
    (matching_eval x h).mpr ((indexedRaysMatch_iff order injective).mpr matchRay),?_⟩
  · simpa only [forallF_eval,List.mem_finRange,true_implies,xLt_eval] using order.gaps
  · exact (turnOrder_eval x h).mpr ⟨order.east,order.west⟩
  · simp only [forallF_eval,List.mem_finRange,true_implies,balances_eval]
    exact balanced

private abbrev entryCount (w : List Junction) :=
  (w.length+2)*(w.length+2) + (runNumber w w.length+1)*(runNumber w w.length+1)

private def number (w : List Junction) : Comparison w ≃ Fin (entryCount w) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def mapAtoms {α β : Type} (f : α → β) : Proposition α → Proposition β
  | .atom a => .atom (f a)
  | .falsum => .falsum
  | .and a b => .and (mapAtoms f a) (mapAtoms f b)
  | .or a b => .or (mapAtoms f a) (mapAtoms f b)
  | .imp a b => .imp (mapAtoms f a) (mapAtoms f b)

private theorem eval_mapAtoms {α β : Type} (f : α → β) (v : β → Bool) (p : Proposition α) :
    (mapAtoms f p).eval v = p.eval (v ∘ f) := by
  induction p <;> simp_all [mapAtoms,Function.comp_def]

/-- Numbered SAT instance for certifying feasibility of an indexed diagram. -/
def problem (w : List Junction) : CNF Nat :=
  (mapAtoms (number w) (constraints w)).plaistedGreenbaumNumberedCNF

private theorem satisfiable_problem_iff (w : List Junction) :
    (problem w).Satisfiable ↔ ∃ v : Comparison w → Bool, (constraints w).eval v = true := by
  rw [problem,Proposition.satisfiable_plaistedGreenbaumNumberedCNF_iff]
  simp only [eval_mapAtoms]
  constructor
  · exact fun ⟨v,holds⟩ => ⟨v ∘ number w,holds⟩
  · rintro ⟨v,holds⟩
    refine ⟨v ∘ (number w).symm,?_⟩
    have same : (v ∘ (number w).symm) ∘ number w = v := by funext p; simp
    rwa [same]

theorem satisfiable_of_solveWordCached {w : List Junction} (accepted : solveWordCached w = true) :
    (problem w).Satisfiable := by
  classical
  obtain ⟨x,h,order,injective,stations,checked⟩ := (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  rw [satisfiable_problem_iff]
  exact ⟨_,(Proposition.eval_prop_iff_eval_bool _ _).mp (constraints_of_check x h order injective stations checked)⟩

theorem solveWordCached_eq_false_of_unsatisfiable {w : List Junction} (refuted : ¬ (problem w).Satisfiable) :
    solveWordCached w = false := Bool.eq_false_iff.mpr (refuted ∘ satisfiable_of_solveWordCached)


private def rank {α : Type} [Fintype α] (before : α → α → Prop) [DecidableRel before] (a : α) : Nat :=
  (Finset.univ.filter fun b => before b a).card

private theorem rank_lt_iff {α : Type} [Fintype α] (before : α → α → Prop) [DecidableRel before]
    (irrefl : ∀ a, ¬ before a a)
    (trans : ∀ a b c, before a b → before b c → before a c)
    (negTrans : ∀ a b c, ¬ before a b → ¬ before b c → ¬ before a c) (a b : α) :
    rank before a < rank before b ↔ before a b := by
  classical
  let earlier (a : α) := Finset.univ.filter fun b => before b a
  change (earlier a).card < (earlier b).card ↔ _
  constructor
  · intro smaller
    by_contra notBefore
    have sub : earlier b ⊆ earlier a := by
      intro p pm
      simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and] at pm ⊢
      by_contra out
      exact negTrans p a b out notBefore pm
    exact smaller.not_ge (Finset.card_le_card sub)
  · intro beforeAB
    have sub : earlier a ⊆ earlier b := by
      intro p pm
      simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and] at pm ⊢
      exact trans p a b pm beforeAB
    have ne : earlier a ≠ earlier b := by
      intro eq
      have inside : a ∈ earlier b := by simp [earlier,beforeAB]
      have outside : a ∉ earlier a := by simp [earlier,irrefl]
      exact outside (eq ▸ inside)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)

private theorem exists_coordinates_of_eval_order {α : Type} [Fintype α]
    (v : Comparison w → Prop) (pts : List α) (lt : α → α → Formula w)
    (allPoints : ∀ a, a ∈ pts) (holds : (strictWeakOrder pts lt).eval v) :
    ∃ coord : α → Nat, ∀ a b, (lt a b).eval v ↔ coord a < coord b := by
  classical
  simp only [strictWeakOrder,Proposition.eval_and_prop,forallF_eval,Proposition.eval_imp_prop,evalBot] at holds
  let before (a b : α) := (lt a b).eval v
  refine ⟨rank before,fun a b => (rank_lt_iff before ?_ ?_ ?_ a b).symm⟩
  · exact fun a => holds.1 a (allPoints a)
  · exact fun a b c ab bc => (holds.2 a (allPoints a) b (allPoints b) c (allPoints c)).1 ⟨ab,bc⟩
  · exact fun a b c ab bc => (holds.2 a (allPoints a) b (allPoints b) c (allPoints c)).2 ⟨ab,bc⟩

theorem solveWordCached_of_satisfiable {w : List Junction} (satisfiable : (problem w).Satisfiable) :
    solveWordCached w = true := by
  rw [satisfiable_problem_iff] at satisfiable
  obtain ⟨assignment,satisfies⟩ := satisfiable
  let v (atom : Comparison w) : Prop := assignment atom = true
  have values : (fun p => decide (v p)) = assignment := by
    funext p
    simp [v]
  have satisfied : (constraints w).eval v := (Proposition.eval_prop_iff_eval_bool _ _).mpr (values.symm ▸ satisfies)
  have orderInfo := satisfied
  simp only [constraints,all,List.foldr_cons,List.foldr_nil,Proposition.eval_and_prop,evalTop,and_true] at orderInfo
  obtain ⟨x,readX⟩ := exists_coordinates_of_eval_order v _ xLt List.mem_finRange orderInfo.1
  obtain ⟨h,readH⟩ := exists_coordinates_of_eval_order v _ yLt List.mem_finRange orderInfo.2.1
  have valuationEq : valuation x h = v := by
    funext p
    apply propext
    rcases p with ⟨p,q⟩ | ⟨p,q⟩
    · exact (readX p q).symm
    · exact (readH p q).symm
  have verified : (constraints w).eval (valuation x h) := by rwa [valuationEq]
  simp only [constraints,all,List.foldr_cons,List.foldr_nil,Proposition.eval_and_prop,evalTop,and_true] at verified
  obtain ⟨_,_,gaps,turns,separated,distinct,clear,matched,balanced⟩ := verified
  have order : WordDrawingOrder x h := by
    obtain ⟨east,west⟩ := (turnOrder_eval x h).mp turns
    exact ⟨by simpa only [forallF_eval,List.mem_finRange,true_implies,xLt_eval] using gaps,east,west⟩
  have injective := (heightSeparation_eval x h).mp distinct
  have stations {p q} := (stationSeparation_eval x h).mp separated p q
  apply (AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
  refine ⟨x,h,order,injective,stations,(check_iff_indexed_balance order injective).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · exact (indexedConnectorsClear_iff order injective stations).mp ((connectors_eval x h).mp clear)
  · exact (indexedRaysMatch_iff order injective).mp ((matching_eval x h).mp matched)
  · simpa only [forallF_eval,List.mem_finRange,true_implies,balances_eval] using balanced

/-- The finite SAT instance describes exactly the cached solver's
acceptance condition. -/
theorem satisfiable_iff_solveWordCached (w : List Junction) :
    (problem w).Satisfiable ↔ solveWordCached w = true :=
  ⟨solveWordCached_of_satisfiable,satisfiable_of_solveWordCached⟩


private def stackAtom {n : Nat} : Exact.Comparison n ≃ Fin ((2*n)*(2*n)) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- The static stack SAT formula with numbered variables for LRAT certificates. -/
def stackProblem {n : Nat} (mv : Assignment n) : CNF Nat := (Exact.formula mv).relabel (Fin.val ∘ stackAtom)

theorem stackProblem_satisfiable_iff {n : Nat} (mv : Assignment n) :
    (stackProblem mv).Satisfiable ↔ FlatFoldable mv := by
  rw [stackProblem,CNF.satisfiable_relabel (Fin.val_injective.comp stackAtom.injective),
    Exact.formula_satisfiable_iff]


private def conjuncts {α : Type} : Proposition α → List (Proposition α)
  | .and a b => conjuncts a ++ conjuncts b
  | formula => [formula]

private theorem conjuncts_hold {α : Type} (v : α → Prop) (formula : Proposition α) (holds : formula.eval v) :
    ∀ p ∈ conjuncts formula, p.eval v := by
  induction formula with
  | and a b ihA ihB =>
    intro p pm
    exact (List.mem_append.mp pm).elim (ihA holds.1 p) (ihB holds.2 p)
  | atom | falsum | or | imp =>
    intro p pm
    rw [List.mem_singleton.mp pm]
    exact holds

/-- Numbered conjuncts of the geometry formula, available for extracting
small SAT refutations. -/
def numberedConjuncts (w : List Junction) : List (Proposition (Fin (entryCount w))) :=
  (conjuncts (constraints w)).map (mapAtoms (number w))

/-- SAT formula for a selected list of indexed diagram constraints.
A refutation of any selection also refutes the entire diagram problem. -/
def selectedProblem (w : List Junction) (indices : List Nat) : CNF Nat :=
  (indices.foldr (fun i rest => Proposition.and ((numberedConjuncts w)[i]?.getD ⊤) rest)
    ⊤).plaistedGreenbaumNumberedCNF

theorem selectedProblem_satisfiable_of_solveWordCached {w : List Junction} (indices : List Nat)
    (accepted : solveWordCached w = true) : (selectedProblem w indices).Satisfiable := by
  classical
  obtain ⟨x,h,order,injective,stations,checked⟩ := (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  have holds := constraints_of_check x h order injective stations checked
  let v : Fin (entryCount w) → Bool := fun n => decide (valuation x h ((number w).symm n))
  rw [selectedProblem,Proposition.satisfiable_plaistedGreenbaumNumberedCNF_iff]
  refine ⟨v,?_⟩
  have each (p : Proposition (Fin (entryCount w))) (mem : p ∈ numberedConjuncts w) : p.eval v = true := by
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp mem
    have same : v ∘ number w = fun a => decide (valuation x h a) := by funext a; simp [v]
    rw [eval_mapAtoms,same]
    exact (Proposition.eval_prop_iff_eval_bool _ _).mp (conjuncts_hold _ _ holds _ qm)
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change (((numberedConjuncts w)[i]?.getD ⊤).and _).eval v = true
    rw [Proposition.eval_and_bool,ih,Bool.and_true]
    cases eq : (numberedConjuncts w)[i]? with
    | none => rfl
    | some p => exact each p (List.mem_of_getElem? eq)

theorem solveWordCached_eq_false_of_selected_unsatisfiable {w : List Junction} {indices : List Nat}
    (refuted : ¬ (selectedProblem w indices).Satisfiable) :
    solveWordCached w = false :=
  Bool.eq_false_iff.mpr (refuted ∘ selectedProblem_satisfiable_of_solveWordCached indices)

end MapFolding.GluingCandidate.DiagramSAT
