import MapFolding.TurnBandOrders
import MapFolding.RaySeparatorInduction
import MapFolding.CoveredCeilingSlices
import MapFolding.CeilingReversal
import MapFolding.TerminalAnchor

/-! Insert one side of an exposed cut just inside a terminal tunnel. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

variable {n : Nat} {first : Bool} {word : Fin n → Junction}

private theorem link_cross_symm (coords : Wall n → Nat) (p q : Wall n × Wall n) :
    linkCrosses coords p q ↔ linkCrosses coords q p := by
  unfold linkCrosses Alternates
  exact or_comm

set_option maxHeartbeats 700000 in
/-- Move a block lying above the terminal tunnel to just inside its
upper wall. The links joining the blocks must meet the lower block
inside that tunnel and use the page exposing its upper wall. -/
theorem exists_move_block_inside_terminal (old : TunnelWallOrder first word)
    (right : Fin (n + 1) → Bool) (terminalLeft : right (Fin.last n) = false)
    (above : ∀ p q : Wall n, right p.2 = false → right q.2 = true → old.wallRank p < old.wallRank q)
    (joins : ∀ j : Fin n, right j.castSucc ≠ right j.succ → j.val % 2 = n % 2 ∧
      ∀ p : Wall n, (p.2 = j.castSucc ∨ p.2 = j.succ) → right p.2 = false →
        old.wallRank p < old.wallRank (true, Fin.last n))
    (exposed : ∀ j : Fin n, j.val % 2 = n % 2 → right j.castSucc = false → right j.succ = false →
      ∀ a : Bool, let pair := link word j a
        ¬ BetweenWalls (old.wallRank pair.1).val (old.wallRank pair.2).val
          (old.wallRank (true, Fin.last n)).val) :
    ∃ out : TunnelWallOrder first word,
      (∀ p q : Wall n, right p.2 = right q.2 →
        (out.wallRank p < out.wallRank q ↔ old.wallRank p < old.wallRank q)) ∧
      ∀ p : Fin (n + 1), right p = true →
        InsideTunnel (wallInterval out.wallRank p) (wallInterval out.wallRank (Fin.last n)) := by
  let top := old.wallRank (true, Fin.last n)
  let key (p : Wall n) : Nat ×ₗ (Bool ×ₗ Nat) :=
    if right p.2 then toLex (top.val, toLex (false, (old.wallRank p).val))
    else toLex ((old.wallRank p).val, toLex (true, 0))
  have keyLeft (p : Wall n) (left : right p.2 = false) :
      key p = toLex ((old.wallRank p).val, toLex (true, 0)) := by simp [key, left]
  have keyRight (p : Wall n) (member : right p.2 = true) :
      key p = toLex (top.val, toLex (false, (old.wallRank p).val)) := by simp [key, member]
  have leftRight {p q : Wall n} (hp : right p.2 = false) (hq : right q.2 = true) :
      key p < key q ↔ old.wallRank p < top := by
    change key p < key q ↔ (old.wallRank p).val < top.val
    simp [keyLeft p hp, keyRight q hq, Prod.Lex.toLex_lt_toLex]
  have rightLeft {p q : Wall n} (hp : right p.2 = true) (hq : right q.2 = false) :
      key p < key q ↔ top ≤ old.wallRank q := by
    simp only [keyLeft q hq, keyRight p hp, Prod.Lex.toLex_lt_toLex, Bool.false_lt_true, true_or,
      and_true, Fin.le_def]
    omega
  have keySame {p q : Wall n} (side : right p.2 = right q.2) :
      key p < key q ↔ old.wallRank p < old.wallRank q := by
    change key p < key q ↔ (old.wallRank p).val < (old.wallRank q).val
    cases hp : right p.2
    · have hq := side.symm.trans hp
      simp [keyLeft p hp, keyLeft q hq, Prod.Lex.toLex_lt_toLex]
    · have hq := side.symm.trans hp
      simp [keyRight p hp, keyRight q hq, Prod.Lex.toLex_lt_toLex]
  have inj : Function.Injective key := by
    intro p q eq
    by_cases same : right p.2 = right q.2
    · apply old.distinct
      exact le_antisymm (le_of_not_gt (fun lt => (lt_irrefl (key p)) (eq.symm ▸ (keySame same.symm).mpr lt)))
        (le_of_not_gt (fun lt => (lt_irrefl (key p)) (eq ▸ (keySame same).mpr lt)))
    · have sameTag := congrArg (fun key : Nat ×ₗ (Bool ×ₗ Nat) => (ofLex (ofLex key).2).1) eq
      cases hp : right p.2 <;> cases hq : right q.2 <;> simp_all [key]
  obtain ⟨rank, distinct, compare⟩ :=
    exists_rank_of_coordinates (n := 2 * (n + 1)) (by simp [Fintype.card_prod]) inj
  let coords (p : Wall n) := (rank p).val
  let before (p : Wall n) := (old.wallRank p).val
  have same {p q : Wall n} (eq : right p.2 = right q.2) :
      coords p < coords q ↔ before p < before q := (compare p q).trans (keySame eq)
  have lr {p q : Wall n} (hp : right p.2 = false) (hq : right q.2 = true) :
      coords p < coords q ↔ old.wallRank p < top := (compare p q).trans (leftRight hp hq)
  have rl {p q : Wall n} (hp : right p.2 = true) (hq : right q.2 = false) :
      coords p < coords q ↔ top ≤ old.wallRank q := (compare p q).trans (rightLeft hp hq)
  have span (p : Fin (n + 1)) : coords (false, p) < coords (true, p) := (same (p := (false, p)) (q := (true, p)) rfl).mpr (old.ordered p)
  have laminar {p q : Fin (n + 1)} (ne : p ≠ q) :
      LaminarTunnels (wallInterval rank p) (wallInterval rank q) := by
    by_cases side : right p = right q
    · have prev := old.laminar ne
      change before (true, p) < before (false, q) ∨ before (true, q) < before (false, p) ∨
        (before (false, q) < before (false, p) ∧ before (true, p) < before (true, q)) ∨
        (before (false, p) < before (false, q) ∧ before (true, q) < before (true, p)) at prev
      change coords (true, p) < coords (false, q) ∨ coords (true, q) < coords (false, p) ∨
        (coords (false, q) < coords (false, p) ∧ coords (true, p) < coords (true, q)) ∨
        (coords (false, p) < coords (false, q) ∧ coords (true, q) < coords (true, p))
      simpa only [same (p := (true, p)) (q := (false, q)) side,
        same (p := (true, q)) (q := (false, p)) side.symm,
        same (p := (false, q)) (q := (false, p)) side.symm,
        same (p := (true, p)) (q := (true, q)) side,
        same (p := (false, p)) (q := (false, q)) side,
        same (p := (true, q)) (q := (true, p)) side.symm] using prev
    have mixed {p q : Fin (n + 1)} (pLeft : right p = false) (qRight : right q = true) :
        LaminarTunnels (wallInterval rank p) (wallInterval rank q) := by
      unfold LaminarTunnels BelowTunnel InsideTunnel
      change coords (true, p) < coords (false, q) ∨ coords (true, q) < coords (false, p) ∨
        (coords (false, q) < coords (false, p) ∧ coords (true, p) < coords (true, q)) ∨
        (coords (false, p) < coords (false, q) ∧ coords (true, q) < coords (true, p))
      by_cases lo : old.wallRank (false, p) < top
      · by_cases hi : old.wallRank (true, p) < top
        · exact Or.inl ((lr pLeft qRight).mpr hi)
        · exact Or.inr (Or.inr (Or.inr ⟨(lr pLeft qRight).mpr lo,
            (rl qRight pLeft).mpr (le_of_not_gt hi)⟩))
      · exact Or.inr (Or.inl ((rl qRight pLeft).mpr (le_of_not_gt lo)))
    cases hp : right p <;> cases hq : right q
    · exact (side (hp.trans hq.symm)).elim
    · exact mixed hp hq
    · exact (mixed (p := q) (q := p) hq hp).symm
    · exact (side (hp.trans hq.symm)).elim
  let safe (p : Wall n) : Prop := right p.2 = true ∨ old.wallRank p < top
  have retainSafe {p q : Wall n} (hp : safe p) (hq : safe q) :
      coords p < coords q ↔ before p < before q := by
    cases dp : right p.2 <;> cases dq : right q.2
    · exact same (dp.trans dq.symm)
    · exact iff_of_true ((lr dp dq).mpr (hp.resolve_left (by simp [dp]))) (above p q dp dq)
    · exact iff_of_false (fun lt =>
        (hq.resolve_left (by simp [dq])).not_ge ((rl dp dq).mp lt))
        (above q p dq dp).not_gt
    · exact same (dp.trans dq.symm)
  have crossSafe (j : Fin n) (cross : right j.castSucc ≠ right j.succ) {p : Wall n}
      (incident : p.2 = j.castSucc ∨ p.2 = j.succ) : safe p := by
    cases side : right p.2
    · exact Or.inr ((joins j cross).2 p incident side)
    · exact Or.inl side
  have cutCompare (j : Fin n) :
      ∀ p q : Wall n, (p.2 = j.castSucc ∨ p.2 = j.succ) →
        (q.2 = j.castSucc ∨ q.2 = j.succ) → (coords p < coords q ↔ before p < before q) := by
    intro p q hp hq
    by_cases side : right j.castSucc = right j.succ
    · have equality : right p.2 = right q.2 := by
        rcases hp with h | h <;> rcases hq with k | k <;> rw [h, k] <;> first | exact side | exact side.symm
      exact same equality
    · exact retainSafe (crossSafe j side hp) (crossSafe j side hq)
  have step (j : Fin n) : TunnelStep (word j) (tunnelPhase first word j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have prev := old.step j
    unfold TunnelStep at prev ⊢
    cases label : word j <;> cases phase : tunnelPhase first word j.castSucc <;>
      simp only [label, phase, Bool.false_eq_true, ↓reduceIte, BelowTunnel, InsideTunnel, wallInterval] at prev ⊢
    all_goals
      first
      | exact (cutCompare j _ _ (by simp) (by simp)).mpr prev
      | exact ⟨(cutCompare j _ _ (by simp) (by simp)).mpr prev.1,
          (cutCompare j _ _ (by simp) (by simp)).mpr prev.2⟩
  let leftCut (j : Fin n) : Prop := right j.castSucc = false ∧ right j.succ = false
  let edge (j : Fin n) (a : Bool) := link word j a
  have beforeLink (j k : Fin n) (ne : j ≠ k) (face : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses before (edge j a) (edge k b) := old.links j k ne face a b
  have viaComparison {s : Set (Wall n)} (cmp : ∀ p q : s, coords p < coords q ↔ before p < before q)
      {j k : Fin n} {a b : Bool}
      (h₁ : (edge j a).1 ∈ s) (h₂ : (edge j a).2 ∈ s) (h₃ : (edge k b).1 ∈ s) (h₄ : (edge k b).2 ∈ s)
      (prev : ¬ linkCrosses before (edge j a) (edge k b)) :
      ¬ linkCrosses coords (edge j a) (edge k b) := by
    apply not_congr (alternates_of_comparisons cmp ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, h₃⟩ ⟨_, h₄⟩) |>.mpr
    exact prev
  have safeLink {j : Fin n} (notLeft : ¬ leftCut j) (a : Bool) : safe (edge j a).1 ∧ safe (edge j a).2 := by
    by_cases cross : right j.castSucc ≠ right j.succ
    · exact ⟨crossSafe j cross (Or.inl rfl), crossSafe j cross (Or.inr rfl)⟩
    · have eq := not_not.mp cross
      have both : right j.castSucc = true ∧ right j.succ = true := by
        cases h : right j.castSucc <;> simp_all [leftCut]
      exact ⟨Or.inl both.1, Or.inl both.2⟩
  have mixedSafe (j k : Fin n) (left : leftCut j) (notLeft : ¬ leftCut k)
      (ne : j ≠ k) (face : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coords (edge j a) (edge k b) := by
    let e := edge j a
    let f := edge k b
    have eL : right e.1.2 = false := left.1
    have eR : right e.2.2 = false := left.2
    have diff (p q : Wall n) (ne : p.2 ≠ q.2) : coords p ≠ coords q :=
      fun eq => ne (congrArg Prod.snd (distinct (Fin.ext eq)))
    obtain ⟨ac, ad, bc, bd⟩ := separated_cuts ne face
    change ¬ Alternates (coords e.1) (coords e.2) (coords f.1) (coords f.2)
    apply (not_alternates_iff_between_walls (diff e.1 f.1 ac) (diff e.1 f.2 ad)
      (diff e.2 f.1 bc) (diff e.2 f.2 bd)).mpr
    by_cases cross : right k.castSucc ≠ right k.succ
    swap
    · have eq := not_not.mp cross
      have f1 : right f.1.2 = true := by
        change right k.castSucc = true
        cases h : right k.castSucc
        · exact (notLeft ⟨h, eq.symm.trans h⟩).elim
        · rfl
      have f2 : right f.2.2 = true := eq.symm.trans f1
      simp only [BetweenWalls, lr eL f1, lr eR f1, rl f1 eL, rl f1 eR,
        lr eL f2, lr eR f2, rl f2 eL, rl f2 eR]
    have page := (joins k cross).1
    have jPage := face.trans page
    have upperFree := exposed j jPage left.1 left.2 a
    have e1 : e.1.2 ≠ Fin.last n := fun eq => j.isLt.ne (congrArg Fin.val eq)
    have e2 : e.2.2 ≠ Fin.last n := by
      intro eq
      have num : j.val + 1 = n := congrArg Fin.val eq
      omega
    have notTop {p : Wall n} (ne : p.2 ≠ Fin.last n) : old.wallRank p ≠ top :=
      fun eq => ne (congrArg Prod.snd (old.distinct eq))
    have freeRight {p : Wall n} (own : right p.2 = true) :
        ¬ BetweenWalls (coords e.1) (coords e.2) (coords p) := by
      simp only [BetweenWalls, lr eL own, lr eR own, rl own eL, rl own eR]
      change ¬ ((before e.1 < top.val ∧ top.val ≤ before e.2) ∨
        (before e.2 < top.val ∧ top.val ≤ before e.1))
      have lo : before e.1 ≠ top.val := fun eq => notTop e1 (Fin.ext eq)
      have hi : before e.2 ≠ top.val := fun eq => notTop e2 (Fin.ext eq)
      change ¬ BetweenWalls (before e.1) (before e.2) top.val at upperFree
      unfold BetweenWalls at upperFree
      omega
    have beforeEq : BetweenWalls (before e.1) (before e.2) (before f.1) ↔
        BetweenWalls (before e.1) (before e.2) (before f.2) :=
      old.link_endpoints_between_iff ne face a b
    have oldFree {p : Wall n} (own : right p.2 = true) :
        ¬ BetweenWalls (before e.1) (before e.2) (before p) := by
      have hi₁ := above e.1 p eL own
      have hi₂ := above e.2 p eR own
      change before e.1 < before p at hi₁
      change before e.2 < before p at hi₂
      unfold BetweenWalls
      omega
    have leftCompare {p : Wall n} (own : right p.2 = false) :
        BetweenWalls (coords e.1) (coords e.2) (coords p) ↔
          BetweenWalls (before e.1) (before e.2) (before p) := by
      simp only [BetweenWalls, same (eL.trans own.symm), same (eR.trans own.symm),
        same (own.trans eL.symm), same (own.trans eR.symm)]
    cases f1 : right f.1.2 <;> cases f2 : right f.2.2
    · exact (cross (f1.trans f2.symm)).elim
    · exact iff_of_false (fun hit => oldFree f2 (beforeEq.mp ((leftCompare f1).mp hit))) (freeRight f2)
    · exact iff_of_false (freeRight f1) (fun hit => oldFree f1 (beforeEq.mpr ((leftCompare f2).mp hit)))
    · exact (cross (f1.trans f2.symm)).elim
  have links (j k : Fin n) (ne : j ≠ k) (face : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coords (edge j a) (edge k b) := by
    by_cases leftJ : leftCut j <;> by_cases leftK : leftCut k
    · exact viaComparison (s := {p | right p.2 = false})
        (fun p q => same (p.property.trans q.property.symm)) leftJ.1 leftJ.2 leftK.1 leftK.2
        (beforeLink j k ne face a b)
    · exact mixedSafe j k leftJ leftK ne face a b
    · exact fun crossing => mixedSafe k j leftK leftJ ne.symm face.symm b a
        ((link_cross_symm coords (edge j a) (edge k b)).mp crossing)
    · obtain ⟨one, two⟩ := safeLink leftJ a
      obtain ⟨three, four⟩ := safeLink leftK b
      exact viaComparison (s := {p | safe p}) (fun p q => retainSafe p.property q.property)
        one two three four (beforeLink j k ne face a b)
  refine ⟨⟨rank, distinct, span, laminar, step, links⟩, fun _ _ side => same side, ?_⟩
  intro p own
  exact ⟨(lr terminalLeft own).mpr (old.ordered _), (rl own terminalLeft).mpr le_rfl⟩

end MapFolding.TunnelWallOrder

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

private theorem final_columnData_append (a b : List Run) :
    columnData (a ++ b) = columnData a ++ columnData b := by
  change ((Segment.all (a ++ b)).map (fun s => (s.run.height, s.traversalEndpoints))) =
    (Segment.all a).map (fun s => (s.run.height, s.traversalEndpoints)) ++
      (Segment.all b).map (fun s => (s.run.height, s.traversalEndpoints))
  simp only [Segment.all_traversalData, List.flatMap_append]

/-- Inserting one mark on the final unmarked run changes the last
column and adds one column. Every earlier column keeps its endpoints
and every old column keeps its height. -/
theorem FinalCeilingOrdersInternal.indexed_final_mark_geometry {w : List Junction} {label : Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint (w ++ [label]) → Nat} {hs : RunIndex (w ++ [label]) → Nat}
    (order : WordDrawingOrder x h) (ord : WordDrawingOrder xs hs)
    {past : List Run} {last : Run} {line finish : Nat} {color : Ray}
    (drawn : drawWord x h = past ++ [last]) (unmarked : last.marks = [])
    (drawnNew : drawWord xs hs = past ++ [{last with finish, marks := [(line, color)]}]) :
    let interval : JunctionInterval (w ++ [label]).length w.length := ⟨0, by simp⟩
    (∀ p : Gap w, hs (gapRun _ (interval.gap p)) = h (gapRun w p) ∧
      xs (interval.gap p).castSucc = x p.castSucc ∧
      xs (interval.gap p).succ = if p = Fin.last w.length then line else x p.succ) ∧
    xs (Fin.last (w ++ [label]).length).castSucc = line ∧
      xs (Fin.last (w ++ [label]).length).succ = finish := by
  classical
  let v := w ++ [label]
  let interval : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  let c := columnData past
  let r := {last with finish, marks := [(line, color)]}
  have oldRow : columnData [last] = [(last.height, last.start, last.finish)] := by
    change (Segment.all [last]).map (fun s => (s.run.height, s.traversalEndpoints)) = _
    rw [Segment.all_traversalData]
    simp [Run.points, unmarked]
  have newRow : columnData [r] = [(last.height, last.start, line), (last.height, line, finish)] := by
    change (Segment.all [r]).map (fun s => (s.run.height, s.traversalEndpoints)) = _
    rw [Segment.all_traversalData]
    rfl
  have oldData : columnData (drawWord x h) = c ++ [(last.height, last.start, last.finish)] := by
    rw [drawn, final_columnData_append, oldRow]
  have newData : columnData (drawWord xs hs) =
      c ++ [(last.height, last.start, line), (last.height, line, finish)] := by
    rw [drawnNew, final_columnData_append, newRow]
  have len : c.length = w.length := by
    have size := congrArg List.length ((Segment.all_traversalData (drawWord x h)).trans
      (drawWord_traversalData order))
    change (columnData (drawWord x h)).length = _ at size
    rw [oldData] at size
    simpa using size
  have same (p : Gap w) :
      (hs (gapRun v (interval.gap p)), xs (interval.gap p).castSucc, xs (interval.gap p).succ) =
        (h (gapRun w p), x p.castSucc, if p = Fin.last w.length then line else x p.succ) := by
    have nd := congrArg (fun data : List (Nat × Nat × Nat) => data[(interval.gap p).val]?) newData
    have od := congrArg (fun data : List (Nat × Nat × Nat) => data[p.val]?) oldData
    rw [columnDataAtGap ord, show (interval.gap p).val = p.val from Nat.zero_add _] at nd
    rw [columnDataAtGap order] at od
    by_cases last : p = Fin.last w.length
    · subst p
      simp only [Fin.val_last, ↓reduceIte] at od nd ⊢
      rw [List.getElem?_append_right len.le, len, Nat.sub_self, List.getElem?_cons_zero] at od nd
      exact (Option.some.inj nd).trans (by
        have data := Option.some.inj od
        exact Prod.ext (congrArg Prod.fst data).symm
          (Prod.ext (congrArg (fun q : Nat × Nat × Nat => q.2.1) data).symm rfl))
    · have earlier : p.val < c.length := by
        rw [len]
        exact lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => last (Fin.ext eq))
      rw [List.getElem?_append_left earlier] at nd od
      simp only [last, ↓reduceIte]
      exact Option.some.inj (nd.trans od.symm)
  have ghost : (hs (gapRun v (Fin.last v.length)), xs (Fin.last v.length).castSucc,
      xs (Fin.last v.length).succ) = (last.height, line, finish) := by
    have data := congrArg (fun data : List (Nat × Nat × Nat) => data[(Fin.last v.length).val]?) newData
    rw [columnDataAtGap ord, Fin.val_last, List.getElem?_append_right (by simp [v, len])] at data
    have lastIndex : v.length - c.length = 1 := by simp [v, len]
    rw [lastIndex] at data
    exact Option.some.inj data
  exact ⟨fun p => ⟨congrArg Prod.fst (same p), Prod.mk.inj (congrArg Prod.snd (same p))⟩,
    Prod.mk.inj (congrArg Prod.snd ghost)⟩

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching TunnelWallOrder

/-- The block on the far side of the added final ray can be placed
inside the old terminal gap. The original overlap comparisons on
each side survive the placement. -/
theorem FinalCeilingOrdersInternal.exists_layout_of_augmented_final_separator {w : List Junction} {label : Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint (w ++ [label]) → Nat} {hs : RunIndex (w ++ [label]) → Nat}
    {line : Nat} (first : Bool)
    (separator : DiagramSeparator xs line) (ord : WordDrawingOrder xs hs)
    (injective : Function.Injective hs)
    (stations : ∀ {s t}, IsStation (w ++ [label]) s → xs s = xs t → s = t)
    (checked : check (drawWord xs hs) = true)
    (interval : JunctionInterval (w ++ [label]).length w.length)
    (start : interval.start = 0) (letters : interval.letters (w ++ [label]).get = w.get)
    (levels : ∀ p, hs (gapRun _ (interval.gap p)) = h (gapRun w p))
    (bounds : ∀ p : Gap w, p ≠ Fin.last w.length →
      xs (gapLeft _ (interval.gap p)) = x (gapLeft w p) ∧ xs (gapRight _ (interval.gap p)) = x (gapRight w p))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (backward : Bool)
    (terminalBounds : if backward then
      xs (gapLeft _ (interval.gap (Fin.last w.length))) = line ∧
      xs (gapRight _ (interval.gap (Fin.last w.length))) = x (gapRight w (Fin.last w.length))
      else xs (gapLeft _ (interval.gap (Fin.last w.length))) = x (gapLeft w (Fin.last w.length)) ∧
        xs (gapRight _ (interval.gap (Fin.last w.length))) = line)
    (ghostBound : if backward then xs (gapRight _ (Fin.last (w ++ [label]).length)) = line
      else xs (gapLeft _ (Fin.last (w ++ [label]).length)) = line)
    (ray : label.switchWalls = true) (many : 2 ≤ (raysAt xs line).card)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) :
    ∃ out : TunnelWallOrder first w.get, RespectsTunnelNesting out x h := by
  classical
  let v := w ++ [label]
  let g := Fin.last w.length
  let added : Fin v.length := ⟨w.length, by simp [v]⟩
  have before : added.castSucc = interval.gap g := Fin.ext (by
    change w.length = interval.start + w.length
    simp [start])
  have after : added.succ = Fin.last v.length := Fin.ext (by simp [added, v])
  have leftOf (p : Gap v) : rightBlock xs line p = false ↔ xs (gapRight v p) ≤ line := by
    constructor
    · intro left
      exact (separator.separated p).resolve_right (of_decide_eq_false left)
    · intro bound
      exact decide_eq_false ((ord.gaps p).trans_le bound).not_ge
  let side (p : Gap v) := rightBlock xs line p ^^ backward
  have sideEq (p : Gap v) : side p = false ↔ rightBlock xs line p = backward := by
    cases backward <;> cases dir : rightBlock xs line p <;> simp [side, dir]
  have sideNe {p q : Gap v} : side p ≠ side q ↔ rightBlock xs line p ≠ rightBlock xs line q := by
    cases backward <;> cases hp : rightBlock xs line p <;> cases hq : rightBlock xs line q <;>
      simp [side, hp, hq]
  have leftSide : side added.castSucc = false := by
    rw [sideEq, before]
    cases backward
    · exact (leftOf _).mpr (by rw [(show _ ∧ _ from terminalBounds).2])
    · exact decide_eq_true ((show _ ∧ _ from terminalBounds).1.ge)
  have rightSide : side added.succ = true := by
    rw [after]
    cases backward
    · have physical : rightBlock xs line (Fin.last v.length) = true := decide_eq_true
        (show xs (gapLeft v (Fin.last v.length)) = line from ghostBound).ge
      simp [side, physical]
    · have physical : rightBlock xs line (Fin.last v.length) = false :=
        (leftOf _).mpr (show xs (gapRight v (Fin.last v.length)) = line from ghostBound).le
      simp [side, physical]
  have crossing : joinsBlocks (rightBlock xs line) added :=
    sideNe.mp (by rw [leftSide, rightSide]; decide)
  have addRay := separator.joinsBlocks_iff.mp crossing
  have size : drawingSize v = drawingSize w + 4 := by
    simp only [drawingSize, v, List.length_append, List.length_singleton, List.countP_append,
      List.countP_cons, ray, ↓reduceIte, List.countP_nil, Nat.zero_add]
    omega
  obtain ⟨chosen, drawingOrder, contains, separated⟩ :=
    exists_separated_layout_of_ray_separator_with_budget separator (Finset.card_pos.mp (by omega))
      ord injective (fun {_ _} => stations) checked (fun u le => smaller u (by
        change drawingSize u + 3 * (raysAt xs line).card ≤ drawingSize v + 1 at le
        rw [size] at le
        omega))
  obtain ⟨phase, augmented, nested, separated⟩ : ∃ (phase : Bool) (augmented : TunnelWallOrder phase v.get),
      RespectsTunnelNesting augmented xs hs ∧ ∀ (p q : Gap v), side p = false → side q = true →
        BelowTunnel (wallInterval augmented.wallRank p) (wallInterval augmented.wallRank q) := by
    cases backward
    · exact ⟨chosen, drawingOrder, contains, fun p q lo hi => separated p q
        (by simpa [side] using lo) (by simpa [side] using hi)⟩
    · refine ⟨!chosen, drawingOrder.flip, fun p q lo ov =>
        (drawingOrder.inside_flip_iff p q).mpr (contains p q lo ov), ?_⟩
      intro p q lo hi
      have prev := separated q p (by simpa [side] using hi) (by simpa [side] using lo)
      change (drawingOrder.wallRank (true, q)).val < (drawingOrder.wallRank (false, p)).val at prev
      change (drawingOrder.wallRank (false, p)).rev.val < (drawingOrder.wallRank (true, q)).rev.val
      exact Fin.rev_lt_rev.mpr prev
  let right (p : Gap w) := side (interval.gap p)
  have gLeft : right g = false := by
    change side (interval.gap g) = false
    rwa [← before]
  let suborder := interval.restrictPartialWallOrder (PartialWallOrder.restrict augmented interval.columns)
  obtain ⟨baseOrder, cmp⟩ := suborder.complete (fun p => Finset.mem_univ p)
  have initial : tunnelPhase phase v.get (interval.gap 0) = phase := by
    have zero : interval.gap 0 = 0 := Fin.ext (by simp [JunctionInterval.gap, start])
    rw [zero, tunnelPhase_zero]
  have pref : ∃ baseOrder : TunnelWallOrder phase w.get,
      ∀ p q : Wall w.length, baseOrder.wallRank p < baseOrder.wallRank q ↔
        augmented.wallRank (interval.wall p) < augmented.wallRank (interval.wall q) := by
    have result : ∃ baseOrder : TunnelWallOrder (tunnelPhase phase v.get (interval.gap 0))
        (interval.letters v.get),
        ∀ p q : Wall w.length, baseOrder.wallRank p < baseOrder.wallRank q ↔
          augmented.wallRank (interval.wall p) < augmented.wallRank (interval.wall q) :=
      ⟨baseOrder, fun _ _ => cmp (Finset.mem_univ _) (Finset.mem_univ _)⟩
    rwa [initial, letters] at result
  obtain ⟨baseOrder, compare⟩ := pref
  have less {p q : Wall v.length} (lo : side p.2 = false)
      (hi : side q.2 = true) :
      augmented.wallRank p < augmented.wallRank q := by
    have gap := separated p.2 q.2 lo hi
    have pOrd := augmented.ordered p.2
    have qOrd := augmented.ordered q.2
    rcases p with ⟨a,p⟩
    rcases q with ⟨b,q⟩
    cases a <;> cases b
    all_goals
      change (augmented.wallRank (true, p)).val < (augmented.wallRank (false, q)).val at gap
      simp only [Fin.lt_def] at pOrd qOrd ⊢
      omega
  have place (j : Fin w.length) (cross : right j.castSucc ≠ right j.succ) :
      j.val % 2 = w.length % 2 ∧
        ∀ p : Wall w.length, (p.2 = j.castSucc ∨ p.2 = j.succ) → right p.2 = false →
          baseOrder.wallRank p < baseOrder.wallRank (true, g) := by
    let k := interval.junction j
    have cut : joinsBlocks (rightBlock xs line) k := by
      apply sideNe.mp
      rw [← interval.gap_castSucc, ← interval.gap_succ]
      exact cross
    obtain ⟨kRay, kLine⟩ := separator.joinsBlocks_iff.mp cut
    have parity := (RayStationStack.aligned_agree ord injective (fun {_ _} => stations) checked
      kRay addRay.1 (kLine.trans addRay.2.symm)).2
    have page : j.val % 2 = w.length % 2 := by simpa [k, JunctionInterval.junction, start, added] using parity
    refine ⟨page, ?_⟩
    intro p incident onLeft
    have which : interval.gap p.2 = leftTunnelColumn v k ∨ interval.gap p.2 = rightTunnelColumn v k := by
      refine incident.elim (fun eq => ?_) (fun eq => ?_)
      · rw [eq, interval.gap_castSucc]
        change k.castSucc = _ ∨ k.castSucc = _
        cases dir : goingRight v k.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir]
      · rw [eq, interval.gap_succ]
        change k.succ = _ ∨ k.succ = _
        cases dir : goingRight v k.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir]
    have sideOf := (sideEq _).mp onLeft
    obtain ⟨leftBlock, rightBlock⟩ := separator.geometric_blocks cut
    obtain ⟨leftEnd, rightStart⟩ := adjacent_ray_gaps k kRay
    have overlap : GapOverlap xs (interval.gap p.2) (interval.gap g) := by
      cases backward
      · have edge : xs (gapRight v (interval.gap p.2)) = line := by
          rw [which.resolve_right (by intro eq; rw [eq, rightBlock] at sideOf; contradiction), leftEnd, kLine]
        have terminal := (show _ ∧ _ from terminalBounds).2
        exact ⟨((ord.gaps _).trans_eq edge).trans_eq terminal.symm,
          ((ord.gaps _).trans_eq terminal).trans_eq edge.symm⟩
      · have edge : xs (gapLeft v (interval.gap p.2)) = line := by
          rw [which.resolve_left (by intro eq; rw [eq, leftBlock] at sideOf; contradiction), rightStart, kLine]
        have terminal := (show _ ∧ _ from terminalBounds).1
        exact ⟨edge.trans_lt (terminal.symm.trans_lt (ord.gaps _)),
          terminal.trans_lt (edge.symm.trans_lt (ord.gaps _))⟩
    have notRoot : p.2 ≠ g := by
      intro eq
      have index := congrArg Fin.val (incident.resolve_left (fun atLeft => j.isLt.ne
        (congrArg Fin.val (atLeft.symm.trans eq))))
      have len : j.val + 1 = w.length := index.symm.trans (congrArg Fin.val eq)
      omega
    have lower : hs (gapRun v (interval.gap p.2)) < hs (gapRun v (interval.gap g)) := by
      rw [levels, levels]
      exact highest _ notRoot
    have inside := nested _ _ lower overlap
    apply (compare p (true, g)).mpr
    rcases p with ⟨a, p⟩
    cases a
    · have ordered := augmented.ordered (interval.gap p)
      exact ordered.trans inside.2
    · exact inside.2
  have free (j : Fin w.length) (page : j.val % 2 = w.length % 2)
      (left₁ : right j.castSucc = false) (left₂ : right j.succ = false) (a : Bool) :
      let e := link w.get j a
      ¬ BetweenWalls (baseOrder.wallRank e.1).val (baseOrder.wallRank e.2).val
        (baseOrder.wallRank (true, g)).val := by
    let k := interval.junction j
    let e := link v.get k a
    have face : k.val % 2 = added.val % 2 := by
      simpa [k, JunctionInterval.junction, start, added] using page
    have ne : k ≠ added := by
      intro eq
      have val := congrArg Fin.val eq
      exact j.isLt.ne (by simpa [k, JunctionInterval.junction, start, added] using val)
    have leftE₁ : side e.1.2 = false := by
      change side k.castSucc = false
      rw [← interval.gap_castSucc]
      exact left₁
    have leftE₂ : side e.2.2 = false := by
      change side k.succ = false
      rw [← interval.gap_succ]
      exact left₂
    let p : Wall v.length := (true ^^ (v.get added).switchWalls, added.succ)
    have bound₁ := less (p := e.1) (q := p) leftE₁ rightSide
    have bound₂ := less (p := e.2) (q := p) leftE₂ rightSide
    have rightFree : ¬ BetweenWalls (augmented.wallRank e.1).val (augmented.wallRank e.2).val
        (augmented.wallRank p).val := by
      unfold BetweenWalls
      change (augmented.wallRank e.1).val < (augmented.wallRank p).val at bound₁
      change (augmented.wallRank e.2).val < (augmented.wallRank p).val at bound₂
      omega
    have atOld : ¬ BetweenWalls (augmented.wallRank e.1).val (augmented.wallRank e.2).val
        (augmented.wallRank (true, added.castSucc)).val :=
      fun hit => rightFree ((augmented.link_endpoints_between_iff ne face a true).mp hit)
    have linkMap (a : Bool) : link v.get k a = Prod.map interval.wall interval.wall (link w.get j a) := by
      have kind : v.get k = w.get j := congrFun letters j
      unfold link
      rw [kind]
      simp [JunctionInterval.wall, k, interval.gap_castSucc, interval.gap_succ]
    rw [show e = _ from linkMap a, before] at atOld
    simp only [Prod.map_fst, Prod.map_snd] at atOld
    change ¬ BetweenWalls (augmented.wallRank (interval.wall (link w.get j a).1)).val
      (augmented.wallRank (interval.wall (link w.get j a).2)).val
      (augmented.wallRank (interval.wall (true, g))).val at atOld
    simpa only [BetweenWalls, ← Fin.lt_def, compare] using atOld
  obtain ⟨out, keeps, inside⟩ := baseOrder.exists_move_block_inside_terminal right gLeft
    (fun p q lp hq => (compare p q).mpr (less lp hq)) place free
  have result : RespectsTunnelNesting out x h := by
    intro p q low overlap
    have different : p ≠ q := fun eq => (lt_irrefl _) (eq ▸ low)
    have pOld : p ≠ g := by
      intro eq
      have compare := highest q (fun same => different (eq.trans same.symm))
      rw [eq] at low
      exact compare.not_gt low
    by_cases qRoot : q = g
    · subst q
      cases pSide : right p
      · have nearBlock := (sideEq _).mp pSide
        have stillOverlaps : GapOverlap xs (interval.gap p) (interval.gap g) := by
          have ⟨lo, hi⟩ := bounds p pOld
          cases backward
          · have ⟨left, right⟩ := show _ ∧ _ from terminalBounds
            have atCut := (leftOf _).mp nearBlock
            exact ⟨((ord.gaps _).trans_le atCut).trans_eq right.symm, by rw [left, hi]; exact overlap.2⟩
          · have ⟨left, right⟩ := show _ ∧ _ from terminalBounds
            have atCut := of_decide_eq_true nearBlock
            exact ⟨by rw [lo, right]; exact overlap.1,
              left.trans_lt (atCut.trans_lt (ord.gaps _))⟩
        have original := nested (interval.gap p) (interval.gap g) (by rwa [levels, levels]) stillOverlaps
        have sameSide := pSide.trans gLeft.symm
        refine ⟨(keeps (false, g) (false, p) sameSide.symm).mpr ((compare _ _).mpr original.1),
          (keeps (true, p) (true, g) sameSide).mpr ((compare _ _).mpr original.2)⟩
      · exact inside p pSide
    · have together : GapOverlap xs (interval.gap p) (interval.gap q) := by
        rw [GapOverlap, (bounds p pOld).1, (bounds p pOld).2, (bounds q qRoot).1, (bounds q qRoot).2]
        exact overlap
      have sameSide : right p = right q := by
        change side (interval.gap p) = side (interval.gap q)
        unfold side
        rw [separator.same_block_of_overlap together]
      have original := nested (interval.gap p) (interval.gap q) (by rwa [levels, levels]) together
      exact ⟨(keeps (false, q) (false, p) sameSide.symm).mpr ((compare _ _).mpr original.1),
        (keeps (true, p) (true, q) sameSide).mpr ((compare _ _).mpr original.2)⟩
  by_cases same : first = phase
  · exact same.symm ▸ ⟨out, result⟩
  · have flip : first = !phase := by cases first <;> cases phase <;> simp at same ⊢
    exact flip.symm ▸ ⟨out.flip, fun p q low overlap => (out.inside_flip_iff p q).mpr (result p q low overlap)⟩

end MapFolding.ComponentAssembly
