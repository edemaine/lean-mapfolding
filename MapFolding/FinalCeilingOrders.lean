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
private theorem indexed_final_mark_geometry {w : List Junction} {label : Junction}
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
private theorem exists_layout_of_augmented_final_separator {w : List Junction} {label : Junction}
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

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

private theorem gap_endpoint_extrema {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    min (x p.castSucc) (x p.succ) = x (gapLeft w p) ∧ max (x p.castSucc) (x p.succ) = x (gapRight w p) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · exact ⟨min_eq_left width.le, max_eq_right width.le⟩

theorem unmarked_gap_run_endpoints {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (unmarked : (gapSegment order injective g).run.marks = []) :
    let roof := gapSegment order injective g
    (roof.left = roof.run.left ∧ roof.right = roof.run.right) ∧
      roof.traversalEndpoints = (roof.run.start, roof.run.finish) ∧
      roof.traversalEndpoints = (x g.castSucc, x g.succ) := by
  let roof := gapSegment order injective g
  have roofUnmarked : roof.run.marks = [] := unmarked
  have roofBounds : roof.left = roof.run.left ∧ roof.right = roof.run.right := by
    have segments : roof.run.segments = [(roof.run.left, roof.run.right)] := by
      cases dir : roof.run.forward
      · have le : roof.run.finish ≤ roof.run.start := Nat.le_of_not_gt (of_decide_eq_false dir)
        simp [Run.segments, dir, Run.points, roofUnmarked, Run.left, Run.right,
          min_eq_right le, max_eq_left le]
      · have le : roof.run.start ≤ roof.run.finish := (of_decide_eq_true dir : roof.run.start < roof.run.finish).le
        simp [Run.segments, dir, Run.points, roofUnmarked, Run.left, Run.right,
          min_eq_left le, max_eq_right le]
    exact Prod.mk.inj (List.mem_singleton.mp (segments ▸ roof.segmentMem))
  have roofEnds := gapSegment_traversalEndpoints order injective checked g
  have traversal : roof.traversalEndpoints = (roof.run.start, roof.run.finish) := by
    cases dir : roof.run.forward
    · have le : roof.run.finish ≤ roof.run.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simp [traversalEndpoints, dir, roofBounds.1, roofBounds.2, Run.left, Run.right,
        min_eq_right le, max_eq_left le]
    · have le : roof.run.start ≤ roof.run.finish := (of_decide_eq_true dir : roof.run.start < roof.run.finish).le
      simp [traversalEndpoints, dir, roofBounds.1, roofBounds.2, Run.left, Run.right,
        min_eq_left le, max_eq_right le]
  exact ⟨roofBounds, traversal, roofEnds⟩

/-- The run of an unmarked final gap is the last run in traversal order. -/
theorem final_run_of_unmarked_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = []) :
    ∃ (past : List Run) (last : Run), drawWord x h = past ++ [last] ∧
      (gapSegment order injective (Fin.last w.length)).run = last := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  let runs := drawWord x h
  have nonempty : runs ≠ [] := fun nil => by rw [show drawWord x h = [] from nil] at checked; contradiction
  let last := runs.getLast nonempty
  let past := runs.dropLast
  have drawn : drawWord x h = past ++ [last] := (List.dropLast_append_getLast nonempty).symm
  have lastFinish : last.finish = x g.succ := by
    have data := congrArg (fun s : List Nat => s.getLast?) (drawWord_stations x h)
    have ends : g.succ = Fin.last (w.length + 1) := Fin.ext rfl
    simp only [drawn, stationAbscissas, List.map_append, List.map_cons, List.map_nil, stationIndices,
      ← List.cons_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at data
    simpa only [ends] using data
  obtain ⟨_, traversal, roofEnds⟩ := unmarked_gap_run_endpoints order injective checked unmarked
  have atLast : roof.run = last := by
    have finishEq : roof.run.finish = last.finish := by
      exact (congrArg Prod.snd (traversal.symm.trans roofEnds)).trans lastFinish.symm
    have distinct := (RunConnections.of_check checked).stations.sublist
      (List.sublist_append_right _ _)
    exact List.inj_on_of_nodup_map distinct roof.runMem (List.getLast_mem nonempty) finishEq
  exact ⟨past, last, drawn, atLast⟩

/-- Identify the unmarked maximum at the final traversal index with the last run. -/
private theorem final_run_of_unmarked_highest_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = []) :
    ∃ (past : List Run) (last : Run), drawWord x h = past ++ [last] ∧
      (gapSegment order injective (Fin.last w.length)).run = last ∧
      ∀ s ∈ past, s.height < last.height := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast⟩ := final_run_of_unmarked_gap order injective checked unmarked
  have lastHighest (s : Run) (sm : s ∈ past) : s.height < last.height := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    obtain ⟨p, atHeight, _, _⟩ := drawWord_run_span_of_gaps order.gaps mem
    have distinct := (RunConditions.of_check checked).heights
    have different : s ≠ last := by
      intro eq
      rw [drawn, List.map_append, List.nodup_append] at distinct
      exact distinct.2.2 s.height (List.mem_map_of_mem sm) last.height (by simp) (congrArg Run.height eq)
    have ne : p ≠ g := by
      rintro rfl
      exact different (drawWord_run_eq_of_height injective mem (atLast ▸ roof.runMem)
        (atHeight.trans ((gapSegment_height order injective g).symm.trans (congrArg Run.height atLast))))
    rw [atHeight, ← atLast, gapSegment_height]
    exact highest p ne
  exact ⟨past, last, drawn, atLast, lastHighest⟩

/-- The final run has room for its free endpoint on either side of the drawing. -/
private theorem exists_layout_of_final_gap_with_visible_ray_of_positive_coordinates {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (positive : ∀ p, 0 < x p)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast, lastHighest⟩ :=
    final_run_of_unmarked_highest_gap order injective checked highest unmarked
  obtain ⟨roofBounds, traversal, roofEnds⟩ :=
    unmarked_gap_run_endpoints order injective checked unmarked
  let rays := Finset.univ.filter (fun j => VisibleToGap x h j g)
  have present : rays.Nonempty := by
    obtain ⟨j, sees⟩ := visible
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sees⟩⟩
  have margin (s : Run) (sm : s ∈ past) : 0 < s.left := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    obtain ⟨p, _, left, _⟩ := drawWord_run_span_of_gaps order.gaps mem
    exact left ▸ positive _
  obtain ⟨j, member, extremal⟩ : ∃ j ∈ rays, ∀ k ∈ rays, if last.forward then
      x (markerPoint j) ≤ x (markerPoint k) else x (markerPoint k) ≤ x (markerPoint j) := by
    cases dir : last.forward
    · simpa only [dir, Bool.false_eq_true, ↓reduceIte] using
        Finset.exists_max_image rays (fun j => x (markerPoint j)) present
    · simpa only [dir, ↓reduceIte] using
        Finset.exists_min_image rays (fun j => x (markerPoint j)) present
  let line := x (markerPoint j)
  have sees : VisibleToGap x h j g := (Finset.mem_filter.mp member).2
  obtain ⟨finish, color, outward, _, valid, separate, reads⟩ :=
    CoveredCeilingChain.exists_separator_at_first_visible_ray_of_final_gap checked sees
      drawn atLast lastHighest (atLast ▸ unmarked) (fun _ => margin)
      (fun k sees => extremal k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sees⟩))
  let label := if color = .north then Junction.north else Junction.south
  let v := w ++ [label]
  let updated : Run := {last with finish, marks := [(line, color)]}
  let augmented := past ++ [updated]
  have valid' : check augmented = true := valid
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid'
  have readWord : word augmented = v := reads
  generalize word augmented = u at xs hs ord inj stations drawing readWord
  subst u
  let interval : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  have letters : interval.letters v.get = w.get := by
    funext j
    simpa only [v, JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction, interval,
      List.get_eq_getElem, Nat.zero_add] using (List.getElem_append_left (as := w) (bs := [label]) j.isLt)
  have data := indexed_final_mark_geometry (label := label) order ord drawn (atLast ▸ unmarked) drawing
  have sep : DiagramSeparator xs line := by
    refine ⟨ord.gaps, fun p => ?_⟩
    let s := gapSegment ord inj p
    have member : s.run ∈ augmented :=
      (congrArg (fun runs => s.run ∈ runs) drawing).mp s.runMem
    have outside := separate s.run member s.left s.right s.segmentMem
    have lo : s.left = xs (gapLeft v p) := rfl
    have hi : s.right = xs (gapRight v p) := rfl
    rw [lo, hi] at outside
    change ¬ (xs (gapLeft v p) < line ∧ line < xs (gapRight v p)) at outside
    omega
  let extra : Fin v.length := ⟨w.length, by simp [v]⟩
  let retained := interval.junction j
  have retainedRay : (v.get retained).switchWalls = true := by
    change ((interval.letters v.get) j).switchWalls = true
    rw [letters]
    exact sees.1
  have atLine : xs (markerPoint retained) = line := by
    have eq : (interval.gap j.succ).castSucc = markerPoint retained := by rw [interval.gap_succ]; rfl
    rw [← eq]
    exact (data.1 j.succ).2.1
  have extraRay : (v.get extra).switchWalls = true := by
    have eq : v.get extra = label := by simp [v, extra, List.get_eq_getElem, List.getElem_append_right]
    rw [eq]
    dsimp [label]
    split <;> rfl
  have extraLine : xs (markerPoint extra) = line := by
    rw [show markerPoint extra = (Fin.last v.length).castSucc from Fin.ext (by simp [markerPoint, extra, v])]
    exact data.2.1
  have rays : 2 ≤ (raysAt xs line).card := by
    have one := mem_raysAt.mpr ⟨retainedRay, atLine⟩
    have two := mem_raysAt.mpr ⟨extraRay, extraLine⟩
    have distinct : retained ≠ extra := by
      intro eq
      have index := congrArg Fin.val eq
      exact j.isLt.ne (by simpa [retained, extra, interval, JunctionInterval.junction] using index)
    calc
      2 = ({retained, extra} : Finset (Fin v.length)).card := by simp [distinct]
      _ ≤ (raysAt xs line).card := Finset.card_le_card (by
        intro i member
        rcases Finset.mem_insert.mp member with rfl | rest
        · exact one
        · obtain rfl := Finset.mem_singleton.mp rest
          exact two)
  have originalBounds (p : Gap w) (other : p ≠ g) :
      xs (gapLeft v (interval.gap p)) = x (gapLeft w p) ∧
      xs (gapRight v (interval.gap p)) = x (gapRight w p) := by
    obtain ⟨oldLeft, oldRight⟩ := gap_endpoint_extrema order p
    obtain ⟨newLeft, newRight⟩ := gap_endpoint_extrema ord (interval.gap p)
    obtain ⟨_, left, right⟩ := data.1 p
    rw [ite_eq_right other] at right
    rw [← oldLeft, ← oldRight, ← newLeft, ← newRight, left, right]
    exact ⟨rfl, rfl⟩
  let backward := !last.forward
  have terminalBounds : if backward then
      xs (gapLeft v (interval.gap g)) = line ∧ xs (gapRight v (interval.gap g)) = x (gapRight w g)
      else xs (gapLeft v (interval.gap g)) = x (gapLeft w g) ∧ xs (gapRight v (interval.gap g)) = line := by
    obtain ⟨newLeft, newRight⟩ := gap_endpoint_extrema ord (interval.gap g)
    have oldStarts : x g.castSucc = last.start :=
      (congrArg Prod.fst (traversal.symm.trans roofEnds)).symm.trans (congrArg Run.start atLast)
    obtain ⟨_, a, b⟩ := data.1 g
    rw [ite_eq_left rfl] at b
    rw [← newLeft, ← newRight, a, b]
    have lo := sees.2.1.1
    change x (gapLeft w g) < line at lo
    have hi := sees.2.1.2
    change line < x (gapRight w g) at hi
    cases dir : last.forward
    · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have oldRight : x (gapRight w g) = last.start := roofBounds.2.trans (by
        rw [atLast, Run.right, max_eq_left le])
      rw [oldRight, ← oldStarts] at hi ⊢
      simp [backward, dir, min_eq_right hi.le, max_eq_left hi.le]
    · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
      have oldLeft : x (gapLeft w g) = last.start := roofBounds.1.trans (by
        rw [atLast, Run.left, min_eq_left le])
      rw [oldLeft, ← oldStarts] at lo ⊢
      simp [backward, dir, min_eq_left lo.le, max_eq_right lo.le]
  have ghostBound : if backward then xs (gapRight v (Fin.last v.length)) = line
      else xs (gapLeft v (Fin.last v.length)) = line := by
    have ⟨left, right⟩ := gap_endpoint_extrema ord (Fin.last v.length)
    have lo := sees.2.1.1
    change x (gapLeft w g) < line at lo
    have hi := sees.2.1.2
    change line < x (gapRight w g) at hi
    cases dir : last.forward
    · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have oldLeft : x (gapLeft w g) = last.finish := roofBounds.1.trans (by
        rw [atLast, Run.left, min_eq_right le])
      rw [oldLeft] at lo
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at outward
      simp only [backward, dir, Bool.not_false, ↓reduceIte]
      rw [← right, data.2.1, data.2.2, max_eq_left (outward.trans_lt lo).le]
    · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
      have oldRight : x (gapRight w g) = last.finish := roofBounds.2.trans (by
        rw [atLast, Run.right, max_eq_right le])
      rw [oldRight] at hi
      simp only [dir, ↓reduceIte] at outward
      simp only [backward, dir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← left, data.2.1, data.2.2, min_eq_left (hi.trans_le outward).le]
  exact exists_layout_of_augmented_final_separator first sep ord inj (fun {_ _} => stations)
    (drawing.symm ▸ valid') interval rfl letters (fun p => (data.1 p).1) originalBounds
    highest backward terminalBounds ghostBound (by dsimp [label]; split <;> rfl) rays smaller

/-- A final maximum with a visible ray has a compatible wall order by
induction on the drawing size, in either traversal direction. -/
theorem exists_layout_of_final_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let f (p : Nat) := p + 1
  let xs := f ∘ x
  have shifted := drawWord_reindex x h f id
  have coord : CoordinateOrder (drawWord x h) f id :=
    ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => Iff.rfl⟩
  have ord : WordDrawingOrder xs h := ⟨fun p => Nat.add_lt_add_right (order.gaps p) 1, order.east, order.west⟩
  have valid : check (drawWord xs h) = true := shifted ▸ (coord.check_reindex.trans checked)
  have sees : ∃ j, VisibleToGap xs h j (Fin.last w.length) := by
    simpa [VisibleToGap, InGap, xs, f] using visible
  have noMarks : (gapSegment ord injective (Fin.last w.length)).run.marks = [] := by
    let old := gapSegment order injective (Fin.last w.length)
    let new := gapSegment ord injective (Fin.last w.length)
    have mem : old.run.reindex f id ∈ drawWord xs h :=
      shifted.symm ▸ List.mem_map_of_mem old.runMem
    have eq : new.run = old.run.reindex f id := drawWord_run_eq_of_height injective new.runMem mem (by
      change new.run.height = old.run.height
      rw [gapSegment_height, gapSegment_height])
    change new.run.marks = []
    rw [eq]
    simp [Run.reindex, show old.run.marks = [] from unmarked]
  obtain ⟨layout, nested⟩ := exists_layout_of_final_gap_with_visible_ray_of_positive_coordinates
    ord injective valid sees highest noMarks (by intro p; simp [xs, f]) smaller first
  exact ⟨layout, fun p q low overlap => nested p q low (by simpa [GapOverlap, xs, f] using overlap)⟩

/-- The rightward specialization of the final-gap construction. -/
theorem exists_layout_of_forward_final_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (_forward : (gapSegment order injective (Fin.last w.length)).run.forward = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_with_visible_ray order injective checked visible highest unmarked smaller first

/-- A run blocks a ray precisely when one of its closed gaps does. -/
private theorem blocks_iff_gap_blocks {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {p lo hi : Nat} :
    (∃ k : Gap w, lo < h (gapRun w k) ∧ h (gapRun w k) < hi ∧
      x (runLeftPoint k).val ≤ p ∧ p ≤ x (runRightPoint k).val) ↔
    (∃ k : Gap w, lo < h (gapRun w k) ∧ h (gapRun w k) < hi ∧
      x (gapLeft w k) ≤ p ∧ p ≤ x (gapRight w k)) := by
  constructor
  · rintro ⟨k, lower, higher, left, right⟩
    obtain ⟨r, mem, atHeight, atLeft, atRight⟩ :=
      drawWord_run_of_gap_of_order order.gaps injective k
    rw [← atLeft] at left
    rw [← atRight] at right
    have sOrdered := (drawWord_localGeometry_of_order order).2.1 r mem
    have wide : r.left < r.right := by
      have ne := r.start_ne_finish sOrdered
      unfold Run.left Run.right
      omega
    have existsSegment : ∃ a b, (a,b) ∈ r.segments ∧ a ≤ p ∧ p ≤ b := by
      rcases right.lt_or_eq with short | atEnd
      · obtain ⟨a, b, segment, lb, ub⟩ := r.segment_covering_unit left short
        exact ⟨a, b, segment, lb, ub.le⟩
      · obtain ⟨a, b, segment, lb, ub⟩ := r.segment_covering_unit
          (x := r.right - 1) (by omega) (by omega)
        exact ⟨a, b, segment, by omega, by omega⟩
    obtain ⟨a, b, segment, lb, ub⟩ := existsSegment
    obtain ⟨j, same, aEq, bEq⟩ := gap_of_segment order injective mem segment
    have height := same.symm.trans atHeight
    exact ⟨j, height.symm ▸ lower, height.symm ▸ higher, aEq ▸ lb, bEq ▸ ub⟩
  · rintro ⟨k, lower, higher, left, right⟩
    obtain ⟨lb, ub⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps k
    exact ⟨k, lower, higher, lb.trans left, right.trans ub⟩

/-- In a connected drawing, the unique highest index belongs to an unmarked run. -/
private theorem unmarked_of_connected_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w}
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) :
    (gapSegment order injective g).run.marks = [] := by
  let r := gapSegment order injective g
  have allUnder (p : Segment (drawWord x h)) : p.Within r := by
    obtain ⟨k, rfl⟩ := (gapSegment_bijective order injective).surjective p
    exact within k
  have single : Subsingleton (TopComponent (drawWord x h)) :=
    ⟨fun a b => Subtype.ext ((a.property _ (allUnder a.val)).trans (b.property _ (allUnder b.val)).symm)⟩
  obtain ⟨t, marks, _, strict⟩ := exists_highest_gap checked single
  have same : r = t := by
    by_contra ne
    have low := strict r ne
    obtain ⟨k, rfl⟩ := (gapSegment_bijective order injective).surjective t
    have high := highest k (fun eq => ne (by rw [eq]))
    change (gapSegment order injective g).height < (gapSegment order injective k).height at low
    rw [Segment.height, Segment.height, gapSegment_height, gapSegment_height] at low
    exact low.not_gt high
  change r.run.marks = []
  rw [same]
  exact marks

/-- The initial maximum is handled by the final-gap proof after
reversing the traversal. -/
theorem exists_layout_of_initial_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _,
    idx, pointData, geometry⟩ := exists_indexed_reversal_geometry order injective checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let g := Fin.last v.length
  have root : e 0 = g := Fin.ext (by rw [idx]; simp [g, length])
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (geometry p).1
  have topHeight (p : Gap v) (ne : p ≠ g) : hs (gapRun v p) < hs (gapRun v g) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root, level, level]
    exact highest q (fun equal => ne (equal ▸ root))
  have preserves := (reversed_gap_span_parity (0 : Gap w) e points bound mirror pointData geometry).2.2.2.2
  have unmarked := unmarked_of_connected_highest ord inj valid topHeight (by
    intro p
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root]
    exact (preserves q 0).2.mpr (within q))
  obtain ⟨j, ray, inside, lower, clear⟩ := visible
  let r := reverseIndex length j
  have marker : markerPoint r = points (markerPoint j) := by
    apply Fin.ext
    simp only [r, reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
      Fin.val_cast, Fin.val_rev, markerPoint, Fin.val_castSucc, Fin.val_succ, (pointData _).1]
    have := j.isLt
    omega
  have coord := (pointData (markerPoint j)).2
  rw [← marker] at coord
  have markerBound : x (markerPoint j) ≤ bound := inside.2.le.trans (geometry 0).2.2.1
  have starts : r.castSucc = e j.succ := Fin.ext (by
    simp only [r, reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast,
      Fin.val_castSucc, Fin.val_rev, idx, Fin.val_succ])
  have newRay : (v.get r).switchWalls = true := by
    have rv : w.length - 1 - r.val = j.val := by
      rw [reverseIndex_val]
      have := j.isLt
      omega
    have letter : v[r.val] = w[j.val].reverseTurn := by
      rw [List.getElem_of_eq (show v = reverseWord w from read)]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      congr 1
      exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using rv))
    exact (congrArg Junction.switchWalls letter).trans (Junction.switchWalls_reverseTurn _ |>.trans ray)
  have rayLevel : hs (gapRun v r.castSucc) = h (gapRun w j.castSucc) := by
    rw [starts, level, ray_same_run j ray]
  have newVisible : VisibleToGap xs hs r g := by
    refine ⟨newRay, ?_, ?_, ?_⟩
    · exact root ▸ (inGap_iff_of_reversal_geometry order injective ord inj e bound mirror geometry
        coord markerBound 0).mpr inside
    · rwa [rayLevel, ← root, level]
    · intro block
      rw [rayLevel, ← root, level] at block
      obtain ⟨p, h₁, h₂, a, b⟩ := (blocks_iff_gap_blocks ord inj).mp block
      obtain ⟨q, rfl⟩ := e.surjective p
      have edges := (geometry q).2.2.2
      have lb := (geometry q).2.1
      have ub := (geometry q).2.2.1
      change x (gapLeft w q) ≤ bound at lb
      change x (gapRight w q) ≤ bound at ub
      change (xs (gapLeft v (e q)), xs (gapRight v (e q))) =
        (if mirror then (bound - x (gapRight w q), bound - x (gapLeft w q))
          else (x (gapLeft w q), x (gapRight w q))) at edges
      change xs (gapLeft v (e q)) ≤ xs (markerPoint r) at a
      change xs (markerPoint r) ≤ xs (gapRight v (e q)) at b
      rw [level] at h₁ h₂
      apply clear
      refine (blocks_iff_gap_blocks order injective).mpr ⟨q, h₁, h₂, ?_, ?_⟩ <;>
        cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at edges coord <;> omega
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nesting⟩ := exists_layout_of_final_gap_with_visible_ray ord inj valid ⟨r, newVisible⟩
    topHeight unmarked (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e idx level
    (fun a b ov => (preserves a b).1.mpr ov) layout nesting first

/-- Select the tunnel before or after a ray in traversal order. -/
def rayEnd {n : Nat} (j : Fin n) (after : Bool) : Fin (n + 1) :=
  if after then j.succ else j.castSucc

/-- Whether the selected tunnel of a ray is below the other tunnel. -/
def rayEndBelow {n : Nat} (first : Bool) (tags : Fin n → Junction) (j : Fin n) (after : Bool) : Bool :=
  (tunnelPhase first tags j.castSucc ^^ (tags j == .south)) == after

private theorem tunnelPhase_xor_first {n : Nat} (a b : Bool) (tags : Fin n → Junction) (i : Fin (n + 1)) :
    tunnelPhase (a ^^ b) tags i = (a ^^ tunnelPhase b tags i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [tunnelPhase_succ, tunnelPhase_succ, ih, Bool.xor_assoc]

/-- Two rays place the selected tunnel of the first on the opposite side of
the second ray from the port. If that tunnel is the far one, both tunnels
of the first ray are separated from the port. -/
def RaySideExposure {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (port : Gap w) (k : Fin w.length) : Prop :=
  ∃ (j : Fin w.length) (far host : Bool),
    (w.get k).switchWalls = true ∧ (w.get j).switchWalls = true ∧
    (∀ first, rayEndBelow first w.get k far = !rayEndBelow first w.get j host) ∧
    (∃ (q : Gap w) (endSide : Bool), Rising x h (rayEnd j endSide) q) ∧
    (rayEnd k far = rayEnd j host ∨ Rising x h (rayEnd k far) (rayEnd j host)) ∧
    (port = rayEnd j (!host) ∨ Rising x h port (rayEnd j (!host)))

private theorem ray_end_comparison {n : Nat} {first : Bool} {tags : Fin n → Junction}
    {j : Fin n} (ray : (tags j).switchWalls = true)
    (interval : Fin (n + 1) → Nat × Nat) (endSide : Bool)
    (step : TunnelStep (tags j) (tunnelPhase first tags j.castSucc) (interval j.castSucc) (interval j.succ)) :
    if rayEndBelow first tags j endSide then
      BelowTunnel (interval (rayEnd j endSide)) (interval (rayEnd j (!endSide)))
    else BelowTunnel (interval (rayEnd j (!endSide))) (interval (rayEnd j endSide)) := by
  cases kind : tags j <;> cases phase : tunnelPhase first tags j.castSucc <;> cases endSide <;>
    simp_all [Junction.switchWalls, rayEndBelow, rayEnd, TunnelStep]

/-- Regions on opposite sides of the second ray keep both endpoints
of each first-ray link away from the port. -/
theorem ray_side_exposes_link {n : Nat} {first : Bool} {tags : Fin n → Junction}
    {k j : Fin n} {far host : Bool} {port : Fin (n + 1)} (coord : Wall n → Nat)
    (portOrdered : coord (false,port) < coord (true,port))
    (kOrdered : ∀ i, coord (false,rayEnd k i) < coord (true,rayEnd k i))
    (rayK : (tags k).switchWalls = true) (rayJ : (tags j).switchWalls = true)
    (kStep : TunnelStep (tags k) (tunnelPhase first tags k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ))
    (jStep : TunnelStep (tags j) (tunnelPhase first tags j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (opposite : rayEndBelow first tags k far = !rayEndBelow first tags j host)
    (insideK : rayEnd k far = rayEnd j host ∨
      InsideTunnel (coordinateInterval coord (rayEnd k far)) (coordinateInterval coord (rayEnd j host)))
    (insideP : port = rayEnd j (!host) ∨
      InsideTunnel (coordinateInterval coord port) (coordinateInterval coord (rayEnd j (!host))))
    (a b : Bool) :
    let e := link tags k b
    ¬ TunnelWallOrder.BetweenWalls (coord e.1) (coord e.2) (coord (a,port)) := by
  have kCmp := ray_end_comparison rayK (coordinateInterval coord) far kStep
  have jCmp := ray_end_comparison rayJ (coordinateInterval coord) host jStep
  have encloses (x y : Fin (n + 1)) (inside : x = y ∨
      InsideTunnel (coordinateInterval coord x) (coordinateInterval coord y)) :
      coord (false,y) ≤ coord (false,x) ∧ coord (true,x) ≤ coord (true,y) := by
    rcases inside with rfl | part
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨part.1.le, part.2.le⟩
  have kIn := encloses _ _ insideK
  have pIn := encloses _ _ insideP
  have farWide := kOrdered far
  have nearWide := kOrdered (!far)
  cases direction : rayEndBelow first tags j host <;> rw [direction] at opposite jCmp <;>
    rw [opposite] at kCmp <;> cases far <;> cases a <;> cases b <;>
    simp only [link, rayK, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, rayEnd, coordinateInterval, BelowTunnel, TunnelWallOrder.BetweenWalls] at kCmp jCmp kIn pIn farWide nearWide ⊢ <;> omega

private theorem reverse_ray_end_below {m n : Nat} (length : m = n)
    (old : Fin n → Junction) (rev : Fin m → Junction)
    (label : ∀ i, rev (reverseIndex length i) = (old i).reverseTurn)
    (first : Bool) (j : Fin n) (ray : (old j).switchWalls = true) (side : Bool) :
    rayEndBelow first rev (reverseIndex length j) (!side) =
      rayEndBelow (first ^^ tunnelPhase false old (Fin.last n)) old j side := by
  subst m
  have index (i : Fin n) : reverseIndex rfl i = i.rev := rfl
  simp only [index] at label ⊢
  have revEq : rev = fun i => (old i.rev).reverseTurn := funext fun i => by simpa using label i.rev
  let oldFirst := first ^^ tunnelPhase false old (Fin.last n)
  have endPhase : tunnelPhase oldFirst old (Fin.last n) = first := by
    have eq := tunnelPhase_xor_first oldFirst false old (Fin.last n)
    rw [Bool.xor_false] at eq
    rw [eq]
    dsimp only [oldFirst]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have phase : tunnelPhase first rev j.rev.castSucc = tunnelPhase oldFirst old j.succ := by
    rw [← endPhase, revEq, phase_reverse, Fin.rev_castSucc, Fin.rev_rev]
  rw [rayEndBelow, rayEndBelow, phase, tunnelPhase_succ, label, ray]
  cases kind : old j <;> cases val : tunnelPhase oldFirst old j.castSucc <;> cases side <;>
    simp_all [Junction.switchWalls, Junction.reverseTurn]

/-- Geometric conditions ensuring neither wall of a gap lies between
the endpoints of either junction link in a compatible layout. -/
def GapExposesLink {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (p : Gap w) (k : Fin w.length) : Prop :=
  InGap x (markerPoint k) p ∨
  (Rising x h k.castSucc p ∧ Rising x h k.succ p) ∨
  (Rising x h p k.castSucc ∧ Rising x h p k.succ) ∨ RaySideExposure x h p k

/-- The slot outside the anchor can agree with the port by avoiding a
link, staying in its turn band, sharing its ray tunnel, or wrapping its turn. -/
def GapLinkRegionAgreement {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (port anchor : Gap w) (k : Fin w.length) : Prop :=
  ((anchor ≠ k.castSucc ∧ anchor ≠ k.succ) ∧
    ((GapExposesLink x h port k ∧ GapExposesLink x h anchor k) ∨
      ((w.get k).switchWalls = true ∧ (Rising x h anchor k.castSucc ∨ Rising x h anchor k.succ)) ∨
      (Rising x h k.castSucc port ∧ Rising x h anchor k.succ) ∨
      (Rising x h k.succ port ∧ Rising x h anchor k.castSucc))) ∨
  (anchor = k.castSucc ∧ Rising x h k.succ anchor ∧ Rising x h port k.succ) ∨
  (anchor = k.succ ∧ Rising x h k.castSucc anchor ∧ Rising x h port k.castSucc)

/-- The two tunnels incident to a retained ray are disjoint. -/
theorem ray_columns_disjoint_in_partial_order {w : List Junction} {first : Bool} {cols : Finset (Gap w)}
    (old : PartialWallOrder first w.get cols) {k : Fin w.length}
    (kept : RetainedCut cols k) (ray : (w.get k).switchWalls = true) :
    BelowTunnel (coordinateInterval old.coord k.castSucc) (coordinateInterval old.coord k.succ) ∨
      BelowTunnel (coordinateInterval old.coord k.succ) (coordinateInterval old.coord k.castSucc) := by
  have step := old.step k kept
  cases kind : w.get k <;> cases phase : tunnelPhase first w.get k.castSucc <;>
    simp only [kind, Junction.switchWalls, Bool.false_eq_true] at ray <;>
    simp only [kind, phase, TunnelStep, Bool.false_eq_true, ite_false, ite_true] at step <;>
    first | exact Or.inl step | exact Or.inr step

open TunnelWallOrder in
/-- Placing a wall just outside the anchor has the same link interval
membership as the corresponding port wall when their regions agree. -/
theorem GapLinkRegionAgreement.compare_around_anchor
    {w : List Junction} {first : Bool} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {cols : Finset (Gap w)} (old : PartialWallOrder first w.get cols)
    (nest : ∀ {i j : Gap w}, Rising x h i j → j ∈ cols →
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j))
    {q p : Gap w} (qm : q ∈ cols) (pm : p ∈ cols)
    (rises : Rising x h p q)
    {k : Fin w.length} (kept : RetainedCut cols k)
    (exposed : ∀ {i : Gap w}, i ∈ cols → GapExposesLink x h i k → ∀ a b : Bool,
      let e := link w.get k b
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, i)))
    (agreement : GapLinkRegionAgreement x h p q k) (a b : Bool) :
    let e := link w.get k b
    BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
  let e := link w.get k b
  let inside (i j : Gap w) := InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j)
  have pq : inside p q := nest rises qm
  have pWide := old.ordered p pm
  have qWide := old.ordered q qm
  have leftWide := old.ordered _ kept.1
  have rightWide := old.ordered _ kept.2
  have band (swapped : Bool) (l r : Gap w)
      (ll : k.castSucc = if swapped then r else l) (rr : k.succ = if swapped then l else r)
      (lo : inside l p) (hi : inside q r) (wide : old.coord (false, l) < old.coord (true, l)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases swapped <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at lo hi pq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases swapped <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at lo hi pq sep <;> omega
  have atEnd (isLeft : Bool) (i : Gap w)
      (ll : k.castSucc = if isLeft then q else i) (rr : k.succ = if isLeft then i else q)
      (pi : inside p i) (iq : inside i q) (wide : old.coord (false, i) < old.coord (true, i)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases isLeft <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at pi iq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases isLeft <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at iq sep <;> omega
  rcases agreement with ⟨⟨neL, neR⟩, relation⟩ | ⟨atL, own, around⟩ | ⟨atR, own, around⟩
  · rcases relation with ⟨pFree, qFree⟩ | ⟨ray, host⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · have pOutside := exposed pm pFree a b
      have qOutside := exposed qm qFree a b
      have left : old.coord e.1 ≠ old.coord (a, q) := fun eq =>
        neL.symm (congrArg Prod.snd (old.distinct kept.1 qm eq))
      have right : old.coord e.2 ≠ old.coord (a, q) := fun eq =>
        neR.symm (congrArg Prod.snd (old.distinct kept.2 qm eq))
      exact (betweenOuterSlot_iff_of_ne a left right).trans (iff_of_false qOutside pOutside)
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rcases host with left | right
      · have within := nest left kept.1
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
      · have within := nest right kept.2
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
    · exact band false _ _ rfl rfl (nest lo pm) (nest hi kept.2) leftWide
    · exact band true _ _ rfl rfl (nest lo pm) (nest hi kept.1) rightWide
  · exact atEnd true _ atL.symm rfl (nest around kept.2) (nest own qm) rightWide
  · exact atEnd false _ rfl atR.symm (nest around kept.1) (nest own qm) leftWide

/-- An earlier tunnel can supply both slots for an endpoint ceiling.
It contains the attaching port and all the ceiling's required lower
tunnels, and its walls agree with the port on the turn's page. -/
def EndpointCeilingAnchor {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (turn : Fin w.length) (roof port : Gap w) : Prop :=
  ∃ q : Gap w, q ≠ roof ∧ Rising x h port q ∧
    (∀ p, p ≠ roof → GapOverlap x p roof → p = q ∨ Rising x h p q) ∧
    ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      GapLinkRegionAgreement x h port q k

/-- A ray separates two tunnels lying in its opposite incident tunnels. -/
def SeparatedByRay {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (p q : Gap w) : Prop :=
  ∃ j : Fin w.length, (w.get j).switchWalls = true ∧
    (((p = j.castSucc ∨ Rising x h p j.castSucc) ∧ (q = j.succ ∨ Rising x h q j.succ)) ∨
      ((p = j.succ ∨ Rising x h p j.succ) ∧ (q = j.castSucc ∨ Rising x h q j.castSucc)))

/-- Geometric certificates that one retained tunnel cannot be placed
inside another in an order respecting the drawing. -/
inductive GapCannotNest {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (removed : Fin w.length) : Gap w → Gap w → Prop where
  | separated {p q} : SeparatedByRay x h q p → GapCannotNest x h removed p q
  | reversedContainment {p q} : Rising x h q p → GapCannotNest x h removed p q
  | ofInside {a p q} : Rising x h a p → GapCannotNest x h removed a q → GapCannotNest x h removed p q
  | turn {p q} (j k : Fin w.length) (outer : Gap w) :
      j ≠ removed → k ≠ removed → j.val % 2 = k.val % 2 →
      (w.get j).switchWalls = false → (w.get k).switchWalls = true →
      ((j.castSucc = outer ∧ j.succ = p) ∨ (j.castSucc = p ∧ j.succ = outer)) →
      (q = k.castSucc ∨ q = k.succ) → Rising x h k.castSucc outer → Rising x h k.succ outer →
      GapCannotNest x h removed p q
  | oppositeTurns {p q} (forward : Bool) (k t j r e : Fin w.length) :
      k ≠ removed → t ≠ removed → j ≠ removed → r ≠ removed → e ≠ removed →
      ConsecutiveFour forward k t j r →
      (w.get k).switchWalls = true →
      (w.get k = w.get r ∨ ∃ next : Fin w.length, next ≠ removed ∧ ConsecutiveJunctions forward r next ∧
        w.get r = w.get next ∧ (w.get r).switchWalls = true) →
      (w.get t).switchWalls = false → (w.get j).switchWalls = false →
      e ≠ r → r.val % 2 = e.val % 2 →
      ((e.castSucc = p ∧ e.succ = traversalBefore forward k) ∨
        (e.castSucc = traversalBefore forward k ∧ e.succ = p)) →
      Rising x h k.castSucc (traversalAfter forward t) →
      Rising x h k.succ (traversalAfter forward t) →
      Rising x h r.castSucc (traversalAfter forward t) →
      Rising x h r.succ (traversalAfter forward t) →
      q = traversalBefore forward r → GapCannotNest x h removed p q

/-- A retained turn on the attachment page can protect the port.
Its outer tunnel covers the retained drawing. Every other junction
on that page has an incident gap that cannot nest inside the inner tunnel. -/
def EndpointTurnExposure {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (turn : Fin w.length) (roof port : Gap w) : Prop :=
  ∃ (j : Fin w.length) (outer inner : Gap w),
    j ≠ turn ∧ j.val % 2 = turn.val % 2 ∧ (w.get j).switchWalls = false ∧
    ((j.castSucc = outer ∧ j.succ = inner) ∨ (j.castSucc = inner ∧ j.succ = outer)) ∧
    Rising x h inner outer ∧ Rising x h port inner ∧
    (∀ p : Gap w, p ≠ roof → p ≠ outer → Rising x h p outer) ∧
    ∀ k : Fin w.length, k ≠ turn → k ≠ j → k.val % 2 = turn.val % 2 →
      GapCannotNest x h turn k.castSucc inner ∨ GapCannotNest x h turn k.succ inner

/-- Insert a highest final turn using its port, an exposed page, an enclosing anchor, or a protecting turn. -/
theorem exists_layout_of_final_gap_of_attachment_anchor_or_turn {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : (((∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k) ∨
      EndpointCeilingAnchor x h turn turn.succ turn.castSucc) ∨
      EndpointTurnExposure x h turn turn.succ turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast, lastHighest⟩ :=
    final_run_of_unmarked_highest_gap order injective checked highest unmarked
  have lastUnmarked : last.marks = [] := atLast ▸ unmarked
  have nonempty : past ≠ [] := by
    intro empty
    have read := (word_drawWord_of_order order).symm.trans (congrArg word drawn)
    simp [empty, word, lastUnmarked] at read
    exact (read ▸ turn).elim0
  let v := word past
  have valid : check (past ++ [last]) = true := drawn ▸ checked
  have readWhole : w = word (past ++ [last]) :=
    (word_drawWord_of_order order).symm.trans (congrArg word drawn)
  have read : w = v ++ [.west] := by
    have append := word_snoc_unmarked past.dropLast (past.getLast nonempty) last lastUnmarked
    rw [List.dropLast_append_getLast nonempty, ite_eq_right (lastHighest _ (List.getLast_mem nonempty)).not_gt] at append
    exact readWhole.trans append
  have length : v.length + 1 = w.length := by rw [read]; simp
  have size : drawingSize v < drawingSize w := by rw [read]; simp [drawingSize, Junction.switchWalls]
  have top : roof.IsTop := by
    intro t under
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).surjective t
    by_contra ne
    have different : p ≠ g := fun eq => ne (by rw [eq])
    have low := highest p different
    have le := under.height_le
    rw [Segment.height, Segment.height, gapSegment_height, gapSegment_height] at le
    exact low.not_ge le
  let mapped := cast (congrArg Segment drawn) roof
  have carryTop {rs ts : List Run} (eq : rs = ts) (s : Segment rs) (top : s.IsTop) :
      (cast (congrArg Segment eq) s).IsTop := by cases eq; exact top
  have mappedTop := carryTop drawn roof top
  have mappedRun : mapped.run = last := by
    have preserved {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
    exact (preserved drawn roof).trans atLast
  have maximal := CeilingCut.maximal_unmarked_final_run lastUnmarked mapped mappedRun mappedTop
  obtain ⟨xs, hs, ord, inj, drawing, stations, validPrefix, geom⟩ :=
    CeilingCut.exists_indexed_prefix_of_top_terminal_run valid nonempty lastUnmarked maximal
  let embed (p : Gap v) : Gap w := p.castSucc.cast (congrArg (· + 1) length)
  have embedVal (p : Gap v) : (embed p).val = p.val := rfl
  have embedLast : embed (Fin.last v.length) = turn.castSucc := Fin.ext (by
    have atEnd := congrArg Fin.val terminal
    simp only [Fin.val_succ, Fin.val_last] at atEnd
    rw [embedVal, Fin.val_last, Fin.val_castSucc]
    omega)
  have embedNe (p : Gap v) : embed p ≠ g := by
    intro eq
    have val := congrArg Fin.val eq
    rw [embedVal, Fin.val_last] at val
    omega
  have isPrefix (p : Gap w) (ne : p ≠ g) : ∃ q, embed q = p := by
    have i : p.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
      (fun eq => ne (Fin.ext eq))
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  have prefixGeometry (p : Gap v) :
      hs (gapRun v p) = h (gapRun w (embed p)) ∧
      xs (gapLeft v p) = x (gapLeft w (embed p)) ∧ xs (gapRight v p) = x (gapRight w (embed p)) ∧
      xs p.succ = x (embed p).succ := by
    let q := (embed p).cast (congrArg (fun u : List Junction => u.length + 1) readWhole)
    have carry := (CeilingCut.cast_gapSegment_eq_ofColumn order injective valid drawn (embed p)).symm
    change Segment.ofColumn valid q = _ at carry
    have data := (geom p q rfl).trans carry
    let attrs {rs : List Run} (s : Segment rs) :=
      (s.height, s.left, s.right, s.traversalEndpoints.2)
    have castPreserves {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        attrs (cast (congrArg Segment eq) s) = attrs s := by cases eq; rfl
    have attributes := congrArg (fun s : Segment (past ++ [last]) => attrs s) data
    change attrs (cast (congrArg Segment drawing) (gapSegment ord inj p)) =
      attrs (cast (congrArg Segment drawn) (gapSegment order injective (embed p))) at attributes
    rw [castPreserves drawing, castPreserves drawn] at attributes
    exact ⟨by simpa only [attrs, Segment.height, gapSegment_height] using congrArg Prod.fst attributes,
      congrArg (fun t => t.2.1) attributes, congrArg (fun t => t.2.2.1) attributes,
      by simpa only [attrs, gapSegment_traversalEndpoints ord inj validPrefix,
        gapSegment_traversalEndpoints order injective checked] using congrArg (fun t => t.2.2.2) attributes⟩
  obtain ⟨before, nested⟩ := smaller v size xs hs ord inj (fun {_ _} => stations) validPrefix first
  have orderPreserved {a b : Gap v} (lt : h (gapRun w (embed a)) < h (gapRun w (embed b)))
      (ov : GapOverlap x (embed a) (embed b)) :
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) := by
    apply nested a b (by rwa [(prefixGeometry a).1, (prefixGeometry b).1])
    unfold GapOverlap
    rwa [(prefixGeometry a).2.1, (prefixGeometry a).2.2.1, (prefixGeometry b).2.1, (prefixGeometry b).2.2.1]
  have nestAlong {p q : Gap w} (path : Rising x h p q) : ∀ a b : Gap v, embed a = p → embed b = q →
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) := by
    induction path with
    | single edge =>
      intro a b atA atB
      apply orderPreserved <;> rw [atA, atB]
      exacts [edge.2, edge.1]
    | @tail mid q path edge ih =>
      intro a b atA atB
      have midOld : mid ≠ g := by
        intro isTop
        have below := edge.2
        rw [isTop, ← atB] at below
        exact below.not_gt (highest _ (embedNe b))
      obtain ⟨c, atC⟩ := isPrefix mid midOld
      have firstBox := ih a c atA atC
      have secondBox := orderPreserved (atC.symm ▸ atB.symm ▸ edge.2) (atC.symm ▸ atB.symm ▸ edge.1)
      exact ⟨secondBox.1.trans firstBox.1, firstBox.2.trans secondBox.2⟩
  let needs (p : Gap v) := GapOverlap x (embed p) g
  let port := Fin.last v.length
  let cut (k : Fin v.length) := k.castSucc.cast length
  have endVal : turn.val = v.length := by
    have ends := congrArg Fin.val embedLast
    simpa only [embedVal, Fin.val_last, Fin.val_castSucc] using ends.symm
  have oldCut (k : Fin v.length) : cut k ≠ turn := by
    intro eq
    exact k.isLt.ne ((congrArg Fin.val eq).trans endVal)
  have cutSide (k : Fin v.length) (side : k.val % 2 = v.length % 2) :
      (cut k).val % 2 = turn.val % 2 := by simpa only [cut, Fin.val_cast, Fin.val_castSucc, endVal] using side
  have left (k : Fin v.length) : embed k.castSucc = (cut k).castSucc := Fin.ext rfl
  have right (k : Fin v.length) : embed k.succ = (cut k).succ := Fin.ext rfl
  have cutLabel (k : Fin v.length) : w.get (cut k) = v.get k := by
    change w.get (k.castSucc.cast length) = v.get k
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_of_eq read, List.getElem_append_left k.isLt]
  have prefixCut (r : Fin w.length) (ne : r ≠ turn) : ∃ k : Fin v.length, cut k = r := by
    refine ⟨⟨r.val, ?_⟩, Fin.ext rfl⟩
    have small := r.isLt
    have unequal : r.val ≠ v.length := fun eq => ne (Fin.ext (eq.trans endVal.symm))
    omega
  have freeInPrefix (i : Gap v) (k : Fin v.length) (free : GapExposesLink x h (embed i) (cut k))
      (a b : Bool) :
      let e := link v.get k b
      ¬ TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
        (before.wallRank (a, i)).val := by
    have atLeft := left k
    have atRight := right k
    let j := cut k
    rcases free with pass | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
    · have marker : (embed k.castSucc).succ = markerPoint j := Fin.ext rfl
      have original : InGap xs (markerPoint k) i := by
        unfold InGap at pass ⊢
        rw [(prefixGeometry _).2.1, (prefixGeometry _).2.2.1]
        have atMarker := (prefixGeometry k.castSucc).2.2.2
        rw [marker] at atMarker
        rw [show markerPoint k = k.castSucc.succ from rfl, atMarker]
        exact pass
      exact RayStationStack.through_gap_exposed ord inj (fun {_ _} => stations) validPrefix
        (fun p => (before.wallRank p).val) before.ordered (fun ov lt => nested _ _ lt ov) original b a
    · have insideLeft := nestAlong l k.castSucc i atLeft rfl
      have insideRight := nestAlong r k.succ i atRight rfl
      have leftOrder := before.ordered k.castSucc
      have rightOrder := before.ordered k.succ
      change ¬ TunnelWallOrder.BetweenWalls _ _ (before.wallRank (a, i)).val
      cases a <;> cases b <;> cases isRay : (v.get k).switchWalls <;>
        simp only [link, isRay, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls] at insideLeft insideRight ⊢ <;> omega
    · have insideLeft := nestAlong l i k.castSucc rfl atLeft
      have insideRight := nestAlong r i k.succ rfl atRight
      have portOrder := before.ordered i
      change ¬ TunnelWallOrder.BetweenWalls _ _ (before.wallRank (a, i)).val
      cases isRay : (v.get k).switchWalls
      · cases a <;> cases b <;>
          simp only [link, isRay, Bool.xor_false, InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls]
            at insideLeft insideRight ⊢ <;> omega
      · have separated := before.disjoint_ray_columns k isRay
        cases dir : goingRight v k.val <;>
          simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false,
            BelowTunnel, InsideTunnel, wallInterval] at separated insideLeft insideRight <;>
          rcases separated with sep | sep <;> omega
    · obtain ⟨r, far, host, rayK, rayR, opposite, _, along, apart⟩ := rayPair
      have turnLabel : w.get turn = .west := by
        change w[turn.val] = .west
        simp [List.getElem_of_eq read, endVal, List.getElem_append_right]
      have oldR : r ≠ turn := by
        intro eq
        rw [eq, turnLabel] at rayR
        contradiction
      obtain ⟨r, rfl⟩ := prefixCut r oldR
      have phase (i : Gap v) : tunnelPhase first v.get i = tunnelPhase first w.get (embed i) := by
        induction i using Fin.induction with
        | zero =>
          rw [show embed 0 = 0 from Fin.ext rfl]
          rfl
        | succ i ih =>
          rw [tunnelPhase_succ, ih, left i, right i, tunnelPhase_succ, cutLabel]
      have side (i : Fin v.length) (choose : Bool) :
          rayEndBelow first w.get (cut i) choose = rayEndBelow first v.get i choose := by
        rw [rayEndBelow, rayEndBelow, ← left i, ← phase, cutLabel]
      have endAt (i : Fin v.length) (choose : Bool) :
          embed (rayEnd i choose) = rayEnd (cut i) choose := by
        cases choose
        · exact left i
        · exact right i
      have carry (i j : Gap v) (connected : embed i = embed j ∨ Rising x h (embed i) (embed j)) :
          i = j ∨ InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank j) :=
        connected.imp (fun eq => Fin.ext (congrArg (fun p : Gap w => p.val) eq))
          (fun path => nestAlong path i j rfl rfl)
      have ends := carry (rayEnd k far) (rayEnd r host) (by rwa [endAt, endAt])
      have outside := carry i (rayEnd r (!host)) (by rwa [endAt])
      have comp := opposite first
      rw [side, side] at comp
      exact ray_side_exposes_link (fun w => (before.wallRank w).val) (before.ordered i)
        (fun _ => before.ordered _) (cutLabel k ▸ rayK) (cutLabel r ▸ rayR)
        (before.step k) (before.step r) comp ends outside a b
  have exposedFromTurn (turnExposure : EndpointTurnExposure x h turn turn.succ turn.castSucc) :
      before.TerminalPageExposed := by
    obtain ⟨j, outer, inner, jNe, jPage, jTurn, jEnds, band, portIn, all, sep⟩ := turnExposure
    obtain ⟨j, rfl⟩ := prefixCut j jNe
    have jSide : j.val % 2 = v.length % 2 := by simpa only [cut, Fin.val_cast, Fin.val_castSucc, endVal] using jPage
    have retained (p : Gap w) (incident : p = (cut j).castSucc ∨ p = (cut j).succ) : p ≠ g := by
      rcases incident with same | same
      · exact ((left j).trans same.symm) ▸ embedNe j.castSucc
      · exact ((right j).trans same.symm) ▸ embedNe j.succ
    have outerOld : outer ≠ g := retained _ (jEnds.elim (fun e => Or.inl e.1.symm) (fun e => Or.inr e.2.symm))
    have innerOld : inner ≠ g := retained _ (jEnds.elim (fun e => Or.inr e.2.symm) (fun e => Or.inl e.1.symm))
    obtain ⟨outer, rfl⟩ := isPrefix outer outerOld
    obtain ⟨inner, rfl⟩ := isPrefix inner innerOld
    have ends : (j.castSucc = outer ∧ j.succ = inner) ∨
        (j.castSucc = inner ∧ j.succ = outer) := by
      rw [← left, ← right] at jEnds
      exact jEnds.elim
        (fun e => Or.inl ⟨Fin.ext (congrArg (fun i : Gap w => i.val) e.1), Fin.ext (congrArg (fun i : Gap w => i.val) e.2)⟩)
        (fun e => Or.inr ⟨Fin.ext (congrArg (fun i : Gap w => i.val) e.1), Fin.ext (congrArg (fun i : Gap w => i.val) e.2)⟩)
    have turnLabel : (v.get j).switchWalls = false := cutLabel j ▸ jTurn
    have band := nestAlong band inner outer rfl rfl
    have portIn := nestAlong portIn port inner embedLast rfl
    have bounds {p q : Gap v} (sub : embed p = embed q ∨ Rising x h (embed p) (embed q)) :
        (before.wallRank (false, q)).val ≤ (before.wallRank (false, p)).val ∧
        (before.wallRank (true, p)).val ≤ (before.wallRank (true, q)).val := by
      rcases sub with same | rise
      · have eq : p = q := Fin.ext (congrArg (fun i : Gap w => i.val) same)
        subst q
        exact ⟨le_rfl, le_rfl⟩
      · have fits := nestAlong rise p q rfl rfl
        exact ⟨fits.1.le, fits.2.le⟩
    have separate {p q : Gap v} (apart : SeparatedByRay x h (embed p) (embed q)) :
        ¬ InsideTunnel (wallInterval before.wallRank q) (wallInterval before.wallRank p) := by
      obtain ⟨r, ray, opposite⟩ := apart
      have rNe : r ≠ turn := by
        intro eq
        have west := (highest_column_incident_turns order highest).1 turn terminal
        rw [eq, west] at ray
        contradiction
      obtain ⟨r, rfl⟩ := prefixCut r rNe
      rw [← left, ← right] at opposite
      have pair : BelowTunnel (wallInterval before.wallRank r.castSucc) (wallInterval before.wallRank r.succ) ∨
          BelowTunnel (wallInterval before.wallRank r.succ) (wallInterval before.wallRank r.castSucc) := by
        have ordered := before.disjoint_ray_columns r (cutLabel r ▸ ray)
        cases dir : goingRight v r.val <;>
          simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using ordered
      have disjoint {a b : Gap v} (firstPair : embed p = embed a ∨ Rising x h (embed p) (embed a))
          (secondPair : embed q = embed b ∨ Rising x h (embed q) (embed b))
          (order : BelowTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) ∨
            BelowTunnel (wallInterval before.wallRank b) (wallInterval before.wallRank a)) :
          ¬ InsideTunnel (wallInterval before.wallRank q) (wallInterval before.wallRank p) := by
        have fitP := bounds firstPair
        have fitQ := bounds secondPair
        have p := before.ordered p
        have q := before.ordered q
        rcases order with low | high <;>
          simp only [BelowTunnel, InsideTunnel, wallInterval] at * <;> omega
      exact opposite.elim (fun e => disjoint e.1 e.2 pair)
        (fun e => disjoint e.1 e.2 (pair.elim Or.inr Or.inl))
    have outsideInner {a b : Gap w} (cert : GapCannotNest x h turn a b) :
        ∀ {p q : Gap v}, embed p = a → embed q = b →
          ¬ InsideTunnel (wallInterval before.wallRank p) (wallInterval before.wallRank q) := by
      have unembed {a b : Gap v} (eq : embed a = embed b) : a = b :=
        Fin.ext (congrArg (fun i : Gap w => i.val) eq)
      have beforeCut (forward : Bool) (k : Fin v.length) :
          embed (traversalBefore forward k) = traversalBefore forward (cut k) := by
        cases forward
        · exact right k
        · exact left k
      have afterCut (forward : Bool) (k : Fin v.length) :
          embed (traversalAfter forward k) = traversalAfter forward (cut k) := by
        cases forward
        · exact left k
        · exact right k
      induction cert with
      | separated apart =>
        intro p q ep eq
        exact separate (ep.symm ▸ eq.symm ▸ apart)
      | reversedContainment rise =>
        intro p q ep eq inside
        exact Nat.lt_asymm (nestAlong rise q p eq ep).1 inside.1
      | @ofInside a b c rise _ ih =>
        intro p q ep eq inside
        have aOld : a ≠ g := by
          intro same
          have low := rise.height_lt
          rw [same, ← ep] at low
          exact low.not_gt (highest _ (embedNe p))
        obtain ⟨a, ea⟩ := isPrefix a aOld
        have under := nestAlong rise a p ea ep
        exact ih ea eq ⟨inside.1.trans under.1, under.2.trans inside.2⟩
      | turn s r host sOld rOld page sTurn rRay arms atRay l rr =>
        intro q p eq ep
        obtain ⟨s, rfl⟩ := prefixCut s sOld
        obtain ⟨r, rfl⟩ := prefixCut r rOld
        have hostOld : host ≠ g := by
          rcases arms with ⟨link, _⟩ | ⟨_, link⟩
          · exact ((left s).trans link) ▸ embedNe s.castSucc
          · exact ((right s).trans link) ▸ embedNe s.succ
        obtain ⟨host, rfl⟩ := isPrefix host hostOld
        have ends' : (s.castSucc = host ∧ s.succ = q) ∨ (s.castSucc = q ∧ s.succ = host) := by
          rw [← left, ← right, ← eq] at arms
          exact arms.imp (fun e => ⟨unembed e.1, unembed e.2⟩) (fun e => ⟨unembed e.1, unembed e.2⟩)
        have atRay' : p = r.castSucc ∨ p = r.succ := by
          rw [← left, ← right, ← ep] at atRay
          exact atRay.imp unembed unembed
        have sTurn' : (v.get s).switchWalls = false := cutLabel s ▸ sTurn
        have rRay' : (v.get r).switchWalls = true := cutLabel r ▸ rRay
        have ne : s ≠ r := by
          rintro rfl
          rw [sTurn'] at rRay'
          contradiction
        have page' : s.val % 2 = r.val % 2 := by
          simpa only [cut, Fin.val_cast, Fin.val_castSucc] using page
        exact before.turn_inner_not_inside_ray_gap ne page' sTurn' rRay' ends'
          (nestAlong l r.castSucc host (left r) rfl) (nestAlong rr r.succ host (right r) rfl) atRay'
      | oppositeTurns forward k t j r e kOld tOld jOld rOld eOld sequence ray labels tTurn jTurn
          eNe page probe aIn bIn cIn dIn atQ =>
        intro p q ep eq
        obtain ⟨k, rfl⟩ := prefixCut k kOld
        obtain ⟨t, rfl⟩ := prefixCut t tOld
        obtain ⟨j, rfl⟩ := prefixCut j jOld
        obtain ⟨r, rfl⟩ := prefixCut r rOld
        obtain ⟨e, rfl⟩ := prefixCut e eOld
        have sequence' : ConsecutiveFour forward k t j r := by
          simpa only [ConsecutiveFour, cut, Fin.val_cast, Fin.val_castSucc] using sequence
        have matchRays : v.get k = v.get r ∨ ∃ next : Fin v.length, ConsecutiveJunctions forward r next ∧
            v.get r = v.get next ∧ (v.get r).switchWalls = true := by
          rcases labels with same | ⟨next, nextOld, follows, same, isRay⟩
          · exact Or.inl ((cutLabel k).symm.trans (same.trans (cutLabel r)))
          · obtain ⟨next, rfl⟩ := prefixCut next nextOld
            refine Or.inr ⟨next, ?_, (cutLabel r).symm.trans (same.trans (cutLabel next)),
              cutLabel r ▸ isRay⟩
            simpa only [ConsecutiveJunctions, cut, Fin.val_cast, Fin.val_castSucc] using follows
        have eNe' : e ≠ r := fun eq => eNe (congrArg cut eq)
        have page' : r.val % 2 = e.val % 2 := by
          simpa only [cut, Fin.val_cast, Fin.val_castSucc] using page
        have probe' : (e.castSucc = p ∧ e.succ = traversalBefore forward k) ∨
            (e.castSucc = traversalBefore forward k ∧ e.succ = p) := by
          rw [← left, ← right, ← ep, ← beforeCut] at probe
          exact probe.imp (fun e => ⟨unembed e.1, unembed e.2⟩) (fun e => ⟨unembed e.1, unembed e.2⟩)
        have qIs : q = traversalBefore forward r := unembed (eq.trans (atQ.trans (beforeCut _ _).symm))
        subst q
        have atA (s : Fin v.length) (side : Bool)
            (path : Rising x h (if side then (cut s).castSucc else (cut s).succ) (traversalAfter forward (cut t))) :
            InsideTunnel (wallInterval before.wallRank (if side then s.castSucc else s.succ))
              (wallInterval before.wallRank (traversalAfter forward t)) := by
          cases side
          · exact nestAlong path _ _ (right s) (afterCut _ _)
          · exact nestAlong path _ _ (left s) (afterCut _ _)
        have kL := atA k true aIn
        have kR := atA k false bIn
        have rL := atA r true cIn
        have rR := atA r false dIn
        apply before.not_nested_across_two_turns sequence' (cutLabel k ▸ ray) matchRays
          (cutLabel t ▸ tTurn) (cutLabel j ▸ jTurn) eNe' page' probe'
        all_goals cases forward <;> first | exact kL | exact kR | exact rL | exact rR
    intro k side a b
    by_cases same : k = j
    · subst k
      change ¬ TunnelWallOrder.BetweenWalls (before.wallRank (b, j.castSucc)).val
        (before.wallRank (b ^^ (v.get j).switchWalls, j.succ)).val (before.wallRank (a, port)).val
      rw [turnLabel, Bool.xor_false]
      have width := before.ordered port
      rcases ends with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r] <;> cases a <;> cases b <;>
        simp only [InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls] at band portIn ⊢ <;> omega
    · have page : j.val % 2 = k.val % 2 := jSide.trans side.symm
      have separated := TunnelWallOrder.separated_cuts (Ne.symm same) page
      have old (p : Gap v) (ne : p ≠ outer) :=
        nestAlong (all (embed p) ((embedNe p).trans_eq terminal.symm)
          (fun eq => ne (Fin.ext (congrArg (fun i : Gap w => i.val) eq)))) p outer rfl rfl
      have kOldL : k.castSucc ≠ outer := ends.elim
        (fun e => e.1 ▸ separated.1.symm) (fun e => e.2 ▸ separated.2.2.1.symm)
      have kOldR : k.succ ≠ outer := ends.elim
        (fun e => e.1 ▸ separated.2.1.symm) (fun e => e.2 ▸ separated.2.2.2.symm)
      have apart := sep (cut k) (oldCut k) (fun eq => same (Fin.ext (congrArg (fun i : Fin w.length => i.val) eq))) (cutSide k side)
      rw [← left, ← right] at apart
      exact before.walls_exposed_of_turn_bands (Ne.symm same) page turnLabel ends band portIn
        (old _ kOldL) (old _ kOldR) (apart.imp (fun c => outsideInner c rfl rfl) (fun c => outsideInner c rfl rfl)) a b
  have attachPrefix :
      before.TerminalPageExposed ∨
      (∀ i : Gap v, needs i → i ≠ port →
        InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank port)) ∨
      ∃ q : Gap v, InsideTunnel (wallInterval before.wallRank port) (wallInterval before.wallRank q) ∧
        (∀ i : Gap v, needs i → i = q ∨
          InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank q)) ∧
        ∀ k : Fin v.length, k.val % 2 = v.length % 2 →
          ∀ a b, let e := link v.get k b
            BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, q)).val a ↔
              TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, port)).val := by
    by_cases turnExposure : EndpointTurnExposure x h turn turn.succ turn.castSucc
    · exact Or.inl (exposedFromTurn turnExposure)
    replace attach := attach.resolve_right turnExposure
    rcases attach with (paths | exposure) | ⟨q, older, reaches, enclosing, links⟩
    · refine Or.inr (Or.inl fun i overlaps notPort => ?_)
      have different : embed i ≠ turn.castSucc := by
        intro eq
        have val := congrArg Fin.val (eq.trans embedLast.symm)
        exact notPort (Fin.ext (by simpa only [embedVal] using val))
      have path := paths _ ((embedNe i).trans_eq terminal.symm) different (terminal.symm ▸ overlaps)
      exact nestAlong path i port rfl embedLast
    · refine Or.inl fun k side a b => ?_
      have free := exposure (cut k) (oldCut k) (cutSide k side)
      exact freeInPrefix port k (embedLast.symm ▸ free) a b
    · obtain ⟨base, rfl⟩ := isPrefix q (older.trans_eq terminal)
      have inner := nestAlong reaches port base embedLast rfl
      refine Or.inr (Or.inr ⟨base, inner, ?_, ?_⟩)
      · intro i overlap
        rcases enclosing _ ((embedNe i).trans_eq terminal.symm) (terminal.symm ▸ overlap) with eq | path
        · exact Or.inl (Fin.ext (congrArg (fun p : Gap w => p.val) eq))
        · exact Or.inr (nestAlong path i base rfl rfl)
      · intro k side a b
        have relation := links (cut k) (oldCut k) (cutSide k side)
        let proveBand (isLeft : Bool) (l r : Gap v)
            (ll : k.castSucc = if isLeft then l else r)
            (rr : k.succ = if isLeft then r else l)
            (lo : InsideTunnel (wallInterval before.wallRank l) (wallInterval before.wallRank port))
            (hi : InsideTunnel (wallInterval before.wallRank base) (wallInterval before.wallRank r)) :
            let e := link v.get k b
            BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, base)).val a ↔
              TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, port)).val := by
          let wide := before.ordered l
          cases isRay : (v.get k).switchWalls
          · cases isLeft <;> cases a <;> cases b <;>
              simp only [link, isRay, Bool.xor_false, BetweenOuterSlot, TunnelWallOrder.BetweenWalls,
                Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
              simp only [InsideTunnel, wallInterval] at lo hi inner <;> omega
          · have sep := before.disjoint_ray_columns k isRay
            cases isLeft <;> cases dir : goingRight v k.val <;>
              simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false] at ll rr sep <;>
              rw [ll, rr] at sep <;>
              simp only [BelowTunnel, InsideTunnel, wallInterval] at sep lo hi inner <;>
              rcases sep with sep | sep <;> omega
        let proveEnd (leftAnchor : Bool) (inside : Gap v)
            (ll : k.castSucc = if leftAnchor then base else inside)
            (rr : k.succ = if leftAnchor then inside else base)
            (portInside : InsideTunnel (wallInterval before.wallRank port) (wallInterval before.wallRank inside))
            (innerInside : InsideTunnel (wallInterval before.wallRank inside) (wallInterval before.wallRank base)) :
            let e := link v.get k b
            BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, base)).val a ↔
              TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, port)).val := by
          have ordered := before.ordered port
          have insideOrdered := before.ordered inside
          cases isRay : (v.get k).switchWalls
          · cases leftAnchor <;> cases a <;> cases b <;>
              simp only [link, isRay, Bool.xor_false, BetweenOuterSlot, TunnelWallOrder.BetweenWalls,
                Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
              simp only [InsideTunnel, wallInterval] at portInside innerInside <;> omega
          · have sep := before.disjoint_ray_columns k isRay
            cases leftAnchor <;> cases dir : goingRight v k.val <;>
              simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false] at ll rr sep <;>
              rw [ll, rr] at sep <;>
              simp only [BelowTunnel, InsideTunnel, wallInterval] at sep innerInside <;>
              rcases sep with sep | sep <;> omega
        rcases relation with ⟨⟨neL, neR⟩, equal⟩ | ⟨endL, ownR, aroundR⟩ | ⟨endR, ownL, aroundL⟩
        · rcases equal with ⟨portFree, baseFree⟩ | ⟨ray, sameHost⟩ | straddles
          · have atLeft : base ≠ k.castSucc := fun eq => neL ((congrArg embed eq).trans (left k))
            have atRight : base ≠ k.succ := fun eq => neR ((congrArg embed eq).trans (right k))
            let e := link v.get k b
            have ne₁ : (before.wallRank e.1).val ≠ (before.wallRank (a, base)).val :=
              fun eq => atLeft.symm (congrArg Prod.snd (before.distinct (Fin.ext eq)))
            have ne₂ : (before.wallRank e.2).val ≠ (before.wallRank (a, base)).val :=
              fun eq => atRight.symm (congrArg Prod.snd (before.distinct (Fin.ext eq)))
            exact (betweenOuterSlot_iff_of_ne a ne₁ ne₂).trans
              (iff_of_false (freeInPrefix base k baseFree a b)
                (freeInPrefix port k (embedLast.symm ▸ portFree) a b))
          · rw [cutLabel k] at ray
            rcases sameHost with host | host
            · have fits := nestAlong host base k.castSucc rfl (left k)
              exact before.betweenOuterSlot_iff_at_ray_of_inside ray (Or.inl rfl)
                ⟨fits.1.trans inner.1, inner.2.trans fits.2⟩ fits a b
            · have fits := nestAlong host base k.succ rfl (right k)
              exact before.betweenOuterSlot_iff_at_ray_of_inside ray (Or.inr rfl)
                ⟨fits.1.trans inner.1, inner.2.trans fits.2⟩ fits a b
          · rcases straddles with ⟨l, r⟩ | ⟨l, r⟩
            · exact proveBand true k.castSucc k.succ rfl rfl
                (nestAlong l k.castSucc port (left k) embedLast) (nestAlong r base k.succ rfl (right k))
            · exact proveBand false k.succ k.castSucc rfl rfl
                (nestAlong l k.succ port (right k) embedLast) (nestAlong r base k.castSucc rfl (left k))
        · have eq : k.castSucc = base := Fin.ext (congrArg (fun p : Gap w => p.val) ((left k).trans endL.symm))
          exact proveEnd true k.succ eq rfl (nestAlong aroundR port k.succ embedLast (right k))
            (nestAlong ownR k.succ base (right k) rfl)
        · have eq : k.succ = base := Fin.ext (congrArg (fun p : Gap w => p.val) ((right k).trans endR.symm))
          exact proveEnd false k.castSucc rfl eq (nestAlong aroundL port k.castSucc embedLast (left k))
            (nestAlong ownL k.castSucc base (left k) rfl)
  have wordBefore {m : Nat} (len : v.length + 1 = m) (letters : Fin m → Junction)
      (readPrefix : (fun i : Fin v.length => letters (i.castSucc.cast len)) = v.get)
      (west : letters ((Fin.last v.length).cast len) = .west) :
      let e (p : Gap v) : Fin (m + 1) := p.castSucc.cast (congrArg (· + 1) len)
      ∃ full : TunnelWallOrder first letters,
        (∀ p q : Wall v.length, full.wallRank (p.1, e p.2) < full.wallRank (q.1, e q.2) ↔
          before.wallRank p < before.wallRank q) ∧
        ∀ i : Gap v, needs i →
          InsideTunnel (wallInterval full.wallRank (e i)) (wallInterval full.wallRank (Fin.last m)) := by
    subst m
    simp only [Fin.cast_eq_self] at readPrefix west ⊢
    change letters ∘ Fin.castSucc = v.get at readPrefix
    have castRanks {a b : Fin v.length → Junction} (eq : a = b) (layout : TunnelWallOrder first a) :
        (cast (congrArg (TunnelWallOrder first) eq) layout).wallRank = layout.wallRank := by
      cases eq
      rfl
    let base : TunnelWallOrder first (letters ∘ Fin.castSucc) :=
      cast (congrArg (TunnelWallOrder first) readPrefix.symm) before
    have same : base.wallRank = before.wallRank := castRanks readPrefix.symm before
    rcases attachPrefix with exposed | paths | ⟨anchor, portInside, encloses, clear⟩
    · have free : base.TerminalPageExposed := by
        unfold TunnelWallOrder.TerminalPageExposed at exposed ⊢
        simpa only [same, readPrefix] using exposed
      obtain ⟨full, compare, encloses⟩ := TunnelWallOrder.exists_enclosing_terminal_west_preserving_order west base free
      exact ⟨full, by simpa only [same] using compare, fun i _ => encloses _ (Fin.castSucc_ne_last i)⟩
    · obtain ⟨full, compare, preserves⟩ := base.exists_layout_after_terminal_turn false west
      refine ⟨full, by simpa only [same] using compare, ?_⟩
      intro i overlap
      by_cases near : i = Fin.last v.length
      · subst i
        have step := full.step (Fin.last v.length)
        rw [west] at step
        exact step
      · exact (preserves i near).mpr (by simpa only [same] using paths i overlap near)
    · obtain ⟨full, compare, wrapped⟩ := base.exists_layout_after_terminal_west_around_anchor west anchor
        (Or.inr (by simpa only [same] using portInside))
        (by simpa only [same, readPrefix] using clear)
      exact ⟨full, by simpa only [same] using compare,
        fun i overlap => wrapped i (by simpa only [same] using encloses i overlap)⟩
  have letters : (fun i : Fin v.length => w.get (i.castSucc.cast length)) = v.get := funext cutLabel
  have west := (highest_column_incident_turns order highest).1 turn terminal
  have terminalLetter : (Fin.last v.length).cast length = turn := Fin.ext (by
    have both := congrArg Fin.val embedLast
    simpa only [embedVal, Fin.val_last, Fin.val_castSucc, Fin.val_cast] using both)
  obtain ⟨full, compare, preserves⟩ := wordBefore length w.get letters (terminalLetter.symm ▸ west)
  refine ⟨full, fun p q low ov => ?_⟩
  have pOld : p ≠ g := by
    intro eq
    subst p
    have ne : q ≠ g := by
      intro eq
      rw [eq] at low
      exact (lt_irrefl _) low
    exact low.not_gt (highest _ ne)
  obtain ⟨a, rfl⟩ := isPrefix p pOld
  by_cases qRoot : q = g
  · subst q
    exact preserves a ov
  · obtain ⟨b, rfl⟩ := isPrefix q qRoot
    have inside := orderPreserved low ov
    exact ⟨(compare (false, b) (false, a)).mpr inside.1,
      (compare (true, a) (true, b)).mpr inside.2⟩

/-- Insert a highest final turn using its port, an exposed page, or an enclosing anchor. -/
theorem exists_layout_of_final_gap_of_attachment_or_anchor {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : ((∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k) ∨
      EndpointCeilingAnchor x h turn turn.succ turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment_anchor_or_turn order injective checked terminal highest unmarked
    (Or.inl attach) smaller first

/-- A highest final turn extends an exposed prefix or attaches beside its terminal walls. -/
theorem exists_layout_of_final_gap_of_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (attach : (∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.castSucc k)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment_or_anchor order injective checked terminal highest unmarked
    (Or.inl attach) smaller first

/-- A highest final turn can be reinserted when every gap it overlaps
already has to nest inside its attaching gap in the shorter drawing. -/
theorem exists_layout_of_final_gap_with_rising_paths_to_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (paths : ∀ p : Gap w, p ≠ turn.succ → p ≠ turn.castSucc → GapOverlap x p turn.succ →
      Rising x h p turn.castSucc)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_of_attachment order injective checked terminal highest unmarked
    (Or.inl paths) smaller first

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment_anchor_or_turn {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : (((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ) ∨
      EndpointTurnExposure x h turn turn.castSucc turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _,
    idx, pointData, geometry⟩ := exists_indexed_reversal_geometry order injective checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let g := Fin.last v.length
  have root : e 0 = g := Fin.ext (by rw [idx]; simp [g, length])
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (geometry p).1
  have topHeight (p : Gap v) (ne : p ≠ g) : hs (gapRun v p) < hs (gapRun v g) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root, level, level]
    exact highest q (fun equal => ne (equal ▸ root))
  have preserves := (reversed_gap_span_parity (0 : Gap w) e points bound mirror pointData geometry).2.2.2.2
  have unmarked := unmarked_of_connected_highest ord inj valid topHeight (by
    intro p
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root]
    exact (preserves q 0).2.mpr (within q))
  let j := reverseIndex length turn
  have attach : j.castSucc = e turn.succ := Fin.ext (by
    simp only [j, reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ])
  have roof : j.succ = e turn.castSucc := Fin.ext (by
    simp only [j, reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ]
    have := turn.isLt
    omega)
  have turnLast : j.succ = g := roof.trans (congrArg e initial |>.trans root)
  have crosses (p q : Gap w) : GapOverlap xs (e p) (e q) ↔ GapOverlap x p q :=
    (preserves p q).1
  have pathReverse {p q : Gap w} (path : Rising x h p q) : Rising xs hs (e p) (e q) := by
    induction path with
    | single edge => exact .single ⟨(crosses _ _).mpr edge.1, by rw [level, level]; exact edge.2⟩
    | tail _ edge ih => exact .tail ih ⟨(crosses _ _).mpr edge.1, by rw [level, level]; exact edge.2⟩
  have left (u : Fin w.length) : (reverseIndex length u).castSucc = e u.succ := Fin.ext (by
    simp only [reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ])
  have right (u : Fin w.length) : (reverseIndex length u).succ = e u.castSucc := Fin.ext (by
    simp only [reverseIndex_val, idx, Fin.val_castSucc, Fin.val_succ]
    have := u.isLt
    omega)
  have samePage (u : Fin w.length) (side : (reverseIndex length u).val % 2 = j.val % 2) :
      u.val % 2 = turn.val % 2 := by
    simp only [j, reverseIndex_val] at side
    have := u.isLt
    have := turn.isLt
    omega
  have reverseLabel (u : Fin w.length) :
      v.get (reverseIndex length u) = (w.get u).reverseTurn := by
    let r := reverseIndex length u
    have index : w.length - 1 - r.val = u.val := by
      rw [reverseIndex_val]
      have := u.isLt
      omega
    have letter : v[r.val] = w[u.val].reverseTurn := by
      rw [List.getElem_of_eq (show v = reverseWord w from read)]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      congr 1
      exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using index))
    exact letter
  have reverseRay (u : Fin w.length) :
      (v.get (reverseIndex length u)).switchWalls = (w.get u).switchWalls :=
    (congrArg Junction.switchWalls (reverseLabel u)).trans (Junction.switchWalls_reverseTurn _)
  have reverseExposure {p : Gap w} {u : Fin w.length} (free : GapExposesLink x h p u) :
      GapExposesLink xs hs (e p) (reverseIndex length u) := by
    unfold GapExposesLink at free ⊢
    rw [left, right]
    rcases free with pass | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
    · refine Or.inl ?_
      have marker : markerPoint (reverseIndex length u) = points (markerPoint u) := by
        apply Fin.ext
        simp only [reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
          Fin.val_cast, Fin.val_rev, markerPoint, Fin.val_castSucc, Fin.val_succ, (pointData _).1]
        have := u.isLt
        omega
      have markerBound : x (markerPoint u) ≤ bound := pass.2.le.trans (geometry p).2.2.1
      rw [marker]
      exact (inGap_iff_of_reversal_geometry order injective ord inj e bound mirror geometry
        (pointData (markerPoint u)).2 markerBound p).mpr pass
    · exact Or.inr (Or.inl ⟨pathReverse r, pathReverse l⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨pathReverse r, pathReverse l⟩))
    · obtain ⟨r, far, host, rayU, rayR, opposite, ⟨q, endSide, above⟩, along, apart⟩ := rayPair
      have reverseEnd (i : Fin w.length) (side : Bool) :
          rayEnd (reverseIndex length i) (!side) = e (rayEnd i side) := by
        cases side
        · exact right i
        · exact left i
      refine Or.inr (Or.inr (Or.inr ⟨reverseIndex length r, !far, !host,
        (reverseRay u).trans rayU, (reverseRay r).trans rayR, ?_, ?_, ?_, ?_⟩))
      · intro first
        rw [reverse_ray_end_below length w.get v.get reverseLabel first u rayU far,
          reverse_ray_end_below length w.get v.get reverseLabel first r rayR host]
        exact opposite _
      · refine ⟨e q, !endSide, ?_⟩
        rw [reverseEnd]
        exact pathReverse above
      · rw [reverseEnd, reverseEnd]
        exact along.imp (congrArg e) pathReverse
      · have placed := apart.imp (congrArg e) pathReverse
        simpa only [← reverseEnd r (!host)] using placed
  have reverseTurnExposure (exposure : EndpointTurnExposure x h turn turn.castSucc turn.succ) :
      EndpointTurnExposure xs hs j j.succ j.castSucc := by
    obtain ⟨guard, outer, inner, old, page, turnLabel, ends, band, portIn, encloses, separates⟩ := exposure
    have pageReverse : (reverseIndex length guard).val % 2 = j.val % 2 := by
      simp only [j, reverseIndex_val]
      have := guard.isLt
      have := turn.isLt
      omega
    refine ⟨reverseIndex length guard, e outer, e inner,
      fun eq => old ((reverseIndex length).injective eq), pageReverse, (reverseRay guard).trans turnLabel,
      ?_, pathReverse band, ?_, ?_, ?_⟩
    · rw [left, right]
      exact ends.elim
        (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
        (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
    · rw [attach]
      exact pathReverse portIn
    · intro p retained notOuter
      obtain ⟨q, rfl⟩ := e.surjective p
      rw [roof] at retained
      exact pathReverse (encloses q (fun eq => retained (congrArg e eq)) (fun eq => notOuter (congrArg e eq)))
    · intro k kept notGuard side
      obtain ⟨r, rfl⟩ := (reverseIndex length).surjective k
      have parted := separates r (fun eq => kept (congrArg (reverseIndex length) eq))
        (fun eq => notGuard (congrArg (reverseIndex length) eq)) (samePage r side)
      have reverseSeparation {p q : Gap w} (apart : SeparatedByRay x h p q) :
          SeparatedByRay xs hs (e p) (e q) := by
        obtain ⟨r, ray, otherSide⟩ := apart
        refine ⟨reverseIndex length r, (reverseRay r).trans ray, ?_⟩
        rw [left, right]
        exact otherSide.elim
          (fun s => Or.inr ⟨s.1.imp (congrArg e) pathReverse, s.2.imp (congrArg e) pathReverse⟩)
          (fun s => Or.inl ⟨s.1.imp (congrArg e) pathReverse, s.2.imp (congrArg e) pathReverse⟩)
      have reverseNonNesting {a b : Gap w} (cert : GapCannotNest x h turn a b) :
          GapCannotNest xs hs j (e a) (e b) := by
        let rev := reverseIndex length
        have beforeReverse (f : Bool) (k : Fin w.length) :
            traversalBefore (!f) (rev k) = e (traversalBefore f k) := by
          cases f
          · exact left k
          · exact right k
        have afterReverse (f : Bool) (k : Fin w.length) :
            traversalAfter (!f) (rev k) = e (traversalAfter f k) := by
          cases f
          · exact right k
          · exact left k
        have retained {k : Fin w.length} (old : k ≠ turn) : rev k ≠ j :=
          fun eq => old ((reverseIndex length).injective eq)
        have sharedPage {r s : Fin w.length} (page : r.val % 2 = s.val % 2) :
            (rev r).val % 2 = (rev s).val % 2 := by
          simp only [rev, reverseIndex_val]
          have := r.isLt
          have := s.isLt
          omega
        induction cert with
        | separated apart => exact .separated (reverseSeparation apart)
        | reversedContainment rise => exact .reversedContainment (pathReverse rise)
        | ofInside rise _ ih => exact .ofInside (pathReverse rise) ih
        | turn s r host sOld rOld page sTurn rRay arms atRay l rr =>
          refine .turn (rev s) (rev r) (e host) (retained sOld) (retained rOld) (sharedPage page)
            ((reverseRay s).trans sTurn) ((reverseRay r).trans rRay) ?_ ?_ ?_ ?_
          · rw [left, right]
            exact arms.elim (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
              (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
          · rw [left, right]
            exact atRay.elim (fun eq => Or.inr (congrArg e eq)) (fun eq => Or.inl (congrArg e eq))
          · rw [left]
            exact pathReverse rr
          · rw [right]
            exact pathReverse l
        | oppositeTurns forward k t s r probeCut kOld tOld sOld rOld vOld sequence ray labels tTurn sTurn
            vNe page probe aIn bIn cIn dIn atQ =>
          have pattern : ConsecutiveFour (!forward) (rev k) (rev t) (rev s) (rev r) := by
            have := k.isLt
            have := t.isLt
            have := s.isLt
            have := r.isLt
            cases forward <;>
              simp only [ConsecutiveFour, rev, reverseIndex_val, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ite_true, ite_false] at sequence ⊢ <;> omega
          have readLabel (i : Fin w.length) : v.get (rev i) = (w.get i).reverseTurn := by
            let ri := rev i
            have index : w.length - 1 - ri.val = i.val := by
              rw [reverseIndex_val]
              have := i.isLt
              omega
            change v[ri.val] = _
            rw [List.getElem_of_eq (show v = reverseWord w from read)]
            simp only [reverseWord, List.getElem_map, List.getElem_reverse]
            congr 1
            exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using index))
          have sameLabels : v.get (rev k) = v.get (rev r) ∨
              ∃ next : Fin v.length, next ≠ j ∧ ConsecutiveJunctions (!forward) (rev r) next ∧
                v.get (rev r) = v.get next ∧ (v.get (rev r)).switchWalls = true := by
            rcases labels with same | ⟨next, nextOld, follows, same, isRay⟩
            · exact Or.inl ((readLabel k).trans ((congrArg Junction.reverseTurn same).trans (readLabel r).symm))
            · refine Or.inr ⟨rev next, retained nextOld, ?_,
                (readLabel r).trans ((congrArg Junction.reverseTurn same).trans (readLabel next).symm),
                (reverseRay r).trans isRay⟩
              have := r.isLt
              have := next.isLt
              cases forward <;>
                simp only [ConsecutiveJunctions, rev, reverseIndex_val, Bool.not_true, Bool.not_false,
                  Bool.false_eq_true, ite_true, ite_false] at follows ⊢ <;> omega
          refine .oppositeTurns (!forward) (rev k) (rev t) (rev s) (rev r) (rev probeCut)
            (retained kOld) (retained tOld) (retained sOld) (retained rOld) (retained vOld)
            pattern ((reverseRay k).trans ray) sameLabels ((reverseRay t).trans tTurn) ((reverseRay s).trans sTurn)
            (fun eq => vNe ((reverseIndex length).injective eq)) (sharedPage page) ?_ ?_ ?_ ?_ ?_ ?_
          · rw [left, right, beforeReverse]
            exact probe.elim (fun e' => Or.inr ⟨congrArg e e'.2, congrArg e e'.1⟩)
              (fun e' => Or.inl ⟨congrArg e e'.2, congrArg e e'.1⟩)
          · rw [left, afterReverse]
            exact pathReverse bIn
          · rw [right, afterReverse]
            exact pathReverse aIn
          · rw [left, afterReverse]
            exact pathReverse dIn
          · rw [right, afterReverse]
            exact pathReverse cIn
          · rw [beforeReverse]
            exact congrArg e atQ
      rw [left, right]
      exact parted.elim (fun l => Or.inr (reverseNonNesting l)) (fun r => Or.inl (reverseNonNesting r))
  have reverseAttachment (attachCases : (((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ)) :
      ((∀ p : Gap v, p ≠ j.succ → p ≠ j.castSucc → GapOverlap xs p j.succ →
        Rising xs hs p j.castSucc) ∨
      ∀ k : Fin v.length, k ≠ j → k.val % 2 = j.val % 2 →
        GapExposesLink xs hs j.castSucc k) ∨
      EndpointCeilingAnchor xs hs j j.succ j.castSucc := by
    rcases attachCases with (paths | exposure) | ⟨q, different, encloses, overlaps, links⟩
    · refine Or.inl (Or.inl fun p notRoof notPort overlap => ?_)
      obtain ⟨q, rfl⟩ := e.surjective p
      rw [attach] at notPort ⊢
      rw [roof] at notRoof overlap
      exact pathReverse (paths q (fun eq => notRoof (congrArg e eq)) (fun eq => notPort (congrArg e eq))
        ((crosses _ _).mp overlap))
    · refine Or.inl (Or.inr fun k different side => ?_)
      obtain ⟨u, rfl⟩ := (reverseIndex length).surjective k
      rw [attach]
      exact reverseExposure (exposure u (fun eq => different (congrArg (reverseIndex length) eq)) (samePage u side))
    · refine Or.inr ⟨e q, ?_, ?_, ?_, ?_⟩
      · rw [roof]
        exact fun eq => different (e.injective eq)
      · rw [attach]
        exact pathReverse encloses
      · intro p ne ov
        obtain ⟨r, rfl⟩ := e.surjective p
        rw [roof] at ne ov
        exact (overlaps r (fun eq => ne (congrArg e eq)) ((crosses _ _).mp ov)).imp
          (congrArg e) pathReverse
      · intro k ne parity
        obtain ⟨u, rfl⟩ := (reverseIndex length).surjective k
        have regions := links u
          (fun heq => ne (congrArg (reverseIndex length) heq)) (samePage u parity)
        rw [attach]
        unfold GapLinkRegionAgreement at regions ⊢
        rw [left, right]
        rcases regions with ⟨⟨neL, neR⟩, free⟩ | ⟨endL, ownR, aroundR⟩ | ⟨endR, ownL, aroundL⟩
        · refine Or.inl ⟨⟨fun eq => neR (e.injective eq), fun eq => neL (e.injective eq)⟩, ?_⟩
          rcases free with ⟨portFree, qFree⟩ | ⟨ray, host⟩ | ⟨l, r⟩ | ⟨l, r⟩
          · exact Or.inl ⟨reverseExposure portFree, reverseExposure qFree⟩
          · exact Or.inr (Or.inl ⟨(reverseRay u).trans ray, host.elim
              (fun l => Or.inr (pathReverse l)) (fun r => Or.inl (pathReverse r))⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨pathReverse l, pathReverse r⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨pathReverse l, pathReverse r⟩))
        · exact Or.inr (Or.inr ⟨congrArg e endL, pathReverse ownR, pathReverse aroundR⟩)
        · exact Or.inr (Or.inl ⟨congrArg e endR, pathReverse ownL, pathReverse aroundL⟩)
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nesting⟩ := exists_layout_of_final_gap_of_attachment_anchor_or_turn
    ord inj valid turnLast topHeight unmarked
    (attachCases.elim (fun cases => Or.inl (reverseAttachment cases)) (fun turns => Or.inr (reverseTurnExposure turns))) (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e idx level (fun p q => (crosses p q).mpr) layout nesting first

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment_or_anchor {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : ((∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k) ∨
      EndpointCeilingAnchor x h turn turn.castSucc turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment_anchor_or_turn order injective checked initial highest within
    (Or.inl attachCases) smaller first

/-- The initial ceiling uses the same attachment constructions after reversal. -/
theorem exists_layout_of_initial_gap_of_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (attachCases : (∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ) ∨
      ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
        GapExposesLink x h turn.succ k)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment_or_anchor order injective checked initial highest within
    (Or.inl attachCases) smaller first

/-- Reversing the drawing transports the rising paths to its initial attachment. -/
theorem exists_layout_of_initial_gap_with_rising_paths_to_attachment {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {turn : Fin w.length}
    (initial : turn.castSucc = 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (paths : ∀ p : Gap w, p ≠ turn.castSucc → p ≠ turn.succ → GapOverlap x p turn.castSucc →
      Rising x h p turn.succ)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_initial_gap_of_attachment order injective checked initial highest within
    (Or.inl paths) smaller first

end MapFolding.ComponentAssembly
