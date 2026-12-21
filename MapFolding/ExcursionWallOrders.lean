import MapFolding.DoubleCapOrders

/-! Wall orders for the interior of an excursion across a separator. -/

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayMatching

/-- Clipping an excursion on the right and staggering its lower
initial endpoint preserves the word and yields both exposed ports
from a compatible order on its capped word. -/
theorem exposed_orders_of_right_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  let full := pre ++ a :: (middle ++ b :: post)
  let head := a.clipped line bound
  let last := b.clipped line bound
  let clipped := head :: (middle ++ [last])
  have clip := slice_inside_right_excursion checked bounded aCross bCross apart goRight
  change slice full line bound = clipped at clip
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := by simp [full]
  have midMem (r : Run) (mem : r ∈ middle) : r ∈ full := by simp [full, mem]
  have ordered := ordered_of_check checked
  have atBound : IsSeparator full bound := by
    intro r mem l h segment split
    have right := (r.point_between_edges (List.all_eq_true.mp ordered r mem)
      (r.segment_endpoints_mem segment).2).2
    exact split.2.not_ge (right.trans (bounded r mem))
  have conditions : RunConditions clipped := clip ▸ (RunConditions.of_check checked).slice separate atBound
  have oldPath := RunConnections.of_check checked
  obtain ⟨opp, _, inside⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have returnLeft : b.forward = false := by
    cases dir : b.forward
    · rfl
    · exact (opp (goRight.trans dir.symm)).elim
  have aDir : a.start < a.finish := of_decide_eq_true goRight
  have bDir : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
  have stagedHead : head = ⟨line, a.finish, a.height, a.marks.filter
      (fun m => line < m.1 && m.1 < bound)⟩ := by
    have endBound : a.finish ≤ bound := (le_max_right _ _).trans (bounded a aMem)
    simp only [head, Run.clipped, goRight, ↓reduceIte, max_eq_left aCross.1.le,
      Run.right, max_eq_right aDir.le, min_eq_right endBound]
  have stagedLast : last = ⟨b.start, line, b.height, b.marks.filter
      (fun m => line < m.1 && m.1 < bound)⟩ := by
    have startBound : b.start ≤ bound := (le_max_left _ _).trans (bounded b bMem)
    simp only [last, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, max_eq_left bCross.1.le,
      Run.right, max_eq_left bDir, min_eq_right startBound]
  have hDir : head.forward = true := by
    rw [stagedHead]
    exact decide_eq_true (show line < a.finish by simpa [Run.right, max_eq_right aDir.le] using aCross.2)
  have lDir : last.forward = false := by
    rw [stagedLast]
    have past : line < b.start := by simpa [Run.right, max_eq_left bDir] using bCross.2
    exact decide_eq_false past.not_gt
  have midRight (r : Run) (mem : r ∈ middle) : line < r.left := by
    simpa only [goRight, ↓reduceIte] using inside r mem
  have pos : 0 < line := aCross.1.pos
  have keep (r : Run) (mem : r ∈ middle) : r.clipped line bound = r :=
    Run.clipped_eq_self_of_bounds (List.all_eq_true.mp ordered r (midMem r mem))
      ⟨(midRight r mem).le, bounded r (midMem r mem)⟩
  have mapClip : (a :: (middle ++ [b])).map (fun r => r.clipped line bound) = clipped := by
    simp only [List.map_cons, List.map_append, clipped, head, last]
    congr 2
    simpa only [show (fun r : Run => r) = id from rfl, List.map_id] using (List.map_congr_left (g := fun r => r) keep)
  have finishesSub : ((a :: middle).map Run.finish).Sublist (full.map Run.finish) := by
    apply List.Sublist.map
    rw [show full = pre ++ ((a :: middle) ++ b :: post) from rfl]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have finishMem {x : Nat} (mem : x ∈ (a :: middle).map Run.finish) : x ∈ stationAbscissas full :=
    List.mem_append_right _ (finishesSub.subset mem)
  have finishList : clipped.map Run.finish = (a :: middle).map Run.finish ++ [line] := by
    simp [clipped, stagedHead, stagedLast]
  have ends : (clipped.map Run.finish).Nodup := by
    rw [finishList, List.nodup_append]
    refine ⟨oldPath.stations.sublist (finishesSub.trans (List.sublist_append_right _ _)), by simp, ?_⟩
    intro x mem y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun eq => fresh (finishMem (eq ▸ mem))
  have clear (r : Run) (mem : r ∈ clipped) (m : Mark) (mark : m ∈ r.marks) :
      m.1 ∉ clipped.map Run.finish := by
    obtain ⟨s, source, positive, rfl⟩ := mem_slice.mp (clip.symm ▸ mem)
    have keepMark : m ∈ s.marks ∧ line < m.1 ∧ m.1 < bound := by simpa using mark
    rw [finishList, List.mem_append, List.mem_singleton]
    exact fun h => h.elim
      (fun hm => oldPath.marks s source m keepMark.1 (finishMem hm))
      (fun eq => keepMark.2.1.ne eq.symm)
  have positive (r : Run) (mem : r ∈ a :: (middle ++ [b])) :
      max line r.left < min bound r.right := by
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [max_eq_left aCross.1.le, min_eq_right (bounded _ aMem)]
      exact aCross.2
    · rcases List.mem_append.mp rest with mid | atEnd
      · rw [max_eq_right (midRight r mid).le, min_eq_right (bounded r (midMem r mid))]
        have ne := r.start_ne_finish (List.all_eq_true.mp ordered r (midMem r mid))
        unfold Run.left Run.right
        omega
      · obtain rfl := List.mem_singleton.mp atEnd
        rw [max_eq_left bCross.1.le, min_eq_right (bounded _ bMem)]
        exact bCross.2
  have edges (u v : Run) (edge : (u,v) ∈ clipped.zip clipped.tail) :
      joins clipped u v = true := by
    rw [← mapClip, ← List.map_tail, List.zip_map] at edge
    obtain ⟨⟨s,t⟩, pair, pairEq⟩ := List.mem_map.mp edge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pairEq
    have original : (s,t) ∈ full.zip full.tail := by
      rw [show full = pre ++ a :: (middle ++ b :: post) from rfl, zip_tail_at_crossing]
      apply List.mem_append_right
      rw [show a :: (middle ++ b :: post) = (a :: middle) ++ b :: post from rfl, zip_tail_at_crossing]
      exact List.mem_append_left _ pair
    have sMem := (List.of_mem_zip pair).1
    have tMem : t ∈ middle ++ [b] := (List.of_mem_zip pair).2
    have tStart : line ≤ t.start := by
      rcases List.mem_append.mp tMem with mid | atEnd
      · exact (midRight t mid).le.trans (min_le_left _ _)
      · obtain rfl := List.mem_singleton.mp atEnd
        exact (max_eq_left bDir : t.right = t.start) ▸ bCross.2.le
    have joined := joins_of_check checked original
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
    have same := joined.1.1
    rw [← clip]
    exact joins_slice_of_positive checked original (same ▸ tStart)
      ((le_max_right _ _).trans (bounded s (List.of_mem_zip original).1))
      (positive s sMem) (positive t (List.mem_cons_of_mem _ tMem))
  dsimp only
  rw [clip] at orders ⊢
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  exact exposed_orders_of_left_return conditions hDir lDir (congrArg Run.start stagedHead)
    (congrArg Run.finish stagedLast) pos midRight (by simpa only [head, last, Run.clipped_height] using rise) ends clear edges orders first

/-- In length induction, the inside of a rightward rising excursion
with a whole run outside it has a wall order exposing both ports. -/
theorem exposed_orders_of_shorter_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short)
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty :=
  exposed_orders_of_right_excursion checked bounded aCross bCross apart separate fresh goRight rise
    (smaller _ (capped_word_of_slice_inside_right_excursion_shorter checked bounded aCross bCross
      apart separate goRight exterior)) first

end MapFolding.RayDiagram
