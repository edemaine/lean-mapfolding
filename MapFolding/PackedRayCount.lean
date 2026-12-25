import MapFolding.PackedEndpointEscape

/-! An innermost fork in a reduced word requires four distinct
interior rays, in addition to the first and last ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {p q : Nat}

open List

private theorem gap_ray (reduced : TurnContraction.NoEqualTurnPair w)
    (noEW : ¬ [.east,.west] <:+: w) (gap : i.val + 4 ≤ k.val) :
    ∃ a : Fin w.length, i.val < a.val ∧ a.val < k.val ∧ (w.get a).switchWalls = true := by
  by_contra no
  have pair {a b : Fin w.length} (l : i.val < a.val) (r : b.val < k.val)
      (adj : a.val + 1 = b.val) : w.get a = .west ∧ w.get b = .east := by
    have left : (w.get a).switchWalls ≠ true := fun h => no ⟨a,l,by omega,h⟩
    have right : (w.get b).switchWalls ≠ true := fun h => no ⟨b,by omega,r,h⟩
    have part : [w.get a,w.get b] <:+: w := by
      apply List.infix_iff_getElem?.mpr
      refine ⟨a.val,by simp; omega,?_⟩
      intro u hu
      have small : u < 2 := hu
      rcases show u = 0 ∨ u = 1 by omega with rfl | rfl
      · simp
      · simp [Nat.add_comm 1,adj]
    have eq (east : Bool) : ¬ [if east then .east else .west,if east then .east else .west] <:+: w := by
      rintro ⟨x,y,h⟩
      exact reduced ⟨x,y,east,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.symm⟩
    cases a' : w.get a <;> cases b' : w.get b <;>
      simp only [a',b',Junction.switchWalls,ne_eq,not_true_eq_false,not_false_eq_true,reduceCtorEq, and_self] at left right part ⊢
    all_goals first | contradiction | exact (eq true part).elim | exact (eq false part).elim
  let a : Fin w.length := ⟨i.val+1,by omega⟩
  let b : Fin w.length := ⟨i.val+2,by omega⟩
  let c : Fin w.length := ⟨i.val+3,by omega⟩
  have l := pair (a := a) (b := b) (by dsimp [a]; omega) (by dsimp [b]; omega) rfl
  have r := pair (a := b) (b := c) (by dsimp [b]; omega) (by dsimp [c]; omega) rfl
  cases l.2.symm.trans r.1

/-- If two terminal descendants are just two junctions apart,
the step joining them must also be a ray. -/
theorem TerminalRay.between (l : TerminalRay s i) (r : TerminalRay s k)
    (ij : Split s i j) (kj : Split s k j) {a : Fin w.length}
    (left : i.val + 1 = a.val) (right : a.val + 1 = k.val) : (w.get a).switchWalls = true := by
  have step : Ends a i.succ k.castSucc :=
    .inl ⟨Fin.ext left,Fin.ext right.symm⟩
  apply step.is_ray (s := s)
  have ne : i.succ ≠ k.castSucc := step.different
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact ij.separate kj (r.2 _) (.inl ⟨rfl,rfl⟩) (.inr (h.resolve_left ne))
  · exact kj.separate ij (l.2 _) (.inr ⟨rfl,rfl⟩) (.inl (h.resolve_left ne.symm))

private theorem ray_count {S : List (Fin w.length)} (distinct : S.Nodup)
    (incl : S ⊆ (List.finRange w.length).filter (fun i => (w.get i).switchWalls)) :
    S.length ≤ (w.filter Junction.switchWalls).length := by
  let f := fun i : Fin w.length => (w.get i).switchWalls
  have le := List.Subperm.length_le (List.subperm_of_subset distinct incl)
  have eq : ((List.finRange w.length).filter f).length = (w.filter Junction.switchWalls).length := by
    have h := List.filter_map (p := Junction.switchWalls) (f := w.get) (l := List.finRange w.length)
    rw [List.map_get_finRange] at h
    rw [h,List.length_map]
    rfl
  exact le.trans_eq eq

private theorem count_six (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (a b c d : Fin w.length) (l : 0 < a.val) (m : a.val < b.val) (n : b.val < c.val)
    (q : c.val < d.val) (r : d.val + 1 < w.length)
    (ra : (w.get a).switchWalls = true) (rb : (w.get b).switchWalls = true)
    (rc : (w.get c).switchWalls = true) (rd : (w.get d).switchWalls = true) :
    6 ≤ (w.filter Junction.switchWalls).length := by
  have pos : 0 < w.length := by omega
  have ne : w ≠ [] := List.length_pos_iff.mp pos
  let x : Fin w.length := ⟨0,pos⟩
  let y : Fin w.length := ⟨w.length-1,by omega⟩
  have rx : (w.get x).switchWalls = true := by
    simpa [x,List.head?_eq_getElem?,List.getElem?_eq_getElem pos] using head
  have ry : (w.get y).switchWalls = true := by
    simpa [y,List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem] using tail
  let S := [x,a,b,c,d,y]
  have distinct : S.Nodup := by
    simp [S,Fin.ext_iff,x,y]
    omega
  let f := fun i : Fin w.length => (w.get i).switchWalls
  have incl : S ⊆ (List.finRange w.length).filter f := by
    intro i mi
    refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact ray_count distinct incl

private theorem count_seven (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (a b c d e : Fin w.length) (l : 0 < a.val) (m : a.val < b.val) (n : b.val < c.val)
    (q : c.val < d.val) (de : d.val < e.val) (r : e.val + 1 < w.length)
    (ra : (w.get a).switchWalls = true) (rb : (w.get b).switchWalls = true)
    (rc : (w.get c).switchWalls = true) (rd : (w.get d).switchWalls = true)
    (re : (w.get e).switchWalls = true) :
    7 ≤ (w.filter Junction.switchWalls).length := by
  have pos : 0 < w.length := by omega
  have ne : w ≠ [] := List.length_pos_iff.mp pos
  let x : Fin w.length := ⟨0,pos⟩
  let y : Fin w.length := ⟨w.length-1,by omega⟩
  have rx : (w.get x).switchWalls = true := by
    simpa [x,List.head?_eq_getElem?,List.getElem?_eq_getElem pos] using head
  have ry : (w.get y).switchWalls = true := by
    simpa [y,List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem] using tail
  let S := [x,a,b,c,d,e,y]
  have distinct : S.Nodup := by
    simp [S,Fin.ext_iff,x,y]
    omega
  let f := fun i : Fin w.length => (w.get i).switchWalls
  have incl : S ⊆ (List.finRange w.length).filter f := by
    intro i mi
    refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact ray_count distinct incl

private theorem terminal_count (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w)
    (noEW : ¬ [.east,.west] <:+: w) (minim : FewestSplits s) (red : ReducedNesting s)
    (deep : DeepFork s j) (l : TerminalRay s i) (r : TerminalRay s k)
    (ij : Split s i j) (kj : Split s k j) (lt : i.val < k.val) :
    6 ≤ (w.filter Junction.switchWalls).length ∧
    (0 < j.val → j.val + 1 < w.length → 7 ≤ (w.filter Junction.switchWalls).length) := by
  obtain ⟨_,m,left,_,lo,_⟩ := l.candidate minim red ij deep
  obtain ⟨_,n,_,right,hi,_⟩ := r.candidate minim red kj deep
  have middle : ∃ a : Fin w.length, i.val < a.val ∧ a.val < k.val ∧
      (w.get a).switchWalls = true := by
    by_cases gap : i.val + 4 ≤ k.val
    · exact gap_ray reduced noEW gap
    let a : Fin w.length := ⟨i.val+1,by omega⟩
    exact ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,l.between r ij kj rfl (by dsimp [a]; omega)⟩
  rcases lo with before | after
  · obtain ⟨b,ib,bj,rb⟩ := gap_ray reduced noEW before
    rcases hi with before' | after'
    · obtain ⟨a,ia,ak,ra⟩ := middle
      obtain ⟨c,kc,cj,rc⟩ := gap_ray reduced noEW before'
      refine ⟨count_six head tail i a k c left ia ak kc (by omega) l.1 ra r.1 rc,?_⟩
      intro _ last
      exact count_seven head tail i a k c j left ia ak kc cj last l.1 ra r.1 rc deep.ray
    · obtain ⟨c,jc,ck,rc⟩ := gap_ray reduced noEW after'
      have all := count_seven head tail i b j c k left ib bj jc ck right l.1 rb deep.ray rc r.1
      exact ⟨by omega,fun _ _ => all⟩
  · obtain ⟨a,ia,ak,ra⟩ := middle
    obtain ⟨b,jb,bi,rb⟩ := gap_ray reduced noEW after
    refine ⟨count_six head tail b i a k (by omega) bi ia ak right rb l.1 ra r.1,?_⟩
    intro first _
    exact count_seven head tail j b i a k first jb bi ia ak right deep.ray rb l.1 ra r.1

theorem DeepFork.six_rays (deep : DeepFork s j) (minim : FewestSplits s)
    (red : ReducedNesting s) (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w) :
    6 ≤ (w.filter Junction.switchWalls).length ∧
    (0 < j.val → j.val + 1 < w.length → 7 ≤ (w.filter Junction.switchWalls).length) := by
  by_contra no
  apply deep.fork
  intro i k ij kj diff
  by_contra apart
  obtain ⟨a,ma,aj,ta⟩ := terminal_below ij
  obtain ⟨b,mb,bj,tb⟩ := terminal_below kj
  have ne : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (disjoint_subtrees diff apart) ma mb
  apply no
  rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with l | l
  · exact terminal_count head tail reduced noEW minim red deep ta tb aj bj l
  · exact terminal_count head tail reduced noEW minim red deep tb ta bj aj l

/-- No enumeration or split-count bound is needed. -/
theorem exists_free_of_five_rays (old : TunnelWallOrder first w.get)
    (head : w.head?.any Junction.switchWalls = true) (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w)
    (few : (w.filter Junction.switchWalls).length ≤ 5) :
    ∃ s : TunnelWallOrder first w.get, ForkFree s := by
  obtain ⟨s,minim,small⟩ := minimum_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨_,h⟩ := deepFork_exists bad
  exact (Nat.not_succ_le_self 5) ((h.six_rays minim small.reduced head tail reduced noEW).1.trans few)

theorem solveWordCached_of_five_rays (old : TunnelWallOrder false w.get)
    (head : w.head?.any Junction.switchWalls = true) (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w)
    (few : (w.filter Junction.switchWalls).length ≤ 5) : solveWordCached w = true := by
  obtain ⟨_,span⟩ := (exists_spans_iff_exists_forkFree head tail noEW).mpr
    (exists_free_of_five_rays old head tail reduced noEW few)
  exact span.solve

end MapFolding.RayDiagram.Sweep.Packed
