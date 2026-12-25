import MapFolding.PackedGuarded

/-! Turning twice at a peak can force both neighbouring rays to split
away from it. A word cut free of splits need not occur at a ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

/-- If x and y turn into the same outer tunnel and y meets a ray
on the page of the turn from x, that ray prevents y from enclosing x. -/
theorem peak_not_inside (turn : Ends j x g) (xg : Inner s x g)
    (yg : Inner s y g) (e : Ends k y v) (ray : (w.get k).switchWalls = true)
    (page : j.val % 2 = k.val % 2) : ¬ Inner s x y := by
  have tj : (w.get j).switchWalls = false := by
    cases h : (w.get j).switchWalls
    · rfl
    · exact ((turn.ray_apart h s).1 (.inr xg)).elim
  have ne : j ≠ k := by rintro rfl; simp_all
  have link := s.between_turn_tunnels_iff ne page tj
  intro xy
  have mid : BetweenTunnels (wallInterval s.wallRank y)
      (wallInterval s.wallRank j.castSucc) (wallInterval s.wallRank j.succ) := by
    rcases turn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨xy,yg⟩
    · exact .inr ⟨xy,yg⟩
  rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Bool.noConfusion (ray.symm.trans (link.1 mid).2)
  · exact Bool.noConfusion (ray.symm.trans (link.2 mid).2)

/-- A ray from x on the page of the turn from y cannot leave the peak. -/
theorem peak_closed (l : Ends j x g) (r : Ends k g y)
    (xg : Inner s x g) (yg : Inner s y g) (ne : x ≠ y)
    (a : Ends i x u) (pa : i.val % 2 = k.val % 2)
    {b : Fin w.length} (e : Ends b y v) (ray : (w.get b).switchWalls = true)
    (pb : j.val % 2 = b.val % 2) : Inner s u g := by
  by_contra out
  have o : Outlet s g (k.val % 2) x := ⟨xg,i,u,pa,a,out⟩
  exact peak_not_inside l xg yg e ray pb ((o.under_turn r rfl yg).resolve_left ne)

/-- A ray between two turns on the opposite page cannot have both
its endpoints inside both outer tunnels. -/
theorem valley_exit (s : TunnelWallOrder first w.get)
    (e : Ends i x y) (ray : (w.get i).switchWalls = true)
    (ne : j ≠ k) (page : j.val % 2 = k.val % 2)
    (tj : (w.get j).switchWalls = false) (tk : (w.get k).switchWalls = false)
    (l : turnInner w.get j = x) (r : turnInner w.get k = y)
    (diff : turnOuter w.get j ≠ turnOuter w.get k)
    (right : Inner s x (turnOuter w.get k)) : ¬ Inner s y (turnOuter w.get j) := by
  intro left
  have inside : Inner s x (turnOuter w.get j) := l ▸ s.turn_inner_inside j tj
  have sep := e.ray_apart ray s
  rcases Under.compare (.inr inside) (.inr right) with h | h
  · have sub := s.same_side_turns_force_inside ne.symm page.symm tk tj (h.resolve_left diff) (r.symm ▸ left)
    rw [l,r] at sub
    exact sep.2 (.inr sub)
  · have sub := s.same_side_turns_force_inside ne page tj tk (h.resolve_left diff.symm) (l.symm ▸ right)
    rw [l,r] at sub
    exact sep.1 (.inr sub)

theorem split_of_exit (e : Ends i x y) (xg : Inner s x g) (out : ¬ Inner s y g)
    (l : Ends j g v) (page : i.val % 2 = j.val % 2)
    (ray : (w.get j).switchWalls = true) : Split s i j := by
  have o : Outlet s g (j.val % 2) x := ⟨xg,i,y,page,e,out⟩
  obtain ⟨k,_,a,kj,_⟩ := o.split rfl ray l
  have eq := e.reverse.unique (page.trans kj.2.2.1.symm) (a.imp And.left And.left)
  exact eq ▸ kj

def Spanned (s : TunnelWallOrder first w.get) (i : Fin w.length) :=
  ∃ k j, Split s k j ∧ Straddles k i j

open List

/-- The interval between two terminal branches is spanned at every
junction, including turns. It contains at least three guarded rays. -/
theorem FewestSplits.fork_band (minim : FewestSplits s) (bad : ¬ ForkFree s)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w) :
    ∃ i m k : Fin w.length, i ∈ guardedRays w ∧ m ∈ guardedRays w ∧ k ∈ guardedRays w ∧
      i.val < m.val ∧ m.val < k.val ∧
      ∀ a : Fin w.length, i.val ≤ a.val → a.val ≤ k.val → Spanned s a := by
  by_contra no
  apply bad
  rw [forkFree_iff_terminal]
  intro i k j ij kj ti tk
  have band {i k : Fin w.length} (ij : Split s i j) (kj : Split s k j)
      (ti : TerminalRay s i) (tk : TerminalRay s k) (lt : i.val < k.val) : False := by
    have cross (a : Fin w.length) (l : i.val ≤ a.val) (r : a.val ≤ k.val) : Spanned s a := by
      rcases le_total a.val j.val with h | h
      · exact ⟨i,j,ij,by unfold Straddles; omega⟩
      · exact ⟨k,j,kj,by unfold Straddles; omega⟩
    have mid : ∃ m : Fin w.length, i.val < m.val ∧ m.val < k.val ∧ (w.get m).switchWalls = true := by
      by_cases big : i.val + 4 ≤ k.val
      · exact gap_ray reduced noEW big
      have p := ij.2.2.1
      have q := kj.2.2.1
      let m : Fin w.length := ⟨i.val+1,by omega⟩
      exact ⟨m,by dsimp [m]; omega,by dsimp [m]; omega,
        ti.between tk ij kj rfl (by dsimp [m]; omega)⟩
    obtain ⟨m,im,mk,rm⟩ := mid
    have li := (ti.child minim ij).2.2.2.2.1
    have rk := (tk.child minim kj).2.2.2.2.1
    obtain ⟨a,l,e⟩ := li.1
    obtain ⟨b,r,u⟩ := rk.2
    have gm : Guarded w m := ⟨⟨a,l.trans im,e⟩,b,mk.trans r,u⟩
    exact no ⟨i,m,k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ti.1,li⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rm,gm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,tk.1,rk⟩,im,mk,cross⟩
  rcases lt_trichotomy i.val k.val with l | eq | l
  · exact (band ij kj ti tk l).elim
  · exact Fin.ext eq
  · exact (band kj ij tk ti l).elim

theorem solveWordCached_of_separators {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w)
    (cuts : ∀ i m k : Fin w.length, i ∈ guardedRays w → m ∈ guardedRays w → k ∈ guardedRays w →
      i.val < m.val → m.val < k.val →
      ∃ a : Fin w.length, i.val ≤ a.val ∧ a.val ≤ k.val ∧ ¬ Spanned s a) :
    solveWordCached w = true := by
  have free : ForkFree s := by
    by_contra bad
    obtain ⟨i,m,k,l,c,r,im,mk,full⟩ := minim.fork_band bad reduced noEW
    obtain ⟨a,x,y,no⟩ := cuts i m k l c r im mk
    exact no (full a x y)
  obtain ⟨_,span⟩ := (exists_spans_iff_exists_forkFree head tail noEW).mpr ⟨s,free⟩
  exact span.solve

namespace DoubleValley

def word : List Junction := [.north,.east,.north,.west,.east,.north,.west,.north]

local instance : NeZero word.length := ⟨by decide⟩

private def rank : Ranking 9 := fun (row,col) =>
  if row = 0 then
    ([4,5,6,3,17,11,14,13,12] : List (Fin 18)).get col
  else
    ([1,8,7,2,0,10,15,16,9] : List (Fin 18)).get col

def stack : TunnelWallOrder false word.get :=
  ofStack ((checkStack_iff (Assignment.fromJunctions false word.get) rank).mp (by decide))

theorem forced (s : TunnelWallOrder first word.get) : Split s 2 0 ∧ Split s 5 7 := by
  have p : Ends (w := word) 3 3 4 := .inl ⟨rfl,rfl⟩
  have q : Ends (w := word) 4 4 5 := .inl ⟨rfl,rfl⟩
  have l : Ends (w := word) 2 2 3 := .inl ⟨rfl,rfl⟩
  have r : Ends (w := word) 5 5 6 := .inl ⟨rfl,rfl⟩
  have left : Inner s 3 4 := s.step 3
  have right : Inner s 5 4 := s.step 4
  have x := peak_closed p q left right (by decide) l.reverse rfl r rfl rfl
  have y := peak_closed q.reverse p.reverse right left (by decide) r rfl l.reverse rfl rfl
  have exitL : ¬ Inner s 3 1 :=
    valley_exit (j := 1) (k := 3) s l rfl (by decide) rfl rfl rfl rfl rfl (by decide) x
  have exitR : ¬ Inner s 5 7 :=
    valley_exit (j := 6) (k := 4) s r.reverse rfl (by decide) rfl rfl rfl rfl rfl (by decide) y
  exact ⟨split_of_exit l (g := 1) (s.step 1) exitL (.inr ⟨rfl,rfl⟩) rfl rfl,
    split_of_exit r.reverse (g := 7) (s.step 6) exitR (.inl ⟨rfl,rfl⟩) rfl rfl⟩

theorem every_ray_spanned (s : TunnelWallOrder first word.get)
    (i : Fin word.length) (ray : (word.get i).switchWalls = true) :
    Spanned s i := by
  have cases : ∀ a : Fin word.length, (word.get a).switchWalls = true →
      Straddles 2 a 0 ∨ Straddles 5 a 7 := by unfold Straddles; decide
  rcases cases i ray with h | h
  · exact ⟨2,0,(forced s).1,h⟩
  · exact ⟨5,7,(forced s).2,h⟩

theorem peak_unspanned : ∀ i j, Split stack i j → ¬ Straddles i 3 j ∧ ¬ Straddles i 4 j := by
  unfold Split Inner InsideTunnel Straddles
  decide

theorem accepted : solveWordCached word = true :=
  solveWordCached_of_no_guarded stack rfl rfl (by decide) (by decide)

end DoubleValley

end MapFolding.RayDiagram.Sweep.Packed
