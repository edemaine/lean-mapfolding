import MapFolding.PackedChildren
import MapFolding.AlternatingValleys
import MapFolding.RayReflection
import MapFolding.RayTurnPairInsertion

/-! In a minimum-nesting supported stack with no forks, only split
ray pairs have to be checked for agreement of boundary levels. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {p q t : Nat} {x y : Column w}

def SplitLevels (s : TunnelWallOrder first w.get) :=
  ∀ ⦃i j a b g u⦄, Split s i j → Ends i a b → Ends j g u →
    Inner s a g → level w a = level w g

theorem BoundaryLevels.split (h : BoundaryLevels s) : SplitLevels s := by
  intro i j a b g u sp l r ag
  refine h l ag ?_
  intro bg
  have no := sp.not_both (r.imp And.left And.left)
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no ag bg
  · exact no bg ag

private def Agree (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) :=
  ∀ ⦃a⦄, Outlet s g p a → level w a = level w g

private theorem inside_level (ag : Under s a c) (cg : Inner s c g) (o : Outlet s g p a)
    (ih : ∀ c, Inner s c g → ∀ q, Agree s c q) : level w a = level w c := by
  rcases ag with rfl | ac
  · rfl
  · exact ih c cg p (o.descend ac cg)

private theorem tight_level (levels : SplitLevels s) (tight : ¬ Loose s g p)
    (ih : ∀ c, Inner s c g → ∀ q, Agree s c q) : Agree s g p := by
  intro a o
  by_cases inc : IncidentRay g p
  · obtain ⟨j,m,r,u,k⟩ := inc
    obtain ⟨i,b,e,sp,_⟩ := o.split m r k
    exact levels sp e k o.inner
  obtain ⟨i,u,e,m,turn,ug⟩ := inward_of_tight tight inc
  refine (inside_level (o.under_turn e m ug) ug o ih).trans ?_
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact turn_level turn
  · exact (turn_level turn).symm

private theorem agree (minim : Shallow s) (free : ForkFree s) (supp : Supported s)
    (levels : SplitLevels s) (g : Column w) (p : Nat) : Agree s g p := by
  have ih : ∀ c, Inner s c g → ∀ q, Agree s c q :=
    fun c _ q => agree minim free supp levels c q
  by_cases l : Loose s g p
  · intro x ox
    have hp : p < 2 := by
      obtain ⟨i,b,m,_⟩ := ox.link
      omega
    have tight := supp.tight l hp
    obtain ⟨a,o⟩ := l.opposite hp minim.reduced ox.inner
    obtain ⟨c,cg,ac⟩ := child_above o.inner
    have chain := minim.chains free supp
    have xc := l.only_child hp minim.reduced (chain g _) (chain c _) cg o ac ox.inner
    exact (inside_level xc cg.1 ox ih).trans
      ((inside_level ac cg.1 o ih).symm.trans (tight_level levels tight ih o))
  · exact tight_level levels l ih
termination_by radius w - depth s g
decreasing_by
  have := bounded s c
  have := depth_lt ‹Inner s c g›
  omega

theorem spans_iff_splits {s : TunnelWallOrder false w.get}
    (minim : Shallow s) (supp : Supported s) :
    Spans s (walk s) ↔ ForkFree s ∧ SplitLevels s := by
  rw [spans_iff_supported minim supp]
  refine ⟨fun h => ⟨h.1,h.2.split⟩,?_⟩
  rintro ⟨free,levels⟩
  refine ⟨free,?_⟩
  intro i a b g e ag out
  exact agree minim free supp levels g (i.val % 2) ⟨ag,i,b,rfl,e,out⟩

open List in
theorem supported_of_no_EW (s : TunnelWallOrder first w.get)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true) (noEW : ¬ [.east,.west] <:+: w) :
    Supported s := by
  intro g
  have ne : w ≠ [] := by rintro rfl; simp at head
  have len := List.length_pos_of_ne_nil ne
  have ray {i : Fin w.length} {u} (e : Ends i g u) (k : (w.get i).switchWalls = true) :
      ¬ Inner s g u := fun l => (e.ray_apart k s).1 (.inr l)
  by_cases start : g = 0
  · let i : Fin w.length := ⟨0,len⟩
    have e : Ends i g i.succ := .inl ⟨start,rfl⟩
    exact ⟨i,_,e,ray e (by simpa [i,List.head?_eq_getElem?,List.getElem?_eq_getElem len] using head)⟩
  by_cases stop : g = Fin.last w.length
  · let i : Fin w.length := ⟨w.length-1,by omega⟩
    have e : Ends i g i.castSucc := .inr ⟨stop.trans (Fin.ext (by change w.length = w.length-1+1; omega)),rfl⟩
    exact ⟨i,_,e,ray e (by
      simpa [i,List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem] using tail)⟩
  have pos : 0 < g.val := Nat.pos_of_ne_zero fun eq => start (Fin.ext eq)
  have bd : g.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) fun eq => stop (Fin.ext eq)
  let j : Fin w.length := ⟨g.val-1,by omega⟩
  let k : Fin w.length := ⟨g.val,bd⟩
  have left : j.succ = g := Fin.ext (by change g.val-1+1=g.val; omega)
  have right : k.castSucc = g := rfl
  have ej : Ends j g j.castSucc := .inr ⟨left.symm,rfl⟩
  have ek : Ends k g k.succ := .inl ⟨right.symm,rfl⟩
  cases labelJ : w.get j
  · exact ⟨j,_,ej,ray ej (by rw [labelJ]; rfl)⟩
  · exact ⟨j,_,ej,ray ej (by rw [labelJ]; rfl)⟩
  · cases labelK : w.get k
    · exact ⟨k,_,ek,ray ek (by rw [labelK]; rfl)⟩
    · exact ⟨k,_,ek,ray ek (by rw [labelK]; rfl)⟩
    · have step := s.step k
      rw [labelK] at step
      exact ⟨k,_,ek,fun h => h.asymm step⟩
    · have adj : j.val+1 = k.val := congrArg Fin.val (left.trans right.symm)
      apply (noEW (List.infix_iff_getElem?.mpr ⟨j.val,by simp; have := k.isLt; omega,?_⟩)).elim
      intro i hi
      have small : i < 2 := hi
      have cases' : i = 0 ∨ i = 1 := by omega
      rcases cases' with rfl | rfl
      · simp [← List.get_eq_getElem,labelJ]
      · rw [Nat.add_comm 1 j.val,adj,List.getElem?_eq_getElem k.isLt,← List.get_eq_getElem,labelK]
        rfl
  · have step := s.step j
    rw [labelJ] at step
    refine ⟨j,_,ej,?_⟩
    rw [← left]
    exact fun h => h.asymm step

open List in
/-- Completeness reduces directly to words starting with north, ending with a
ray, and containing no adjacent east-west turn pair, by contracting equal turn
pairs and ruling out `east, west` on reduced foldable words. -/
theorem solveAssignment_complete_of_no_EW
    (complete : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_iff_north_endpoint_with_east_before_west.mpr ?_ mv folded
  intro w
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    intro firstNorth lastRay _ flat
    by_cases reduced : TurnContraction.NoEqualTurnPair w
    · have noEW := RayBoundedAlternatingValleys.not_infix_east_west
        (fun bad => bad.not_flatFoldable false flat) reduced (List.infix_refl w)
        (by simp [firstNorth, Junction.switchWalls]) lastRay
      exact complete w firstNorth lastRay noEW flat
    · obtain ⟨leading, trailing, east, rfl⟩ := not_not.mp reduced
      let turn : Junction := if east then .east else .west
      let short := leading ++ trailing
      have contracted : FlatFoldable (Assignment.fromJunctions false short.get) :=
        TurnContraction.flatFoldable_contract_turn_pair false leading trailing east flat
      have shortAccepted : solveWordCached short = true := by
        by_cases valley : [.east, .west] <+ short
        · have shorter : short.length < (leading ++ turn :: turn :: trailing).length := by
            simp [short]
          have head : short.head? = some .north := by
            cases leading with
            | nil => cases east <;> simp at firstNorth
            | cons a rest => simpa [short] using firstNorth
          have last : short.getLast?.any Junction.switchWalls = true := by
            cases trailing with
            | nil => cases east <;> simp [List.getLast?_append, Junction.switchWalls] at lastRay
            | cons a rest => simpa [short, List.getLast?_append] using lastRay
          exact ih short shorter head last valley contracted
        · exact solveWordCached_of_no_east_before_west valley
      exact solveWordCached_insert_turn_pair leading trailing east shortAccepted

open List in
/-- On the remaining words it suffices to find a minimum-nesting stack
whose split relation is a union of chains and respects levels. -/
theorem solveAssignment_complete_of_splits
    (choose : ∀ w : List Junction, w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → ¬ [.east,.west] <:+: w →
      TunnelWallOrder false w.get →
      ∃ s : TunnelWallOrder false w.get, Shallow s ∧ ForkFree s ∧ SplitLevels s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_EW ?_ mv folded
  intro w head tail noEW flat
  obtain ⟨old⟩ := (flatFoldable_iff_tunnelWallOrder false w.get).mp flat
  obtain ⟨s,minim,free,levels⟩ := choose w head tail noEW old
  have supp := supported_of_no_EW s (by rw [head]; rfl) tail noEW
  exact ((spans_iff_splits minim supp).mpr ⟨free,levels⟩).solve

end MapFolding.RayDiagram.Sweep.Packed
