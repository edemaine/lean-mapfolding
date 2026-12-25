import MapFolding.PackedGrownPiece
import MapFolding.PackedRayCount

/-! In a minimum-split stack, a terminal ray spanned by a split
requires an east turn to its left and a west turn to its right. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}

theorem Outward.prefix (s : TunnelWallOrder first w.get)
    (no : ∀ k : Fin w.length, k.val < i.val → w.get k ≠ .east) :
    Outward s (fun a => a.val ≤ i.val) i.castSucc Fin.val := by
  refine ⟨Fin.val_injective,fun _ m => m,?_⟩
  intro k a b e ma mb lt
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨rfl,?_⟩
    have e : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
    have step := s.step k
    have ex := no k (by simpa using mb)
    cases letter : w.get k with
    | east => exact (ex letter).elim
    | west =>
      rw [letter] at step
      exact Inner.asymm (s := s) step
    | north | south =>
      exact fun h => (e.ray_apart (by rw [letter]; rfl) s).2 (.inr h)
  · simp at lt

theorem Outward.suffix (s : TunnelWallOrder first w.get)
    (no : ∀ k : Fin w.length, i.val < k.val → w.get k ≠ .west) :
    Outward s (fun a => ¬ a.val ≤ i.val) i.succ (fun a => w.length - a.val) := by
  refine ⟨?_,?_,?_⟩
  · intro a b eq
    apply Fin.ext
    dsimp at eq
    omega
  · intro a m
    simp only [Fin.val_succ]
    omega
  intro k a b e ma mb lt
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [Fin.val_castSucc,Fin.val_succ] at lt
    omega
  · refine ⟨by simp only [Fin.val_castSucc,Fin.val_succ]; omega,?_⟩
    have e : Ends k k.succ k.castSucc := .inr ⟨rfl,rfl⟩
    have step := s.step k
    have ex := no k (by simpa using mb)
    cases letter : w.get k with
    | west => exact (ex letter).elim
    | east =>
      rw [letter] at step
      exact Inner.asymm (s := s) step
    | north | south =>
      exact fun h => (e.ray_apart (by rw [letter]; rfl) s).2 (.inr h)

def Guarded (w : List Junction) (i : Fin w.length) :=
  (∃ a : Fin w.length, a.val < i.val ∧ w.get a = .east) ∧
  (∃ b : Fin w.length, i.val < b.val ∧ w.get b = .west)

theorem TerminalRay.guarded (term : TerminalRay s i) (minim : FewestSplits s)
    (pair : Split s k j) (span : Straddles k i j) : Guarded w i := by
  unfold Straddles at span
  constructor
  · by_contra no
    have walk := Outward.prefix (i := i) s (fun a lt eq => no ⟨a,lt,eq⟩)
    obtain ⟨z,h⟩ := walk.compact (WordCut.prefix i) term
    apply (minim z).not_gt (h.improve (WordCut.prefix i) pair ?_)
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  · by_contra no
    have walk := Outward.suffix (i := i) s (fun a lt eq => no ⟨a,lt,eq⟩)
    obtain ⟨z,h⟩ := walk.compact (WordCut.prefix i).reverse term
    apply (minim z).not_gt (h.improve (WordCut.prefix i).reverse pair ?_)
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega

/-- Tests for a terminal descendant of any fork. -/
def GuardedChild (w : List Junction) (j i : Fin w.length) :=
  (w.get i).switchWalls = true ∧ i.val % 2 = j.val % 2 ∧
  2 ≤ i.val ∧ i.val + 2 < w.length ∧ Guarded w i ∧ i ∉ rayBlock w j

def GuardedPair (w : List Junction) (j : Fin w.length) (gap : Nat) :=
  ∃ i k : Fin w.length, i.val < k.val ∧ GuardedChild w j i ∧ GuardedChild w j k ∧
    (i.val + gap ≤ j.val ∨ j.val + gap ≤ i.val) ∧
    (k.val + gap ≤ j.val ∨ j.val + gap ≤ k.val) ∧
    ∀ a : Fin w.length, i.val + 1 = a.val → a.val + 1 = k.val → (w.get a).switchWalls = true

/-- A deepest fork needs two guarded children. Any neighbouring
ray also has a fork, possibly with a smaller gap to its children. -/
def GuardedFork (w : List Junction) :=
  ∃ j : Fin w.length, (w.get j).switchWalls = true ∧ GuardedPair w j 4 ∧
    ∀ a : Fin w.length, (a.val + 1 = j.val ∨ j.val + 1 = a.val) →
      (w.get a).switchWalls = true → GuardedPair w a 2

instance (w : List Junction) (i : Fin w.length) : Decidable (Guarded w i) := by
  unfold Guarded
  infer_instance

instance (w : List Junction) (j i : Fin w.length) : Decidable (GuardedChild w j i) := by
  unfold GuardedChild
  infer_instance

instance (w : List Junction) (j : Fin w.length) (gap : Nat) : Decidable (GuardedPair w j gap) := by
  unfold GuardedPair
  infer_instance

instance (w : List Junction) : Decidable (GuardedFork w) := by
  unfold GuardedFork
  infer_instance

theorem TerminalRay.child (h : TerminalRay s i) (minim : FewestSplits s)
    (ij : Split s i j) : GuardedChild w j i := by
  have span : Straddles i i j := ⟨min_le_left _ _,le_max_left _ _⟩
  have far := h.away minim ij span
  refine ⟨h.1,ij.2.2.1,far.1,far.2,h.guarded minim ij span,?_⟩
  intro m
  apply (h.along (j := j) minim ?_).2 i ij
  intro a lo hi
  exact (Finset.mem_filter.mp m).2 a (by omega) (by omega)

theorem guardedPair_of_fork (minim : FewestSplits s) (fork : ¬ LinearBelow s j)
    {gap : Nat} (space : ∀ ⦃i⦄, TerminalRay s i → Split s i j →
      i.val + gap ≤ j.val ∨ j.val + gap ≤ i.val) : GuardedPair w j gap := by
  by_contra no
  apply fork
  intro i k ij kj diff
  by_contra apart
  obtain ⟨a,ma,aj,ta⟩ := terminal_below ij
  obtain ⟨b,mb,bj,tb⟩ := terminal_below kj
  have ne : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (disjoint_subtrees diff apart) ma mb
  apply no
  rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with l | l
  · exact ⟨a,b,l,ta.child minim aj,tb.child minim bj,space ta aj,space tb bj,
      fun _ => ta.between tb aj bj⟩
  · exact ⟨b,a,l,tb.child minim bj,ta.child minim aj,space tb bj,space ta aj,
      fun _ => tb.between ta bj aj⟩

theorem DeepFork.guarded (h : DeepFork s j) (minim : FewestSplits s)
    (red : ReducedNesting s) : GuardedFork w := by
  refine ⟨j,h.ray,guardedPair_of_fork minim h.fork (fun _ t ij => t.spacing minim red ij h),?_⟩
  intro a adj ray
  have fork : ¬ LinearBelow s a := by
    have ne : j ≠ a := fun eq => by subst a; omega
    rcases adj with l | r
    · exact h.next minim (.inl ⟨rfl,rfl⟩) (.inr ⟨Fin.ext l.symm,rfl⟩) ne ray
    · exact h.next minim (.inr ⟨rfl,rfl⟩) (.inl ⟨Fin.ext r,rfl⟩) ne ray
  apply guardedPair_of_fork minim fork
  intro i _ ia
  have page := ia.2.2.1
  have diff : i.val ≠ a.val := fun eq => Split.irrefl ((Fin.ext eq : i = a) ▸ ia)
  omega

theorem exists_free_of_no_guarded (old : TunnelWallOrder first w.get) (no : ¬ GuardedFork w) :
    ∃ s : TunnelWallOrder first w.get, ForkFree s := by
  obtain ⟨s,minim,small⟩ := minimum_exists old
  refine ⟨s,?_⟩
  by_contra bad
  obtain ⟨_,h⟩ := deepFork_exists bad
  exact no (h.guarded minim small.reduced)

open List in
theorem solveWordCached_of_no_guarded (old : TunnelWallOrder false w.get)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [.east,.west] <:+: w) (no : ¬ GuardedFork w) :
    solveWordCached w = true := by
  obtain ⟨_,span⟩ := (exists_spans_iff_exists_forkFree head tail noEW).mpr
    (exists_free_of_no_guarded old no)
  exact span.solve

/-- With no E before a W, a split would have no possible terminal
descendant. This does not require any reduction of the word. -/
theorem FewestSplits.no_split_of_turn_order (minim : FewestSplits s)
    (order : ∀ a b : Fin w.length, w.get a = .east → w.get b = .west → b.val < a.val) :
    ¬ Split s i j := by
  intro sp
  obtain ⟨k,_,kj,t⟩ := terminal_below sp
  obtain ⟨⟨a,l,e⟩,b,r,u⟩ := (t.child minim kj).2.2.2.2.1
  exact (order a b e u).not_gt (l.trans r)

open List

/-- There must be three rays strictly between one E and a later W. -/
theorem GuardedFork.three (h : GuardedFork w)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w) :
    ∃ a i m k b : Fin w.length, w.get a = .east ∧ w.get b = .west ∧
      a.val < i.val ∧ i.val < m.val ∧ m.val < k.val ∧ k.val < b.val ∧
      (w.get i).switchWalls = true ∧ (w.get m).switchWalls = true ∧ (w.get k).switchWalls = true := by
  obtain ⟨j,_,⟨i,k,lt,⟨ri,pi,_,_,⟨⟨a,l,e⟩,_⟩,_⟩,⟨rk,pk,_,_,⟨_,b,r,u⟩,_⟩,_,_,mid⟩,_⟩ := h
  have gap : ∃ m : Fin w.length, i.val < m.val ∧ m.val < k.val ∧ (w.get m).switchWalls = true := by
    by_cases big : i.val + 4 ≤ k.val
    · exact gap_ray reduced noEW big
    let m : Fin w.length := ⟨i.val+1,by omega⟩
    exact ⟨m,by dsimp [m]; omega,by dsimp [m]; omega,mid m rfl (by dsimp [m]; omega)⟩
  obtain ⟨m,im,mk,rm⟩ := gap
  exact ⟨a,i,m,k,b,e,u,l,im,mk,r,ri,rm,rk⟩

def guardedRays (w : List Junction) :=
  Finset.univ.filter fun i : Fin w.length => (w.get i).switchWalls = true ∧ Guarded w i

theorem GuardedFork.count (h : GuardedFork w)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w) :
    3 ≤ (guardedRays w).card := by
  obtain ⟨a,i,m,k,b,e,u,ai,im,mk,kb,ri,rm,rk⟩ := h.three reduced noEW
  have mem (x : Fin w.length) (ax : a.val < x.val) (xb : x.val < b.val)
      (r : (w.get x).switchWalls = true) : x ∈ guardedRays w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,⟨a,ax,e⟩,b,xb,u⟩
  have sub : ({i,m,k} : Finset _) ⊆ guardedRays w := by
    intro x mx
    simp only [Finset.mem_insert,Finset.mem_singleton] at mx
    rcases mx with rfl | rfl | rfl <;> exact mem _ (by omega) (by omega) (by assumption)
  have size : ({i,m,k} : Finset _).card = 3 := by
    simp [Fin.ext_iff,show i.val ≠ m.val by omega,show i.val ≠ k.val by omega,show m.val ≠ k.val by omega]
  exact size.symm.trans_le (Finset.card_le_card sub)

theorem solveWordCached_of_two_guarded_rays (old : TunnelWallOrder false w.get)
    (head : w.head?.any Junction.switchWalls = true) (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east,.west] <:+: w)
    (few : (guardedRays w).card ≤ 2) : solveWordCached w = true :=
  solveWordCached_of_no_guarded old head tail noEW
    (fun h => (Nat.not_succ_le_self 2) ((h.count reduced noEW).trans few))

end MapFolding.RayDiagram.Sweep.Packed
