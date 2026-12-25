import MapFolding.PackedRelayPrefix
import MapFolding.PackedUnroll

/-! Apply exposed-piece propagation to crossings between outermost
tunnels (roots of the tunnel forest). Every visit to a single root has
both attachment columns exposed relative to its internal row links. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c g g' : Column w} {i j k : Fin w.length} {d f l : Bool}
    {root : Column w → Column w}

/-- A junction where the word steps between two distinct root subtrees. -/
def RootCrossing (root : Column w → Column w) (i : Fin w.length) : Prop :=
  root i.castSucc ≠ root i.succ

/-- Two root crossings with no root crossing strictly between them. -/
def ConsecutiveCrossings (root : Column w → Column w) (i j : Fin w.length) : Prop :=
  i.val < j.val ∧ RootCrossing root i ∧ RootCrossing root j ∧
  ∀ k : Fin w.length, i.val < k.val → k.val < j.val → ¬ RootCrossing root k

namespace Forest

theorem same_root_of_no_crossing
    (no : ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → ¬ RootCrossing root k)
    (le : a.val ≤ b.val) : root a = root b := by
  suffices ∀ n (b : Column w), b.val = a.val + n →
      (∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → ¬ RootCrossing root k) →
      root a = root b from this (b.val - a.val) b (by omega) no
  intro n
  induction n with
  | zero =>
    intro b eq _
    exact congrArg root (Fin.ext (by omega))
  | succ n ih =>
    intro b eq hno
    let k : Fin w.length := ⟨a.val + n, by omega⟩
    have eq1 : root a = root k.castSucc :=
      ih k.castSucc (by simp [k]) (fun m lm mb => hno m lm (by simp [k] at mb; omega))
    have eq2 : root k.castSucc = root k.succ :=
      by_contra fun ne => hno k (by simp [k]) (by simp [k]; omega) ne
    exact eq1.trans (eq2.trans (congrArg root (Fin.ext (by simp [k]; omega))))

theorem not_between_outside (sep : Separate s g g')
    (ag : Under s a g) (bg : Under s b g) (cg' : Under s c g') (d f l : Bool) :
    ¬ BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c) := by
  have ne : depth s g ≠ depth s g' := wall_diff s sep.ne false false
  rcases lt_or_gt_of_ne ne with lt | lt
  · have ha := sep.order ag cg' d l lt
    have hb := sep.order bg cg' f l lt
    unfold BetweenWalls; omega
  · have ha := sep.symm.order cg' ag l d lt
    have hb := sep.symm.order cg' bg l f lt
    unfold BetweenWalls; omega

end Forest

/-- A partition into intervals of the wall order. Labels need not be enclosing
columns. This flexibility lets a zone absorb a block placed beside its boundary. -/
structure Zones (s : TunnelWallOrder first w.get) (r : Column w → Column w) : Prop where
  outside : ∀ ⦃a b c : Column w⦄, r a = r b → r a ≠ r c → ∀ d f l,
    ¬ BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c)

theorem Forest.zones (F : Forest s root) : Zones s root where
  outside := by
    intro a b c ab ac d f l
    exact Forest.not_between_outside (F.apart ac) (F.under a) (ab.symm ▸ F.under b) (F.under c) d f l

namespace Zones

theorem same (F : Zones s root) (ha : Under s a b) : root a = root b := by
  rcases ha with rfl | hab
  · rfl
  by_contra ne
  apply F.outside (a := b) (c := a) rfl (Ne.symm ne) false true false
  have ord := s.ordered a
  simp only [Inner, InsideTunnel, wallInterval, wallAt, BetweenWalls, Fin.lt_def] at *
  omega

theorem apart (F : Zones s root) (h : root a ≠ root b) : Separate s a b :=
  ⟨fun u => h (F.same u), fun u => h (F.same u).symm⟩

theorem flank {x y : Column w} (F : Zones s root) (hne : root x ≠ root y)
    (hay : root a = root y) :
    (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
    (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x) := by
  have ha : root x ≠ root a := by rw [hay]; exact hne
  have ne : depth s x ≠ depth s a := wall_diff s (F.apart ha).ne false false
  rcases lt_or_gt_of_ne ne with lt | lt
  · have hn := F.outside hay ha.symm false false false
    refine ⟨fun _ => (F.apart ha).order (.inl rfl) (.inl rfl) true false lt, ?_⟩
    exact fun h => (hn (.inr ⟨h,lt⟩)).elim
  · have hn := F.outside hay ha.symm false false false
    refine ⟨?_, fun _ => (F.apart ha.symm).order (.inl rfl) (.inl rfl) true false lt⟩
    exact fun h => (hn (.inl ⟨lt,h⟩)).elim

theorem crossing_ray (F : Zones s root) (h : RootCrossing root i) :
    (w.get i).switchWalls = true :=
  Ends.is_ray (i := i) (.inl ⟨rfl,rfl⟩)
    (F.apart h)

theorem crossing_exposed_left (F : Zones s root) (cr : RootCrossing root j)
    (ne : k ≠ j) (page : k.val % 2 = j.val % 2)
    (rk1 : root k.castSucc = root j.castSucc) (rk2 : root k.succ = root j.castSucc)
    (d f : Bool) :
    ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s f j.castSucc) := fun h =>
  F.outside (rk1.trans rk2.symm) (by rw [rk1]; exact cr) _ _ _
    ((s.link_between_iff ne page d f).mp h)

theorem crossing_exposed_right (F : Zones s root) (cr : RootCrossing root i)
    (ne : k ≠ i) (page : k.val % 2 = i.val % 2)
    (rk1 : root k.castSucc = root i.succ) (rk2 : root k.succ = root i.succ)
    (d f : Bool) :
    ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s f i.succ) := by
  have ray := F.crossing_ray cr
  have eq : ((!f) ^^ (w.get i).switchWalls) = f := by rw [ray]; cases f <;> rfl
  intro h
  rw [← eq] at h
  exact F.outside (rk1.trans rk2.symm) (by rw [rk1]; exact cr.symm) _ _ _
    ((s.link_between_iff ne page d (!f)).mpr h)

theorem crossing_not_inner_left (F : Zones s root) (cr : RootCrossing root j)
    (same : root i.succ = root j.castSucc) (rayI : (w.get i).switchWalls = true)
    (page : i.val % 2 = j.val % 2) (no : ¬ Split s j i) :
    ¬ Inner s j.castSucc i.succ := by
  intro inn
  have out : ¬ Inner s j.succ i.succ := fun h =>
    cr (same.symm.trans (F.same (.inr h)).symm)
  exact no (split_of_exit (.inl ⟨rfl,rfl⟩) inn out (.inr ⟨rfl,rfl⟩) page.symm rayI)

theorem crossing_not_inner_right (F : Zones s root) (cr : RootCrossing root i)
    (same : root i.succ = root j.castSucc) (rayJ : (w.get j).switchWalls = true)
    (page : i.val % 2 = j.val % 2) (no : ¬ Split s i j) :
    ¬ Inner s i.succ j.castSucc := by
  intro inn
  have out : ¬ Inner s i.castSucc j.castSucc := fun h =>
    cr ((F.same (.inr h)).trans same.symm)
  exact no (split_of_exit (.inr ⟨rfl,rfl⟩) inn out (.inl ⟨rfl,rfl⟩) page rayJ)

/-- The first crossing between zones already has an exposed prefix in `s`. -/
theorem exposedPrefix_first (F : Zones s root) (cr : RootCrossing root j)
    (firstC : ∀ k : Fin w.length, k.val < j.val → ¬ RootCrossing root k) :
    ExposedPrefix s j := by
  apply ExposedPrefix.of_uncovered
  intro k lt page d f
  have rk1 : root k.castSucc = root j.castSucc :=
    Forest.same_root_of_no_crossing (fun m _ mb => firstC m (by simp at mb; omega)) (by simp; omega)
  have rk2 : root k.succ = root j.castSucc :=
    Forest.same_root_of_no_crossing (fun m _ mb => firstC m (by simp at mb; omega)) (by simp; omega)
  exact F.crossing_exposed_left cr (Fin.ne_of_lt lt) page rk1 rk2 d f

/-- The last crossing between zones already has an exposed suffix in `s`. -/
theorem exposedSuffix_last (F : Zones s root) (cr : RootCrossing root i)
    (lastC : ∀ k : Fin w.length, i.val < k.val → ¬ RootCrossing root k) :
    ExposedSuffix s i := by
  apply ExposedSuffix.of_uncovered
  intro k lt page d f
  have rk1 : root i.succ = root k.castSucc :=
    Forest.same_root_of_no_crossing (fun m am _ => lastC m (by simp at am; omega)) (by simp; omega)
  have rk2 : root i.succ = root k.succ :=
    Forest.same_root_of_no_crossing (fun m am _ => lastC m (by simp at am; omega)) (by simp; omega)
  exact F.crossing_exposed_right cr (Fin.ne_of_gt lt) page rk1.symm rk2.symm d f

/-- Propagate an exposed prefix across a single zone visit between consecutive
zone crossings, provided the outgoing crossing does not split across the incoming one. -/
theorem exposedPrefix_step (F : Zones s root) (h : ExposedPrefix s i)
    (cc : ConsecutiveCrossings root i j) (no : ¬ Split s j i) :
    ExposedPrefix s j := by
  obtain ⟨lt,ci,cj,mid⟩ := cc
  have same : root i.succ = root j.castSucc :=
    Forest.same_root_of_no_crossing (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega))
      (by simp; omega)
  have inVisit (k : Fin w.length) (ik : i.val < k.val) (kj : k.val < j.val) :
      root k.castSucc = root i.succ ∧ root k.succ = root i.succ := by
    constructor
    · exact (Forest.same_root_of_no_crossing
        (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega)) (by simp; omega)).symm
    · exact (Forest.same_root_of_no_crossing
        (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega)) (by simp; omega)).symm
  exact h.relay lt (F.crossing_ray ci)
    (fun k ik kj page d f =>
      let ⟨r1,r2⟩ := inVisit k ik kj
      F.crossing_exposed_right ci (Fin.ne_of_gt ik) page r1 r2 d f)
    (fun k ik kj page d f =>
      let ⟨r1,r2⟩ := inVisit k ik kj
      F.crossing_exposed_left cj (Fin.ne_of_lt kj) page (r1.trans same) (r2.trans same) d f)
    (fun page => F.crossing_not_inner_left cj same (F.crossing_ray ci) page no)

/-- Propagate an exposed suffix backwards across a single zone visit between
consecutive zone crossings, provided the incoming crossing does not split across the outgoing one. -/
theorem exposedSuffix_step (F : Zones s root) (h : ExposedSuffix s j)
    (cc : ConsecutiveCrossings root i j) (no : ¬ Split s i j) :
    ExposedSuffix s i := by
  obtain ⟨lt,ci,cj,mid⟩ := cc
  have same : root i.succ = root j.castSucc :=
    Forest.same_root_of_no_crossing (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega))
      (by simp; omega)
  have inVisit (k : Fin w.length) (ik : i.val < k.val) (kj : k.val < j.val) :
      root k.castSucc = root i.succ ∧ root k.succ = root i.succ := by
    constructor
    · exact (Forest.same_root_of_no_crossing
        (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega)) (by simp; omega)).symm
    · exact (Forest.same_root_of_no_crossing
        (fun m am mb => mid m (by simp at am; omega) (by simp at mb; omega)) (by simp; omega)).symm
  exact h.relay lt (F.crossing_ray cj)
    (fun k ik kj page d f =>
      let ⟨r1,r2⟩ := inVisit k ik kj
      F.crossing_exposed_left cj (Fin.ne_of_lt kj) page (r1.trans same) (r2.trans same) d f)
    (fun k ik kj page d f =>
      let ⟨r1,r2⟩ := inVisit k ik kj
      F.crossing_exposed_right ci (Fin.ne_of_gt ik) page r1 r2 d f)
    (fun page => F.crossing_not_inner_right ci same (F.crossing_ray cj) page no)

/-- Inductive exposed-prefix propagation along all zone crossings up to `j`. -/
theorem exposedPrefix_of_no_return (F : Zones s root) (cr : RootCrossing root j)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → b.val ≤ j.val → ¬ Split s b a) :
    ExposedPrefix s j := by
  classical
  suffices ∀ n (j : Fin w.length), j.val = n → RootCrossing root j →
      (∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → b.val ≤ j.val → ¬ Split s b a) →
      ExposedPrefix s j from this j.val j rfl cr no
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j eq crj hno
    let prev := Finset.univ.filter fun a : Fin w.length => a.val < j.val ∧ RootCrossing root a
    by_cases ne : prev.Nonempty
    · obtain ⟨i,mi,largest⟩ := Finset.exists_max_image prev Fin.val ne
      obtain ⟨lt,cri⟩ := (Finset.mem_filter.mp mi).2
      have cc : ConsecutiveCrossings root i j := by
        refine ⟨lt,cri,crj,fun k ik kj crk => ?_⟩
        have mk : k ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj,crk⟩
        exact (largest k mk).not_gt ik
      have hi : ExposedPrefix s i :=
        ih i.val (by omega) i rfl cri fun a b cab bi => hno cab (bi.trans lt.le)
      exact F.exposedPrefix_step hi cc (hno cc le_rfl)
    · apply F.exposedPrefix_first crj
      intro k lt crk
      exact ne ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,crk⟩⟩

/-- Inductive exposed-suffix propagation backwards along all zone crossings from `i`. -/
theorem exposedSuffix_of_no_return (F : Zones s root) (cr : RootCrossing root i)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → i.val ≤ a.val → ¬ Split s a b) :
    ExposedSuffix s i := by
  classical
  suffices ∀ n (i : Fin w.length), w.length - i.val = n → RootCrossing root i →
      (∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → i.val ≤ a.val → ¬ Split s a b) →
      ExposedSuffix s i from this (w.length - i.val) i rfl cr no
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i eq cri hno
    let next := Finset.univ.filter fun b : Fin w.length => i.val < b.val ∧ RootCrossing root b
    by_cases ne : next.Nonempty
    · obtain ⟨j,mj,smallest⟩ := Finset.exists_min_image next Fin.val ne
      obtain ⟨lt,crj⟩ := (Finset.mem_filter.mp mj).2
      have cc : ConsecutiveCrossings root i j := by
        refine ⟨lt,cri,crj,fun k ik kj crk => ?_⟩
        have mk : k ∈ next := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik,crk⟩
        exact (smallest k mk).not_gt kj
      have hj : ExposedSuffix s j :=
        ih (w.length - j.val) (by omega) j rfl crj fun a b cab ja => hno cab (lt.le.trans ja)
      exact F.exposedSuffix_step hj cc (hno cc le_rfl)
    · apply F.exposedSuffix_last cri
      intro k lt crk
      exact ne ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,crk⟩⟩

theorem not_spanned_of_no_prefix_return (F : Zones s root) (cr : RootCrossing root j)
    (term : TerminalRay s j) (minim : FewestSplits s)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → b.val ≤ j.val → ¬ Split s b a) :
    ¬ Spanned s j :=
  (F.exposedPrefix_of_no_return cr no).not_spanned term minim

theorem not_spanned_of_no_suffix_return (F : Zones s root) (cr : RootCrossing root i)
    (term : TerminalRay s i) (minim : FewestSplits s)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → i.val ≤ a.val → ¬ Split s a b) :
    ¬ Spanned s i :=
  (F.exposedSuffix_of_no_return cr no).not_spanned term minim

/-- Any spanned terminal zone crossing in a minimum-split stack must be preceded
by a consecutive pair of zone crossings where the later splits across the earlier. -/
theorem exists_prefix_return_split (F : Zones s root) (cr : RootCrossing root j)
    (term : TerminalRay s j) (minim : FewestSplits s) (span : Spanned s j) :
    ∃ a b : Fin w.length, ConsecutiveCrossings root a b ∧ b.val ≤ j.val ∧ Split s b a := by
  by_contra no
  exact F.not_spanned_of_no_prefix_return cr term minim
    (fun a b cab bj sp => no ⟨a,b,cab,bj,sp⟩) span

/-- Any spanned terminal zone crossing in a minimum-split stack must be followed
by a consecutive pair of zone crossings where the earlier splits across the later. -/
theorem exists_suffix_return_split (F : Zones s root) (cr : RootCrossing root i)
    (term : TerminalRay s i) (minim : FewestSplits s) (span : Spanned s i) :
    ∃ a b : Fin w.length, ConsecutiveCrossings root a b ∧ i.val ≤ a.val ∧ Split s a b := by
  by_contra no
  exact F.not_spanned_of_no_suffix_return cr term minim
    (fun a b cab ia sp => no ⟨a,b,cab,ia,sp⟩) span

end Zones

/- Specialize the propagation results to the forest of outermost tunnels. -/
namespace Forest

theorem crossing_ray (F : Forest s root) (h : RootCrossing root i) :
    (w.get i).switchWalls = true :=
  F.zones.crossing_ray h

theorem crossing_exposed_left (F : Forest s root) (cr : RootCrossing root j)
    (ne : k ≠ j) (page : k.val % 2 = j.val % 2)
    (rk1 : root k.castSucc = root j.castSucc) (rk2 : root k.succ = root j.castSucc)
    (d f : Bool) :
    ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s f j.castSucc) :=
  F.zones.crossing_exposed_left cr ne page rk1 rk2 d f

theorem crossing_exposed_right (F : Forest s root) (cr : RootCrossing root i)
    (ne : k ≠ i) (page : k.val % 2 = i.val % 2)
    (rk1 : root k.castSucc = root i.succ) (rk2 : root k.succ = root i.succ)
    (d f : Bool) :
    ¬ BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s f i.succ) :=
  F.zones.crossing_exposed_right cr ne page rk1 rk2 d f

theorem crossing_not_inner_left (F : Forest s root) (cr : RootCrossing root j)
    (same : root i.succ = root j.castSucc) (rayI : (w.get i).switchWalls = true)
    (page : i.val % 2 = j.val % 2) (no : ¬ Split s j i) :
    ¬ Inner s j.castSucc i.succ :=
  F.zones.crossing_not_inner_left cr same rayI page no

theorem crossing_not_inner_right (F : Forest s root) (cr : RootCrossing root i)
    (same : root i.succ = root j.castSucc) (rayJ : (w.get j).switchWalls = true)
    (page : i.val % 2 = j.val % 2) (no : ¬ Split s i j) :
    ¬ Inner s i.succ j.castSucc :=
  F.zones.crossing_not_inner_right cr same rayJ page no

theorem exposedPrefix_first (F : Forest s root) (cr : RootCrossing root j)
    (firstC : ∀ k : Fin w.length, k.val < j.val → ¬ RootCrossing root k) :
    ExposedPrefix s j :=
  F.zones.exposedPrefix_first cr firstC

theorem exposedSuffix_last (F : Forest s root) (cr : RootCrossing root i)
    (lastC : ∀ k : Fin w.length, i.val < k.val → ¬ RootCrossing root k) :
    ExposedSuffix s i :=
  F.zones.exposedSuffix_last cr lastC

theorem exposedPrefix_step (F : Forest s root) (h : ExposedPrefix s i)
    (cc : ConsecutiveCrossings root i j) (no : ¬ Split s j i) :
    ExposedPrefix s j :=
  F.zones.exposedPrefix_step h cc no

theorem exposedSuffix_step (F : Forest s root) (h : ExposedSuffix s j)
    (cc : ConsecutiveCrossings root i j) (no : ¬ Split s i j) :
    ExposedSuffix s i :=
  F.zones.exposedSuffix_step h cc no

theorem exposedPrefix_of_no_return (F : Forest s root) (cr : RootCrossing root j)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → b.val ≤ j.val → ¬ Split s b a) :
    ExposedPrefix s j :=
  F.zones.exposedPrefix_of_no_return cr no

theorem exposedSuffix_of_no_return (F : Forest s root) (cr : RootCrossing root i)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → i.val ≤ a.val → ¬ Split s a b) :
    ExposedSuffix s i :=
  F.zones.exposedSuffix_of_no_return cr no

theorem not_spanned_of_no_prefix_return (F : Forest s root) (cr : RootCrossing root j)
    (term : TerminalRay s j) (minim : FewestSplits s)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → b.val ≤ j.val → ¬ Split s b a) :
    ¬ Spanned s j :=
  F.zones.not_spanned_of_no_prefix_return cr term minim no

theorem not_spanned_of_no_suffix_return (F : Forest s root) (cr : RootCrossing root i)
    (term : TerminalRay s i) (minim : FewestSplits s)
    (no : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings root a b → i.val ≤ a.val → ¬ Split s a b) :
    ¬ Spanned s i :=
  F.zones.not_spanned_of_no_suffix_return cr term minim no

theorem exists_prefix_return_split (F : Forest s root) (cr : RootCrossing root j)
    (term : TerminalRay s j) (minim : FewestSplits s) (span : Spanned s j) :
    ∃ a b : Fin w.length, ConsecutiveCrossings root a b ∧ b.val ≤ j.val ∧ Split s b a :=
  F.zones.exists_prefix_return_split cr term minim span

theorem exists_suffix_return_split (F : Forest s root) (cr : RootCrossing root i)
    (term : TerminalRay s i) (minim : FewestSplits s) (span : Spanned s i) :
    ∃ a b : Fin w.length, ConsecutiveCrossings root a b ∧ i.val ≤ a.val ∧ Split s a b :=
  F.zones.exists_suffix_return_split cr term minim span

end Forest

end MapFolding.RayDiagram.Sweep.Packed
