import MapFolding.PackedCutUnroll
import MapFolding.PackedRelayRoots

/-! Unconditional consequences of `MinimalContainments.rootPotential`:
any excursion leaving and returning to a root without revisiting it must
cross on the same page, and any single contiguous intermediate visit
between equal-root columns must also enter and exit on the same page.
Hence strict page alternation along consecutive root crossings forces
all root visits to be distinct, making every root crossing terminal and
unspanned in a minimum-split stack. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c g h u : Column w} {i j k : Fin w.length} {r : Column w → Column w}

private theorem potential_const_of_iff {H : Column w → Column w → ℤ}
    (step : ∀ (k : Fin w.length) (u : Column w),
      H k.succ u - H k.castSucc u =
        (k.val % 2 : ℤ) *
          ((if r k.succ = u then 1 else 0) - (if r k.castSucc = u then 1 else 0)))
    (le : a.val ≤ b.val)
    (same : ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val →
      (r k.castSucc = u ↔ r k.succ = u)) :
    H a u = H b u := by
  suffices ∀ n (b : Column w), b.val = a.val + n →
      (∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val →
        (r k.castSucc = u ↔ r k.succ = u)) →
      H a u = H b u from this (b.val - a.val) b (by omega) same
  intro n
  induction n with
  | zero =>
    intro b eq _
    exact congrArg (fun x => H x u) (Fin.ext (by omega))
  | succ n ih =>
    intro b eq hsame
    let k : Fin w.length := ⟨a.val + n, by omega⟩
    have h1 : H a u = H k.castSucc u :=
      ih k.castSucc (by simp [k]) (fun m lm mb => hsame m lm (by simp [k] at mb; omega))
    have hiff : r k.castSucc = u ↔ r k.succ = u :=
      hsame k (by simp [k]) (by simp [k]; omega)
    have hstep := step k u
    have h2 : H k.castSucc u = H k.succ u := by
      by_cases hu : r k.castSucc = u
      · have hv := hiff.mp hu
        simp only [hu,hv,↓reduceIte,sub_self,mul_zero] at hstep
        omega
      · have hv := mt hiff.mpr hu
        simp only [hu,hv,↓reduceIte,sub_self,mul_zero] at hstep
        omega
    exact h1.trans (h2.trans (congrArg (fun x => H x u) (Fin.ext (by simp [k]; omega))))

namespace MinimalContainments

/-- Leaving a root at `i` and returning to it at `j` with no intermediate
visit to that root forces both crossings to lie on the same page. -/
theorem excursion_same_page (red : MinimalContainments s) (F : Forest s r)
    (lt : i.val < j.val) (eq : r i.castSucc = r j.succ)
    (avoid : ∀ c : Column w, i.val < c.val → c.val ≤ j.val → r c ≠ r i.castSucc) :
    i.val % 2 = j.val % 2 := by
  obtain ⟨H,hconst,hstep⟩ := red.rootPotential F
  let g := r i.castSucc
  have h0 : H i.castSucc g = H j.succ g := hconst eq g
  have hi := hstep i g
  have hne1 : r i.succ ≠ g := avoid i.succ (by simp) (by simp; omega)
  have hmid : H i.succ g = H j.castSucc g :=
    potential_const_of_iff hstep (by simp; omega) fun k lk kj =>
      iff_of_false (avoid k.castSucc (by simp at lk ⊢; omega) (by simp at kj ⊢; omega))
        (avoid k.succ (by simp at lk ⊢; omega) (by simp at kj ⊢; omega))
  have hj := hstep j g
  have hne2 : r j.castSucc ≠ g := avoid j.castSucc (by simp; omega) (by simp)
  have heq1 : r i.castSucc = g := rfl
  have heq2 : r j.succ = g := eq.symm
  simp only [heq1,hne1,hne2,heq2,↓reduceIte] at hi hj
  omega

/-- Between two columns `a` and `b` in the same root, a root `h` visited
exclusively as the contiguous segment `(i, j]` must enter at `i` and exit
at `j` on the same page. -/
theorem single_visit_same_page (red : MinimalContainments s) (F : Forest s r)
    (ai : a.val ≤ i.val) (lt : i.val < j.val) (jb : j.val + 1 ≤ b.val)
    (eq : r a = r b)
    (inV : ∀ c : Column w, i.val < c.val → c.val ≤ j.val → r c = h)
    (outL : ∀ c : Column w, a.val ≤ c.val → c.val ≤ i.val → r c ≠ h)
    (outR : ∀ c : Column w, j.val < c.val → c.val ≤ b.val → r c ≠ h) :
    i.val % 2 = j.val % 2 := by
  obtain ⟨H,hconst,hstep⟩ := red.rootPotential F
  have h0 : H a h = H b h := hconst eq h
  have hL : H a h = H i.castSucc h :=
    potential_const_of_iff hstep (by simp; omega) fun k ak ki =>
      iff_of_false (outL k.castSucc (by simp; omega) (by simp at ki ⊢; omega))
        (outL k.succ (by simp; omega) (by simp at ki ⊢; omega))
  have hM : H i.succ h = H j.castSucc h :=
    potential_const_of_iff hstep (by simp; omega) fun k ik kj =>
      iff_of_true (inV k.castSucc (by simp at ik ⊢; omega) (by simp at kj ⊢; omega))
        (inV k.succ (by simp at ik ⊢; omega) (by simp at kj ⊢; omega))
  have hR : H j.succ h = H b h :=
    potential_const_of_iff hstep (by simp; omega) fun k jk kb =>
      iff_of_false (outR k.castSucc (by simp at jk ⊢; omega) (by simp; omega))
        (outR k.succ (by simp at jk ⊢; omega) (by simp; omega))
  have hi := hstep i h
  have hj := hstep j h
  have h1 : r i.castSucc ≠ h := outL i.castSucc (by simp; omega) (by simp)
  have h2 : r i.succ = h := inV i.succ (by simp) (by simp; omega)
  have h3 : r j.castSucc = h := inV j.castSucc (by simp; omega) (by simp)
  have h4 : r j.succ ≠ h := outR j.succ (by simp) (by simp; omega)
  simp only [h1,h2,h3,h4,↓reduceIte] at hi hj
  omega

/-- If consecutive root crossings `i < j` lie on opposite pages, then any
pair of equal-root columns `a ≤ i` and `b ≥ j + 1` must revisit the middle
root `r i.succ` elsewhere in `[a, i]` or `[j + 1, b]`. -/
theorem revisit_across_page_change (red : MinimalContainments s) (F : Forest s r)
    (cc : ConsecutiveCrossings r i j) (diff : i.val % 2 ≠ j.val % 2)
    (ai : a.val ≤ i.val) (jb : j.val + 1 ≤ b.val) (eq : r a = r b) :
    ∃ c : Column w, r c = r i.succ ∧
      ((a.val ≤ c.val ∧ c.val ≤ i.val) ∨ (j.val < c.val ∧ c.val ≤ b.val)) := by
  by_contra no
  obtain ⟨lt,_,_,mid⟩ := cc
  have inV : ∀ c : Column w, i.val < c.val → c.val ≤ j.val → r c = r i.succ := fun c ic cj =>
    (Forest.same_root_of_no_crossing
      (fun m am mc => mid m (by simp at am; omega) (by omega)) (by simp; omega)).symm
  have outL : ∀ c : Column w, a.val ≤ c.val → c.val ≤ i.val → r c ≠ r i.succ :=
    fun c ac ci hc => no ⟨c,hc,.inl ⟨ac,ci⟩⟩
  have outR : ∀ c : Column w, j.val < c.val → c.val ≤ b.val → r c ≠ r i.succ :=
    fun c jc cb hc => no ⟨c,hc,.inr ⟨jc,cb⟩⟩
  exact diff (red.single_visit_same_page F ai lt jb eq inV outL outR)

/-- Under strict page alternation between consecutive root crossings,
all visits to roots are distinct: equal roots at `a ≤ b` force the same
root throughout `[a, b]`. -/
theorem distinct_visits_of_alternating (red : MinimalContainments s) (F : Forest s r)
    (alt : ∀ ⦃i j : Fin w.length⦄, ConsecutiveCrossings r i j → i.val % 2 ≠ j.val % 2)
    (ac : a.val ≤ c.val) (cb : c.val ≤ b.val) (eq : r a = r b) :
    r c = r a := by
  classical
  by_contra ne
  let P := Finset.univ.filter fun p : Column w × Column w =>
    p.1.val ≤ p.2.val ∧ r p.1 = r p.2 ∧
      ∃ d : Column w, p.1.val ≤ d.val ∧ d.val ≤ p.2.val ∧ r d ≠ r p.1
  have hne : P.Nonempty :=
    ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ac.trans cb,eq,c,ac,cb,ne⟩⟩
  obtain ⟨⟨x,y⟩,mxy,smallest⟩ := Finset.exists_min_image P (fun p => p.2.val - p.1.val) hne
  obtain ⟨xy,rxy,d,xd,dy,rdx⟩ := (Finset.mem_filter.mp mxy).2
  dsimp only at xy rxy xd dy rdx
  have xdy : x.val < d.val ∧ d.val < y.val := by
    refine ⟨lt_of_le_of_ne xd fun h => rdx (congrArg r (Fin.ext h.symm)),
      lt_of_le_of_ne dy fun h => rdx ((congrArg r (Fin.ext h)).trans rxy.symm)⟩
  have avoid : ∀ u : Column w, x.val < u.val → u.val < y.val → r u ≠ r x := by
    intro u xu uy rux
    by_cases du : d.val ≤ u.val
    · have mu : (x,u) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,xu.le,rux.symm,d,xd,du,rdx⟩
      have := smallest (x,u) mu
      dsimp at this
      omega
    · have mu : (u,y) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,uy.le,rux.trans rxy,d,by dsimp; omega,dy,
          fun h => rdx (h.trans rux)⟩
      have := smallest (u,y) mu
      dsimp at this
      omega
  let i : Fin w.length := ⟨x.val,by omega⟩
  have hx : i.castSucc = x := Fin.ext rfl
  have cri : RootCrossing r i := by
    intro h
    exact avoid i.succ (by simp [i]) (by simp [i]; omega) (hx ▸ h.symm)
  let jEnd : Fin w.length := ⟨y.val - 1,by omega⟩
  have hjEnd : jEnd.succ = y := Fin.ext (by simp [jEnd]; omega)
  have crEnd : RootCrossing r jEnd := by
    intro h
    exact avoid jEnd.castSucc (by dsimp [jEnd]; omega) (by dsimp [jEnd]; omega)
      (h.trans (hjEnd.symm ▸ rxy.symm))
  let C := Finset.univ.filter fun k : Fin w.length => i.val < k.val ∧ RootCrossing r k
  have hC : C.Nonempty := ⟨jEnd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [i,jEnd]; omega,crEnd⟩⟩
  obtain ⟨j,mj,firstJ⟩ := Finset.exists_min_image C Fin.val hC
  obtain ⟨ij,crj⟩ := (Finset.mem_filter.mp mj).2
  have jy : j.val ≤ jEnd.val := firstJ jEnd (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by dsimp [i,jEnd]; omega,crEnd⟩)
  have cc : ConsecutiveCrossings r i j := by
    refine ⟨ij,cri,crj,fun k ik kj crk => ?_⟩
    exact (firstJ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ik,crk⟩)).not_gt kj
  obtain ⟨u,ru,side⟩ := red.revisit_across_page_change F cc (alt cc)
    (by dsimp [i]; omega) (by dsimp [jEnd] at jy; omega) rxy
  rcases side with ⟨xu,ui⟩ | ⟨ju,uy⟩
  · have ux : u = x := Fin.ext (by dsimp [i] at ui; omega)
    exact cri (hx.symm ▸ (ux ▸ ru))
  · have uy' : u.val < y.val := lt_of_le_of_ne uy fun h =>
      avoid i.succ (by simp [i]) (by simp [i]; omega) (ru.symm.trans ((congrArg r (Fin.ext h)).trans rxy.symm))
    have sameJ : r i.succ = r j.castSucc :=
      Forest.same_root_of_no_crossing
        (fun m am mj' => cc.2.2.2 m (by simp at am; omega) (by simp at mj'; omega))
        (by simp; omega)
    have mu : (i.succ,u) ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp; omega,ru.symm,
        j.succ,by simp; omega,by simp; omega,fun h => crj (sameJ.symm.trans h.symm)⟩
    have := smallest (i.succ,u) mu
    dsimp [i] at this
    omega

/-- Under strict alternation, no ray can split across a root crossing. -/
theorem crossing_no_split_left (red : MinimalContainments s) (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : ¬ Split s k i := by
  intro sp
  have ne : k ≠ i := fun eq => Split.irrefl (eq ▸ sp)
  have eqs : (r k.castSucc = r i.castSucc ∧ r k.succ = r i.succ) ∨
      (r k.castSucc = r i.succ ∧ r k.succ = r i.castSucc) :=
    sp.2.2.2.imp (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
      (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
  rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with lt | lt <;>
    rcases eqs with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp; omega) (by simp) h2).trans h2)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp; omega) (by simp) h1).trans h1)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp) (by simp; omega) h1.symm).symm)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp) (by simp; omega) h2.symm).symm)

/-- Under strict alternation, no root crossing can split across any ray. -/
theorem crossing_no_split_right (red : MinimalContainments s) (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : ¬ Split s i k := by
  intro sp
  have ne : i ≠ k := fun eq => Split.irrefl (eq ▸ sp)
  have eqs : (r i.castSucc = r k.castSucc ∧ r i.succ = r k.succ) ∨
      (r i.castSucc = r k.succ ∧ r i.succ = r k.castSucc) :=
    sp.2.2.2.imp (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
      (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
  rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with lt | lt <;>
    rcases eqs with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp) (by simp; omega) h1).symm)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp) (by simp; omega) h1).symm)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp; omega) (by simp) h2.symm).trans h2.symm)
  · exact cr ((red.distinct_visits_of_alternating F alt (by simp; omega) (by simp) h2.symm).trans h2.symm)

/-- Under strict alternation, every root crossing is a terminal ray. -/
theorem crossing_terminal (red : MinimalContainments s) (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : TerminalRay s i :=
  ⟨F.crossing_ray cr,fun _ => red.crossing_no_split_left F alt cr⟩

theorem crossing_exposedPrefix (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : ExposedPrefix s i :=
  F.exposedPrefix_of_no_return cr fun _ _ cab _ sp => alt cab sp.2.2.1.symm

theorem crossing_exposedSuffix (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : ExposedSuffix s i :=
  F.exposedSuffix_of_no_return cr fun _ _ cab _ sp => alt cab sp.2.2.1

/-- Under strict alternation, in a minimum-split stack with minimal containments,
no split can straddle any root crossing. -/
theorem crossing_not_spanned (red : MinimalContainments s) (minim : FewestSplits s)
    (F : Forest s r)
    (alt : ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → a.val % 2 ≠ b.val % 2)
    (cr : RootCrossing r i) : ¬ Spanned s i :=
  (crossing_exposedPrefix F alt cr).not_spanned (red.crossing_terminal F alt cr) minim

end MinimalContainments

end MapFolding.RayDiagram.Sweep.Packed
