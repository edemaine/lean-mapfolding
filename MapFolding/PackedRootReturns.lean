import MapFolding.PackedRootPath
import MapFolding.PackedRootIncidence
import MapFolding.PackedExposedPeak

/-! Integrate root-crossing return exclusions, same-page peak visits,
projected root-graph uniqueness, and separator-based acceptance.

Under `FewestSplits s` and `Forest s r`:
1. Excluding consecutive root crossings with a later ray splitting across
   an earlier one (`NoLeftReturn`) is equivalent to the dual exclusion
   (`NoRightReturn`) and to every root crossing being unspanned; each
   implies every root crossing is terminal and participates in no split.
2. When no root crossing is spanned, every root other than `r 0` and
   `r (Fin.last w.length)` has projected edges on both pages.
3. Under `MinimalContainments s`, `rootEdge_unique` then yields a unique
   projected target per page at every root.
4. Combined with `solveWordCached_of_separators`, one-sided return
   exclusion plus a root crossing between any three ordered guarded rays
   yields `solveWordCached w = true`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c g u v x y z : Column w} {i j k : Fin w.length} {p : Nat}
    {r : Column w → Column w}

/-- No consecutive root crossings where the later ray splits across the earlier. -/
def NoLeftReturn (s : TunnelWallOrder first w.get) (r : Column w → Column w) : Prop :=
  ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → ¬ Split s b a

/-- No consecutive root crossings where the earlier ray splits across the later. -/
def NoRightReturn (s : TunnelWallOrder first w.get) (r : Column w → Column w) : Prop :=
  ∀ ⦃a b : Fin w.length⦄, ConsecutiveCrossings r a b → ¬ Split s a b

namespace Forest

/-- A split pair preserves root crossings: the inner ray crosses roots
if and only if the outer ray does. -/
theorem split_crossing_iff (F : Forest s r) (sp : Split s k j) :
    RootCrossing r k ↔ RootCrossing r j := by
  have eqs : (r k.castSucc = r j.castSucc ∧ r k.succ = r j.succ) ∨
      (r k.castSucc = r j.succ ∧ r k.succ = r j.castSucc) :=
    sp.2.2.2.imp (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
      (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
  unfold RootCrossing
  rcases eqs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact ne_comm

/-- Under `NoLeftReturn` and `FewestSplits`, every root crossing is terminal. -/
theorem crossing_terminal_of_noLeftReturn (F : Forest s r) (minim : FewestSplits s)
    (noL : NoLeftReturn s r) (cr : RootCrossing r j) : TerminalRay s j := by
  refine ⟨F.crossing_ray cr, ?_⟩
  intro k kj
  obtain ⟨t, _, tj, term⟩ := terminal_below kj
  have crt : RootCrossing r t := (F.split_crossing_iff tj).mpr cr
  have span : Spanned s t := ⟨t, j, tj, by unfold Straddles; omega⟩
  obtain ⟨a, b, cab, _, sp⟩ := F.exists_prefix_return_split crt term minim span
  exact noL cab sp

/-- Under `NoRightReturn` and `FewestSplits`, every root crossing is terminal. -/
theorem crossing_terminal_of_noRightReturn (F : Forest s r) (minim : FewestSplits s)
    (noR : NoRightReturn s r) (cr : RootCrossing r j) : TerminalRay s j := by
  refine ⟨F.crossing_ray cr, ?_⟩
  intro k kj
  obtain ⟨t, _, tj, term⟩ := terminal_below kj
  have crt : RootCrossing r t := (F.split_crossing_iff tj).mpr cr
  have span : Spanned s t := ⟨t, j, tj, by unfold Straddles; omega⟩
  obtain ⟨a, b, cab, _, sp⟩ := F.exists_suffix_return_split crt term minim span
  exact noR cab sp

/-- Under `NoLeftReturn` and `FewestSplits`, no root crossing is spanned. -/
theorem crossing_not_spanned_of_noLeftReturn (F : Forest s r) (minim : FewestSplits s)
    (noL : NoLeftReturn s r) (cr : RootCrossing r j) : ¬ Spanned s j :=
  F.not_spanned_of_no_prefix_return cr (F.crossing_terminal_of_noLeftReturn minim noL cr)
    minim fun _ _ cab _ => noL cab

/-- Under `NoRightReturn` and `FewestSplits`, no root crossing is spanned. -/
theorem crossing_not_spanned_of_noRightReturn (F : Forest s r) (minim : FewestSplits s)
    (noR : NoRightReturn s r) (cr : RootCrossing r j) : ¬ Spanned s j :=
  F.not_spanned_of_no_suffix_return cr (F.crossing_terminal_of_noRightReturn minim noR cr)
    minim fun _ _ cab _ => noR cab

/-- An unspanned root crossing cannot participate in any split pair. -/
theorem crossing_no_split_of_not_spanned (unsp : ¬ Spanned s j) :
    (∀ k, ¬ Split s k j) ∧ (∀ k, ¬ Split s j k) :=
  ⟨fun k sp => unsp ⟨k, j, sp, by unfold Straddles; omega⟩,
   fun k sp => unsp ⟨j, k, sp, by unfold Straddles; omega⟩⟩

theorem crossing_no_split_of_noLeftReturn (F : Forest s r) (minim : FewestSplits s)
    (noL : NoLeftReturn s r) (cr : RootCrossing r j) :
    (∀ k, ¬ Split s k j) ∧ (∀ k, ¬ Split s j k) :=
  crossing_no_split_of_not_spanned (F.crossing_not_spanned_of_noLeftReturn minim noL cr)

theorem crossing_no_split_of_noRightReturn (F : Forest s r) (minim : FewestSplits s)
    (noR : NoRightReturn s r) (cr : RootCrossing r j) :
    (∀ k, ¬ Split s k j) ∧ (∀ k, ¬ Split s j k) :=
  crossing_no_split_of_not_spanned (F.crossing_not_spanned_of_noRightReturn minim noR cr)

/-- Equivalence between `NoLeftReturn` and all root crossings being unspanned. -/
theorem noLeftReturn_iff_crossings_unspanned (F : Forest s r) (minim : FewestSplits s) :
    NoLeftReturn s r ↔ ∀ j : Fin w.length, RootCrossing r j → ¬ Spanned s j :=
  ⟨fun noL _ cr => F.crossing_not_spanned_of_noLeftReturn minim noL cr,
   fun unsp _ b cab sp => unsp b cab.2.2.1 ⟨b, _, sp, by unfold Straddles; omega⟩⟩

/-- Equivalence between `NoRightReturn` and all root crossings being unspanned. -/
theorem noRightReturn_iff_crossings_unspanned (F : Forest s r) (minim : FewestSplits s) :
    NoRightReturn s r ↔ ∀ j : Fin w.length, RootCrossing r j → ¬ Spanned s j :=
  ⟨fun noR _ cr => F.crossing_not_spanned_of_noRightReturn minim noR cr,
   fun unsp a _ cab sp => unsp a cab.2.1 ⟨a, _, sp, by unfold Straddles; omega⟩⟩

/-- In a minimum-split stack, the left and right consecutive-return exclusions
are equivalent. -/
theorem noLeftReturn_iff_noRightReturn (F : Forest s r) (minim : FewestSplits s) :
    NoLeftReturn s r ↔ NoRightReturn s r :=
  (F.noLeftReturn_iff_crossings_unspanned minim).trans
    (F.noRightReturn_iff_crossings_unspanned minim).symm

/-- When no root crossing is spanned, every root other than `r 0` and
`r (Fin.last w.length)` has projected edges on both pages. -/
theorem root_both_pages_of_unspanned (F : Forest s r)
    (unsp : ∀ j : Fin w.length, RootCrossing r j → ¬ Spanned s j)
    (hg : r g = g) (h0 : g ≠ r 0) (hlast : g ≠ r (Fin.last w.length)) :
    ∀ p, p < 2 → ∃ y, RootEdge r p g y := by
  classical
  let Lset := Finset.univ.filter fun i : Fin w.length => i.val < g.val ∧ RootCrossing r i
  have hLne : Lset.Nonempty := by
    by_contra h
    apply h0
    have hno : ∀ k : Fin w.length, (0 : Column w).val ≤ k.val → k.val < g.val →
        ¬ RootCrossing r k := by
      intro k _ kg crk
      exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, kg, crk⟩⟩
    exact ((same_root_of_no_crossing hno (Nat.zero_le _)).trans hg).symm
  obtain ⟨iL, miL, maxL⟩ := Finset.exists_max_image Lset Fin.val hLne
  obtain ⟨iLg, crL⟩ := (Finset.mem_filter.mp miL).2
  let Rset := Finset.univ.filter fun i : Fin w.length => g.val ≤ i.val ∧ RootCrossing r i
  have hRne : Rset.Nonempty := by
    by_contra h
    apply hlast
    have hno : ∀ k : Fin w.length, g.val ≤ k.val → k.val < (Fin.last w.length).val →
        ¬ RootCrossing r k := by
      intro k gk _ crk
      exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gk, crk⟩⟩
    exact hg.symm.trans (same_root_of_no_crossing hno (Nat.le_of_lt_succ g.isLt))
  obtain ⟨iR, miR, minR⟩ := Finset.exists_min_image Rset Fin.val hRne
  obtain ⟨giR, crR⟩ := (Finset.mem_filter.mp miR).2
  have visit : ∀ c : Column w, iL.succ.val ≤ c.val → c.val ≤ iR.castSucc.val → r c = g := by
    intro c hcL hcR
    rcases le_total c.val g.val with cg | gc
    · have hno : ∀ k : Fin w.length, c.val ≤ k.val → k.val < g.val → ¬ RootCrossing r k := by
        intro k ck kg crk
        have hle := maxL k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, kg, crk⟩)
        simp only [Fin.val_succ] at hcL
        omega
      exact (same_root_of_no_crossing hno cg).trans hg
    · have hno : ∀ k : Fin w.length, g.val ≤ k.val → k.val < c.val → ¬ RootCrossing r k := by
        intro k gk kc crk
        have hle := minR k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gk, crk⟩)
        simp only [Fin.val_castSucc] at hcR
        omega
      exact (same_root_of_no_crossing hno gc).symm.trans hg
  have rL : r iL.succ = g :=
    visit iL.succ le_rfl (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have rR : r iR.castSucc = g :=
    visit iR.castSucc (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) le_rfl
  have extL : r iL.castSucc ≠ g := by rw [← rL]; exact crL
  have extR : r iR.succ ≠ g := by rw [← rR]; exact crR.symm
  have diffPage : iL.val % 2 ≠ iR.val % 2 := by
    intro eqPage
    have ⟨_, hsp⟩ := F.same_page_visit (a := iL.succ) (z := iR.castSucc)
      (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_castSucc]; omega)
      visit rfl rfl extL extR eqPage
    rcases hsp with sp | sp
    · exact unsp iL crL ⟨iL, iR, sp, by unfold Straddles; omega⟩
    · exact unsp iR crR ⟨iR, iL, sp, by unfold Straddles; omega⟩
  have edgeL : RootEdge r (iL.val % 2) g (r iL.castSucc) :=
    ⟨extL.symm, iL, iL.succ, iL.castSucc, rfl, .inr ⟨rfl, rfl⟩, rL, rfl⟩
  have edgeR : RootEdge r (iR.val % 2) g (r iR.succ) :=
    ⟨extR.symm, iR, iR.castSucc, iR.succ, rfl, .inl ⟨rfl, rfl⟩, rR, rfl⟩
  intro p hp
  rcases show p = iL.val % 2 ∨ p = iR.val % 2 by omega with rfl | rfl
  · exact ⟨r iL.castSucc, edgeL⟩
  · exact ⟨r iR.succ, edgeR⟩

theorem root_both_pages_of_noLeftReturn (F : Forest s r) (minim : FewestSplits s)
    (noL : NoLeftReturn s r)
    (hg : r g = g) (h0 : g ≠ r 0) (hlast : g ≠ r (Fin.last w.length)) :
    ∀ p, p < 2 → ∃ y, RootEdge r p g y :=
  F.root_both_pages_of_unspanned (fun _ cr => F.crossing_not_spanned_of_noLeftReturn minim noL cr)
    hg h0 hlast

theorem root_both_pages_of_noRightReturn (F : Forest s r) (minim : FewestSplits s)
    (noR : NoRightReturn s r)
    (hg : r g = g) (h0 : g ≠ r 0) (hlast : g ≠ r (Fin.last w.length)) :
    ∀ p, p < 2 → ∃ y, RootEdge r p g y :=
  F.root_both_pages_of_unspanned (fun _ cr => F.crossing_not_spanned_of_noRightReturn minim noR cr)
    hg h0 hlast

end Forest

/-- Under minimal containments and unspanned root crossings, every root has
at most one projected neighbor per page. -/
theorem MinimalContainments.rootEdge_unique_of_unspanned (red : MinimalContainments s)
    (F : Forest s r) (unsp : ∀ j : Fin w.length, RootCrossing r j → ¬ Spanned s j) :
    ∀ ⦃p x y z⦄, RootEdge r p x y → RootEdge r p x z → y = z :=
  red.rootEdge_unique F fun _ hg h0 hlast => F.root_both_pages_of_unspanned unsp hg h0 hlast

/-- Under minimal containments, minimum splits, and `NoLeftReturn`, every root
has at most one projected neighbor per page. -/
theorem MinimalContainments.rootEdge_unique_of_noLeftReturn (red : MinimalContainments s)
    (minim : FewestSplits s) (F : Forest s r) (noL : NoLeftReturn s r) :
    ∀ ⦃p x y z⦄, RootEdge r p x y → RootEdge r p x z → y = z :=
  red.rootEdge_unique_of_unspanned F
    (fun _ cr => F.crossing_not_spanned_of_noLeftReturn minim noL cr)

/-- Under minimal containments, minimum splits, and `NoRightReturn`, every root
has at most one projected neighbor per page. -/
theorem MinimalContainments.rootEdge_unique_of_noRightReturn (red : MinimalContainments s)
    (minim : FewestSplits s) (F : Forest s r) (noR : NoRightReturn s r) :
    ∀ ⦃p x y z⦄, RootEdge r p x y → RootEdge r p x z → y = z :=
  red.rootEdge_unique_of_unspanned F
    (fun _ cr => F.crossing_not_spanned_of_noRightReturn minim noR cr)

open List in
/-- Necessary obstruction for a fork in a minimum-split stack on a reduced
word without `EW`: either consecutive root crossings form both a left and a
right return split, or three ordered guarded rays lie entirely within a single
root visit (with no root crossing between them). -/
theorem FewestSplits.fork_return_or_same_root {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r) (bad : ¬ ForkFree s)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w) :
    ((∃ a b : Fin w.length, ConsecutiveCrossings r a b ∧ Split s b a) ∧
     (∃ a b : Fin w.length, ConsecutiveCrossings r a b ∧ Split s a b)) ∨
    (∃ i m k : Fin w.length, i ∈ guardedRays w ∧ m ∈ guardedRays w ∧ k ∈ guardedRays w ∧
      i.val < m.val ∧ m.val < k.val ∧
      (∀ a : Fin w.length, i.val ≤ a.val → a.val ≤ k.val → ¬ RootCrossing r a) ∧
      (∀ c : Column w, i.val ≤ c.val → c.val ≤ k.val + 1 → r c = r i.castSucc)) := by
  by_cases hL : NoLeftReturn s r
  · right
    obtain ⟨i, m, k, hi, hm, hk, im, mk, span⟩ := minim.fork_band bad reduced noEW
    have noCr : ∀ a : Fin w.length, i.val ≤ a.val → a.val ≤ k.val → ¬ RootCrossing r a :=
      fun a ia ak cr => F.crossing_not_spanned_of_noLeftReturn minim hL cr (span a ia ak)
    refine ⟨i, m, k, hi, hm, hk, im, mk, noCr, ?_⟩
    intro c ic ck
    exact (Forest.same_root_of_no_crossing
      (fun a ia ac => noCr a (by simp only [Fin.val_castSucc] at ia; omega) (by omega))
      (by simp only [Fin.val_castSucc]; omega)).symm
  · left
    have hR : ¬ NoRightReturn s r := mt (F.noLeftReturn_iff_noRightReturn minim).mpr hL
    unfold NoLeftReturn at hL
    unfold NoRightReturn at hR
    push Not at hL hR
    exact ⟨hL, hR⟩

open List in
/-- Acceptance from a minimum-split stack whenever either one-sided return
exclusion holds and every three ordered guarded rays bracket a root crossing. -/
theorem solveWordCached_of_root_separators {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w)
    (noRet : NoLeftReturn s r ∨ NoRightReturn s r)
    (sep : ∀ i m k : Fin w.length, i ∈ guardedRays w → m ∈ guardedRays w → k ∈ guardedRays w →
      i.val < m.val → m.val < k.val →
      ∃ a : Fin w.length, i.val ≤ a.val ∧ a.val ≤ k.val ∧ RootCrossing r a) :
    solveWordCached w = true := by
  have unsp : ∀ j : Fin w.length, RootCrossing r j → ¬ Spanned s j := by
    rcases noRet with noL | noR
    · exact fun _ cr => F.crossing_not_spanned_of_noLeftReturn minim noL cr
    · exact fun _ cr => F.crossing_not_spanned_of_noRightReturn minim noR cr
  refine solveWordCached_of_separators minim head tail reduced noEW ?_
  intro i m k hi hm hk im mk
  obtain ⟨a, ia, ak, cra⟩ := sep i m k hi hm hk im mk
  exact ⟨a, ia, ak, unsp a cra⟩

open List in
theorem solveWordCached_of_noLeftReturn {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w)
    (noL : NoLeftReturn s r)
    (sep : ∀ i m k : Fin w.length, i ∈ guardedRays w → m ∈ guardedRays w → k ∈ guardedRays w →
      i.val < m.val → m.val < k.val →
      ∃ a : Fin w.length, i.val ≤ a.val ∧ a.val ≤ k.val ∧ RootCrossing r a) :
    solveWordCached w = true :=
  solveWordCached_of_root_separators minim F head tail reduced noEW (.inl noL) sep

open List in
theorem solveWordCached_of_noRightReturn {s : TunnelWallOrder false w.get}
    (minim : FewestSplits s) (F : Forest s r)
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (noEW : ¬ [.east, .west] <:+: w)
    (noR : NoRightReturn s r)
    (sep : ∀ i m k : Fin w.length, i ∈ guardedRays w → m ∈ guardedRays w → k ∈ guardedRays w →
      i.val < m.val → m.val < k.val →
      ∃ a : Fin w.length, i.val ≤ a.val ∧ a.val ≤ k.val ∧ RootCrossing r a) :
    solveWordCached w = true :=
  solveWordCached_of_root_separators minim F head tail reduced noEW (.inr noR) sep

end MapFolding.RayDiagram.Sweep.Packed
