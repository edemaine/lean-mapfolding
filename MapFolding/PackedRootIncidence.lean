import MapFolding.PackedRootGraph
import MapFolding.PackedCutUnroll
import MapFolding.PackedRelayRoots

/-! Projected edges between distinct outermost roots of a stack.
Combining `MinimalContainments.rootPotential` with `rootGraph_unique`
and `rootGraph_missing_color` yields:
1. single target per page at every root whenever every non-endpoint root
   has projected edges on both pages;
2. unconditionally under `MinimalContainments`, every nonempty set of
   roots contains a root missing at least one page relative to the set;
3. at a root endpoint of a `DeepFork` under `FewestSplits`, the root has
   projected edges on both pages (in particular, a target on the opposite page). -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c g u v x y z : Column w} {i j : Fin w.length} {p : Nat}
    {r : Column w → Column w}

/-- Projected edge on page `p` between two distinct roots `x` and `y`:
some junction `i` on page `p` connects a column under `x` to a column under `y`. -/
def RootEdge (r : Column w → Column w) (p : Nat) (x y : Column w) : Prop :=
  x ≠ y ∧ ∃ (i : Fin w.length) (a b : Column w),
    i.val % 2 = p ∧ Ends i a b ∧ r a = x ∧ r b = y

/-- The subtype of root columns (fixed points of `r`). -/
abbrev RootVertex (r : Column w → Column w) := {x : Column w // r x = x}

namespace RootEdge

theorem irrefl (h : RootEdge r p x y) : x ≠ y := h.1

theorem symm (h : RootEdge r p x y) : RootEdge r p y x := by
  obtain ⟨ne, i, a, b, mp, e, ra, rb⟩ := h
  exact ⟨ne.symm, i, b, a, mp, e.reverse, rb, ra⟩

theorem color (h : RootEdge r p x y) : p < 2 := by
  obtain ⟨_, i, _, _, mp, _, _, _⟩ := h
  omega

theorem of_crossing (cr : RootCrossing r i) :
    RootEdge r (i.val % 2) (r i.castSucc) (r i.succ) :=
  ⟨cr, i, i.castSucc, i.succ, rfl, .inl ⟨rfl, rfl⟩, rfl, rfl⟩

theorem left_root (F : Forest s r) (h : RootEdge r p x y) : r x = x := by
  obtain ⟨_, _, a, _, _, _, rfl, _⟩ := h
  exact F.fixed a

theorem right_root (F : Forest s r) (h : RootEdge r p x y) : r y = y :=
  h.symm.left_root F

theorem crossing (h : RootEdge r p x y) :
    ∃ i : Fin w.length, i.val % 2 = p ∧ RootCrossing r i ∧
      ((r i.castSucc = x ∧ r i.succ = y) ∨ (r i.castSucc = y ∧ r i.succ = x)) := by
  obtain ⟨ne, i, a, b, mp, e, ra, rb⟩ := h
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨i, mp, by unfold RootCrossing; rw [ra, rb]; exact ne, .inl ⟨ra, rb⟩⟩
  · exact ⟨i, mp, by unfold RootCrossing; rw [ra, rb]; exact ne.symm, .inr ⟨rb, ra⟩⟩

end RootEdge

/-- The algebraic root potential from `MinimalContainments.rootPotential`
satisfies the edge-difference equation on all projected `RootEdge`s. -/
theorem MinimalContainments.rootEdge_potential (red : MinimalContainments s) (F : Forest s r) :
    ∃ H : Column w → Column w → Int,
      (∀ ⦃a b : Column w⦄, r a = r b → ∀ u, H a u = H b u) ∧
      (∀ ⦃p : Nat⦄ ⦃x y : Column w⦄, RootEdge r p x y → ∀ u,
        H y u - H x u = (p : Int) * ((if y = u then 1 else 0) - (if x = u then 1 else 0))) := by
  obtain ⟨H, hconst, hstep⟩ := red.rootPotential F
  refine ⟨H, hconst, ?_⟩
  intro p x y h u
  obtain ⟨_, i, a, b, mp, e, ra, rb⟩ := h
  have hx : H x u = H a u := hconst ((congrArg r ra.symm).trans (F.fixed a)) u
  have hy : H y u = H b u := hconst ((congrArg r rb.symm).trans (F.fixed b)) u
  have hs := hstep i u
  have hmod : ((i.val : Int) % 2) = (p : Int) := by omega
  rw [hmod] at hs
  rw [hx, hy]
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ra, rb] at hs
    exact hs
  · rw [ra, rb] at hs
    split_ifs at hs ⊢ <;> omega

/-- Under minimal containments, if every root other than `r 0` and
`r (Fin.last w.length)` has projected edges on both pages, then each
root has at most one projected neighbor per page. -/
theorem MinimalContainments.rootEdge_unique (red : MinimalContainments s) (F : Forest s r)
    (deg : ∀ x : Column w, r x = x → x ≠ r 0 → x ≠ r (Fin.last w.length) →
      ∀ p, p < 2 → ∃ y, RootEdge r p x y) :
    ∀ ⦃p x y z⦄, RootEdge r p x y → RootEdge r p x z → y = z := by
  obtain ⟨H, _, hstep⟩ := red.rootEdge_potential F
  let L : RootVertex r := ⟨r 0, F.fixed 0⟩
  let R : RootVertex r := ⟨r (Fin.last w.length), F.fixed (Fin.last w.length)⟩
  let eV : Nat → RootVertex r → RootVertex r → Prop := fun p x y => RootEdge r p x.1 y.1
  let HV : RootVertex r → RootVertex r → Int := fun x y => H x.1 y.1
  have irreflV : ∀ ⦃p : Nat⦄ ⦃x y : RootVertex r⦄, eV p x y → x ≠ y :=
    fun _ _ _ h eq => h.irrefl (congrArg Subtype.val eq)
  have colorV : ∀ ⦃p : Nat⦄ ⦃x y : RootVertex r⦄, eV p x y → p < 2 :=
    fun _ _ _ h => h.color
  have stepV : ∀ ⦃p : Nat⦄ ⦃x y : RootVertex r⦄, eV p x y → ∀ u : RootVertex r,
      HV y u - HV x u = (p : Int) * ((if y = u then 1 else 0) - (if x = u then 1 else 0)) := by
    intro p x y h u
    dsimp only [HV]
    rw [if_congr (Subtype.ext_iff : y = u ↔ y.1 = u.1) rfl rfl,
        if_congr (Subtype.ext_iff : x = u ↔ x.1 = u.1) rfl rfl]
    exact hstep h u.1
  have degV : ∀ v : RootVertex r, v ≠ L → v ≠ R → ∀ p, p < 2 → ∃ u : RootVertex r, eV p v u := by
    intro v hvL hvR p hp
    have hL : v.1 ≠ r 0 := fun eq => hvL (Subtype.ext eq)
    have hR : v.1 ≠ r (Fin.last w.length) := fun eq => hvR (Subtype.ext eq)
    obtain ⟨y, hy⟩ := deg v.1 v.2 hL hR p hp
    exact ⟨⟨y, hy.right_root F⟩, hy⟩
  intro p x y z hxy hxz
  let vx : RootVertex r := ⟨x, hxy.left_root F⟩
  let vy : RootVertex r := ⟨y, hxy.right_root F⟩
  let vz : RootVertex r := ⟨z, hxz.right_root F⟩
  exact congrArg Subtype.val (rootGraph_unique irreflV colorV stepV degV (a := vx) (b := vy) (c := vz) hxy hxz)

/-- Unconditionally under `MinimalContainments` (with no chain or fork-free
hypothesis), every nonempty finite set of columns contains an element with
no projected root edge into the set on at least one page. -/
theorem MinimalContainments.root_missing_page (red : MinimalContainments s) (F : Forest s r)
    {T : Finset (Column w)} (hT : T.Nonempty) :
    ∃ x ∈ T, ∃ p, p < 2 ∧ ∀ y ∈ T, ¬ RootEdge r p x y := by
  obtain ⟨H, _, hstep⟩ := red.rootEdge_potential F
  exact rootGraph_missing_color (edge := RootEdge r) (H := H)
    (fun _ _ _ h => h.irrefl) (fun _ _ _ h => h.color) hstep hT

/-- Two passages inside a root `g` force a projected root edge leaving `g`
on the opposite page `1 - p`, because at most one of the two disjoint
opposite-page outlets can connect directly to `g`. -/
theorem TwoPassages.rootEdge_opposite (F : Forest s r) (h : TwoPassages s g p) (hg : r g = g) :
    ∃ z, RootEdge r (1 - p) g z := by
  obtain ⟨_, y, _, b, _, oy, _, _, ob, _, _, sep⟩ := h
  obtain ⟨k₁, c₁, m₁, e₁, out₁⟩ := oy.link
  obtain ⟨k₂, c₂, m₂, e₂, out₂⟩ := ob.link
  have mk {u c : Column w} {k : Fin w.length} (ug : Inner s u g) (mkp : k.val % 2 = 1 - p)
      (e : Ends k u c) (out : ¬ Inner s c g) (ne : c ≠ g) : RootEdge r (1 - p) g (r c) := by
    have rne : g ≠ r c := by
      intro eq
      have cu : Under s c g := eq ▸ F.under c
      exact cu.elim ne out
    have ru : r u = g := (F.same (.inr ug)).trans hg
    exact ⟨rne, k, u, c, mkp, e, ru, rfl⟩
  by_cases h1 : c₁ = g
  · by_cases h2 : c₂ = g
    · subst h1; subst h2
      have eqk : k₁ = k₂ :=
        (e₁.unique (m₁.trans m₂.symm) (e₂.reverse.imp And.left And.left)).symm
      subst eqk
      have eqyb : y = b := by
        rcases e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e₂ with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
        · rfl
        · have := congrArg Fin.val h'; simp at this
        · have := congrArg Fin.val h'; simp at this
        · rfl
      exact (sep.ne eqyb).elim
    · exact ⟨r c₂, mk ob.inner m₂ e₂ out₂ h2⟩
  · exact ⟨r c₁, mk oy.inner m₁ e₁ out₁ h1⟩

/-- A deepest fork incident to a root `g` gives a projected edge on its own page. -/
theorem DeepFork.rootEdge_self (F : Forest s r) (deep : DeepFork s j)
    (e : Ends j g v) (hg : r g = g) :
    RootEdge r (j.val % 2) g (r v) := by
  have sep := e.ray_apart deep.ray s
  have ne : g ≠ r v := by
    intro eq
    exact sep.2 (eq ▸ F.under v)
  exact ⟨ne, j, g, v, rfl, e, hg, rfl⟩

/-- A deepest fork incident to a root `g` in a minimum-split stack forces a
projected edge leaving `g` on the opposite page `1 - j.val % 2`. -/
theorem DeepFork.rootEdge_opposite (F : Forest s r) (minim : FewestSplits s)
    (deep : DeepFork s j) (e : Ends j g v) (hg : r g = g) :
    ∃ z, RootEdge r (1 - j.val % 2) g z :=
  (deep.passages minim e).rootEdge_opposite F hg

/-- A deepest fork incident to a root `g` in a minimum-split stack forces
projected edges leaving `g` on both pages. -/
theorem DeepFork.rootEdge_both (F : Forest s r) (minim : FewestSplits s)
    (deep : DeepFork s j) (e : Ends j g v) (hg : r g = g) :
    ∀ p, p < 2 → ∃ z, RootEdge r p g z := by
  intro p hp
  rcases show p = j.val % 2 ∨ p = 1 - j.val % 2 by omega with rfl | rfl
  · exact ⟨r v, deep.rootEdge_self F e hg⟩
  · exact deep.rootEdge_opposite F minim e hg

end MapFolding.RayDiagram.Sweep.Packed
