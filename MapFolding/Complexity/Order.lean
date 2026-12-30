import MapFolding.Common.Grid
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Generic NP membership for abstract directed crease ordering

This module formalizes an abstract flat-folding order instance—a list of binary-encoded cell IDs
and a list of directed crease triples `(lower, upper, side)`—together with its strict-order
specification matching `MapFolding.Common.ValidStack` and `MapFolding.Common.Alternates`.

We prove:
* equivalence between existence of a strict total order (`OrderInstance.Foldable`), existence of
  a duplicate-free cell ordering (`OrderInstance.ValidOrdering`), and existence of a bounded
  ranking (`OrderInstance.ValidRanking`);
* exact equivalence with `MapFolding.Common.FlatFoldable` on rectangular grids via
  `OrderInstance.ofGrid`;
* polynomial-time computability of the ordering checker `checkOrder` using compositional
  `Turing.MultiTapeTM.ComputableInPolyTime` combinators;
* `OrderProblem ∈ Cslib.Complexity.NP encOrderInstance` (explicit cell list) and
  `CreaseListProblem ∈ Cslib.Complexity.NP encCreaseList` (universe restricted to mentioned IDs),
  plus reusable reduction helpers `mem_NP_of_polyTime_toOrderInstance` and
  `mem_NP_of_polyTime_toCreaseList`.
-/

namespace MapFolding.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Data types, encodings, and polynomial-time accessors -/

/-- An abstract directed crease between two cell identifiers on a side class. -/
@[ext]
structure DirectedCrease where
  lower : Nat
  upper : Nat
  side : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An abstract flat-folding order instance: an explicit list of cell identifiers together with
a list of directed creases. -/
@[ext]
structure OrderInstance where
  cells : List Nat
  creases : List DirectedCrease
  deriving DecidableEq, Repr, Inhabited

/-- Convert a directed crease to its underlying triple of natural numbers. -/
def DirectedCrease.toTuple (c : DirectedCrease) : Nat × Nat × Nat :=
  (c.lower, c.upper, c.side)

/-- Construct a directed crease from a triple of natural numbers. -/
def DirectedCrease.ofTuple (t : Nat × Nat × Nat) : DirectedCrease :=
  ⟨t.1, t.2.1, t.2.2⟩

/-- Framed binary encoding of a `DirectedCrease` as `(lower, (upper, side))`. -/
def encDirectedCrease : DirectedCrease ↪ List Bool :=
  (⟨DirectedCrease.toTuple, fun a b h => by
    cases a; cases b; cases h; rfl⟩ : DirectedCrease ↪ Nat × Nat × Nat).trans
    (encProd encNat (encProd encNat encNat))

@[simp]
theorem encDirectedCrease_apply (c : DirectedCrease) :
    encDirectedCrease c = encProd encNat (encProd encNat encNat) (c.lower, c.upper, c.side) :=
  rfl

/-- Convert an `OrderInstance` to its pair `(cells, creases)`. -/
def OrderInstance.toTuple (inst : OrderInstance) : List Nat × List DirectedCrease :=
  (inst.cells, inst.creases)

/-- Construct an `OrderInstance` from a pair `(cells, creases)`. -/
def OrderInstance.ofTuple (t : List Nat × List DirectedCrease) : OrderInstance :=
  ⟨t.1, t.2⟩

/-- Framed binary encoding of an `OrderInstance` as `(cells, creases)`. -/
def encOrderInstance : OrderInstance ↪ List Bool :=
  (⟨OrderInstance.toTuple, fun a b h => by
    cases a; cases b; cases h; rfl⟩ : OrderInstance ↪ List Nat × List DirectedCrease).trans
    (encProd (encList encNat) (encList encDirectedCrease))

@[simp]
theorem encOrderInstance_apply (inst : OrderInstance) :
    encOrderInstance inst =
      encProd (encList encNat) (encList encDirectedCrease) (inst.cells, inst.creases) :=
  rfl

/-- Framed binary encoding of a pure list of directed creases. -/
abbrev encCreaseList : List DirectedCrease ↪ List Bool :=
  encList encDirectedCrease

/-- Total decoder for `encDirectedCrease`. -/
def directedCreaseDecoder : Decoder encDirectedCrease :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat)).map
    DirectedCrease.ofTuple DirectedCrease.toTuple
    (fun c => by cases c; rfl)
    (fun _ => rfl)

/-- Total decoder for `encOrderInstance`. -/
def orderInstanceDecoder : Decoder encOrderInstance :=
  (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list directedCreaseDecoder)).map
    OrderInstance.ofTuple OrderInstance.toTuple
    (fun inst => by cases inst; rfl)
    (fun _ => rfl)

/-- Total decoder for `encCreaseList`. -/
def creaseListDecoder : Decoder encCreaseList :=
  Decoder.list directedCreaseDecoder

theorem encOrderInstance_cells_length_le (inst : OrderInstance) :
    (encList encNat inst.cells).length ≤ (encOrderInstance inst).length :=
  length_le_encProd_left (encList encNat) (encList encDirectedCrease) inst.toTuple

theorem encOrderInstance_creases_length_le (inst : OrderInstance) :
    (encList encDirectedCrease inst.creases).length ≤ (encOrderInstance inst).length :=
  length_le_encProd_right (encList encNat) (encList encDirectedCrease) inst.toTuple

theorem encDirectedCrease_toTuple_polyTime :
    ComputableInPolyTime DirectedCrease.toTuple encDirectedCrease
      (encProd encNat (encProd encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem encDirectedCrease_lower_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DirectedCrease} (hf : ComputableInPolyTime f encIn encDirectedCrease) :
    ComputableInPolyTime (fun x => (f x).lower) encIn encNat :=
  (encDirectedCrease_toTuple_polyTime.comp hf).fst'

@[fun_prop]
theorem encDirectedCrease_upper_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DirectedCrease} (hf : ComputableInPolyTime f encIn encDirectedCrease) :
    ComputableInPolyTime (fun x => (f x).upper) encIn encNat :=
  (encDirectedCrease_toTuple_polyTime.comp hf).snd'.fst'

@[fun_prop]
theorem encDirectedCrease_side_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DirectedCrease} (hf : ComputableInPolyTime f encIn encDirectedCrease) :
    ComputableInPolyTime (fun x => (f x).side) encIn encNat :=
  (encDirectedCrease_toTuple_polyTime.comp hf).snd'.snd'

@[fun_prop]
theorem encDirectedCrease_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l u s : γ → Nat}
    (hl : ComputableInPolyTime l encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => DirectedCrease.mk (l x) (u x) (s x)) encIn encDirectedCrease :=
  (hl.prod (hu.prod hs)).of_enc_eq fun _ => rfl

theorem encOrderInstance_toTuple_polyTime :
    ComputableInPolyTime OrderInstance.toTuple encOrderInstance
      (encProd (encList encNat) (encList encDirectedCrease)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem encOrderInstance_cells_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → OrderInstance} (hf : ComputableInPolyTime f encIn encOrderInstance) :
    ComputableInPolyTime (fun x => (f x).cells) encIn (encList encNat) :=
  (encOrderInstance_toTuple_polyTime.comp hf).fst'

@[fun_prop]
theorem encOrderInstance_creases_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → OrderInstance} (hf : ComputableInPolyTime f encIn encOrderInstance) :
    ComputableInPolyTime (fun x => (f x).creases) encIn (encList encDirectedCrease) :=
  (encOrderInstance_toTuple_polyTime.comp hf).snd'

@[fun_prop]
theorem encOrderInstance_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {cs : γ → List Nat} {cr : γ → List DirectedCrease}
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hcr : ComputableInPolyTime cr encIn (encList encDirectedCrease)) :
    ComputableInPolyTime (fun x => OrderInstance.mk (cs x) (cr x)) encIn encOrderInstance :=
  (hcs.prod hcr).of_enc_eq fun _ => rfl

/-! ### 2. Strict-order specification and equivalence with orderings and rankings -/

/-- Every crease endpoint belongs to the listed cells of `inst`. -/
def OrderInstance.WellFormed (inst : OrderInstance) : Prop :=
  ∀ c ∈ inst.creases, c.lower ∈ inst.cells ∧ c.upper ∈ inst.cells

/-- A relation `lt` is a strict total order on the elements of `cells`. -/
def StrictTotalOrderOn (cells : List Nat) (lt : Nat → Nat → Prop) : Prop :=
  (∀ x ∈ cells, ¬ lt x x) ∧
  (∀ x ∈ cells, ∀ y ∈ cells, ∀ z ∈ cells, lt x y → lt y z → lt x z) ∧
  (∀ x ∈ cells, ∀ y ∈ cells, x ≠ y → lt x y ∨ lt y x)

/-- A strict total order `lt` on `inst.cells` satisfying all directed crease bounds and same-side
nonalternation, generalizing `MapFolding.Common.ValidStack`. -/
def OrderInstance.ValidOrder (inst : OrderInstance) (lt : Nat → Nat → Prop) : Prop :=
  inst.WellFormed ∧
  StrictTotalOrderOn inst.cells lt ∧
  (∀ c ∈ inst.creases, lt c.lower c.upper) ∧
  (∀ c₁ ∈ inst.creases, ∀ c₂ ∈ inst.creases, c₁.side = c₂.side →
    ¬ MapFolding.Common.Alternates lt c₁.lower c₁.upper c₂.lower c₂.upper)

/-- Existence of a valid strict total order on the listed cells of `inst`. -/
def OrderInstance.Foldable (inst : OrderInstance) : Prop :=
  ∃ lt, inst.ValidOrder lt

/-- `ValidOrder` depends only on the sets of listed cells and creases, not order or duplicates. -/
theorem OrderInstance.validOrder_congr {inst₁ inst₂ : OrderInstance} {lt : Nat → Nat → Prop}
    (hcells : ∀ x, x ∈ inst₁.cells ↔ x ∈ inst₂.cells)
    (hcreases : ∀ c, c ∈ inst₁.creases ↔ c ∈ inst₂.creases) :
    inst₁.ValidOrder lt ↔ inst₂.ValidOrder lt := by
  simp only [OrderInstance.ValidOrder, OrderInstance.WellFormed, StrictTotalOrderOn, hcells,
    hcreases]

/-- `Foldable` depends only on the sets of listed cells and creases, not order or duplicates. -/
theorem OrderInstance.foldable_congr {inst₁ inst₂ : OrderInstance}
    (hcells : ∀ x, x ∈ inst₁.cells ↔ x ∈ inst₂.cells)
    (hcreases : ∀ c, c ∈ inst₁.creases ↔ c ∈ inst₂.creases) :
    inst₁.Foldable ↔ inst₂.Foldable :=
  exists_congr fun _ => OrderInstance.validOrder_congr hcells hcreases

/-- A ranking `r : Nat → Nat` induces a valid strict total order on `inst`. -/
def OrderInstance.ValidRanking (inst : OrderInstance) (r : Nat → Nat) : Prop :=
  inst.ValidOrder (fun x y => r x < r y)

/-- A duplicate-free list `p` enumerating `inst.cells` whose index order is valid for `inst`. -/
def OrderInstance.ValidOrdering (inst : OrderInstance) (p : List Nat) : Prop :=
  p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ inst.cells) ∧ inst.ValidOrder (fun x y => p.idxOf x < p.idxOf y)

theorem OrderInstance.validRanking_iff (inst : OrderInstance) (r : Nat → Nat) :
    inst.ValidRanking r ↔
      inst.WellFormed ∧
      (∀ x ∈ inst.cells, ∀ y ∈ inst.cells, r x = r y → x = y) ∧
      (∀ c ∈ inst.creases, r c.lower < r c.upper) ∧
      (∀ c₁ ∈ inst.creases, ∀ c₂ ∈ inst.creases, c₁.side = c₂.side →
        ¬ MapFolding.Common.Alternates (fun x y => r x < r y)
            c₁.lower c₁.upper c₂.lower c₂.upper) := by
  constructor
  · rintro ⟨hwf, ⟨_, _, htot⟩, hbounds, hnonalt⟩
    refine ⟨hwf, ?_, hbounds, hnonalt⟩
    intro x hx y hy hreq
    by_contra hne
    rcases htot x hx y hy hne with hxy | hyx
    · exact Nat.lt_irrefl _ (hreq ▸ hxy)
    · exact Nat.lt_irrefl _ (hreq ▸ hyx)
  · rintro ⟨hwf, hinj, hbounds, hnonalt⟩
    refine ⟨hwf, ⟨fun x _ => Nat.lt_irrefl _, fun _ _ _ _ _ _ => Nat.lt_trans, ?_⟩,
      hbounds, hnonalt⟩
    intro x hx y hy hne
    have hrne : r x ≠ r y := fun h => hne (hinj x hx y hy h)
    exact Nat.lt_or_gt_of_ne hrne

private def insertBy (r : Nat → Nat → Bool) (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if r a b then a :: b :: l else b :: insertBy r a l

private def sortBy (r : Nat → Nat → Bool) : List Nat → List Nat
  | [] => []
  | a :: l => insertBy r a (sortBy r l)

private theorem perm_insertBy (r : Nat → Nat → Bool) (a : Nat) (l : List Nat) :
    (insertBy r a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

private theorem perm_sortBy (r : Nat → Nat → Bool) (l : List Nat) :
    (sortBy r l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    exact (perm_insertBy r a (sortBy r l)).trans (List.Perm.cons a ih)

private theorem pairwise_insertBy {cells : List Nat} {lt : Nat → Nat → Prop}
    (hsto : StrictTotalOrderOn cells lt)
    {r : Nat → Nat → Bool}
    (hr : ∀ x ∈ cells, ∀ y ∈ cells, r x y = true ↔ lt x y)
    {a : Nat} (ha : a ∈ cells) :
    ∀ {l : List Nat}, (∀ x ∈ l, x ∈ cells) → a ∉ l → l.Pairwise lt →
      (insertBy r a l).Pairwise lt
  | [], _, _, _ => List.pairwise_singleton _ _
  | b :: l, hl, hnotmem, hp => by
    have hb : b ∈ cells := hl b (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x ∈ cells := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hnotmem_b : a ≠ b := fun h => hnotmem (h ▸ List.mem_cons_self ..)
    have hnotmem_l : a ∉ l := fun h => hnotmem (List.mem_cons_of_mem _ h)
    rcases List.pairwise_cons.mp hp with ⟨hb_all, hl_pw⟩
    simp only [insertBy]
    cases h : r a b
    · have hnba : ¬ lt a b := fun hab => by
        have := (hr a ha b hb).mpr hab
        rw [h] at this
        cases this
      have hba : lt b a := (hsto.2.2 a ha b hb hnotmem_b).resolve_left hnba
      refine List.pairwise_cons.mpr ⟨?_, pairwise_insertBy hsto hr ha hl' hnotmem_l hl_pw⟩
      intro z hz
      have hz' : z ∈ a :: l := (perm_insertBy r a l).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzl
      · exact hba
      · exact hb_all z hzl
    · have hab : lt a b := (hr a ha b hb).mp h
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact hab
      · exact hsto.2.1 a ha b hb z (hl' z hzl) hab (hb_all z hzl)

private theorem pairwise_sortBy {cells : List Nat} {lt : Nat → Nat → Prop}
    (hsto : StrictTotalOrderOn cells lt)
    {r : Nat → Nat → Bool}
    (hr : ∀ x ∈ cells, ∀ y ∈ cells, r x y = true ↔ lt x y) :
    ∀ {l : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ cells) → (sortBy r l).Pairwise lt
  | [], _, _ => List.Pairwise.nil
  | a :: l, hnd, hl => by
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_l⟩
    have ha : a ∈ cells := hl a (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x ∈ cells := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hperm := perm_sortBy r l
    exact pairwise_insertBy hsto hr ha
      (fun x hx => hl' x (hperm.subset hx))
      (fun h => hnotmem (hperm.subset h))
      (pairwise_sortBy hsto hr hnd_l hl')

/-- Any strict total order on `inst.cells` can be represented by a duplicate-free cell ordering
`p : List Nat` whose `idxOf` comparison agrees with `lt` on `inst.cells`. -/
theorem OrderInstance.ValidOrder.exists_ordering {inst : OrderInstance} {lt : Nat → Nat → Prop}
    (h : inst.ValidOrder lt) :
    ∃ p : List Nat, p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ inst.cells) ∧
      (∀ x ∈ inst.cells, ∀ y ∈ inst.cells, p.idxOf x < p.idxOf y ↔ lt x y) := by
  classical
  let r : Nat → Nat → Bool := fun x y => decide (lt x y)
  have hr : ∀ x ∈ inst.cells, ∀ y ∈ inst.cells, r x y = true ↔ lt x y := by
    intro x _ y _
    simp [r]
  let p := sortBy r inst.cells.dedup
  have hperm : p.Perm inst.cells.dedup := perm_sortBy r inst.cells.dedup
  have hnd : p.Nodup := hperm.nodup_iff.mpr (List.nodup_dedup inst.cells)
  have hmem : ∀ x, x ∈ p ↔ x ∈ inst.cells := fun x =>
    hperm.mem_iff.trans List.mem_dedup
  have hpw : p.Pairwise lt :=
    pairwise_sortBy h.2.1 hr (List.nodup_dedup inst.cells) (fun x hx => List.mem_dedup.mp hx)
  refine ⟨p, hnd, hmem, fun x hx y hy => ?_⟩
  have hxp : x ∈ p := (hmem x).mpr hx
  have hyp : y ∈ p := (hmem y).mpr hy
  have hix : p.idxOf x < p.length := List.idxOf_lt_length_iff.mpr hxp
  have hiy : p.idxOf y < p.length := List.idxOf_lt_length_iff.mpr hyp
  have hfwd : p.idxOf x < p.idxOf y → lt x y := fun hij => by
    have := List.pairwise_iff_getElem.mp hpw (p.idxOf x) (p.idxOf y) hix hiy hij
    rwa [List.getElem_idxOf hix, List.getElem_idxOf hiy] at this
  refine ⟨hfwd, fun hxy => ?_⟩
  by_contra hnotlt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnotlt) with hyx | heq
  · have hlt_yx : lt y x := by
      have := List.pairwise_iff_getElem.mp hpw (p.idxOf y) (p.idxOf x) hiy hix hyx
      rwa [List.getElem_idxOf hiy, List.getElem_idxOf hix] at this
    exact h.2.1.1 x hx (h.2.1.2.1 x hx y hy x hx hxy hlt_yx)
  · have hxy_eq : x = y := by
      rw [← List.getElem_idxOf hix, ← List.getElem_idxOf hiy]
      simp [heq]
    exact h.2.1.1 x hx (hxy_eq ▸ hxy)

/-- An instance is foldable iff it admits a valid duplicate-free cell ordering. -/
theorem OrderInstance.foldable_iff_validOrdering (inst : OrderInstance) :
    inst.Foldable ↔ ∃ p : List Nat, inst.ValidOrdering p := by
  constructor
  · rintro ⟨lt, h⟩
    obtain ⟨p, hnd, hmem, hagree⟩ := h.exists_ordering
    refine ⟨p, hnd, hmem, h.1, ?_, ?_, ?_⟩
    · refine ⟨fun x _ => Nat.lt_irrefl _, fun _ _ _ _ _ _ => Nat.lt_trans, fun x hx y hy hne => ?_⟩
      rcases h.2.1.2.2 x hx y hy hne with hxy | hyx
      · exact Or.inl ((hagree x hx y hy).mpr hxy)
      · exact Or.inr ((hagree y hy x hx).mpr hyx)
    · intro c hc
      have ⟨hcl, hcu⟩ := h.1 c hc
      exact (hagree _ hcl _ hcu).mpr (h.2.2.1 c hc)
    · intro c₁ hc₁ c₂ hc₂ hside halt
      have ⟨hl₁, hu₁⟩ := h.1 c₁ hc₁
      have ⟨hl₂, hu₂⟩ := h.1 c₂ hc₂
      apply h.2.2.2 c₁ hc₁ c₂ hc₂ hside
      rcases halt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨(hagree _ hl₁ _ hl₂).mp h1, (hagree _ hl₂ _ hu₁).mp h2,
          (hagree _ hu₁ _ hu₂).mp h3⟩
      · exact Or.inr ⟨(hagree _ hl₂ _ hl₁).mp h1, (hagree _ hl₁ _ hu₂).mp h2,
          (hagree _ hu₂ _ hu₁).mp h3⟩
  · rintro ⟨p, _, _, hval⟩
    exact ⟨_, hval⟩

/-- An instance is foldable iff it admits a valid ranking bounded by `inst.cells.dedup.length`. -/
theorem OrderInstance.foldable_iff_boundedRanking (inst : OrderInstance) :
    inst.Foldable ↔
      ∃ r : Nat → Nat, inst.ValidRanking r ∧ ∀ x ∈ inst.cells, r x < inst.cells.dedup.length := by
  constructor
  · intro h
    obtain ⟨p, hnd, hmem, hval⟩ := (inst.foldable_iff_validOrdering).mp h
    have hperm : p.Perm inst.cells.dedup :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_dedup inst.cells)).mpr fun x =>
        (hmem x).trans List.mem_dedup.symm
    refine ⟨fun x => p.idxOf x, hval, fun x hx => ?_⟩
    rw [← hperm.length_eq]
    exact List.idxOf_lt_length_iff.mpr ((hmem x).mpr hx)
  · rintro ⟨r, hr, _⟩
    exact ⟨_, hr⟩

/-- An instance is foldable iff it admits a valid ranking `r : Nat → Nat`. -/
theorem OrderInstance.foldable_iff_ranking (inst : OrderInstance) :
    inst.Foldable ↔ ∃ r : Nat → Nat, inst.ValidRanking r :=
  ⟨fun h => let ⟨r, hr, _⟩ := (inst.foldable_iff_boundedRanking).mp h; ⟨r, hr⟩,
   fun ⟨_, hr⟩ => ⟨_, hr⟩⟩

/-! ### 3. Exact bridge to `MapFolding.Common.Grid` -/

/-- Canonical injective encoding of `MapFolding.Common.Side` into `Nat`. -/
def sideToNat : MapFolding.Common.Side → Nat
  | .top => 0
  | .bottom => 1
  | .left => 2
  | .right => 3

theorem sideToNat_injective : Function.Injective sideToNat := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp [sideToNat] at h <;> rfl

/-- Canonical injective encoding of grid cells `(i, j) : Cell m n` into `Nat`. -/
def cellToNat {m n : Nat} (c : MapFolding.Common.Cell m n) : Nat :=
  c.1.val * n + c.2.val

theorem cellToNat_injective {m n : Nat} :
    Function.Injective (cellToNat (m := m) (n := n)) := by
  intro c₁ c₂ h
  rcases c₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
  rcases c₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
  simp only [cellToNat] at h
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj₁
  have h1 : i₁ = i₂ := by
    have hd1 : (i₁ * n + j₁) / n = i₁ := by
      rw [Nat.mul_comm i₁ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj₁, Nat.add_zero]
    have hd2 : (i₂ * n + j₂) / n = i₂ := by
      rw [Nat.mul_comm i₂ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj₂, Nat.add_zero]
    rw [← hd1, ← hd2, h]
  have h2 : j₁ = j₂ := by
    subst h1
    omega
  subst h1; subst h2
  rfl

/-- Convert a rectangular grid crease assignment from `MapFolding.Common.Grid` into an abstract
`OrderInstance`. -/
def OrderInstance.ofGrid {m n : Nat} (a : MapFolding.Common.Assignment m n) : OrderInstance where
  cells := (MapFolding.Common.cells m n).map cellToNat
  creases := (MapFolding.Common.segments m n).map fun s =>
    { lower := cellToNat (MapFolding.Common.lower a s)
      upper := cellToNat (MapFolding.Common.upper a s)
      side := sideToNat s.side }

theorem mem_map_cellToNat_cells_iff {m n k : Nat} :
    k ∈ (MapFolding.Common.cells m n).map (cellToNat (m := m) (n := n)) ↔ k < m * n := by
  constructor
  · intro hk
    rcases List.mem_map.mp hk with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, _, rfl⟩
    simp only [cellToNat]
    have hmul : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro hk
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hk
      · exact hpos
    have hi : k / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hk
    have hj : k % n < n := Nat.mod_lt k hn
    refine List.mem_map.mpr ⟨(⟨k / n, hi⟩, ⟨k % n, hj⟩), MapFolding.Common.mem_cells _, ?_⟩
    simp only [cellToNat]
    have hdiv := Nat.div_add_mod k n
    rw [Nat.mul_comm] at hdiv
    exact hdiv

/-- An abstract `OrderInstance.ofGrid a` is foldable iff `a` is `MapFolding.Common.FlatFoldable`. -/
theorem OrderInstance.foldable_ofGrid_iff {m n : Nat} (a : MapFolding.Common.Assignment m n) :
    (OrderInstance.ofGrid a).Foldable ↔ MapFolding.Common.FlatFoldable a := by
  constructor
  · rintro ⟨lt, _, hsto, hbounds, hnonalt⟩
    refine ⟨fun x y => lt (cellToNat x) (cellToNat y), ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact hsto.1 (cellToNat x) (List.mem_map.mpr ⟨x, MapFolding.Common.mem_cells x, rfl⟩)
    · intro x y z hxy hyz
      exact hsto.2.1 _ (List.mem_map.mpr ⟨x, MapFolding.Common.mem_cells x, rfl⟩)
        _ (List.mem_map.mpr ⟨y, MapFolding.Common.mem_cells y, rfl⟩)
        _ (List.mem_map.mpr ⟨z, MapFolding.Common.mem_cells z, rfl⟩) hxy hyz
    · intro x y hne
      exact hsto.2.2 _ (List.mem_map.mpr ⟨x, MapFolding.Common.mem_cells x, rfl⟩)
        _ (List.mem_map.mpr ⟨y, MapFolding.Common.mem_cells y, rfl⟩)
        (fun heq => hne (cellToNat_injective heq))
    · intro s
      exact hbounds _ (List.mem_map.mpr ⟨s, MapFolding.Common.mem_segments s, rfl⟩)
    · intro s t hside
      exact hnonalt _ (List.mem_map.mpr ⟨s, MapFolding.Common.mem_segments s, rfl⟩)
        _ (List.mem_map.mpr ⟨t, MapFolding.Common.mem_segments t, rfl⟩)
        (congrArg sideToNat hside)
  · rintro ⟨lt, hirr, htrans, htot, hbounds, hnonalt⟩
    let ltNat : Nat → Nat → Prop := fun u v =>
      ∃ x y : MapFolding.Common.Cell m n, cellToNat x = u ∧ cellToNat y = v ∧ lt x y
    have hltNat_iff : ∀ x y : MapFolding.Common.Cell m n,
        ltNat (cellToNat x) (cellToNat y) ↔ lt x y := by
      intro x y
      constructor
      · rintro ⟨x', y', hx', hy', hxy'⟩
        rw [← cellToNat_injective hx', ← cellToNat_injective hy']
        exact hxy'
      · intro hxy
        exact ⟨x, y, rfl, rfl, hxy⟩
    refine ⟨ltNat, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨s, _, rfl⟩
      exact ⟨List.mem_map.mpr ⟨_, MapFolding.Common.mem_cells _, rfl⟩,
        List.mem_map.mpr ⟨_, MapFolding.Common.mem_cells _, rfl⟩⟩
    · intro u hu
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rw [hltNat_iff]
      exact hirr x
    · intro u hu v hv w hw huv hvw
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, _, rfl⟩
      rcases List.mem_map.mp hw with ⟨z, _, rfl⟩
      rw [hltNat_iff] at huv hvw ⊢
      exact htrans huv hvw
    · intro u hu v hv hne
      rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hne (congrArg cellToNat h)
      rcases htot x y hxy with h | h
      · exact Or.inl ((hltNat_iff x y).mpr h)
      · exact Or.inr ((hltNat_iff y x).mpr h)
    · intro c hc
      rcases List.mem_map.mp hc with ⟨s, _, rfl⟩
      exact (hltNat_iff _ _).mpr (hbounds s)
    · intro c₁ hc₁ c₂ hc₂ hside halt
      rcases List.mem_map.mp hc₁ with ⟨s, _, rfl⟩
      rcases List.mem_map.mp hc₂ with ⟨t, _, rfl⟩
      have hst : s.side = t.side := sideToNat_injective hside
      apply hnonalt s t hst
      rcases halt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨(hltNat_iff _ _).mp h1, (hltNat_iff _ _).mp h2, (hltNat_iff _ _).mp h3⟩
      · exact Or.inr ⟨(hltNat_iff _ _).mp h1, (hltNat_iff _ _).mp h2, (hltNat_iff _ _).mp h3⟩

/-! ### 4. Executable ordering checker and witness length bound -/

/-- Executable alternation check on four natural-number positions. -/
def alternatesNat (a b c d : Nat) : Bool :=
  (decide (a < c) && decide (c < b) && decide (b < d)) ||
  (decide (c < a) && decide (a < d) && decide (d < b))

@[simp]
theorem alternatesNat_eq_true_iff (a b c d : Nat) :
    alternatesNat a b c d = true ↔ MapFolding.Common.Alternates (· < ·) a b c d := by
  simp [alternatesNat, MapFolding.Common.Alternates, and_assoc]

/-- Executable well-formedness check: every crease endpoint is listed in `inst.cells`. -/
def wellFormedBool (inst : OrderInstance) : Bool :=
  inst.creases.all fun c => inst.cells.contains c.lower && inst.cells.contains c.upper

theorem wellFormedBool_eq_true_iff (inst : OrderInstance) :
    wellFormedBool inst = true ↔ inst.WellFormed := by
  simp [wellFormedBool, OrderInstance.WellFormed]

/-- Executable check that `p` enumerates `cells` without duplicates. -/
def enumeratesCellsBool (cells p : List Nat) : Bool :=
  (cells.all fun v => p.contains v) &&
  (p.all fun u => cells.contains u) &&
  (p.zipIdx.all fun e => decide (p.idxOf e.1 = e.2))

theorem enumeratesCellsBool_eq_true_iff (cells p : List Nat) :
    enumeratesCellsBool cells p = true ↔ p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ cells) := by
  have hnodup : (∀ e ∈ p.zipIdx, p.idxOf e.1 = e.2) ↔ p.Nodup := by
    constructor
    · intro h
      rw [List.nodup_iff_injective_get]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.get_eq_getElem] at hij
      have hi' : p.idxOf p[i] = i :=
        h (p[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
      have hj' : p.idxOf p[j] = j :=
        h (p[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
      rw [hij] at hi'
      exact Fin.ext (hi'.symm.trans hj')
    · intro hnd e he
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
      rw [← heq, hnd.idxOf_getElem]
  simp only [enumeratesCellsBool, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, hnodup]
  constructor
  · rintro ⟨⟨hcells, hp⟩, hnd⟩
    exact ⟨hnd, fun x => ⟨hp x, hcells x⟩⟩
  · rintro ⟨hnd, hmem⟩
    exact ⟨⟨fun x hx => (hmem x).mpr hx, fun x hx => (hmem x).mp hx⟩, hnd⟩

/-- Executable check that every crease is oriented consistently with the ordering `p`. -/
def boundsBool (inst : OrderInstance) (p : List Nat) : Bool :=
  inst.creases.all fun c => decide (p.idxOf c.lower < p.idxOf c.upper)

theorem boundsBool_eq_true_iff (inst : OrderInstance) (p : List Nat) :
    boundsBool inst p = true ↔ ∀ c ∈ inst.creases, p.idxOf c.lower < p.idxOf c.upper := by
  simp [boundsBool]

/-- Executable check that no two same-side creases alternate under the ordering `p`. -/
def nonAlternatingBool (inst : OrderInstance) (p : List Nat) : Bool :=
  inst.creases.all fun c₁ =>
    inst.creases.all fun c₂ =>
      !(c₁.side == c₂.side) ||
        !alternatesNat (p.idxOf c₁.lower) (p.idxOf c₁.upper) (p.idxOf c₂.lower) (p.idxOf c₂.upper)

theorem nonAlternatingBool_eq_true_iff (inst : OrderInstance) (p : List Nat) :
    nonAlternatingBool inst p = true ↔
      ∀ c₁ ∈ inst.creases, ∀ c₂ ∈ inst.creases, c₁.side = c₂.side →
        ¬ MapFolding.Common.Alternates (fun x y => p.idxOf x < p.idxOf y)
            c₁.lower c₁.upper c₂.lower c₂.upper := by
  simp only [nonAlternatingBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, beq_iff_eq, alternatesNat_eq_true_iff, imp_iff_not_or]
  rfl

/-- Executable checker for a candidate cell ordering `p` on an `OrderInstance`. -/
def checkOrder (inst : OrderInstance) (p : List Nat) : Bool :=
  wellFormedBool inst &&
  enumeratesCellsBool inst.cells p &&
  boundsBool inst p &&
  nonAlternatingBool inst p

theorem checkOrder_eq_true_iff (inst : OrderInstance) (p : List Nat) :
    checkOrder inst p = true ↔ inst.ValidOrdering p := by
  simp only [checkOrder, Bool.and_eq_true, wellFormedBool_eq_true_iff,
    enumeratesCellsBool_eq_true_iff, boundsBool_eq_true_iff, nonAlternatingBool_eq_true_iff,
    OrderInstance.ValidOrdering, OrderInstance.ValidOrder]
  constructor
  · rintro ⟨⟨⟨hwf, hnd, hmem⟩, hbounds⟩, hnonalt⟩
    refine ⟨hnd, hmem, hwf, ⟨fun x _ => Nat.lt_irrefl _, fun _ _ _ _ _ _ => Nat.lt_trans, ?_⟩,
      hbounds, hnonalt⟩
    intro x hx y hy hne
    have hix : p.idxOf x < p.length := List.idxOf_lt_length_iff.mpr ((hmem x).mpr hx)
    have hiy : p.idxOf y < p.length := List.idxOf_lt_length_iff.mpr ((hmem y).mpr hy)
    have hine : p.idxOf x ≠ p.idxOf y := fun heq => by
      apply hne
      rw [← List.getElem_idxOf hix, ← List.getElem_idxOf hiy]
      simp [heq]
    exact Nat.lt_or_gt_of_ne hine
  · rintro ⟨hnd, hmem, hwf, _, hbounds, hnonalt⟩
    exact ⟨⟨⟨hwf, hnd, hmem⟩, hbounds⟩, hnonalt⟩

private theorem length_encList_perm {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [encList_cons, List.length_append, ih]
  | swap a b l =>
    simp only [encList_cons, List.length_append]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem length_encList_sublist {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [encList_cons, List.length_append]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    simp only [encList_cons, List.length_append]
    exact Nat.add_le_add_left ih _

/-- Any duplicate-free ordering of `inst.cells` has encoded length at most `(encOrderInstance inst).length`. -/
theorem length_encList_le_encOrderInstance {inst : OrderInstance} {p : List Nat}
    (hnd : p.Nodup) (hmem : ∀ x, x ∈ p ↔ x ∈ inst.cells) :
    (encList encNat p).length ≤ (encOrderInstance inst).length := by
  have hperm : p.Perm inst.cells.dedup :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_dedup inst.cells)).mpr fun x =>
      (hmem x).trans List.mem_dedup.symm
  calc (encList encNat p).length
      = (encList encNat inst.cells.dedup).length := length_encList_perm encNat hperm
    _ ≤ (encList encNat inst.cells).length :=
        length_encList_sublist encNat (List.dedup_sublist inst.cells)
    _ ≤ (encOrderInstance inst).length := encOrderInstance_cells_length_le inst

/-! ### 5. Polynomial-time computability and NP membership -/

@[fun_prop]
theorem computableInPolyTime_alternatesNat {γ : Type} {encIn : γ ↪ List Bool}
    {a b c d : γ → Nat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => alternatesNat (a x) (b x) (c x) (d x)) encIn encBool := by
  unfold alternatesNat
  fun_prop

@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encOrderInstance encBool := by
  unfold wellFormedBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_enumeratesCellsBool :
    ComputableInPolyTime (fun x : List Nat × List Nat => enumeratesCellsBool x.1 x.2)
      (encProd (encList encNat) (encList encNat)) encBool := by
  unfold enumeratesCellsBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_boundsBool :
    ComputableInPolyTime (fun x : OrderInstance × List Nat => boundsBool x.1 x.2)
      (encProd encOrderInstance (encList encNat)) encBool := by
  unfold boundsBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_nonAlternatingBool :
    ComputableInPolyTime (fun x : OrderInstance × List Nat => nonAlternatingBool x.1 x.2)
      (encProd encOrderInstance (encList encNat)) encBool := by
  unfold nonAlternatingBool
  fun_prop

/-- Checking a candidate cell ordering on an encoded `OrderInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_checkOrder :
    ComputableInPolyTime (fun x : OrderInstance × List Nat => checkOrder x.1 x.2)
      (encProd encOrderInstance (encList encNat)) encBool := by
  unfold checkOrder
  fun_prop

/-- The decision problem of abstract directed-crease flat foldability with explicit cell lists. -/
def OrderProblem : Set OrderInstance :=
  {inst | inst.Foldable}

@[simp]
theorem mem_orderProblem_iff (inst : OrderInstance) : inst ∈ OrderProblem ↔ inst.Foldable :=
  Iff.rfl

/-- Explicit bit-string verifier for `OrderProblem` using framed binary-encoded ordering lists. -/
def orderVerifier : OrderInstance × List Bool → Bool :=
  witnessVerifier (Decoder.list Decoder.nat) (fun x => checkOrder x.1 x.2)

@[fun_prop]
theorem computableInPolyTime_orderVerifier :
    ComputableInPolyTime orderVerifier (encProd encOrderInstance encBits) encBool :=
  computableInPolyTime_witnessVerifier (Decoder.list Decoder.nat) computableInPolyTime_checkOrder

theorem isVerifier_orderVerifier :
    ∀ inst : OrderInstance, inst ∈ OrderProblem ↔
      ∃ w : List Bool,
        w.length = (2 * Polynomial.X + 1).eval (encOrderInstance inst).length ∧
        orderVerifier (inst, w) = true := by
  have hset : OrderProblem = {inst : OrderInstance | ∃ p : List Nat, checkOrder inst p = true} := by
    ext inst
    simp [OrderProblem, OrderInstance.foldable_iff_validOrdering, checkOrder_eq_true_iff]
  rw [hset]
  exact isVerifier_witnessVerifier (Decoder.list Decoder.nat) (p := Polynomial.X)
    (fun _ _ => Iff.rfl)
    fun inst p hp => by
      have ⟨hnd, hmem, _⟩ := (checkOrder_eq_true_iff inst p).mp hp
      exact ⟨p, hp, by simpa using length_encList_le_encOrderInstance hnd hmem⟩

/-- **Generic NP membership (explicit cell list):** deciding existence of a strict total order on
the listed cells satisfying all directed crease bounds and same-side nonalternation is in `NP`. -/
theorem orderProblem_mem_NP : OrderProblem ∈ NP encOrderInstance :=
  mem_NP_of_check (Decoder.list Decoder.nat) (p := Polynomial.X)
    computableInPolyTime_checkOrder
    (fun inst p hp => (inst.foldable_iff_validOrdering).mpr ⟨p, (checkOrder_eq_true_iff inst p).mp hp⟩)
    (fun inst hfold => by
      obtain ⟨p, hp⟩ := (inst.foldable_iff_validOrdering).mp hfold
      exact ⟨p, (checkOrder_eq_true_iff inst p).mpr hp,
        by simpa using length_encList_le_encOrderInstance hp.1 hp.2.1⟩)

/-! ### 6. Pure crease-list problem (mentioned IDs) and reusable NP reduction helpers -/

/-- All cell IDs mentioned as endpoints of a list of directed creases. -/
def mentionedCells (creases : List DirectedCrease) : List Nat :=
  creases.flatMap fun c => [c.lower, c.upper]

/-- Build an `OrderInstance` from a list of directed creases by restricting the universe to the
mentioned cell IDs. -/
def OrderInstance.ofCreases (creases : List DirectedCrease) : OrderInstance where
  cells := mentionedCells creases
  creases := creases

theorem OrderInstance.wellFormed_ofCreases (creases : List DirectedCrease) :
    (OrderInstance.ofCreases creases).WellFormed := by
  intro c hc
  simp only [OrderInstance.ofCreases, mentionedCells, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨⟨c, hc, Or.inl rfl⟩, ⟨c, hc, Or.inr rfl⟩⟩

/-- Decision problem on a pure list of directed creases, with universe restricted to the mentioned
cell IDs. -/
def CreaseListProblem : Set (List DirectedCrease) :=
  {creases | (OrderInstance.ofCreases creases).Foldable}

@[simp]
theorem mem_creaseListProblem_iff (creases : List DirectedCrease) :
    creases ∈ CreaseListProblem ↔ (OrderInstance.ofCreases creases).Foldable :=
  Iff.rfl

@[fun_prop]
theorem computableInPolyTime_mentionedCells :
    ComputableInPolyTime mentionedCells encCreaseList (encList encNat) := by
  unfold mentionedCells
  fun_prop

@[fun_prop]
theorem computableInPolyTime_ofCreases :
    ComputableInPolyTime OrderInstance.ofCreases encCreaseList encOrderInstance := by
  unfold OrderInstance.ofCreases
  fun_prop

theorem creaseListProblem_polyTimeReducible :
    PolyTimeReducible encCreaseList encOrderInstance CreaseListProblem OrderProblem :=
  ⟨OrderInstance.ofCreases, computableInPolyTime_ofCreases, fun _ => Iff.rfl⟩

/-- **Generic NP membership (mentioned cell IDs):** deciding foldability of a list of directed
creases over the mentioned cell IDs is in `NP`. -/
theorem creaseListProblem_mem_NP : CreaseListProblem ∈ NP encCreaseList :=
  creaseListProblem_polyTimeReducible.mem_NP orderProblem_mem_NP

/-- Reusable helper: any encoded problem that reduces in polynomial time to `OrderInstance.Foldable`
belongs to `Cslib.Complexity.NP`. -/
theorem mem_NP_of_polyTime_toOrderInstance {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (f : α → OrderInstance)
    (hf : ComputableInPolyTime f enc encOrderInstance)
    (hiff : ∀ a, a ∈ A ↔ (f a).Foldable) :
    A ∈ NP enc :=
  PolyTimeReducible.mem_NP ⟨f, hf, hiff⟩ orderProblem_mem_NP

/-- Reusable helper: any encoded problem that reduces in polynomial time to `CreaseListProblem`
belongs to `Cslib.Complexity.NP`. -/
theorem mem_NP_of_polyTime_toCreaseList {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (f : α → List DirectedCrease)
    (hf : ComputableInPolyTime f enc encCreaseList)
    (hiff : ∀ a, a ∈ A ↔ (OrderInstance.ofCreases (f a)).Foldable) :
    A ∈ NP enc :=
  PolyTimeReducible.mem_NP ⟨f, hf, hiff⟩ creaseListProblem_mem_NP

end MapFolding.Complexity
