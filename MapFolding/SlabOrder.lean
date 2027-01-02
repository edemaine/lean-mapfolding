import MapFolding.CoordinateOrder
import Mathlib.Data.Finset.Max

/-! Local orders on horizontal slabs give a global height order when
they agree where two runs continue across slabs. -/

namespace MapFolding.SlabOrder

open Relation

variable {α : Type*}

private theorem acyclic_of_common_point (left right : α → Nat) (before : α → α → Prop)
    (nonempty : ∀ a, left a ≤ right a)
    (overlap : ∀ {a b}, before a b → left a ≤ right b ∧ left b ≤ right a)
    (irrefl : ∀ a, ¬ before a a)
    (compose : ∀ {a b c} (x : Nat), left a ≤ x → x ≤ right a →
      left b ≤ x → x ≤ right b → left c ≤ x → x ≤ right c →
      before a b → before b c → before a c) : Acyclic before := by
  classical
  have noCycle (cycle : List α) (someVertex : cycle ≠ []) : ¬ (cycle : Cycle α).Chain before := by
    induction cycle using (measure List.length).wf.induction
    rename_i cycle ih
    intro walk
    obtain ⟨a, aMem⟩ := List.exists_mem_of_ne_nil cycle someVertex
    obtain ⟨pivot, pivotMem, maximal⟩ :=
      Finset.exists_max_image cycle.toFinset left ⟨a, List.mem_toFinset.mpr aMem⟩
    obtain ⟨pre, post, whole⟩ := List.append_of_mem (List.mem_toFinset.mp pivotMem)
    subst cycle
    let rest := post ++ pre
    have rotated : ((pre ++ pivot :: post : List α) : Cycle α) = ((pivot :: rest : List α) : Cycle α) := by
      rw [Cycle.coe_eq_coe]
      simpa only [rest, List.cons_append] using List.isRotated_append (l := pre) (l' := pivot :: post)
    rw [rotated, Cycle.chain_coe_cons] at walk
    have inOld {r} (hr : r ∈ rest) : r ∈ pre ++ pivot :: post := by
      rcases List.mem_append.mp hr with postMem | preMem
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ postMem)
      · exact List.mem_append_left _ preMem
    have bound {r} (hr : r ∈ rest) : left r ≤ left pivot :=
      maximal r (List.mem_toFinset.mpr (inOld hr))
    cases eq : rest with
    | nil =>
      rw [eq] at walk
      exact irrefl pivot (by simpa using walk)
    | cons first tail =>
      have leave : before pivot first := (List.isChain_cons_cons.mp (eq ▸ walk)).1
      have step : ((first :: tail) ++ [pivot]).IsChain before := (List.isChain_cons_cons.mp (eq ▸ walk)).2
      let last := (first :: tail).getLast (by simp)
      have arrive : before last pivot :=
        (List.isChain_append.mp step).2.2 last (by simp [last, List.getLast?_eq_some_getLast]) pivot (by simp)
      have firstMem : first ∈ rest := eq.symm ▸ List.mem_cons_self
      have lastMem : last ∈ rest := eq.symm ▸ List.getLast_mem _
      have across := compose (left pivot) (bound lastMem) (overlap arrive).2 le_rfl (nonempty pivot)
        (bound firstMem) (overlap leave).1 arrive leave
      have shorter : ((first :: tail : List α) : Cycle α).Chain before := by
        rw [Cycle.chain_coe_cons]
        exact List.isChain_append.mpr ⟨(List.isChain_append.mp step).1, List.isChain_singleton _, by
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast (by simp), Option.mem_some_iff] at hx
          simp at hy
          rw [← hx, ← hy]
          exact across⟩
      have lengthLt : (first :: tail).length < (pre ++ pivot :: post).length := by
        rw [← eq]
        simp only [rest, List.length_append, List.length_cons]
        omega
      exact ih (first :: tail) lengthLt (by simp) shorter
  exact Cslib.ForMathlib.Relation.acyclic_iff_forall_nodup_not_cycle_chain.mpr (fun c ne _ => noCycle c ne)

/-- Suppose each run occupies an interval of slab coordinates. Take the
union of the local height comparisons on active runs. The union is
acyclic if each local order is strict and transitive and comparisons of
a pair of runs agree throughout their overlap. -/
theorem acyclic_of_slab_orders (left right : α → Nat) (below : Nat → α → α → Prop)
    (nonempty : ∀ a, left a ≤ right a)
    (irrefl : ∀ x a, ¬ below x a a)
    (trans : ∀ {x a b c}, below x a b → below x b c → below x a c)
    (agree : ∀ {x y a b}, left a ≤ x → x ≤ right a → left b ≤ x → x ≤ right b →
      left a ≤ y → y ≤ right a → left b ≤ y → y ≤ right b → below x a b → below y a b) :
    Acyclic (fun a b =>
      ∃ x, left a ≤ x ∧ x ≤ right a ∧ left b ≤ x ∧ x ≤ right b ∧ below x a b) := by
  apply acyclic_of_common_point left right _ nonempty
  · rintro a b ⟨x, la, ra, lb, rb, _⟩
    exact ⟨la.trans rb, lb.trans ra⟩
  · rintro a ⟨x, _, _, _, _, bad⟩
    exact irrefl x a bad
  · rintro a b c x al ar bl br cl cr ⟨y, ya, ay, yb, by', ab⟩ ⟨z, zb, bz, zc, cz, bc⟩
    exact ⟨x, al, ar, cl, cr, trans (agree ya ay yb by' al ar bl br ab) (agree zb bz zc cz bl br cl cr bc)⟩

end MapFolding.SlabOrder

namespace MapFolding.GluingCandidate.Vertical

/-- A family of compatible slab orders supplies bounded, distinct run
heights as soon as it witnesses the tree's turn and finite-wall orders. -/
theorem exists_heights_of_slab_orders {w : List Junction} {exterior : WordPoint w}
    {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
    (left right : RunIndex w → Nat) (below : Nat → RunIndex w → RunIndex w → Prop)
    (nonempty : ∀ a, left a ≤ right a)
    (irrefl : ∀ x a, ¬ below x a a)
    (trans : ∀ {x a b c}, below x a b → below x b c → below x a c)
    (agree : ∀ {x y a b}, left a ≤ x → x ≤ right a → left b ≤ x → x ≤ right b →
      left a ≤ y → y ≤ right a → left b ≤ y → y ≤ right b → below x a b → below y a b)
    (witnessed : ∀ a b, Below t a b →
      ∃ x, left a ≤ x ∧ x ≤ right a ∧ left b ≤ x ∧ x ≤ right b ∧ below x a b) :
    ∃ height : RunIndex w → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber w w.length + 1) ^ 2) ∧
      (∀ a b, Below t a b → height a < height b) ∧
      ∀ x a b, left a ≤ x → x ≤ right a → left b ≤ x → x ≤ right b →
        below x a b → height a < height b := by
  have acyclic := SlabOrder.acyclic_of_slab_orders left right below nonempty irrefl trans agree
  obtain ⟨height, injective, bounded, ascending⟩ := (exists_injective_rank_iff _).mp acyclic
  exact ⟨height, injective, by simpa only [Nat.pow_two] using bounded, fun a b h => ascending a b (witnessed a b h),
    fun x a b al ar bl br h => ascending a b ⟨x, al, ar, bl, br, h⟩⟩

end MapFolding.GluingCandidate.Vertical
