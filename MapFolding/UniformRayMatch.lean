import MapFolding.RayMatching

/-! Match a run of equal rays at successive crossings of its balance levels. -/

namespace MapFolding.RayMatching

private theorem split_at_balance_crossing (r : Ray) (bottom : List Ray) (level : Int)
    (lower : 0 ≤ level) (above : level < r.turn * balance bottom) :
    ∃ gap rest, bottom = gap ++ r :: rest ∧ r.turn * balance gap = level := by
  induction bottom generalizing level with
  | nil => simp only [balance,Int.mul_zero] at above; omega
  | cons b bs ih =>
    have step : r.turn * b.turn = if b = r then 1 else -1 := by
      cases r <;> cases b <;> decide
    simp only [balance,Int.mul_add,step] at above
    by_cases same : b = r
    · by_cases zero : level = 0
      · subst b
        exact ⟨[],bs,rfl,by simp [balance,zero]⟩
      · rw [ite_eq_left same] at above
        obtain ⟨gap,rest,read,weight⟩ := ih (level-1) (by omega) (by omega)
        refine ⟨b :: gap,rest,congrArg (b :: ·) read,?_⟩
        rw [balance,Int.mul_add,step,ite_eq_left same,weight]
        omega
    · rw [ite_eq_right same] at above
      obtain ⟨gap,rest,read,weight⟩ := ih (level+1) (by omega) (by omega)
      refine ⟨b :: gap,rest,congrArg (b :: ·) read,?_⟩
      rw [balance,Int.mul_add,step,ite_eq_right same,weight]
      omega

private theorem balance_uniform (r : Ray) (k : Nat) :
    r.turn * balance (List.replicate k r) = (k : Int) := by
  induction k with
  | zero => simp [balance]
  | succ k ih =>
    rw [List.replicate_succ,balance,Int.mul_add,ih]
    cases r <;> simp [Ray.turn,Int.add_comm]

/-- If all top rays have one label, the bottom word's total balance is
sufficient for a match with both ends fixed. -/
theorem arrangable_of_uniform_rays {top bottom : List Ray} (r : Ray)
    (uniform : ∀ b ∈ top, b = r) (sameBalance : balance top = balance bottom) :
    Arrangable 0 0 top bottom := by
  have all := balance_uniform r top.length
  have shape := List.eq_replicate_of_mem uniform
  rw [← shape] at all
  clear shape
  induction top generalizing bottom with
  | nil => exact .done (by simpa [balance] using sameBalance.symm)
  | cons b bs ih =>
    have atHead : b = r := uniform b List.mem_cons_self
    subst b
    have crosses : 0 < r.turn * balance bottom := by
      rw [← sameBalance,all]
      simp
    obtain ⟨gap,rest,read,weight⟩ := split_at_balance_crossing r bottom 0 (by decide) crosses
    have zero : balance gap = 0 := by cases r <;> simp only [Ray.turn,Int.one_mul,Int.neg_mul,Int.neg_eq_zero] at weight <;> exact weight
    have total : balance bs = balance rest := by
      rw [read,balance_append,balance,balance,zero,Int.zero_add] at sameBalance
      omega
    have tail := fun b mem => uniform b (List.mem_cons_of_mem _ mem)
    have restBal : r.turn * balance bs = (bs.length : Int) := by
      have square : r.turn*r.turn = 1 := by cases r <;> rfl
      simp only [balance,Int.mul_add,square,List.length_cons,Int.natCast_succ] at all
      omega
    rw [read]
    exact .matchRay zero (ih tail total restBal)

end MapFolding.RayMatching
