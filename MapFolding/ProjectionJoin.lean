import MapFolding.ValleyProjectionSteps

/-! Follow two consecutive parts of a projected path. -/

namespace MapFolding.JunctionInterval.RayProjection

/-- Concatenate projections that meet at the same host at their common gap. -/
theorem join
    {n a b c : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {left : JunctionInterval n b} {right : JunctionInterval n c}
    {layout : TunnelWallOrder first word}
    (p : outer.RayProjection left layout) (q : outer.RayProjection right layout)
    (adjacent : right.start = left.start+b) (sameHost : p.host (Fin.last b) = q.host 0) :
    ∃ full : JunctionInterval n (b+c), full.start = left.start ∧
      ∃ joined : outer.RayProjection full layout,
        joined.host 0 = p.host 0 ∧ joined.host (Fin.last (b+c)) = q.host (Fin.last c) := by
  let full : JunctionInterval n (b+c) := ⟨left.start,by have := right.fits; omega⟩
  let host (g : Fin (b+c+1)) : Fin (a+1) :=
    if inside : g.val ≤ b then p.host ⟨g.val,Nat.lt_succ_of_le inside⟩
    else q.host ⟨g.val-b,by have := g.isLt; omega⟩
  have leftHost {g : Fin (b+c+1)} (bound : g.val ≤ b) :
      host g = p.host ⟨g.val,Nat.lt_succ_of_le bound⟩ := dite_eq_left bound
  have rightHost {g : Fin (b+c+1)} (bound : b ≤ g.val) :
      host g = q.host ⟨g.val-b,by have := g.isLt; omega⟩ := by
    by_cases atBoundary : g.val = b
    · rw [leftHost atBoundary.le]
      have stop : (⟨g.val,Nat.lt_succ_of_le atBoundary.le⟩ : Fin (b+1)) = Fin.last b := Fin.ext atBoundary
      have begin : (⟨g.val-b,by have := g.isLt; omega⟩ : Fin (c+1)) = 0 := Fin.ext (by simp [atBoundary])
      rw [stop,begin,sameHost]
    · exact dite_eq_right (by omega)
  let joined : outer.RayProjection full layout := {
    host := host
    contains := by
      intro g
      by_cases onLeft : g.val ≤ b
      · let i : Fin (b+1) := ⟨g.val,Nat.lt_succ_of_le onLeft⟩
        have same : full.gap g = left.gap i := Fin.ext rfl
        rw [leftHost onLeft,same]
        exact p.contains i
      · let i : Fin (c+1) := ⟨g.val-b,by have := g.isLt; omega⟩
        have bound : b ≤ g.val := by omega
        have same : full.gap g = right.gap i := Fin.ext (by
          change left.start+g.val = right.start+(g.val-b)
          omega)
        rw [rightHost bound,same]
        exact q.contains i
    follows := by
      intro j
      by_cases onLeft : j.val < b
      · let i : Fin b := ⟨j.val,onLeft⟩
        have before : j.castSucc.val ≤ b := onLeft.le
        have after : j.succ.val ≤ b := onLeft
        have same : full.junction j = left.junction i := Fin.ext rfl
        rw [leftHost before,leftHost after,same]
        exact p.follows i
      · let i : Fin c := ⟨j.val-b,by have := j.isLt; omega⟩
        have before : b ≤ j.castSucc.val := by simpa using Nat.le_of_not_gt onLeft
        have after : b ≤ j.succ.val := before.trans (Nat.le_succ _)
        have same : full.junction j = right.junction i := Fin.ext (by
          change left.start+j.val = right.start+(j.val-b)
          omega)
        have endIndex : (⟨j.succ.val-b,by have := j.succ.isLt; omega⟩ : Fin (c+1)) = i.succ :=
          Fin.ext (by change j.val+1-b = j.val-b+1; omega)
        rw [rightHost before,rightHost after,endIndex,same]
        exact q.follows i
  }
  refine ⟨full,rfl,joined,?_,?_⟩
  · exact leftHost (g := 0) (Nat.zero_le b)
  · have read := rightHost (g := Fin.last (b+c)) (by simp)
    have index : (⟨(Fin.last (b+c)).val-b,by simp⟩ : Fin (c+1)) = Fin.last c := Fin.ext (by simp)
    exact read.trans (congrArg q.host index)

end MapFolding.JunctionInterval.RayProjection
