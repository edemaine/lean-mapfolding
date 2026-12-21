import MapFolding.RayChainOrder
import MapFolding.StackAssembly

namespace MapFolding.RayChain

open StackAssembly TunnelWallOrder

/-- Replace the terminal tunnel of the first chain by the entire
second chain, using its exposed first tunnel at the junction. The
second chain occupies a single interval in the combined order. -/
theorem exists_order_with_suffix_interval {n m : Nat} {advance : Nat → Bool}
    {needFinish : Prop} (before : EndOrder n advance True needFinish)
    (after : EndOrder m (fun i => advance (n+i)) True False) :
    ∃ result : EndOrder (n+m) advance True False,
      (∀ i < n, ∀ j ≤ m, result.rank i < result.rank (n+j) ↔ result.rank i < result.rank n) ∧
      (∀ i < m, i % 2 = 1 →
        ¬ BetweenWalls (result.rank (n+i)) (result.rank (n+i+1)) (result.rank n)) := by
  let width := (Finset.range (m+1)).sup after.rank + 1
  have bound {j : Nat} (hj : j ≤ m) : after.rank j < width :=
    Nat.lt_succ_of_le (Finset.le_sup (f := after.rank) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  let rank (i : Nat) :=
    if i < n then before.rank i * width else before.rank n * width + after.rank (i-n)
  have atPrefix {i : Nat} (hi : i < n) : rank i = before.rank i * width := ite_eq_left hi
  have atSuffix (i : Nat) : rank (n+i) = before.rank n * width + after.rank i := by
    simp only [rank,Nat.not_lt.mpr (Nat.le_add_right n i),↓reduceIte,Nat.add_sub_cancel_left]
  have past {i : Nat} (hi : i < n) {j : Nat} (hj : j ≤ m) :
      (rank i < rank (n+j) ↔ before.rank i < before.rank n) ∧
      (rank (n+j) < rank i ↔ before.rank n < before.rank i) ∧ rank i ≠ rank (n+j) := by
    have ne : before.rank i ≠ before.rank n := fun eq => hi.ne (before.distinct hi.le le_rfl eq)
    have lt := bound hj
    have lower {a b : Nat} (ab : a < b) : a*width + after.rank j < b*width := by
      calc
        a*width + after.rank j < a*width + width := Nat.add_lt_add_left lt _
        _ = (a+1)*width := (Nat.succ_mul a width).symm
        _ ≤ b*width := Nat.mul_le_mul_right _ ab
    rw [atPrefix hi,atSuffix]
    rcases lt_or_gt_of_ne ne with lo | hi
    · have order : before.rank i * width < before.rank n * width + after.rank j :=
        ((Nat.le_add_right _ _).trans_lt (lower lo)).trans_le (Nat.le_add_right _ _)
      exact ⟨by simp [lo,order],by simp [lo.not_gt,order.not_gt],order.ne⟩
    · have order := lower hi
      exact ⟨by simp [hi.not_gt,order.not_gt],by simp [hi,order],order.ne.symm⟩
  have multiply (i j : Nat) :
      before.rank i * width < before.rank j * width ↔ before.rank i < before.rank j := by
    have positive : 0 < width := Nat.zero_lt_succ _
    exact Nat.mul_lt_mul_right positive
  have old (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) :
      rank i < rank j ↔ before.rank i < before.rank j := by
    rcases lt_or_eq_of_le hi with pi | rfl <;> rcases lt_or_eq_of_le hj with pj | rfl
    · rw [atPrefix pi,atPrefix pj,multiply]
    · simpa only [Nat.add_zero] using (past pi (Nat.zero_le m)).1
    · simpa only [Nat.add_zero] using (past pj (Nat.zero_le m)).2.1
    · simp
  have new (i j : Nat) : rank (n+i) < rank (n+j) ↔ after.rank i < after.rank j := by
    rw [atSuffix,atSuffix,Nat.add_lt_add_iff_left]
  have distinct {i j : Nat} (hi : i ≤ n+m) (hj : j ≤ n+m) (eq : rank i = rank j) : i = j := by
    by_cases it : i < n <;> by_cases jt : j < n
    · rw [atPrefix it,atPrefix jt] at eq
      have positive : 0 < width := Nat.zero_lt_succ _
      exact before.distinct it.le jt.le ((Nat.mul_right_cancel_iff positive).mp eq)
    · have atJ : j = n+(j-n) := by omega
      exact ((past it (show j-n ≤ m by omega)).2.2 (eq.trans (congrArg rank atJ))).elim
    · have atI : i = n+(i-n) := by omega
      exact ((past jt (show i-n ≤ m by omega)).2.2 (eq.symm.trans (congrArg rank atI))).elim
    · have atI : i = n+(i-n) := by omega
      have atJ : j = n+(j-n) := by omega
      have terms : after.rank (i-n) = after.rank (j-n) := by
        have same := (congrArg rank atI).symm.trans (eq.trans (congrArg rank atJ))
        rw [atSuffix,atSuffix] at same
        exact Nat.add_left_cancel same
      have agree := after.distinct (show i-n ≤ m by omega) (show j-n ≤ m by omega) terms
      omega
  have suffixFree (j : Nat) (hj : j < m) (page : j % 2 = 1) :
      ¬ BetweenWalls (rank (n+j)) (rank (n+j+1)) (rank n) := by
    change ¬ BetweenWalls (rank (n+j)) (rank (n+j+1)) (rank (n+0))
    simpa only [BetweenWalls,Nat.add_assoc,new] using after.startFree trivial j hj page
  have linksApart {i j : Nat} (hi : i < n) (hj : j < m) (page : i % 2 = (n+j) % 2) :
      ¬ Alternates (rank i) (rank (i+1)) (rank (n+j)) (rank (n+j+1)) := by
    have outside {p : Nat} (hp : p < n) :
        ¬ BetweenWalls (rank (n+j)) (rank (n+j+1)) (rank p) := by
      have a := past hp hj.le
      have b := past hp hj
      rw [← Nat.add_assoc n j 1] at b
      unfold BetweenWalls
      omega
    have other : ¬ BetweenWalls (rank (n+j)) (rank (n+j+1)) (rank (i+1)) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with before | atEnd
      · exact outside before
      · change i+1=n at atEnd
        rw [atEnd]
        exact suffixFree j hj (by omega)
    have first := outside hi
    unfold Alternates BetweenWalls at *
    omega
  let result : EndOrder (n+m) advance True False := ⟨rank, distinct, by
    intro i hi
    by_cases early : i < n
    · have step := before.step i early
      cases dir : advance i <;>
        simpa only [dir,Bool.false_eq_true,↓reduceIte,old i (i+1) early.le early,old (i+1) i early early.le] using step
    · let j := i-n
      have size : j < m := by dsimp [j]; omega
      have atI : i = n+j := by dsimp [j]; omega
      rw [atI]
      have step := after.step j size
      cases dir : advance (n+j) <;>
        simpa only [dir,Bool.false_eq_true,↓reduceIte,Nat.add_assoc,new j (j+1),new (j+1) j] using step, by
    intro i j hi hj ne page
    by_cases it : i < n <;> by_cases jt : j < n
    · have compare (p q : {k : Nat // k ≤ n}) :
          rank p.val < rank q.val ↔ before.rank p.val < before.rank q.val := old _ _ p.property q.property
      exact (not_congr (alternates_of_comparisons compare ⟨i,it.le⟩ ⟨i+1,it⟩ ⟨j,jt.le⟩ ⟨j+1,jt⟩)).mpr
        (before.links it jt ne page)
    · have index : j = n+(j-n) := by omega
      rw [index]
      exact linksApart it (by omega) (by omega)
    · have index : i = n+(i-n) := by omega
      rw [index]
      exact fun cross => linksApart jt (by omega) (by omega) cross.symm
    · have atI : i = n+(i-n) := by omega
      have atJ : j = n+(j-n) := by omega
      have avoid := after.links (show i-n < m by omega) (show j-n < m by omega)
        (show i-n ≠ j-n by omega) (show (i-n)%2 = (j-n)%2 by omega)
      rw [atI,atJ]
      simp only [Nat.add_assoc]
      exact (not_congr (alternates_of_comparisons new (i-n) (i-n+1) (j-n) (j-n+1))).mpr avoid, by
    intro _ i hi side
    by_cases empty : n = 0
    · subst n
      simpa only [Nat.zero_add] using suffixFree i (by simpa only [Nat.zero_add] using hi) side
    · have start : 0 < n := Nat.pos_of_ne_zero empty
      by_cases early : i < n
      · simpa only [BetweenWalls,old i 0 early.le start.le,old (i+1) 0 early start.le,
          old 0 i start.le early.le,old 0 (i+1) start.le early] using before.startFree trivial i early side
      · have index : i = n+(i-n) := by omega
        have a := past start (show i-n ≤ m by omega)
        have b := past start (show i-n+1 ≤ m by omega)
        rw [index]
        rw [Nat.add_assoc]
        unfold BetweenWalls
        omega, False.elim⟩
  refine ⟨result,fun i hi j hj => (past hi hj).1.trans ?_,?_⟩
  · simpa only [result,Nat.add_zero] using ((past hi (Nat.zero_le m)).1).symm
  · exact suffixFree

open RayMatching in
/-- A ray chain admits an exposed start while any chosen suffix
occupies one interval. Its first tunnel remains exposed to preceding
links of the suffix itself. -/
theorem exists_order_with_ray_suffix_interval (first : Bool) (rays : List Ray) (cut : Nat)
    (fits : cut ≤ rays.length) :
    ∃ result : EndOrder rays.length (direction first rays) True False,
      (∀ i < cut, ∀ j, cut ≤ j → j ≤ rays.length →
        (result.rank i < result.rank j ↔ result.rank i < result.rank cut)) ∧
      (∀ i, cut ≤ i → i < rays.length → (i-cut) % 2 = 1 →
        ¬ BetweenWalls (result.rank i) (result.rank (i+1)) (result.rank cut)) := by
  let left := rays.take cut
  let right := rays.drop cut
  let advance := direction first rays
  have start : left.length = cut := List.length_take_of_le fits
  have finish : right.length = rays.length-cut := List.length_drop ..
  have length : cut+right.length = rays.length := by omega
  have read : left ++ right = rays := List.take_append_drop ..
  obtain ⟨l⟩ := exists_order_with_start_exposed first left
  let phase := first ^^ decide (cut % 2 = 1)
  obtain ⟨r⟩ := exists_order_with_start_exposed phase right
  have a : EndOrder cut advance True False := ⟨l.rank,by
    intro i j hi hj eq
    exact l.distinct (by rwa [start]) (by rwa [start]) eq,by
    intro j hj
    have dir : direction first left j = advance j := by
      change direction first left j = direction first rays j
      rw [← read]
      unfold direction
      rw [List.getElem?_append_left (start.symm ▸ hj)]
    have step := l.step j (start.symm ▸ hj)
    rwa [dir] at step,by
    intro j k hj hk
    exact l.links (start.symm ▸ hj) (start.symm ▸ hk),by
    intro required j hj
    exact l.startFree required j (start.symm ▸ hj),False.elim⟩
  have b : EndOrder right.length (fun i => advance (cut+i)) True False := ⟨r.rank,r.distinct,by
    intro j hj
    have directionMatch : direction phase right j = advance (cut+j) := by
      change direction phase right j = direction first rays (cut+j)
      rw [← read]
      unfold direction
      rw [List.getElem?_append_right (show left.length ≤ cut+j by omega), start,Nat.add_sub_cancel_left]
      have parity : decide ((cut+j)%2 = 1) = (decide (cut%2=1) ^^ decide (j%2=1)) := by
        by_cases x : cut%2=1 <;> by_cases y : j%2=1 <;> simp [x,y] <;> omega
      rw [parity]
      dsimp only [phase]
      generalize (decide (cut%2=1)) = x
      generalize (decide (j%2=1)) = y
      cases first <;> cases x <;> cases y <;> rfl
    have step := r.step j hj
    rwa [directionMatch] at step,r.links,r.startFree,False.elim⟩
  obtain ⟨result,band,free⟩ := exists_order_with_suffix_interval a b
  rw [← length]
  refine ⟨result,?_,?_⟩
  · intro i left j lo hi
    have read : cut+(j-cut)=j := by omega
    exact read ▸ band i left (j-cut) (by omega)
  · intro i lo hi side
    have read : cut+(i-cut)=i := by omega
    exact read ▸ free (i-cut) (by omega) side

end MapFolding.RayChain
