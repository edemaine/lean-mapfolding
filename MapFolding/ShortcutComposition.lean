import MapFolding.ShortcutWord

/-! Compose shortcuts of disjoint blocks without changing the retained wall order. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

private theorem step_of_comparisons {m n : Nat} {f : Wall m → Fin (2*(m+1))}
    {g : Wall n → Fin (2*(n+1))} (col : Fin (m+1) → Fin (n+1))
    (compare : ∀ a b, f a < f b ↔ g (a.1,col a.2) < g (b.1,col b.2))
    (label : Junction) (phase : Bool) (p q : Fin (m+1)) :
    TunnelStep label phase (wallInterval f p) (wallInterval f q) ↔
      TunnelStep label phase (wallInterval g (col p)) (wallInterval g (col q)) := by
  cases label <;> cases phase <;>
    simp only [TunnelStep,InsideTunnel,BelowTunnel,wallInterval] <;>
    simp only [← Fin.lt_def,compare]

/-- Given a wall order for the later shortcut, contract an earlier block.
The earlier shortcut need only clear the surviving original cuts and the
new link at the later seam. -/
theorem exists_order_after_later_shortcut
    {w : List Junction} {first : Bool} (old : TunnelWallOrder first w.get)
    {i j p q : Fin w.length} (earlier : i < j) (apart : j < p) (later : p < q)
    (earlyPage : i.val%2 = j.val%2) (latePage : p.val%2 = q.val%2)
    (earlyLabel lateLabel : Junction)
    (phase : (tunnelPhase first w.get i.castSucc ^^ earlyLabel.switchWalls) =
      tunnelPhase first w.get j.succ)
    (step : TunnelStep earlyLabel (tunnelPhase first w.get i.castSucc)
      (wallInterval old.wallRank i.castSucc) (wallInterval old.wallRank j.succ))
    (clear : ∀ k : Fin w.length, (k < i ∨ j < k) → (k < p ∨ q < k) →
      k.val%2 = i.val%2 → ∀ a b, let e := link w.get k a
        ¬ Alternates (old.wallRank e.1).val (old.wallRank e.2).val
          (old.wallRank (b,i.castSucc)).val
          (old.wallRank (b ^^ earlyLabel.switchWalls,j.succ)).val)
    (seams : p.val%2 = i.val%2 → ∀ a b,
      ¬ Alternates (old.wallRank (a,p.castSucc)).val
        (old.wallRank (a ^^ lateLabel.switchWalls,q.succ)).val
        (old.wallRank (b,i.castSucc)).val (old.wallRank (b ^^ earlyLabel.switchWalls,j.succ)).val)
    : let v := w.take p.val ++ lateLabel :: w.drop (q.val+1)
    ∀ (lateOrder : TunnelWallOrder first v.get)
    (col : Fin (v.length+1) → Fin (w.length+1))
    (_location : ∀ x, (col x).val = if x.val ≤ p.val then x.val else x.val+(q.val-p.val))
    (_compare : ∀ a b, lateOrder.wallRank a < lateOrder.wallRank b ↔
      old.wallRank (a.1,col a.2) < old.wallRank (b.1,col b.2)),
    let reduced := v.take i.val ++ earlyLabel :: v.drop (j.val+1)
    ∃ finalOrder : TunnelWallOrder first reduced.get,
      ∃ kept : Fin (reduced.length+1) → Fin (w.length+1),
        (∀ x, (kept x).val =
          if x.val ≤ i.val then x.val
          else if x.val+(j.val-i.val) ≤ p.val then x.val+(j.val-i.val)
          else x.val+(j.val-i.val)+(q.val-p.val)) ∧
        ∀ a b, finalOrder.wallRank a < finalOrder.wallRank b ↔
          old.wallRank (a.1,kept a.2) < old.wallRank (b.1,kept b.2) := by
  intro v lateOrder col location compare
  have ilt : i.val < j.val := earlier
  have jlt : j.val < p.val := apart
  have plt : p.val < q.val := later
  have qlt := q.isLt
  have takeLen : (w.take p.val).length = p.val := List.length_take_of_le p.isLt.le
  have len : v.length = w.length-(q.val-p.val) := by
    dsimp only [v]
    rw [List.length_append,takeLen,List.length_cons,List.length_drop]
    omega
  let i' : Fin v.length := ⟨i.val,by omega⟩
  let j' : Fin v.length := ⟨j.val,by omega⟩
  have pre {x : Fin (v.length+1)} (bound : x.val ≤ p.val) : (col x).val = x.val :=
    (location x).trans (ite_eq_left bound)
  have post {x : Fin (v.length+1)} (bound : p.val < x.val) :
      (col x).val = x.val+(q.val-p.val) :=
    (location x).trans (ite_eq_right (Nat.not_le_of_gt bound))
  have prefixPhase (x : Fin (v.length+1)) (y : Fin (w.length+1))
      (same : x.val = y.val) (bound : x.val ≤ p.val) :
      tunnelPhase first v.get x = tunnelPhase first w.get y := by
    apply phase_eq_of_take_eq
    dsimp only [v]
    rw [List.take_append_of_le_length (takeLen.symm ▸ bound),List.take_take,
      Nat.min_eq_left bound,same]
  have leftCol : col i'.castSucc = i.castSucc := Fin.ext (pre (by change i.val ≤ p.val; omega))
  have rightCol : col j'.succ = j.succ := Fin.ext (pre (by change j.val+1 ≤ p.val; omega))
  have leftPhase : tunnelPhase first v.get i'.castSucc = tunnelPhase first w.get i.castSucc :=
    prefixPhase _ _ rfl (by change i.val ≤ p.val; omega)
  have rightPhase : tunnelPhase first v.get j'.succ = tunnelPhase first w.get j.succ :=
    prefixPhase _ _ rfl (by change j.val+1 ≤ p.val; omega)
  have retainedClear (k : Fin v.length) (retained : k < i' ∨ j' < k)
      (page : k.val%2 = i'.val%2) (a b : Bool) :
      let e := link v.get k a
      ¬ Alternates (lateOrder.wallRank e.1).val (lateOrder.wallRank e.2).val
        (lateOrder.wallRank (b,i'.castSucc)).val
        (lateOrder.wallRank (b ^^ earlyLabel.switchWalls,j'.succ)).val := by
    dsimp only
    rw [alternates_of_comparisons compare]
    simp only [link,leftCol,rightCol]
    change k.val%2 = i.val%2 at page
    have beforeOrAfter : k.val < i.val ∨ j.val < k.val := retained
    have klt := k.isLt
    rcases lt_trichotomy k.val p.val with before | atSeam | after
    · let cut : Fin w.length := ⟨k.val,by omega⟩
      have l : col k.castSucc = cut.castSucc := Fin.ext (pre (by exact before.le))
      have r : col k.succ = cut.succ := Fin.ext (pre (by exact before))
      have reads : v.get k = w.get cut := by
        simp only [List.get_eq_getElem,v,List.getElem_append_left (takeLen.symm ▸ before),
          List.getElem_take,cut]
      rw [l,r,reads]
      exact clear cut beforeOrAfter (Or.inl before) page a b
    · have l : col k.castSucc = p.castSucc := Fin.ext ((pre atSeam.le).trans atSeam)
      have r : col k.succ = q.succ := Fin.ext (by
        rw [post (by change p.val < k.val+1; omega)]
        change k.val+1+(q.val-p.val) = q.val+1
        omega)
      have reads : v.get k = lateLabel := by
        rw [List.get_eq_getElem,List.getElem_append_right (takeLen.symm ▸ atSeam.ge)]
        have offset : k.val-(w.take p.val).length = 0 := by rw [takeLen,atSeam,Nat.sub_self]
        simp only [offset,List.getElem_cons_zero]
      rw [l,r,reads]
      exact seams (atSeam ▸ page) a b
    · let cut : Fin w.length := ⟨k.val+(q.val-p.val),by omega⟩
      have l : col k.castSucc = cut.castSucc := Fin.ext (post after)
      have r : col k.succ = cut.succ := Fin.ext (by
        rw [post (by change p.val < k.val+1; omega)]
        change k.val+1+(q.val-p.val) = k.val+(q.val-p.val)+1
        omega)
      have reads : v.get k = w.get cut := by
        have offset : k.val-p.val = (k.val-(p.val+1))+1 := by omega
        simp only [List.get_eq_getElem,v,List.getElem_append_right (by omega : (w.take p.val).length ≤ k.val),
          takeLen,offset,List.getElem_cons_succ,List.getElem_drop,cut]
        congr 1
        omega
      rw [l,r,reads]
      have cutAfter : q < cut := by change q.val < k.val+(q.val-p.val); omega
      apply clear cut (Or.inr (apart.trans (later.trans cutAfter))) (Or.inr cutAfter)
      change (k.val+(q.val-p.val))%2 = i.val%2
      omega
  have pulled := exists_order_of_indexed_shortcut lateOrder (show i' < j' from earlier) earlyPage earlyLabel
    (by simpa only [leftPhase,rightPhase] using phase)
    (by
      rw [leftPhase,step_of_comparisons col compare,leftCol,rightCol]
      exact step)
    retainedClear
  rw [List.ofFn_get] at pulled
  obtain ⟨finalOrder,earlyCol,earlyLocation,earlyCompare⟩ := pulled
  refine ⟨finalOrder,col ∘ earlyCol,?_,fun a b => (earlyCompare a b).trans (compare _ _)⟩
  intro x
  change (col (earlyCol x)).val = _
  rw [location,earlyLocation]
  simp only [i',j']
  by_cases before : x.val ≤ i.val
  · rw [ite_eq_left before,ite_eq_left (by omega : x.val ≤ p.val),ite_eq_left before]
  · rw [ite_eq_right before,ite_eq_right before]

end MapFolding.TunnelWallOrder
