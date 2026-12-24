import MapFolding.PackedCut

/-! Whether a ray leaving the moving block is split can be read
at any one of the enclosing rays crossed by the exchange. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

variable {A : Column w → Prop} {J : Finset (Fin w.length)}
    {src dst : Fin w.length → Column w} {k : Fin w.length}
    {e : Swap w} {side : Bool}

/-- A source column and a destination column cannot share a descendant.
They extend past opposite ends of the exchange interval. -/
theorem Facing.apart (f : Facing s e side u v) (g : Facing s e side a b)
    {x : Column w} (l : Inner s x u) (r : Inner s x b) : False := by
  have ne : u ≠ b := by
    rintro rfl
    cases side <;> simp only [Facing,Bool.false_eq_true,↓reduceIte] at f g <;> omega
  have := e.left
  have := e.right
  have ord := s.ordered x
  have lam := s.laminar ne
  cases side <;> simp only [Facing,Bool.false_eq_true,↓reduceIte,BelowTunnel,Inner,
    InsideTunnel,wallInterval,Fin.lt_def] at f g ord lam l r <;> omega

theorem split_or_same (ends : Ends k a b) (ri : (w.get i).switchWalls = true)
    (rk : (w.get k).switchWalls = true) (page : i.val % 2 = k.val % 2)
    (hit : Inner s i.castSucc a ∨ Inner s i.succ a) :
    Split s i k ∨ (Inner s i.castSucc a ∧ Inner s i.succ a) := by
  have ne : k ≠ i := by
    rintro rfl
    have sep := s.disjoint_ray_columns k rk
    have l := s.ordered k.castSucc
    have r := s.ordered k.succ
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases d : goingRight w k.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,d,Bool.false_eq_true,↓reduceIte,
        BelowTunnel,Inner,InsideTunnel,wallInterval,Fin.lt_def] at sep hit l r <;> omega
  have eq : (Inner s i.castSucc k.castSucc ∨ Inner s i.castSucc k.succ) ↔
      (Inner s i.succ k.castSucc ∨ Inner s i.succ k.succ) :=
    ray_interiors_iff_of_noncrossing ne page.symm rk s.ordered s.laminar
      (s.step k) (s.links _ _ ne page.symm)
  refine or_iff_not_imp_right.mpr fun no => ⟨ri,rk,page,?_⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

theorem Bundle.uniform (tr : Bundle s t A J src dst)
    (ray : ∀ j ∈ J, (w.get j).switchWalls = true)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j))
    (out : ExitRay A i) (hj : j ∈ J) (hk : k ∈ J) (sp : Split s i j) :
    Split s i k := by
  have hit := out.2.1.imp (fun m => (tr.lost m k hk).1) (fun m => (tr.lost m k hk).1)
  refine (split_or_same (tr.ends _ hk) out.1 (ray _ hk) (tr.page _ out _ hk) hit).resolve_right ?_
  rintro ⟨l,r⟩
  have rev : Ends j (dst j) (src j) := by
    rcases tr.ends _ hj with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inr ⟨b,a⟩
    · exact .inl ⟨b,a⟩
  exact (sp.one_in rev).elim ((facing k hk).apart (facing j hj) l)
    ((facing k hk).apart (facing j hj) r)

variable [DecidablePred A]

theorem Bundle.product (tr : Bundle s t A J src dst)
    (ray : ∀ j ∈ J, (w.get j).switchWalls = true)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j)) (hj : j ∈ J) :
    crossings s A J = crossing s A j ×ˢ J := by
  ext ⟨i,k⟩
  simp only [crossings,crossing,Finset.mem_product,Finset.mem_filter]
  constructor
  · rintro ⟨⟨m,hk⟩,sp⟩
    exact ⟨⟨m,tr.uniform ray facing (Finset.mem_filter.mp m).2 hk hj sp⟩,hk⟩
  · rintro ⟨⟨m,sp⟩,hk⟩
    exact ⟨⟨m,hk⟩,tr.uniform ray facing (Finset.mem_filter.mp m).2 hj hk sp⟩

theorem Best.half (best : Best s) (tr : Bundle s t A J src dst)
    (ray : ∀ j ∈ J, (w.get j).switchWalls = true)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j)) (hj : j ∈ J) :
    2 * (crossing s A j).card ≤ (exits A).card := by
  have h := best.bundle tr
  rw [tr.product ray facing hj,Finset.card_product,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Finset.card_pos.mpr ⟨j,hj⟩)

end MapFolding.RayDiagram.Sweep.Packed
