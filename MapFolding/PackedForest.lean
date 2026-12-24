import MapFolding.PackedUniform
import MapFolding.PackedAlignment

/-! The split relation is a forest on the rays. An exchange across a
ray removes entire descendant subtrees from its set of split pairs. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

variable {k : Fin w.length}

theorem Split.trans (ij : Split s i j) (jk : Split s j k) : Split s i k := by
  refine ⟨ij.1,jk.2.1,ij.2.2.1.trans jk.2.2.1,?_⟩
  rcases ij.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases jk.2.2.2 with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨l.trans a,r.trans b⟩
  · exact .inr ⟨l.trans a,r.trans b⟩
  · exact .inr ⟨l.trans b,r.trans a⟩
  · exact .inl ⟨l.trans b,r.trans a⟩

theorem Split.irrefl : ¬ Split s i i := by
  rintro ⟨_,_,_,⟨l,r⟩ | ⟨l,r⟩⟩
  · exact l.asymm l
  · exact l.asymm r

private theorem both_inside (ij : Split s i j) (l : Inner s j.castSucc a)
    (r : Inner s j.succ a) : Inner s i.castSucc a ∧ Inner s i.succ a := by
  rcases ij.2.2.2 with ⟨x,y⟩ | ⟨x,y⟩
  · exact ⟨x.trans l,y.trans r⟩
  · exact ⟨x.trans r,y.trans l⟩

/-- If two rays share an inner ray, neither can lie entirely on one
side of the other. Hence nesting even one incident tunnel forces a split. -/
private theorem above (ij : Split s i j) (ik : Split s i k) (ends : Ends k a b)
    (hit : Inner s j.castSucc a ∨ Inner s j.succ a) : Split s j k := by
  have page := ij.2.2.1.symm.trans ik.2.2.1
  refine (split_or_same ends ij.2.1 ik.2.1 page hit).resolve_right ?_
  rintro ⟨l,r⟩
  obtain ⟨x,y⟩ := both_inside ij l r
  exact ik.not_both (ends.imp And.left And.left) x y

theorem Split.ancestors (ij : Split s i j) (ik : Split s i k) (ne : j ≠ k) :
    Split s j k ∨ Split s k j := by
  obtain ⟨a,b,c,d⟩ := separated_cuts ne (ij.2.2.1.symm.trans ik.2.2.1)
  have cmp {x y : Column w} (diff : x ≠ y) (l : Inner s i.castSucc x)
      (r : Inner s i.castSucc y) : Inner s x y ∨ Inner s y x :=
    LaminarTunnels.containers_comparable (s.laminar diff)
      (show (wallInterval s.wallRank i.castSucc).1 ≤ (wallInterval s.wallRank i.castSucc).2
        from Nat.le_of_lt (s.ordered _)) l r
  have jl : Ends j j.castSucc j.succ := .inl ⟨rfl,rfl⟩
  have jr : Ends j j.succ j.castSucc := .inr ⟨rfl,rfl⟩
  have kl : Ends k k.castSucc k.succ := .inl ⟨rfl,rfl⟩
  have kr : Ends k k.succ k.castSucc := .inr ⟨rfl,rfl⟩
  rcases ij.2.2.2 with ⟨l,_⟩ | ⟨l,_⟩ <;> rcases ik.2.2.2 with ⟨r,_⟩ | ⟨r,_⟩
  · exact (cmp a l r).imp (fun h => above ij ik kl (.inl h)) (fun h => above ik ij jl (.inl h))
  · exact (cmp b l r).imp (fun h => above ij ik kr (.inl h)) (fun h => above ik ij jl (.inr h))
  · exact (cmp c l r).imp (fun h => above ij ik kl (.inr h)) (fun h => above ik ij jr (.inl h))
  · exact (cmp d l r).imp (fun h => above ij ik kr (.inr h)) (fun h => above ik ij jr (.inr h))

/-- Incomparable children of the same ray cannot have nested
tunnels, even on just one side. -/
theorem Split.separate (ij : Split s i j) (kj : Split s k j)
    (no : ¬ Split s i k) (ends : Ends k a b)
    (hit : Inner s i.castSucc a ∨ Inner s i.succ a) : False := by
  have page := ij.2.2.1.trans kj.2.2.1.symm
  obtain ⟨l,r⟩ := (split_or_same ends ij.1 kj.1 page hit).resolve_left no
  have under : Inner s a j.castSucc ∨ Inner s a j.succ := by
    rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rcases kj.2.2.2 with ⟨x,y⟩ | ⟨x,y⟩ <;> tauto
  rcases under with h | h
  · exact ij.not_both (.inl rfl) (l.trans h) (r.trans h)
  · exact ij.not_both (.inr rfl) (l.trans h) (r.trans h)

variable {A : Column w → Prop} {J : Finset (Fin w.length)}
    {src dst : Fin w.length → Column w} {e : Swap w} {side : Bool}

def Downward (s : TunnelWallOrder first w.get) (A : Column w → Prop) :=
  ∀ ⦃a b⦄, Inner s a b → A b → A a

theorem block_downward (complete : ∀ g, whole s e side g) :
    Downward s (member s e side) := by
  intro a b ab m
  have high := (complete b).mp m
  have ord := s.ordered a
  cases side <;> simp only [member,Exchange.block,Bool.false_eq_true,↓reduceIte,
    Inner,InsideTunnel,wallInterval,Fin.lt_def] at m high ord ab ⊢ <;> omega

theorem Split.touches (ki : Split s k i) (down : Downward s A)
    (hit : Touches A i) : Touches A k := by
  rcases ki.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases hit with a | b
  · exact .inl (down l a)
  · exact .inr (down r b)
  · exact .inr (down r a)
  · exact .inl (down l b)

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

variable [DecidablePred A]

theorem Bundle.subtree (tr : Bundle s t A J src dst) (hj : j ∈ J)
    (down : Downward s A) (hit : Touches A i) (ij : Split s i j)
    (ki : k = i ∨ Split s k i) : k ∈ crossing s A j := by
  have kj := ki.elim (fun eq => eq.symm ▸ ij) (fun h => h.trans ij)
  have touch := ki.elim (fun eq => eq.symm ▸ hit) (fun h => h.touches down hit)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj.1,touch,?_⟩,kj⟩
  intro both
  exact kj.not_both ((tr.ends j hj).imp And.left And.left)
    (tr.lost both.1 _ hj).1 (tr.lost both.2 _ hj).1

def subtree (s : TunnelWallOrder first w.get) (i : Fin w.length) :=
  Finset.univ.filter fun k => k = i ∨ Split s k i

/-- A movable block meeting an inner ray must have at least two
exiting rays for each ray in the affected subtree, including its root. -/
theorem Best.subtree_bound (best : Best s) (tr : Bundle s t A J src dst)
    (ray : ∀ j ∈ J, (w.get j).switchWalls = true)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j))
    (hj : j ∈ J) (down : Downward s A) (hit : Touches A i) (ij : Split s i j) :
    2 * (subtree s i).card ≤ (exits A).card := by
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) (best.half tr ray facing hj)
  intro k hk
  exact tr.subtree hj down hit ij (Finset.mem_filter.mp hk).2

theorem disjoint_subtrees (ne : i ≠ k) (apart : ¬ (Split s i k ∨ Split s k i)) :
    Disjoint (subtree s i) (subtree s k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rcases (Finset.mem_filter.mp hp).2 with rfl | a <;>
    rcases (Finset.mem_filter.mp hq).2 with rfl | b
  · exact ne rfl
  · exact apart (.inl b)
  · exact apart (.inr a)
  · exact apart (a.ancestors b ne)

/-- An exchange reaching both branches of a fork must pay for both
subtrees separately, even if it crosses multiple enclosing rays. -/
theorem Best.fork_bound (best : Best s) (tr : Bundle s t A J src dst)
    (ray : ∀ j ∈ J, (w.get j).switchWalls = true)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j))
    (hj : j ∈ J) (down : Downward s A)
    (hi : Touches A i) (hk : Touches A k) (ij : Split s i j) (kj : Split s k j)
    (ne : i ≠ k) (apart : ¬ (Split s i k ∨ Split s k i)) :
    2 * ((subtree s i).card + (subtree s k).card) ≤ (exits A).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_subtrees ne apart)]
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) (best.half tr ray facing hj)
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact tr.subtree hj down hi ij (Finset.mem_filter.mp h).2
  · exact tr.subtree hj down hk kj (Finset.mem_filter.mp h).2

end MapFolding.RayDiagram.Sweep.Packed
