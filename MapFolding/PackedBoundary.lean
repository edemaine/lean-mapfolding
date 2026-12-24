import MapFolding.PackedSlide

/-! A necessary cut inequality for a minimum-split stack.
Charge each eliminated split to a different ray leaving the block. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

variable {A : Column w → Prop} {k : Fin w.length}

local instance (s : TunnelWallOrder first w.get) (a b : Column w) : Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split
  infer_instance

def ExitRay (A : Column w → Prop) (i : Fin w.length) : Prop :=
  (w.get i).switchWalls = true ∧ Touches A i ∧ ¬ (A i.castSucc ∧ A i.succ)

def Ends (j : Fin w.length) (u v : Column w) : Prop :=
  (u = j.castSucc ∧ v = j.succ) ∨ (u = j.succ ∧ v = j.castSucc)

theorem Ends.different (ends : Ends j u v) : u ≠ v := by
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> intro eq <;>
    have := congrArg Fin.val eq <;> simp at this

theorem Ends.unique (ends : Ends j u v) (page : j.val % 2 = k.val % 2)
    (eq : v = k.castSucc ∨ v = k.succ) : k = j := by
  by_contra ne
  obtain ⟨a,b,c,d⟩ := separated_cuts (Ne.symm ne) page
  rcases ends with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact eq.elim c d
  · exact eq.elim a b

theorem Split.one_in (sp : Split t i j) (ends : Ends j u v) :
    Inner t i.castSucc u ∨ Inner t i.succ u := by
  rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    rcases sp.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩ <;> first | exact .inl l | exact .inr r

/-- Move a block across several rays on one page at once. The source
and destination columns for each of these rays are its two ends. -/
structure Bundle (s t : TunnelWallOrder first w.get) (A : Column w → Prop)
    (J : Finset (Fin w.length)) (src dst : Fin w.length → Column w) : Prop where
  ends : ∀ j ∈ J, Ends j (src j) (dst j)
  same : ∀ j ∈ J, ∀ k ∈ J, j.val % 2 = k.val % 2
  page : ∀ i, ExitRay A i → ∀ j ∈ J, i.val % 2 = j.val % 2
  gain : ∀ {a b}, Inner t a b → Inner s a b ∨ (A a ∧ ∃ j ∈ J, b = dst j)
  lost : ∀ {a}, A a → ∀ j ∈ J, Inner s a (src j) ∧ ¬ Inner t a (src j)
  placed : ∀ {a}, A a → ∀ j ∈ J, Inner t a (dst j)

variable {J : Finset (Fin w.length)} {src dst : Fin w.length → Column w}

theorem Transfer.bundle (tr : Transfer s t A u v) (ends : Ends j u v)
    (page : ∀ i, ExitRay A i → i.val % 2 = j.val % 2) :
    Bundle s t A {j} (fun _ => u) (fun _ => v) := by
  refine ⟨by simpa,by simp,by simpa,?_,fun m _ _ => tr.lost m,fun m _ _ => tr.placed m⟩
  intro a b h
  exact (tr.gain h).imp_right fun p => ⟨p.1,j,Finset.mem_singleton_self _,p.2⟩

private def containments (s : TunnelWallOrder first w.get) :=
  Finset.univ.filter fun p : Column w × Column w => Inner s p.1 p.2

private theorem mem_containments {p : Column w × Column w} :
    p ∈ containments s ↔ Inner s p.1 p.2 := by simp [containments]

theorem Bundle.nesting_le (tr : Bundle s t A J src dst) : nesting t ≤ nesting s := by
  classical
  let moves := (Finset.univ.filter A) ×ˢ J
  have gain : (containments t \ containments s).card ≤ moves.card := by
    apply Finset.card_le_card_of_surjOn (fun p => (p.1,dst p.2))
    rintro ⟨a,b⟩ hp
    obtain ⟨ht,hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨m,j,hj,eq⟩ := (tr.gain (mem_containments.mp ht)).resolve_left (mt mem_containments.mpr hs)
    exact ⟨(a,j),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,hj⟩,
      Prod.ext rfl eq.symm⟩
  have loss : moves.card ≤ (containments s \ containments t).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1,src p.2))
    · intro p hp
      obtain ⟨a,j⟩ := Finset.mem_product.mp hp
      obtain ⟨old,no⟩ := tr.lost (Finset.mem_filter.mp a).2 _ j
      exact Finset.mem_sdiff.mpr ⟨mem_containments.mpr old,mt mem_containments.mp no⟩
    · intro p hp q hq eq
      have jp := (Finset.mem_product.mp hp).2
      have jq := (Finset.mem_product.mp hq).2
      have ends : Ends q.2 (dst q.2) (src q.2) := by
        rcases tr.ends _ jq with ⟨a,b⟩ | ⟨a,b⟩
        · exact .inr ⟨b,a⟩
        · exact .inl ⟨b,a⟩
      refine Prod.ext (Prod.mk.inj eq).1 (ends.unique (tr.same _ jq _ jp) ?_)
      rw [← show src p.2 = src q.2 from congrArg Prod.snd eq]
      exact (tr.ends _ jp).imp And.left And.left
  exact Finset.card_sdiff_le_card_sdiff_iff.mp (gain.trans loss)

theorem Bundle.erased (tr : Bundle s t A J src dst) (hj : j ∈ J)
    (hit : Touches A i) (sp : Split s i j) : ¬ Split t i j := by
  intro after
  have before {g} (h : Inner t g (src j)) : Inner s g (src j) :=
    (tr.gain h).resolve_right fun hv => (tr.lost hv.1 _ hj).2 h
  have ends := tr.ends j hj
  have atU : src j = j.castSucc ∨ src j = j.succ := ends.imp And.left And.left
  rcases after.one_in ends with l | r <;> rcases hit with a | b
  · exact (tr.lost a _ hj).2 l
  · exact sp.not_both atU (before l) (tr.lost b _ hj).1
  · exact sp.not_both atU (tr.lost a _ hj).1 (before r)
  · exact (tr.lost b _ hj).2 r

theorem Bundle.created (tr : Bundle s t A J src dst)
    (sp : Split t i k) (fresh : ¬ Split s i k) : ExitRay A i ∧ k ∈ J := by
  have gain : Touches A i ∧ ∃ j ∈ J, dst j = k.castSucc ∨ dst j = k.succ := by
    rcases sp.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
    · rcases tr.gain l with a | ⟨m,j,hj,e⟩
      · rcases tr.gain r with b | ⟨m,j,hj,e⟩
        · exact False.elim (fresh ⟨sp.1,sp.2.1,sp.2.2.1,.inl ⟨a,b⟩⟩)
        · exact ⟨.inr m,j,hj,.inr e.symm⟩
      · exact ⟨.inl m,j,hj,.inl e.symm⟩
    · rcases tr.gain l with a | ⟨m,j,hj,e⟩
      · rcases tr.gain r with b | ⟨m,j,hj,e⟩
        · exact False.elim (fresh ⟨sp.1,sp.2.1,sp.2.2.1,.inr ⟨a,b⟩⟩)
        · exact ⟨.inr m,j,hj,.inl e.symm⟩
      · exact ⟨.inl m,j,hj,.inr e.symm⟩
  obtain ⟨hit,j,hj,endpt⟩ := gain
  have out : ExitRay A i :=
    ⟨sp.1,hit,fun h => sp.not_both endpt (tr.placed h.1 _ hj) (tr.placed h.2 _ hj)⟩
  have eq := (tr.ends j hj).unique ((tr.page i out j hj).symm.trans sp.2.2.1) endpt
  exact ⟨out,eq.symm ▸ hj⟩

variable [DecidablePred A]

instance (i : Fin w.length) : Decidable (ExitRay A i) := by
  unfold ExitRay Touches
  infer_instance

def exits (A : Column w → Prop) [DecidablePred A] :=
  Finset.univ.filter (ExitRay A)

def crossing (s : TunnelWallOrder first w.get) (A : Column w → Prop) [DecidablePred A]
    (j : Fin w.length) := (exits A).filter fun i => Split s i j

private def pairs (s : TunnelWallOrder first w.get) :=
  Finset.univ.filter fun p : Fin w.length × Fin w.length => Split s p.1 p.2

private theorem mem_pairs {p : Fin w.length × Fin w.length} :
    p ∈ pairs s ↔ Split s p.1 p.2 := by simp [pairs]

def crossings (s : TunnelWallOrder first w.get) (A : Column w → Prop) [DecidablePred A]
    (J : Finset (Fin w.length)) := (exits A ×ˢ J).filter fun p => Split s p.1 p.2

/-- Every old crossing disappears. Each of the other exit/ray pairs
can account for at most one new split. -/
theorem Bundle.split_bound (tr : Bundle s t A J src dst) :
    splits t + 2 * (crossings s A J).card ≤ splits s + (exits A).card * J.card := by
  have loss : (crossings s A J).card ≤ (pairs s \ pairs t).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨out,sp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp out
    have hit := (Finset.mem_filter.mp hi).2.2.1
    exact Finset.mem_sdiff.mpr ⟨mem_pairs.mpr sp,mt mem_pairs.mp (tr.erased hj hit sp)⟩
  have gain : (pairs t \ pairs s).card ≤ ((exits A ×ˢ J) \ crossings s A J).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨ht,hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨out,hj⟩ := tr.created (mem_pairs.mp ht) (mt mem_pairs.mpr hs)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,out⟩,hj⟩,
      fun h => hs (mem_pairs.mpr (Finset.mem_filter.mp h).2)⟩
  have old := Finset.card_sdiff_add_card (pairs s) (pairs t)
  have new := Finset.card_sdiff_add_card (pairs t) (pairs s)
  rw [Finset.union_comm] at new
  change (pairs t).card + 2 * (crossings s A J).card ≤ (pairs s).card + (exits A).card * J.card
  have sub : crossings s A J ⊆ exits A ×ˢ J := Finset.filter_subset _ _
  have count := Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.card_product] at count
  omega

theorem Best.bundle (best : Best s) (tr : Bundle s t A J src dst) :
    2 * (crossings s A J).card ≤ (exits A).card * J.card := by
  have := best.secondary t (le_antisymm tr.nesting_le (best.primary t))
  have := tr.split_bound
  omega

theorem Transfer.split_bound (tr : Transfer s t A u v) (ends : Ends j u v)
    (page : ∀ i, ExitRay A i → i.val % 2 = j.val % 2) :
    splits t + 2 * (crossing s A j).card ≤ splits s + (exits A).card := by
  have eq : crossings s A {j} = crossing s A j ×ˢ {j} := by
    ext ⟨i,k⟩
    simp only [crossings,crossing,Finset.mem_product,Finset.mem_filter,Finset.mem_singleton]
    by_cases h : k = j <;> simp [h]
  simpa only [eq,Finset.card_product,Finset.card_singleton,Nat.mul_one] using
    (tr.bundle ends page).split_bound

theorem Best.boundary (best : Best s) (tr : Transfer s t A u v) (ends : Ends j u v)
    (page : ∀ i, ExitRay A i → i.val % 2 = j.val % 2) :
    2 * (crossing s A j).card ≤ (exits A).card := by
  have := best.secondary t (le_antisymm tr.nesting_le (best.primary t))
  have := tr.split_bound ends page
  omega

/-- Check a simultaneous transfer from the original ranks. Only the
paired source and destination columns may straddle the link block. -/
theorem Bundle.of_exchange {e : Swap w} {side : Bool} (ok : e.Allowed s.toRank)
    (ends : ∀ j ∈ J, Ends j (src j) (dst j))
    (same : ∀ j ∈ J, ∀ k ∈ J, j.val % 2 = k.val % 2)
    (page : ∀ i, ExitRay (member s e side) i → ∀ j ∈ J, i.val % 2 = j.val % 2)
    (complete : ∀ g, whole s e side g)
    (barrier : ∀ g, ¬ whole s e (!side) g → ∃ j ∈ J, g = src j ∨ g = dst j)
    (facing : ∀ j ∈ J, Facing s e side (src j) (dst j)) :
    Bundle s (exchanged s e ok) (member s e side) J src dst := by
  have pass := fun j hj => passes_of_bounds complete (facing j hj)
  refine ⟨ends,same,page,?_,fun m j hj => (pass j hj).lost ok m,
    fun m j hj => (pass j hj).placed ok m⟩
  intro a b ab
  refine (new_container ok complete ab).imp_right fun ⟨ma,n⟩ => ⟨ma,?_⟩
  obtain ⟨j,hj,eq⟩ := barrier _ n
  exact ⟨j,hj,eq.resolve_left fun h => ((pass j hj).lost ok ma).2 (h ▸ ab)⟩

end MapFolding.RayDiagram.Sweep.Packed
