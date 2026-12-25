import MapFolding.PackedForks

/-! If the page at a tunnel is free or turns outwards, a prefix
or suffix of the children closed on the other page can be moved
through the wall. This strictly decreases the nesting count. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {p q t : Nat} {e : Swap w}

def Shallow (s : TunnelWallOrder first w.get) :=
  ∀ t : TunnelWallOrder first w.get, nesting s ≤ nesting t

/-- No strict subset of the containments is possible while keeping
fork freedom if it holds. Both squeezing and unrolling only delete
containments, so this also applies after minimizing split pairs. -/
def ReducedNesting (s : TunnelWallOrder first w.get) :=
  ∀ t : TunnelWallOrder first w.get, (∀ ⦃a b⦄, Inner t a b → Inner s a b) →
    (ForkFree s → ForkFree t) → nesting s ≤ nesting t

theorem Shallow.reduced (h : Shallow s) : ReducedNesting s := fun t _ _ => h t

theorem ForkFree.reduce (free : ForkFree s) :
    ∃ t : TunnelWallOrder first w.get, ForkFree t ∧ ReducedNesting t := by
  classical
  have ex : ∃ n, ∃ t : TunnelWallOrder first w.get, ForkFree t ∧ nesting t = n :=
    ⟨_,s,free,rfl⟩
  obtain ⟨t,ft,eq⟩ := Nat.find_spec ex
  exact ⟨t,ft,fun z _ h => eq.trans_le (Nat.find_min' ex ⟨z,h ft,rfl⟩)⟩

theorem Split.mono {z : TunnelWallOrder first w.get} (sp : Split z i j)
    (sub : ∀ ⦃x y⦄, Inner z x y → Inner s x y) : Split s i j := by
  refine ⟨sp.1,sp.2.1,sp.2.2.1,?_⟩
  exact sp.2.2.2.imp (And.imp (fun h => sub h) (fun h => sub h)) (And.imp (fun h => sub h) (fun h => sub h))

def Loose (s : TunnelWallOrder first w.get) (g : Column w) (p : Nat) :=
  ∀ ⦃i u⦄, Ends i g u → i.val % 2 = p → Inner s g u

def Band (s : TunnelWallOrder first w.get) (g v : Column w) (d : Bool) (r : Nat) :=
  r = wallAt s d g ∨ r = wallAt s d v ∨ BetweenWalls (wallAt s d g) (wallAt s d v) r

private theorem turn_closed (k : Ends j g v) (gv : Inner s g v)
    (p : i.val % 2 = j.val % 2) (d f : Bool) :
    Band s g v d (wallAt s f i.castSucc) ↔
    Band s g v d (wallAt s (f ^^ (w.get i).switchWalls) i.succ) := by
  have turn : (w.get j).switchWalls = false := by
    cases r : (w.get j).switchWalls
    · rfl
    · exact ((k.ray_apart r s).1 (.inr gv)).elim
  by_cases eq : j = i
  · subst i
    have l := s.ordered g
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases d <;> cases f <;>
      simp only [Band,turn,Bool.xor_false,wallAt,BetweenWalls,Inner,InsideTunnel,
        wallInterval,Fin.lt_def] at l gv ⊢ <;> (try simp only [true_or,or_true,iff_self]) <;> omega
  have ne {a b : Column w} (ne : a ≠ b) (x y) : wallAt s x a ≠ wallAt s y b :=
    fun e => ne (congrArg Prod.snd (s.distinct (Fin.ext e)))
  obtain ⟨l,r,u,t⟩ := separated_cuts eq p.symm
  have link := s.link_between_iff eq p.symm d f
  simp only [turn,Bool.xor_false] at link
  rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [Band,ne l.symm,ne r.symm,ne u.symm,ne t.symm,false_or] <;>
    first | exact link | simpa only [BetweenWalls,wallAt,or_comm] using link

theorem Loose.band (h : Loose s g p) (d : Bool) :
    ∃ v, Under s g v ∧ ∀ i : Fin w.length, i.val % 2 = p → ∀ f,
      Band s g v d (wallAt s f i.castSucc) ↔
      Band s g v d (wallAt s (f ^^ (w.get i).switchWalls) i.succ) := by
  by_cases inc : ∃ j : Fin w.length, j.val % 2 = p ∧ ∃ v, Ends j g v
  · obtain ⟨j,m,v,k⟩ := inc
    exact ⟨v,.inr (h k m),fun _ l => turn_closed k (h k m) (l.trans m.symm) d⟩
  refine ⟨g,.inl rfl,?_⟩
  intro i m f
  have ne {a : Column w} (k : a = i.castSucc ∨ a = i.succ) (x) :
      wallAt s x a ≠ wallAt s d g := by
    intro eq
    have e : a = g := congrArg Prod.snd (s.distinct (Fin.ext eq))
    apply inc
    subst a
    exact ⟨i,m,k.elim (fun l => ⟨_,.inl ⟨l,rfl⟩⟩) (fun r => ⟨_,.inr ⟨r,rfl⟩⟩)⟩
  simp only [Band,ne (Or.inl rfl),ne (Or.inr rfl),false_or,BetweenWalls]
  omega

private def rowPage (p : Nat) : Side := if p = 0 then .right else .left

theorem allowed_of_blocks (full : ∀ a, whole s e (!d) a)
    (closed : ∀ i : Fin w.length, i.val % 2 ≠ p →
      (member s e (!d) i.castSucc ↔ member s e (!d) i.succ))
    (links : ∀ i : Fin w.length, i.val % 2 = p → ∀ f,
      e.block d (wallAt s f i.castSucc) ↔
      e.block d (wallAt s (f ^^ (w.get i).switchWalls) i.succ)) (hp : p < 2) :
    e.Allowed s.toRank := by
  have both (a : Column w) (f : Bool) : e.block (!d) (wallAt s f a) ↔ member s e (!d) a := by
    cases f
    · rfl
    · exact (full a).symm
  intro page
  refine ⟨if page = rowPage p then d else !d,?_⟩
  intro cr ce
  subst page
  cases cr with
  | seam a =>
    have ne : (Crease.seam a).side ≠ rowPage p := by simp [Crease.side,rowPage]; split <;> simp
    rw [ite_eq_right ne]
    exact (both a _).trans (both a _).symm
  | vertical r k =>
    let i : Fin w.length := ⟨k.val,by omega⟩
    change e.block (if rowPage (i.val % 2) = rowPage p then d else !d)
        (s.wallRank ((r == 0) ^^ tunnelPhase first w.get i.castSucc,i.castSucc)).val ↔
      e.block (if rowPage (i.val % 2) = rowPage p then d else !d)
        (s.wallRank ((r == 0) ^^ tunnelPhase first w.get i.succ,i.succ)).val
    have eq : rowPage (i.val % 2) = rowPage p ↔ i.val % 2 = p := by
      unfold rowPage; split_ifs <;> simp <;> omega
    simp only [eq,tunnelPhase_succ,← Bool.xor_assoc]
    split
    · next same => exact links i same _
    · next diff => exact (both _ _).trans ((closed i diff).trans (both _ _).symm)

local instance (s : TunnelWallOrder first w.get) (a b : Column w) : Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

/-- A lost nesting must have its outer tunnel cut by the wall block. -/
private theorem cut_of_loss (ok : e.Allowed s.toRank) (full : ∀ a, whole s e (!d) a)
    (ab : Inner s a b) (lost : ¬ Inner (exchanged s e ok) a b) : ¬ whole s e d b := by
  intro wh
  by_cases mb : member s e (!d) b
  · exact lost ((unchanged ok (full a) (full b)
      (iff_of_true (block_downward full ab mb) mb)).mpr ab)
  by_cases ma : member s e (!d) a
  · have dis (r) (h : e.block (!d) r) : ¬ e.block d r := by
      cases d <;> simp [Exchange.block] at h ⊢ <;> omega
    have low := dis _ ma
    have high := dis _ ((full a).mp ma)
    have mid : ¬ member s e d b := by
      intro yes
      have top := wh.mp yes
      have ord := s.ordered a
      cases d <;> simp only [member,Exchange.block,Bool.false_eq_true,↓reduceIte,
        Inner,InsideTunnel,wallInterval,Fin.lt_def] at yes top ord ab low <;> omega
    exact lost ((unchanged ok (iff_of_false low high) wh (iff_of_false low mid)).mpr ab)
  exact lost ((unchanged ok (full a) (full b) (iff_of_false ma mb)).mpr ab)

/-- Shrinking cannot destroy a split. Losing one containment forces
the loss of the other, but a single branch cannot meet both sides. -/
private theorem squeeze_split (ok : e.Allowed s.toRank) (full : ∀ a, whole s e (!d) a)
    (keep : ∀ b, ¬ whole s e d b → Under s g b)
    (sub : ∀ ⦃x y⦄, Inner (exchanged s e ok) x y → Inner s x y)
    (sp : Split s i j) : Split (exchanged s e ok) i j := by
  by_contra no
  have cut {x u v} (endpt : x = i.castSucc ∨ x = i.succ) (ends : Ends j u v)
      (old : Inner s x u) : Under s g u := by
    apply keep
    apply cut_of_loss ok full old
    intro hit
    have either : Inner (exchanged s e ok) i.castSucc u ∨
        Inner (exchanged s e ok) i.succ u := by rcases endpt with rfl | rfl <;> tauto
    obtain ⟨l,r⟩ := (split_or_same ends sp.1 sp.2.1 sp.2.2.1 either).resolve_left no
    exact sp.not_both (ends.imp And.left And.left) (sub l) (sub r)
  have l : Ends j j.castSucc j.succ := .inl ⟨rfl,rfl⟩
  have r : Ends j j.succ j.castSucc := .inr ⟨rfl,rfl⟩
  apply (l.ray_apart sp.2.1 s).out (u := g)
  · rcases sp.2.2.2 with ⟨a,_⟩ | ⟨_,a⟩
    · exact cut (.inl rfl) l a
    · exact cut (.inr rfl) l a
  · rcases sp.2.2.2 with ⟨_,a⟩ | ⟨a,_⟩
    · exact cut (.inr rfl) r a
    · exact cut (.inl rfl) r a

private theorem cannot_shrink (minim : ReducedNesting s) (ok : e.Allowed s.toRank)
    (full : ∀ a, whole s e (!d) a) (keep : ∀ b, ¬ whole s e d b → Under s g b)
    (within : ∀ a, member s e (!d) a → Inner s a g)
    (hit : e.block d (wallAt s d g)) (ma : member s e (!d) a) : False := by
  classical
  let z := exchanged s e ok
  have sub ⦃x y⦄ (l : Inner z x y) : Inner s x y := by
    rcases new_container ok full l with old | ⟨mx,k⟩
    · exact old
    rw [Bool.not_not] at k
    exact (keep _ k).outer (within _ mx)
  have lost : ¬ Inner z a g := by
    have hi := (full a).mp ma
    simp only [z,Inner,InsideTunnel,wallInterval,exchanged_wall]
    cases d
    · exact fun h => (e.reverse_blocks hit ma).not_ge h.1.le
    · exact fun h => (e.reverse_blocks hi hit).not_ge h.2.le
  have preserve : ForkFree s → ForkFree z := by
    intro free i k j ij kj ne
    exact (free (ij.mono sub) (kj.mono sub) ne).imp
      (squeeze_split ok full keep sub) (squeeze_split ok full keep sub)
  apply (minim z sub preserve).not_gt
  unfold nesting
  apply Finset.card_lt_card
  refine ⟨fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub (Finset.mem_filter.mp m).2⟩,?_⟩
  intro h
  exact lost (Finset.mem_filter.mp (h (x := (a,g)) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,within a ma⟩))).2

private theorem band_partial (gv : Under s g v)
    (cut : ∀ r, e.block d r ↔ Band s g v d r)
    (k : ¬ whole s e d b) : Under s g b := by
  by_cases eq : g = b
  · exact .inl eq
  by_cases eq' : v = b
  · exact eq' ▸ gv
  have l := s.laminar eq
  have r := s.laminar eq'
  have ob := s.ordered b
  have og := s.ordered g
  have lo := (gv.bounds false).1
  have hi := (gv.bounds true).2
  unfold whole member at k
  rw [cut,cut] at k
  right
  cases d <;> simp only [Band,BetweenWalls,wallAt,depth,Inner,BelowTunnel,
    InsideTunnel,wallInterval,Fin.lt_def] at k l r ob og lo hi ⊢ <;> omega

/-- A prefix (low side) or suffix (high side) of the interior. -/
def Slice (s : TunnelWallOrder first w.get) (g : Column w) (d : Bool) (t r : Nat) :=
  if d then t ≤ r ∧ r < wallAt s true g else wallAt s false g < r ∧ r < t

theorem Loose.escape (l : Loose s g p) (hp : p < 2) (minim : ReducedNesting s)
    (lt : wallAt s false g < t) (le : t ≤ wallAt s true g)
    (full : ∀ x, Slice s g d t (wallAt s false x) ↔ Slice s g d t (wallAt s true x))
    (ma : Slice s g d t (wallAt s false a)) :
    ∃ (i : Fin w.length), ∃ x y, Ends i x y ∧ i.val % 2 ≠ p ∧
      Slice s g d t (wallAt s false x) ∧ ¬ Slice s g d t (wallAt s false y) := by
  obtain ⟨v,gv,links⟩ := l.band d
  have lo : wallAt s false v ≤ wallAt s false g := gv.low
  have hi := (gv.bounds true).2
  have bound : wallAt s true v < 2*(w.length+1) := (s.wallRank _).isLt
  have swap : ∃ e : Swap w, (∀ r, e.block d r ↔ Band s g v d r) ∧
      (∀ r, e.block (!d) r ↔ Slice s g d t r) := by
    cases d
    · refine ⟨⟨wallAt s false v,wallAt s false g+1,t,by omega,?_,by omega⟩,?_,?_⟩
      · simp [Slice] at ma; omega
      all_goals intro r; simp only [Exchange.block,Band,BetweenWalls,Slice,Bool.not_false,
        Bool.false_eq_true,↓reduceIte]; omega
    · refine ⟨⟨t,wallAt s true g,wallAt s true v+1,?_,by omega,by omega⟩,?_,?_⟩
      · simp [Slice] at ma; omega
      · intro r; simp only [Exchange.block,Band,BetweenWalls,↓reduceIte]; omega
      · intro r; simp [Exchange.block,Slice]
  obtain ⟨e,cut,mov⟩ := swap
  have mem (a) : member s e (!d) a ↔ Slice s g d t (wallAt s false a) := mov _
  have whole' (a) : whole s e (!d) a := (mem a).trans ((full a).trans (mov _).symm)
  by_contra no
  have closed (i : Fin w.length) (ne : i.val % 2 ≠ p) :
      member s e (!d) i.castSucc ↔ member s e (!d) i.succ := by
    rw [mem,mem]
    exact ⟨fun m => by_contra fun k => no ⟨i,_,_,.inl ⟨rfl,rfl⟩,ne,m,k⟩,
      fun m => by_contra fun k => no ⟨i,_,_,.inr ⟨rfl,rfl⟩,ne,m,k⟩⟩
  have ok := allowed_of_blocks whole' closed (fun i m f => (cut _).trans
    ((links i m f).trans (cut _).symm)) hp
  refine cannot_shrink minim ok whole' (fun _ => band_partial gv cut) ?_
    ((cut _).mpr (.inl rfl)) ((mem a).mpr ma)
  intro x mx
  have low := (mem x).mp mx
  have high := (full x).mp low
  cases d <;> simp only [Slice,wallAt,Inner,InsideTunnel,wallInterval,Bool.false_eq_true,
    ↓reduceIte] at low high lt le ⊢ <;> omega

end MapFolding.RayDiagram.Sweep.Packed
