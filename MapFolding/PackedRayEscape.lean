import MapFolding.PackedSqueeze

/-! Moving a closed slice through a ray can increase nesting. Even
then, every new container encloses the destination, so the move
can strictly reduce the split relation. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat}

def FewestSplits (s : TunnelWallOrder first w.get) :=
  ∀ t : TunnelWallOrder first w.get, splits s ≤ splits t

theorem fewestSplits_exists (s : TunnelWallOrder first w.get) :
    ∃ t : TunnelWallOrder first w.get, FewestSplits t := by
  classical
  have ex : ∃ n, ∃ t : TunnelWallOrder first w.get, splits t = n := ⟨_,s,rfl⟩
  obtain ⟨t,eq⟩ := Nat.find_spec ex
  exact ⟨t,fun z => eq.trans_le (Nat.find_min' ex ⟨z,rfl⟩)⟩

variable {A : Column w → Prop}

/-- The barriers can cut several ancestors of the destination. -/
theorem Split.before_move (sp : Split z i j) (lands : Lands z A v)
    (gain : ∀ ⦃a b⦄, Inner z a b → Inner s a b ∨ (A a ∧ Under z v b)) :
    Split s i j := by
  have old {a b} (left : a = i.castSucc ∨ a = i.succ)
      (right : b = j.castSucc ∨ b = j.succ) (l : Inner z a b) : Inner s a b := by
    refine (gain l).resolve_right ?_
    rintro ⟨m,h⟩
    have touch : Touches A i := by
      rcases left with rfl | rfl
      · exact .inl m
      · exact .inr m
    obtain ⟨one,two⟩ := lands i sp.1 touch
    exact sp.not_both right (h.outer one) (h.outer two)
  refine ⟨sp.1,sp.2.1,sp.2.2.1,?_⟩
  rcases sp.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨old (.inl rfl) (.inl rfl) l,old (.inr rfl) (.inr rfl) r⟩
  · exact .inr ⟨old (.inl rfl) (.inr rfl) l,old (.inr rfl) (.inl rfl) r⟩

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

theorem FewestSplits.no_move (minim : FewestSplits s) (lands : Lands z A v)
    (gain : ∀ ⦃a b⦄, Inner z a b → Inner s a b ∨ (A a ∧ Under z v b))
    (sp : Split s i j) (touch : Touches A i) (ends : Ends j u v) : False := by
  apply (minim z).not_gt
  unfold splits
  apply Finset.card_lt_card
  refine ⟨fun p h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Split.before_move (Finset.mem_filter.mp h).2 lands gain⟩,?_⟩
  intro sub
  have after : Split z i j :=
    (Finset.mem_filter.mp (sub (x := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sp⟩))).2
  exact after.not_both (ends.reverse.imp And.left And.left) (lands i sp.1 touch).1 (lands i sp.1 touch).2

/-- The wall block stops immediately at the near wall of v. -/
private theorem gain_at_wall (ok : e.Allowed s.toRank) (full : ∀ x, whole s e d x)
    (facing : Facing s e d u v)
    (safe : ∀ x, Inner s x v → whole s e (!d) x)
    (ab : Inner (exchanged s e ok) a b) :
    Inner s a b ∨ (member s e d a ∧ Under (exchanged s e ok) v b) := by
  rcases new_container ok full ab with old | ⟨ma,cut⟩
  · exact .inl old
  have pass := passes_of_bounds full facing
  have av := pass.placed ok ma
  refine .inr ⟨ma,?_⟩
  rcases Under.compare (s := exchanged s e ok) (a := a) (b := v) (c := b)
      (.inr av) (.inr ab) with yes | rfl | bv
  · exact yes
  · exact .inl rfl
  have nv : ¬ member s e d v := fun m => (pass.placed ok m).asymm (pass.placed ok m)
  have nb : ¬ member s e d b := by
    intro mb
    have high := (full b).mp mb
    apply cut
    cases d <;> simp [whole,member,Exchange.block] at mb high ⊢ <;> omega
  exact False.elim (cut (safe b ((unchanged ok (full b) (full v) (iff_of_false nb nv)).mp bv)))

private theorem no_closed_block (minim : FewestSplits s) (ends : Ends j u v)
    (ray : (w.get j).switchWalls = true) (full : ∀ x, whole s e d x)
    (facing : Facing s e d u v)
    (safe : ∀ x, Inner s x v → whole s e (!d) x)
    (band : ∀ r, e.block (!d) r ↔
      (r = (s.wallRank (!d,u)).val ∨ r = (s.wallRank (d,v)).val ∨
        BetweenWalls (s.wallRank (!d,u)).val (s.wallRank (d,v)).val r))
    (ma : member s e d a)
    (closed : ∀ ⦃i x y⦄, Ends i x y → member s e d x → ¬ member s e d y →
      i.val % 2 = j.val % 2 ∧ ¬ Inner s y u) : False := by
  have pass := passes_of_bounds full facing
  have opp (i : Fin w.length) (ne : i.val % 2 ≠ j.val % 2) :
      member s e d i.castSucc ↔ member s e d i.succ := by
    constructor
    · exact fun l => by_contra fun r => ne (closed (.inl ⟨rfl,rfl⟩) l r).1
    · exact fun r => by_contra fun l => ne (closed (.inr ⟨rfl,rfl⟩) r l).1
  have ok : e.Allowed s.toRank := by
    apply allowed_of_blocks (d := !d) (p := j.val % 2)
    · simpa using full
    · simpa using opp
    · exact fun i m f => link_of_facing ray ends band m.symm f
    · omega
  have through {i x y} (k : Ends i x y) (mx : member s e d x) (ny : ¬ member s e d y) :
      Split s i j ∧ Inner s y v := by
    obtain ⟨page,out⟩ := closed k mx ny
    have inside := pass.source x mx
    have o : Outlet s u (j.val % 2) x := ⟨inside,i,y,page,k,out⟩
    obtain ⟨l,b,r,sp,_⟩ := o.split rfl ray ends
    have eq : l = i := by
      have pe := sp.2.2.1.trans page.symm
      exact k.reverse.unique pe.symm (r.imp And.left And.left)
    subst l
    refine ⟨sp,?_⟩
    have one := sp.one_in ends.reverse
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact one.resolve_left (fun h => (ends.ray_apart ray s).out (.inr inside) (.inr h))
    · exact one.resolve_right (fun h => (ends.ray_apart ray s).out (.inr inside) (.inr h))
  have land {i x y} (k : Ends i x y) (mx : member s e d x) :
      Inner (exchanged s e ok) y v := by
    by_cases my : member s e d y
    · exact pass.placed ok my
    have nv : ¬ member s e d v := fun m => (pass.placed ok m).asymm (pass.placed ok m)
    exact (unchanged ok (full y) (full v) (iff_of_false my nv)).mpr (through k mx my).2
  have lands : Lands (exchanged s e ok) (member s e d) v := by
    rintro i _ (l | r)
    · exact ⟨pass.placed ok l,land (.inl ⟨rfl,rfl⟩) l⟩
    · exact ⟨land (.inr ⟨rfl,rfl⟩) r,pass.placed ok r⟩
  have nu : ¬ member s e d u := fun m => (pass.source u m).asymm (pass.source u m)
  obtain ⟨i,x,y,k,mx,ny⟩ := crossing_step _ ma nu
  refine minim.no_move lands (fun _ _ => gain_at_wall ok full facing safe)
    (through k mx ny).1 ?_ ends
  rcases k with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .inl mx
  · exact .inr mx

/-- A nonempty slice of complete tunnels on the side facing the other
end of a ray has an obstruction to sliding. It meets a link leaving
the slice on the opposite page, or a link back into the same tunnel. -/
theorem FewestSplits.escape (minim : FewestSplits s) (ends : Ends j u v)
    (ray : (w.get j).switchWalls = true)
    (dir : d = true ↔ depth s u < depth s v)
    (lt : wallAt s false u < t) (le : t ≤ wallAt s true u)
    (full : ∀ x, Slice s u d t (wallAt s false x) ↔ Slice s u d t (wallAt s true x))
    (ma : Slice s u d t (wallAt s false a)) :
    ∃ (i : Fin w.length), ∃ x y, Ends i x y ∧
      Slice s u d t (wallAt s false x) ∧ ¬ Slice s u d t (wallAt s false y) ∧
      (i.val % 2 ≠ j.val % 2 ∨ Inner s y u) := by
  have sep := ends.ray_apart ray s
  have h := (s.wallRank (true,u)).isLt
  have k := (s.wallRank (true,v)).isLt
  have ord := s.ordered v
  have ex : ∃ e : Swap w, Facing s e (!d) u v ∧
      (∀ r, e.block (!d) r ↔ Slice s u d t r) ∧
      (∀ r, e.block d r ↔ (r = wallAt s d u ∨ r = wallAt s (!d) v ∨
        BetweenWalls (wallAt s d u) (wallAt s (!d) v) r)) ∧
      (∀ x, Inner s x v → whole s e d x) := by
    cases d
    · have vh := sep.symm.order (.inl rfl) (.inl rfl) true false
        ((lt_or_gt_of_ne ((depth_inj s).ne sep.ne)).resolve_left (fun l => by cases dir.mpr l))
      simp only [Slice,wallAt,Bool.false_eq_true,↓reduceIte,Fin.lt_def] at vh ma lt le h k ord
      refine ⟨⟨wallAt s true v,wallAt s false u+1,t,?_,?_,?_⟩,?_,?_,?_,?_⟩
      all_goals try intro x; have ox := s.ordered x
      all_goals try simp only [whole,member,Facing,wallAt,Exchange.block,BetweenWalls,Slice,
        Bool.not_false,Bool.false_eq_true,↓reduceIte,Inner,InsideTunnel,wallInterval]
      all_goals try simp only [Fin.lt_def] at ox
      all_goals intros; first | trivial | omega
    · have uh := sep.order (.inl rfl) (.inl rfl) true false (dir.mp rfl)
      simp only [Slice,wallAt,↓reduceIte,Fin.lt_def] at uh ma lt le h k ord
      refine ⟨⟨t,wallAt s true u,wallAt s false v+1,?_,?_,?_⟩,?_,?_,?_,?_⟩
      all_goals try intro x; have ox := s.ordered x
      all_goals simp only [whole,member,Facing,wallAt,Exchange.block,BetweenWalls,Slice,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,Inner,InsideTunnel,wallInterval]
      all_goals try simp only [Fin.lt_def] at ox
      all_goals intros; first | trivial | omega
  obtain ⟨e,facing,mov,band,safe⟩ := ex
  have mem (x) : member s e (!d) x ↔ Slice s u d t (wallAt s false x) := mov _
  by_contra no
  refine no_closed_block minim ends ray (fun x => (mem x).trans ((full x).trans (mov _).symm))
    facing ?_ ?_ ((mem a).mpr ma) ?_
  · simpa using safe
  · simpa only [Bool.not_not,wallAt] using band
  intro i x y r mx ny
  have stop := fun k => no ⟨i,x,y,r,(mem _).mp mx,mt (mem _).mpr ny,k⟩
  exact ⟨by_contra fun ne => stop (.inl ne),fun inner => stop (.inr inner)⟩

/-- At either end of a ray, a nonempty interior has to connect to
the outside on the other page. Otherwise move the entire interior. -/
theorem FewestSplits.opposite (minim : FewestSplits s) (ends : Ends j u v)
    (ray : (w.get j).switchWalls = true) (au : Inner s a u) :
    ∃ x, Outlet s u (1 - j.val % 2) x := by
  let d := decide (depth s u < depth s v)
  let t := if d then wallAt s false u + 1 else wallAt s true u
  have ord := s.ordered u
  have lt : wallAt s false u < t := by unfold t wallAt; split <;> omega
  have le : t ≤ wallAt s true u := by unfold t wallAt; split <;> omega
  have eq (x : Column w) (b : Bool) : Slice s u d t (wallAt s b x) ↔ Inner s x u := by
    have ox := s.ordered x
    by_cases ne : x = u
    · subst x
      unfold t
      cases h : d <;> cases b <;> simp only [Slice,Bool.false_eq_true,↓reduceIte,
        Inner,InsideTunnel,wallInterval,wallAt,Fin.lt_def] at * <;> omega
    have lam := s.laminar ne
    unfold t
    cases h : d <;> cases b <;> simp only [Slice,Bool.false_eq_true,↓reduceIte,
      Inner,InsideTunnel,BelowTunnel,wallInterval,wallAt,Fin.lt_def] at lam ord ox ⊢ <;> omega
  obtain ⟨i,x,y,r,m,n,o⟩ := minim.escape ends ray (d := d) (by simp [d]) lt le
    (fun x => (eq x false).trans (eq x true).symm) ((eq _ _).mpr au)
  have out := mt (eq y false).mpr n
  have ne := o.resolve_right out
  exact ⟨x,(eq x false).mp m,i,y,by omega,r,out⟩

/-- Between consecutive rays, a nonleaf is equivalent to an inner
ray splitting across either specified incident ray. -/
theorem FewestSplits.nonleaf_iff (minim : FewestSplits s)
    (l : Ends i g u) (r : Ends j g v) (ne : i ≠ j)
    (left : (w.get i).switchWalls = true) (right : (w.get j).switchWalls = true) :
    ¬ Leaf s g ↔ ∃ k, Split s k j := by
  constructor
  · intro h
    unfold Leaf at h
    push Not at h
    obtain ⟨a,ag⟩ := h
    obtain ⟨x,o⟩ := minim.opposite l left ag
    have diff : i.val % 2 ≠ j.val % 2 :=
      fun p => ne (l.reverse.unique p (r.imp And.left And.left)).symm
    obtain ⟨k,_,_,sp,_⟩ := o.split (by omega) right r
    exact ⟨k,sp⟩
  · rintro ⟨k,h⟩ leaf
    exact (h.one_in r).elim (leaf _) (leaf _)

theorem FewestSplits.adjacent (minim : FewestSplits s) (adj : i.succ = j.castSucc)
    (left : (w.get i).switchWalls = true) (right : (w.get j).switchWalls = true) :
    (∃ k, Split s k i) ↔ ∃ k, Split s k j := by
  have l : Ends i i.succ i.castSucc := .inr ⟨rfl,rfl⟩
  have r : Ends j i.succ j.succ := .inl ⟨adj,rfl⟩
  have ne : i ≠ j := by
    have := congrArg Fin.val adj
    simp at this
    omega
  exact (minim.nonleaf_iff r l ne.symm right left).symm.trans
    (minim.nonleaf_iff l r ne left right)

/-- The set of outer rays of split pairs is a union of entire runs. -/
theorem FewestSplits.run (minim : FewestSplits s) {j : Fin w.length} (le : i.val ≤ j.val)
    (rays : ∀ k : Fin w.length, i.val ≤ k.val → k.val ≤ j.val →
      (w.get k).switchWalls = true) :
    (∃ k, Split s k i) ↔ ∃ k, Split s k j := by
  by_cases eq : i = j
  · rw [eq]
  let m : Fin w.length := ⟨j.val - 1,by omega⟩
  have lo : i.val ≤ m.val := by dsimp [m]; omega
  have hi : m.val < j.val := by dsimp [m]; omega
  have adj : m.succ = j.castSucc := Fin.ext (by simp [m]; omega)
  exact (minim.run (j := m) lo fun k l r => rays k l (by omega)).trans
    (minim.adjacent adj (rays m lo hi.le) (rays j le le_rfl))
termination_by j.val

end MapFolding.RayDiagram.Sweep.Packed
