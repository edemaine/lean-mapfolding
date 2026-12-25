import MapFolding.PackedRelocate
import MapFolding.PackedChildren

/-! Relocate an arbitrary interval of complete tunnels. Stop just
short of the first wall linked to the interval at its destination. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat} {A : Column w → Prop}

structure Packet (s : TunnelWallOrder first w.get) (A : Column w → Prop)
    (j : Fin w.length) (u v : Column w) : Prop where
  ends : Ends j u v
  ray : (w.get j).switchWalls = true
  inside : ∀ ⦃x⦄, A x → Inner s x u
  closed : ∀ ⦃i x y⦄, Ends i x y → A x → ¬ A y →
    i.val % 2 = j.val % 2 ∧ ¬ Inner s y u

namespace Packet

theorem target (h : Packet s A j u v) (l : Ends i x y) (mx : A x) (ny : ¬ A y) :
    Split s i j ∧ Inner s y v := by
  obtain ⟨page,out⟩ := h.closed l mx ny
  have inside := h.inside mx
  have o : Outlet s u (j.val % 2) x := ⟨inside,i,y,page,l,out⟩
  obtain ⟨k,b,r,sp,_⟩ := o.split rfl h.ray h.ends
  have eq : k = i :=
    l.reverse.unique (sp.2.2.1.trans page.symm).symm (r.imp And.left And.left)
  subst k
  refine ⟨sp,?_⟩
  have one := sp.one_in h.ends.reverse
  have sep := (h.ends.ray_apart h.ray s).out (.inr inside)
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact one.resolve_left (fun p => sep (.inr p))
  · exact one.resolve_right (fun p => sep (.inr p))

def Target (A : Column w → Prop) (y : Column w) :=
  ∃ i x, Ends i x y ∧ A x ∧ ¬ A y

theorem nearest (h : Packet s A j u v) (ma : A a) (d : Bool) :
    ∃ y, Target A y ∧ ∀ b, Target A b →
      if d then wallAt s true b ≤ wallAt s true y else wallAt s false y ≤ wallAt s false b := by
  classical
  let S := Finset.univ.filter (Target A)
  have nu : ¬ A u := fun m => (h.inside m).asymm (h.inside m)
  obtain ⟨i,x,y,r,mx,ny⟩ := crossing_step A ma nu
  have ne : S.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,x,r,mx,ny⟩⟩
  cases d
  · obtain ⟨z,m,best⟩ := Finset.exists_min_image S (wallAt s false) ne
    exact ⟨z,(Finset.mem_filter.mp m).2,fun b n => best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)⟩
  · obtain ⟨z,m,best⟩ := Finset.exists_max_image S (wallAt s true) ne
    exact ⟨z,(Finset.mem_filter.mp m).2,fun b n => best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)⟩

/-- The open band between an outgoing wall and its mate is closed
on this page. Removing its intersection with A preserves closure,
because no link from A ends in the remaining band. -/
private theorem permit (h : Packet s A j u v)
    (r : Ends i x y) (mx : A x) (ny : ¬ A y)
    (mov : ∀ a f, e.block d (wallAt s f a) ↔ A a)
    (band : ∀ z, e.block (!d) z ↔
      BetweenWalls (wallAt s (!d) x) (wallAt s d y) z ∧ ¬ e.block d z)
    (avoid : ∀ b, Target A b → ∀ f, ¬ e.block (!d) (wallAt s f b)) :
    e.Allowed s.toRank := by
  have mem (a) : member s e d a ↔ A a := mov a false
  have whole' (a) : whole s e d a := (mem a).trans (mov a true).symm
  have opp (k : Fin w.length) (ne : k.val % 2 ≠ j.val % 2) :
      member s e d k.castSucc ↔ member s e d k.succ := by
    rw [mem,mem]
    exact ⟨fun l => by_contra fun p => ne (h.closed (.inl ⟨rfl,rfl⟩) l p).1,
      fun l => by_contra fun p => ne (h.closed (.inr ⟨rfl,rfl⟩) l p).1⟩
  have ri := (h.target r mx ny).1.1
  have pass {k : Fin w.length} {a b} (l : Ends k a b)
      (page : k.val % 2 = j.val % 2) (f : Bool)
      (m : e.block (!d) (wallAt s f a)) :
      e.block (!d) (wallAt s (f ^^ (w.get k).switchWalls) b) := by
    obtain ⟨bt,n⟩ := (band _).mp m
    have na := mt (mov a f).mpr n
    have nb : ¬ A b := fun mb => avoid a ⟨k,b,l.reverse,mb,na⟩ f m
    have ne : i ≠ k := by
      rintro rfl
      rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
    have eq := r.between (s := s) l ne ((h.closed r mx ny).1.trans page.symm) (!d) f
    simp only [ri,Bool.xor_true,Bool.not_not] at eq
    exact (band _).mpr ⟨eq.mp bt,mt (mov _ _).mp nb⟩
  apply allowed_of_blocks (d := !d) (p := j.val % 2)
  · simpa using whole'
  · simpa using opp
  · intro k p f
    refine ⟨pass (.inl ⟨rfl,rfl⟩) p f,?_⟩
    simpa only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using
      pass (k := k) (.inr ⟨rfl,rfl⟩) p (f ^^ (w.get k).switchWalls)
  · omega

private theorem drop (h : Packet s A j u v) (r : Ends i x y) (mx : A x) (ny : ¬ A y)
    (mov : ∀ a f, e.block d (wallAt s f a) ↔ A a)
    (facing : Facing s e d u v) (ok : e.Allowed s.toRank) :
    splits (exchanged s e ok) < splits s := by
  have mem (a) : member s e d a ↔ A a := mov a false
  have full (a) : whole s e d a := (mem a).trans (mov a true).symm
  have pass := passes_of_bounds full facing
  have sep := h.ends.ray_apart h.ray s
  have away ⦃a⦄ (m : member s e d a) : ¬ Inner s a v :=
    fun p => sep.out (.inr (pass.source a m)) (.inr p)
  have land {i a b} (l : Ends i a b) (m : member s e d a) :
      Inner (exchanged s e ok) b v := by
    by_cases mb : member s e d b
    · exact pass.placed ok mb
    have nv : ¬ member s e d v := fun k => sep.2 (.inr (pass.source v k))
    exact (unchanged ok (full b) (full v) (iff_of_false mb nv)).mpr
      (h.target l ((mem _).mp m) (mt (mem _).mpr mb)).2
  have lands : Lands (exchanged s e ok) (member s e d) v := by
    rintro k _ (l | l)
    · exact ⟨pass.placed ok l,land (.inl ⟨rfl,rfl⟩) l⟩
    · exact ⟨land (.inr ⟨rfl,rfl⟩) l,pass.placed ok l⟩
  refine (relocate_of_swap ok full away lands).improve (h.target r mx ny).1 ?_ h.ends
  rcases r with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .inl ((mem _).mpr mx)
  · exact .inr ((mem _).mpr mx)

theorem improve (h : Packet s A j u v) (ma : A a) {lo hi : Nat}
    (left : wallAt s false u < lo) (right : hi ≤ wallAt s true u)
    (block : ∀ x f, (lo ≤ wallAt s f x ∧ wallAt s f x < hi) ↔ A x) :
    ∃ z : TunnelWallOrder first w.get, splits z < splits s := by
  let d := decide (depth s v < depth s u)
  have dir : d = true ↔ depth s v < depth s u := by simp [d]
  obtain ⟨y,⟨i,x,r,mx,ny⟩,best⟩ := h.nearest ma d
  have yv := (h.target r mx ny).2
  have sep := h.ends.ray_apart h.ray s
  have mb := (block x (!d)).mpr mx
  have vo : wallAt s false v < wallAt s true v := s.ordered v
  have yo : wallAt s false y < wallAt s true y := s.ordered y
  have bound := (s.wallRank (true,u)).isLt
  have bound' := (s.wallRank (true,v)).isLt
  have ex : ∃ e : Swap w, Facing s e d u v ∧
      (∀ z, e.block d z ↔ lo ≤ z ∧ z < hi) ∧
      (∀ z, e.block (!d) z ↔
        BetweenWalls (wallAt s (!d) x) (wallAt s d y) z ∧ ¬ e.block d z) ∧
      (∀ b, Target A b → ∀ f, ¬ e.block (!d) (wallAt s f b)) := by
    cases dd : d
    · have uv := sep.order (.inl rfl) (.inl rfl) true false
        ((lt_or_gt_of_ne ((depth_inj s).ne sep.ne)).resolve_right (fun lt => by simp [dd] at dir; omega))
      rw [dd] at mb best
      simp only [wallAt,Inner,InsideTunnel,wallInterval,Bool.not_false] at uv vo yo yv left right mb
      refine ⟨⟨lo,hi,wallAt s false y,?_,?_,?_⟩,?_,?_,?_,?_⟩
      all_goals try intro b m f; have t := best b m; have bo := s.ordered b; cases f
      all_goals simp only [Facing,wallAt,Exchange.block,BetweenWalls,Bool.not_false,
        Bool.false_eq_true,↓reduceIte,Fin.lt_def] at *
      all_goals intros; first | trivial | omega
    · have vu := sep.symm.order (.inl rfl) (.inl rfl) true false (dir.mp dd)
      rw [dd] at mb best
      simp only [wallAt,Inner,InsideTunnel,wallInterval,Bool.not_true] at vu vo yo yv left right mb
      refine ⟨⟨wallAt s true y+1,lo,hi,?_,?_,?_⟩,?_,?_,?_,?_⟩
      all_goals try intro b m f; have t := best b m; have bo := s.ordered b; cases f
      all_goals simp only [Facing,wallAt,Exchange.block,BetweenWalls,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,Fin.lt_def] at *
      all_goals intros; first | trivial | omega
  obtain ⟨e,facing,mov,band,avoid⟩ := ex
  have mem (b f) := (mov (wallAt s f b)).trans (block b f)
  exact ⟨_,h.drop r mx ny mem facing (h.permit r mx ny mem band avoid)⟩

end Packet
end MapFolding.RayDiagram.Sweep.Packed
