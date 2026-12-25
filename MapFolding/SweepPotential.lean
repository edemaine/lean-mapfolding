import MapFolding.SweepMeander

/-! Potentials on two noncrossing partial matchings. Rank zero,
if present, represents the exterior. Arcs to it cost zero. -/

namespace MapFolding.RayDiagram.Sweep.Potential

open TunnelWallOrder

variable {α : Type} {S T : Finset α} {r : α → Nat} {R : Bool → α → α → Prop}
    {x y a b u v : α} {p : Bool}

def delta (p : Bool) (i j : Nat) : Int :=
  if i = 0 ∨ j = 0 then 0 else if i < j then (if p then -1 else 1) else (if p then 1 else -1)

theorem reverse {i j : Nat} (p : Bool) (ne : i ≠ j) : delta p j i = -delta p i j := by
  unfold delta
  cases p <;> split_ifs <;> omega

def Free (S : Finset α) (r : α → Nat) (R : Bool → α → α → Prop) :=
  ∀ T ⊆ S, (∀ x ∈ T, 0 < r x) → T.Nonempty → ∃ x ∈ T, ∃ p, ∀ y ∈ T, ¬ R p x y

structure Graph (S : Finset α) (r : α → Nat) (R : Bool → α → α → Prop) : Prop where
  mem : ∀ ⦃p x y⦄, R p x y → x ∈ S
  symm : ∀ ⦃p x y⦄, R p x y → R p y x
  diff : ∀ ⦃p x y⦄, R p x y → x ≠ y
  unique : ∀ ⦃p x y a⦄, R p x y → R p x a → y = a
  planar : ∀ ⦃p x y u v⦄, R p x y → R p u v → ¬ Alternates (r x) (r y) (r u) (r v)
  free : Free S r R

def Solves (r : α → Nat) (R : Bool → α → α → Prop) (z : α → Int) :=
  ∀ ⦃p x y⦄, R p x y → z y = z x + delta p (r x) (r y)

def Saturated (S : Finset α) (r : α → Nat) (R : Bool → α → α → Prop) :=
  ∀ x ∈ S, 0 < r x → ∀ p, ∃ y, R p x y

theorem Graph.shortest (inj : Function.Injective r) (G : Graph S r R) (full : Saturated S r R)
    (edge : ∃ x y, R false x y ∧ 0 < r x ∧ r x < r y) :
    ∃ x y, R false x y ∧ 0 < r x ∧ r x < r y ∧
      ∀ a ∈ S, ¬ (r x < r a ∧ r a < r y) := by
  classical
  let arcs := (S ×ˢ S).filter fun e => R false e.1 e.2 ∧ 0 < r e.1 ∧ r e.1 < r e.2
  have mem {x y} (h : R false x y) (pos : 0 < r x) (lt : r x < r y) : (x,y) ∈ arcs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨G.mem h,G.mem (G.symm h)⟩,h,pos,lt⟩
  obtain ⟨x,y,e,pos,lt⟩ := edge
  obtain ⟨⟨x,y⟩,m,minimal⟩ := Finset.exists_min_image arcs (fun p => r p.2 - r p.1)
    ⟨_,mem e pos lt⟩
  obtain ⟨xy,pos,lt⟩ := (Finset.mem_filter.mp m).2
  change R false x y at xy
  change r x < r y at lt
  change 0 < r x at pos
  refine ⟨x,y,xy,pos,lt,?_⟩
  intro a ha gap
  obtain ⟨b,ab⟩ := full a ha (by omega) false
  have pl : ¬ Alternates (r x) (r y) (r a) (r b) := G.planar xy ab
  have bx : b ≠ x := by
    rintro rfl
    have := G.unique (G.symm ab) xy
    subst a; omega
  have by' : b ≠ y := by
    rintro rfl
    have := G.unique (G.symm ab) (G.symm xy)
    subst a; omega
  have rb := (not_alternates_iff_between_walls (by omega) (Ne.symm (inj.ne bx))
    (by omega) (Ne.symm (inj.ne by'))).mp pl |>.mp (.inl gap)
  unfold BetweenWalls at rb
  rcases lt_or_gt_of_ne (inj.ne (G.diff ab)) with h | h
  · have small : r y - r x ≤ r b - r a := minimal _ (mem ab (by omega) h)
    omega
  · have small : r y - r x ≤ r a - r b := minimal _ (mem (G.symm ab) (by omega) h)
    omega

theorem splice_delta {a x y b : Nat} (pos : 0 < x) (lt : x < y)
    (outA : a < x ∨ y < a) (outB : b < x ∨ y < b) (diff : a ≠ b)
    (planar : ¬ Alternates x a y b) :
    delta true a b = delta true a x + delta false x y + delta true y b := by
  unfold Alternates at planar
  rcases outA with l | l <;> rcases outB with h | h
  all_goals
    simp only [Nat.min_def,Nat.max_def] at planar
    split_ifs at planar <;> first | omega | (simp [delta]; split_ifs <;> omega)

structure Splice (S : Finset α) (r : α → Nat) (R : Bool → α → α → Prop)
    (a x y b : α) : Prop extends Graph S r R where
  xa : R true x a
  xy : R false x y
  yb : R true y b
  pos : 0 < r x
  lt : r x < r y
  gap : ∀ v ∈ S, ¬ (r x < r v ∧ r v < r y)
  ax : a ≠ x
  ay : a ≠ y
  bx : b ≠ x
  by' : b ≠ y
  diffAB : a ≠ b

variable [DecidableEq α]

def rest (S : Finset α) (x y : α) := S.filter fun u => u ≠ x ∧ u ≠ y

def join (R : Bool → α → α → Prop) (a x y b : α) (p : Bool) (u v : α) :=
  (R p u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y) ∨
    (p = true ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))

omit [DecidableEq α] in
theorem Splice.clear (h : Splice S r R a x y b) (inj : Function.Injective r)
    (uv : R true u v) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    ¬ Alternates (r u) (r v) (r a) (r b) := by
  have ua : u ≠ a := by rintro rfl; exact vx (h.unique uv (h.symm h.xa))
  have ub : u ≠ b := by rintro rfl; exact vy (h.unique uv (h.symm h.yb))
  have va : v ≠ a := by rintro rfl; exact ux (h.unique (h.symm uv) (h.symm h.xa))
  have vb : v ≠ b := by rintro rfl; exact uy (h.unique (h.symm uv) (h.symm h.yb))
  have bridge : BetweenWalls (r u) (r v) (r x) ↔ BetweenWalls (r u) (r v) (r y) := by
    have := h.gap u (h.mem uv)
    have := h.gap v (h.mem (h.symm uv))
    have := h.lt
    have := inj.ne ux
    have := inj.ne uy
    have := inj.ne vx
    have := inj.ne vy
    unfold BetweenWalls
    omega
  have l := (not_alternates_iff_between_walls (inj.ne ux) (inj.ne ua)
    (inj.ne vx) (inj.ne va)).mp (h.planar uv h.xa)
  have k := (not_alternates_iff_between_walls (inj.ne uy) (inj.ne ub)
    (inj.ne vy) (inj.ne vb)).mp (h.planar uv h.yb)
  exact (not_alternates_iff_between_walls (inj.ne ua) (inj.ne ub)
    (inj.ne va) (inj.ne vb)).mpr (l.symm.trans (bridge.trans k))

theorem Splice.free_join (h : Splice S r R a x y b) :
    Free (rest S x y) r (join R a x y b) := by
  intro T sub pos ne
  by_contra full
  push Not at full
  let U := T ∪ ({x,y} : Finset α)
  have mem {u} : u ∈ U ↔ u ∈ T ∨ u = x ∨ u = y := by simp [U,or_comm,or_assoc]
  have su : U ⊆ S := by
    intro u hu
    rcases mem.mp hu with m | rfl | rfl
    · exact (Finset.mem_filter.mp (sub m)).1
    · exact h.mem h.xy
    · exact h.mem h.yb
  have up (u) (hu : u ∈ U) : 0 < r u := by
    rcases mem.mp hu with m | rfl | rfl
    · exact pos u m
    · exact h.pos
    · exact h.pos.trans h.lt
  have old (u) (m : u ∈ T) (d) : ∃ v ∈ U, R d u v := by
    obtain ⟨v,mv,⟨l,_⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩⟩ := full u m d
    · exact ⟨v,mem.mpr (.inl mv),l⟩
    · exact ⟨_,by simp [U],h.symm h.xa⟩
    · exact ⟨_,by simp [U],h.symm h.yb⟩
  by_cases active : a ∈ T ∧ b ∈ T
  · obtain ⟨u,mu,d,miss⟩ := h.free U su up ⟨x,by simp [U]⟩
    rcases mem.mp mu with m | rfl | rfl
    · obtain ⟨v,mv,l⟩ := old u m d
      exact miss v mv l
    · cases d
      · exact miss _ (by simp [U]) h.xy
      · exact miss _ (mem.mpr (.inl active.1)) h.xa
    · cases d
      · exact miss _ (by simp [U]) (h.symm h.xy)
      · exact miss _ (mem.mpr (.inl active.2)) h.yb
  obtain ⟨u,mu,d,miss⟩ := h.free T (sub.trans (Finset.filter_subset _ _)) pos ne
  obtain ⟨v,mv,⟨l,_⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩⟩ := full u mu d
  · exact miss v mv l
  · exact active ⟨mu,mv⟩
  · exact active ⟨mv,mu⟩

theorem Splice.graph (h : Splice S r R a x y b) (inj : Function.Injective r) :
    Graph (rest S x y) r (join R a x y b) := by
  have avoid {u v} (l : R true u v) (vx : v ≠ x) (vy : v ≠ y) : u ≠ a ∧ u ≠ b := by
    constructor
    · rintro rfl; exact vx (h.unique l (h.symm h.xa))
    · rintro rfl; exact vy (h.unique l (h.symm h.yb))
  refine ⟨?_,?_,?_,?_,?_,h.free_join⟩
  · rintro d u v (⟨l,ux,uy,_⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact Finset.mem_filter.mpr ⟨h.mem l,ux,uy⟩
    · exact Finset.mem_filter.mpr ⟨h.mem (h.symm h.xa),h.ax,h.ay⟩
    · exact Finset.mem_filter.mpr ⟨h.mem (h.symm h.yb),h.bx,h.by'⟩
  · rintro d u v (⟨l,ux,uy,vx,vy⟩ | ⟨e,⟨l,m⟩ | ⟨l,m⟩⟩)
    · exact .inl ⟨h.symm l,vx,vy,ux,uy⟩
    · exact .inr ⟨e,.inr ⟨m,l⟩⟩
    · exact .inr ⟨e,.inl ⟨m,l⟩⟩
  · rintro d u v (⟨l,_⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact h.diff l
    · exact h.diffAB
    · exact h.diffAB.symm
  · intro d u v w l k
    rcases l with ⟨l,_,_,vx,vy⟩ | ⟨e,⟨ua,rfl⟩ | ⟨ub,rfl⟩⟩ <;>
      rcases k with ⟨k,_,_,wx,wy⟩ | ⟨f,⟨ua',rfl⟩ | ⟨ub',rfl⟩⟩
    all_goals try subst d
    all_goals first
      | exact h.unique l k
      | exact ((avoid l vx vy).1 ua').elim | exact ((avoid l vx vy).2 ub').elim
      | exact ((avoid k wx wy).1 ua).elim | exact ((avoid k wx wy).2 ub).elim
      | rfl
      | exact (h.diffAB (ua.symm.trans ub')).elim | exact (h.diffAB (ua'.symm.trans ub)).elim
  · rintro d u v c e (⟨l,ux,uy,vx,vy⟩ | ⟨dd,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      (⟨k,cx,cy,ex,ey⟩ | ⟨ff,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    all_goals try subst d
    all_goals first
      | exact h.planar l k
      | simpa only [Alternates,min_comm,max_comm,or_comm] using h.clear inj l ux uy vx vy
      | simpa only [Alternates,min_comm,max_comm,or_comm] using h.clear inj k cx cy ex ey
      | unfold Alternates; omega

omit [DecidableEq α] in
theorem Splice.extend (h : Splice S r R a x y b) (inj : Function.Injective r)
    {z} (sol : Solves r (join R a x y b) z) : ∃ z, Solves r R z := by
  classical
  let l := z a + delta true (r a) (r x)
  let m := l + delta false (r x) (r y)
  let f := fun u => if u = x then l else if u = y then m else z u
  have fx : f x = l := by simp [f]
  have fy : f y = m := by simp [f,Ne.symm (h.diff h.xy)]
  have keep {u} (ux : u ≠ x) (uy : u ≠ y) : f u = z u := by simp [f,ux,uy]
  have d := splice_delta h.pos h.lt
    (a := r a) (b := r b)
    (by have := h.gap a (h.mem (h.symm h.xa)); have := inj.ne h.ax; have := inj.ne h.ay; omega)
    (by have := h.gap b (h.mem (h.symm h.yb)); have := inj.ne h.bx; have := inj.ne h.by'; omega)
    (inj.ne h.diffAB) (h.planar h.xa h.yb)
  have xy : f y = f x + delta false (r x) (r y) := by rw [fy,fx]
  have ax : f x = f a + delta true (r a) (r x) := by rw [fx,keep h.ax h.ay]
  have yb : f b = f y + delta true (r y) (r b) := by
    have eq := sol (p := true) (x := a) (y := b) (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
    rw [keep h.bx h.by',fy,eq,d]
    simp [m,l,add_assoc]
  have rev {u v} {p} (e : R p u v) (eq : f u = f v + delta p (r v) (r u)) :
      f v = f u + delta p (r u) (r v) := by
    rw [reverse p (inj.ne (h.diff e))] at eq
    omega
  have fromX {u p} (e : R p x u) : f u = f x + delta p (r x) (r u) := by
    cases p
    · rw [h.unique e h.xy]; exact xy
    · rw [h.unique e h.xa]; exact rev h.xa ax
  have fromY {u p} (e : R p y u) : f u = f y + delta p (r y) (r u) := by
    cases p
    · rw [h.unique e (h.symm h.xy)]; exact rev (h.symm h.xy) xy
    · rw [h.unique e h.yb]; exact yb
  refine ⟨f,?_⟩
  intro p u v e
  by_cases ux : u = x
  · subst u; exact fromX e
  by_cases uy : u = y
  · subst u; exact fromY e
  by_cases vx : v = x
  · subst v; exact rev e (fromX (h.symm e))
  by_cases vy : v = y
  · subst v; exact rev e (fromY (h.symm e))
  rw [keep ux uy,keep vx vy]
  exact sol (.inl ⟨e,ux,uy,vx,vy⟩)

omit [DecidableEq α] in
theorem Graph.solve (G : Graph S r R) (inj : Function.Injective r) :
    ∃ z, Solves r R z := by
  classical
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases full : Saturated S r R
    · by_cases edge : ∃ x y, R false x y ∧ 0 < r x ∧ r x < r y
      · obtain ⟨x,y,xy,pos,lt,gap⟩ := G.shortest inj full edge
        obtain ⟨a,xa⟩ := full x (G.mem xy) pos true
        obtain ⟨b,yb⟩ := full y (G.mem (G.symm xy)) (pos.trans lt) true
        have opp : ¬ R true x y := by
          intro k
          obtain ⟨u,mu,d,miss⟩ := G.free {x,y}
            (by
              intro u m
              simp only [Finset.mem_insert,Finset.mem_singleton] at m
              rcases m with rfl | rfl
              · exact G.mem xy
              · exact G.mem (G.symm xy))
            (by simp [pos,pos.trans lt]) (by simp)
          simp only [Finset.mem_insert,Finset.mem_singleton] at mu
          rcases mu with rfl | rfl <;> cases d
          · exact miss _ (by simp) xy
          · exact miss _ (by simp) k
          · exact miss _ (by simp) (G.symm xy)
          · exact miss _ (by simp) (G.symm k)
        have h : Splice S r R a x y b :=
          ⟨G,xa,xy,yb,pos,lt,gap,(G.diff xa).symm,fun eq => opp (eq ▸ xa),
           fun eq => opp (eq ▸ G.symm yb),(G.diff yb).symm,
           by rintro rfl; exact G.diff xy (G.unique (G.symm xa) (G.symm yb))⟩
        have sub : rest S x y ⊂ S := ⟨Finset.filter_subset _ _,
          fun k => (Finset.mem_filter.mp (k (G.mem xy))).2.1 rfl⟩
        obtain ⟨z,sol⟩ := ih _ sub (h.graph inj)
        exact h.extend inj sol
      · have zero {x y} (e : R false x y) : r x = 0 ∨ r y = 0 := by
          by_contra no
          rcases lt_or_gt_of_ne (inj.ne (G.diff e)) with lt | lt
          · exact edge ⟨x,y,e,by omega,lt⟩
          · exact edge ⟨y,x,G.symm e,by omega,lt⟩
        have unique {x y} (mx : x ∈ S) (my : y ∈ S) (px : 0 < r x) (py : 0 < r y) :
            x = y := by
          obtain ⟨a,xa⟩ := full x mx px false
          obtain ⟨b,yb⟩ := full y my py false
          have ab := inj (((zero xa).resolve_left px.ne').trans ((zero yb).resolve_left py.ne').symm)
          subst b
          exact G.unique (G.symm xa) (G.symm yb)
        refine ⟨fun _ => 0,?_⟩
        intro p x y e
        have z : r x = 0 ∨ r y = 0 := by
          by_contra no
          exact G.diff e (unique (G.mem e) (G.mem (G.symm e)) (by omega) (by omega))
        simp [delta,z]
    · unfold Saturated at full
      push Not at full
      obtain ⟨x,mx,_,p,miss⟩ := full
      let D := fun d u v => R d u v ∧ u ≠ x ∧ v ≠ x
      have small : Graph (S.erase x) r D := by
        refine ⟨fun _ _ _ h => Finset.mem_erase.mpr ⟨h.2.1,G.mem h.1⟩,
          fun _ _ _ h => ⟨G.symm h.1,h.2.2,h.2.1⟩,fun _ _ _ h => G.diff h.1,
          fun _ _ _ _ h k => G.unique h.1 k.1,fun _ _ _ _ _ h k => G.planar h.1 k.1,?_⟩
        intro T sub pos ne
        obtain ⟨a,m,d,h⟩ := G.free _ (sub.trans (Finset.erase_subset _ _)) pos ne
        exact ⟨a,m,d,fun b mb l => h b mb l.1⟩
      obtain ⟨z,sol⟩ := ih _ (Finset.erase_ssubset mx) small
      have pick : ∃ k, ∀ d y, R d x y → z y = k + delta d (r x) (r y) := by
        by_cases edge : ∃ y, R (!p) x y
        · obtain ⟨y,e⟩ := edge
          refine ⟨z y - delta (!p) (r x) (r y),?_⟩
          intro d v l
          have ne : d ≠ p := by rintro rfl; exact miss _ l
          have same : d = !p := by cases p <;> cases d <;> simp_all
          subst d
          rw [G.unique l e]
          omega
        refine ⟨0,?_⟩
        intro d y l
        have ne : d ≠ p := by rintro rfl; exact miss _ l
        have same : d = !p := by cases p <;> cases d <;> simp_all
        exact (edge ⟨_,same ▸ l⟩).elim
      obtain ⟨k,hk⟩ := pick
      refine ⟨fun a => if a = x then k else z a,?_⟩
      intro d a b e
      by_cases ax : a = x
      · subst a; simpa [Ne.symm (G.diff e)] using hk _ _ e
      by_cases bx : b = x
      · subst b
        have := hk _ _ (G.symm e)
        rw [reverse d (inj.ne (G.diff e))] at this
        simp only [ax,↓reduceIte]
        omega
      simp only [ax,bx,↓reduceIte]
      exact sol ⟨e,ax,bx⟩

end MapFolding.RayDiagram.Sweep.Potential
