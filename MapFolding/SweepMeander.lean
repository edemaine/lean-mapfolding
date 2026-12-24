import MapFolding.TunnelLinkOrder
import Mathlib.Data.Finset.Prod

/-! A winding obstruction for alternating noncrossing matchings.
Contract a shortest arc of one page and splice the two arcs of the
other page. The prescribed unit changes of level survive the splice. -/

namespace MapFolding.RayDiagram.Sweep.Meander

variable {α : Type} {S : Finset α} {r : α → Nat} {z : α → Int}
    {R B : α → α → Prop} {x y a b c d : α}

def Step (r : α → Nat) (z : α → Int) (x y : α) :=
  (r x < r y ∧ z y = z x + 1) ∨ (r y < r x ∧ z x = z y + 1)

structure Page (S : Finset α) (r : α → Nat) (z : α → Int) (R : α → α → Prop) : Prop where
  mem : ∀ ⦃x y⦄, R x y → x ∈ S
  symm : ∀ ⦃x y⦄, R x y → R y x
  total : ∀ x ∈ S, ∃ y, R x y
  unique : ∀ ⦃x y a⦄, R x y → R x a → y = a
  step : ∀ ⦃x y⦄, R x y → Step r z x y
  planar : ∀ ⦃x y a b⦄, R x y → R a b → ¬ Alternates (r x) (r y) (r a) (r b)

theorem Step.symm (h : Step r z x y) : Step r z y x := Or.symm h

theorem Page.shortest (red : Page S r z R) (nonempty : S.Nonempty) :
    ∃ x y, R x y ∧ r x < r y ∧ ∀ a ∈ S, ¬ (r x < r a ∧ r a < r y) := by
  classical
  let arcs := (S ×ˢ S).filter fun e => R e.1 e.2 ∧ r e.1 < r e.2
  have mem {x y} (h : R x y) (lt : r x < r y) : (x,y) ∈ arcs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨red.mem h,red.mem (red.symm h)⟩,h,lt⟩
  have someArc : arcs.Nonempty := by
    obtain ⟨u,hu⟩ := nonempty
    obtain ⟨v,h⟩ := red.total u hu
    rcases red.step h with l | l
    · exact ⟨_,mem h l.1⟩
    · exact ⟨_,mem (red.symm h) l.1⟩
  obtain ⟨⟨x,y⟩,m,minimal⟩ := Finset.exists_min_image arcs (fun p => r p.2 - r p.1) someArc
  obtain ⟨xy,lt⟩ := (Finset.mem_filter.mp m).2
  refine ⟨x,y,xy,lt,?_⟩
  intro a ha between
  obtain ⟨b,ab⟩ := red.total a ha
  have planar := red.planar xy ab
  change ¬ Alternates (r x) (r y) (r a) (r b) at planar
  change r x < r y at lt
  unfold Alternates at planar
  rcases red.step ab with l | l
  · have small : r y - r x ≤ r b - r a := minimal _ (mem ab l.1)
    rw [min_eq_left lt.le,max_eq_right lt.le,min_eq_left l.1.le,max_eq_right l.1.le] at planar
    omega
  · have small : r y - r x ≤ r a - r b := minimal _ (mem (red.symm ab) l.1)
    rw [min_eq_left lt.le,max_eq_right lt.le,min_eq_right l.1.le,max_eq_left l.1.le] at planar
    omega

private theorem splice_step (mid : Step r z x y) (left : Step r (-z) x a)
    (right : Step r (-z) y b) (lt : r x < r y)
    (outA : ¬ (r x < r a ∧ r a < r y)) (outB : ¬ (r x < r b ∧ r b < r y))
    (ay : r a ≠ r y) (bx : r b ≠ r x) (ne : r a ≠ r b)
    (planar : ¬ Alternates (r x) (r a) (r y) (r b)) :
    Step r (-z) a b := by
  unfold Alternates at planar
  simp only [Step,Pi.neg_apply] at mid left right ⊢
  rcases left with l | l <;> rcases right with h | h
  all_goals
    first | rw [min_eq_left l.1.le,max_eq_right l.1.le] at planar
          | rw [min_eq_right l.1.le,max_eq_left l.1.le] at planar
    first | rw [min_eq_left h.1.le,max_eq_right h.1.le] at planar
          | rw [min_eq_right h.1.le,max_eq_left h.1.le] at planar
    obtain ⟨_,_⟩ := l
    obtain ⟨_,_⟩ := h
    dsimp only at planar
    omega

open TunnelWallOrder

private theorem splice_clear (blue : Page S r (-z) B) (inj : Function.Injective r)
    (lt : r x < r y) (gap : ∀ v ∈ S, ¬ (r x < r v ∧ r v < r y))
    (xa : B x a) (yb : B y b) (cd : B c d)
    (cx : c ≠ x) (cy : c ≠ y) (dx : d ≠ x) (dy : d ≠ y) :
    ¬ Alternates (r c) (r d) (r a) (r b) := by
  have ca : c ≠ a := by rintro rfl; exact dx (blue.unique cd (blue.symm xa))
  have cb : c ≠ b := by rintro rfl; exact dy (blue.unique cd (blue.symm yb))
  have da : d ≠ a := by rintro rfl; exact cx (blue.unique (blue.symm cd) (blue.symm xa))
  have db : d ≠ b := by rintro rfl; exact cy (blue.unique (blue.symm cd) (blue.symm yb))
  have bridge : BetweenWalls (r c) (r d) (r x) ↔ BetweenWalls (r c) (r d) (r y) := by
    have := gap c (blue.mem cd)
    have := gap d (blue.mem (blue.symm cd))
    have := inj.ne cx
    have := inj.ne cy
    have := inj.ne dx
    have := inj.ne dy
    unfold BetweenWalls
    omega
  have l := (not_alternates_iff_between_walls (inj.ne cx) (inj.ne ca)
    (inj.ne dx) (inj.ne da)).mp (blue.planar cd xa)
  have h := (not_alternates_iff_between_walls (inj.ne cy) (inj.ne cb)
    (inj.ne dy) (inj.ne db)).mp (blue.planar cd yb)
  exact (not_alternates_iff_between_walls (inj.ne ca) (inj.ne cb)
    (inj.ne da) (inj.ne db)).mpr (l.symm.trans (bridge.trans h))

private theorem splice (blue : Page S r (-z) B) (inj : Function.Injective r)
    (lt : r x < r y) (gap : ∀ v ∈ S, ¬ (r x < r v ∧ r v < r y))
    (xa : B x a) (yb : B y b) (ab : Step r (-z) a b)
    {T : Finset α} (keep : ∀ v, v ∈ T ↔ v ∈ S ∧ v ≠ x ∧ v ≠ y)
    (ma : a ∈ T) (mb : b ∈ T) : ∃ C, Page T r (-z) C := by
  let old (u v : α) := B u v ∧ u ∈ T ∧ v ∈ T
  let C (u v : α) := old u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  have avoid {u v} (h : old u v) : u ≠ a ∧ u ≠ b := by
    have k := (keep _).mp h.2.2
    constructor
    · rintro rfl; exact k.2.1 (blue.unique h.1 (blue.symm xa))
    · rintro rfl; exact k.2.2 (blue.unique h.1 (blue.symm yb))
  have diff : a ≠ b := by rintro rfl; simp [Step] at ab
  have apart {u v} (h : old u v) : ¬ Alternates (r u) (r v) (r a) (r b) := by
    obtain ⟨_,ux,uy⟩ := (keep _).mp h.2.1
    obtain ⟨_,vx,vy⟩ := (keep _).mp h.2.2
    exact splice_clear blue inj lt gap xa yb h.1 ux uy vx vy
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · rintro u v (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h.2.1
    · exact ma
    · exact mb
  · rintro u v (h | ⟨l,m⟩ | ⟨l,m⟩)
    · exact .inl ⟨blue.symm h.1,h.2.2,h.2.1⟩
    · exact .inr (.inr ⟨m,l⟩)
    · exact .inr (.inl ⟨m,l⟩)
  · intro u hu
    obtain ⟨v,h⟩ := blue.total u ((keep _).mp hu).1
    by_cases vx : v = x
    · subst v
      exact ⟨b,.inr (.inl ⟨blue.unique (blue.symm h) xa,rfl⟩)⟩
    by_cases vy : v = y
    · subst v
      exact ⟨a,.inr (.inr ⟨blue.unique (blue.symm h) yb,rfl⟩)⟩
    exact ⟨v,.inl ⟨h,hu,(keep _).mpr ⟨blue.mem (blue.symm h),vx,vy⟩⟩⟩
  · intro u v w h k
    rcases h with l | ⟨ha,rfl⟩ | ⟨hb,rfl⟩ <;> rcases k with m | ⟨ka,rfl⟩ | ⟨kb,rfl⟩
    all_goals first
      | exact blue.unique l.1 m.1
      | rfl
      | exact ((avoid l).1 ka).elim | exact ((avoid l).2 kb).elim
      | exact ((avoid m).1 ha).elim | exact ((avoid m).2 hb).elim
      | exact (diff (ha.symm.trans kb)).elim | exact (diff (ka.symm.trans hb)).elim
  · rintro u v (l | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact blue.step l.1
    · exact ab
    · exact ab.symm
  · rintro u v p q (l | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) (m | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    all_goals first
      | exact blue.planar l.1 m.1
      | simpa only [Alternates,min_comm,max_comm,or_comm] using apart l
      | simpa only [Alternates,min_comm,max_comm,or_comm] using apart m
      | unfold Alternates; omega

/-- There is no nonempty finite set carrying two noncrossing perfect
matchings such that increasing rank raises level by one on one page
and lowers it by one on the other page. -/
theorem impossible (inj : Function.Injective r) (red : Page S r z R)
    (blue : Page S r (-z) B) (nonempty : S.Nonempty) : False := by
  classical
  induction S using Finset.strongInductionOn generalizing R B with
  | _ S ih =>
    obtain ⟨x,y,xy,lt,gap⟩ := red.shortest nonempty
    obtain ⟨a,xa⟩ := blue.total x (red.mem xy)
    obtain ⟨b,yb⟩ := blue.total y (red.mem (red.symm xy))
    have neq : x ≠ y := fun eq => lt.ne (congrArg r eq)
    have ax : a ≠ x := by
      rintro rfl; have := blue.step xa; simp [Step] at this
    have by' : b ≠ y := by
      rintro rfl; have := blue.step yb; simp [Step] at this
    have opposite : ¬ B x y := by
      intro h
      have pos := red.step xy
      have neg := blue.step h
      simp only [Step,Pi.neg_apply] at pos neg
      omega
    have ay : a ≠ y := fun e => opposite (e ▸ xa)
    have bx : b ≠ x := fun e => opposite (e ▸ blue.symm yb)
    have diff : a ≠ b := by
      rintro rfl
      exact neq (blue.unique (blue.symm xa) (blue.symm yb))
    have ma := blue.mem (blue.symm xa)
    have mb := blue.mem (blue.symm yb)
    have ab := splice_step (red.step xy) (blue.step xa) (blue.step yb) lt
      (gap a ma) (gap b mb) (inj.ne ay) (inj.ne bx) (inj.ne diff) (blue.planar xa yb)
    let T := S.filter fun v => v ≠ x ∧ v ≠ y
    have keep (v) : v ∈ T ↔ v ∈ S ∧ v ≠ x ∧ v ≠ y := Finset.mem_filter
    have ta := (keep a).mpr ⟨ma,ax,ay⟩
    obtain ⟨C,hc⟩ := splice blue inj lt gap xa yb ab keep ta ((keep b).mpr ⟨mb,bx,by'⟩)
    have sub : T ⊂ S := ⟨Finset.filter_subset _ _,fun h => ((keep x).mp (h (red.mem xy))).2.1 rfl⟩
    let D := fun u v => R u v ∧ u ∈ T ∧ v ∈ T
    apply ih T sub (R := D) (B := C) _ hc ⟨a,ta⟩
    refine ⟨fun _ _ h => h.2.1,fun _ _ h => ⟨red.symm h.1,h.2.2,h.2.1⟩,?_,
      fun _ _ _ h k => red.unique h.1 k.1,fun _ _ h => red.step h.1,
      fun _ _ _ _ h k => red.planar h.1 k.1⟩
    intro u hu
    obtain ⟨m,ux,uy⟩ := (keep _).mp hu
    obtain ⟨v,h⟩ := red.total _ m
    refine ⟨v,h,hu,(keep _).mpr ⟨red.mem (red.symm h),?_,?_⟩⟩
    · rintro rfl; exact uy (red.unique (red.symm h) xy)
    · rintro rfl; exact ux (red.unique (red.symm h) (red.symm xy))

end MapFolding.RayDiagram.Sweep.Meander
