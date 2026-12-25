import MapFolding.PackedFanSlice
import MapFolding.PackedFanSide

/-! At a deepest fork, the contacts to either side of a chosen contact
form intervals. Selecting all moving pieces that reach such an interval
produces a smaller cut with both ends of the outer ray fixed. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k : Fin w.length} {r : Column w → Column w}
    {a b c u v x y : Column w} {A B : Column w → Prop} {d f l : Bool}

theorem strictFanContact_iff_outlet (ej : Ends j x y) (ray : (w.get j).switchWalls = true) :
    StrictFanContact s j x y a ↔ Outlet s y (j.val % 2) a := by
  constructor
  · rintro ⟨ay,k,b,kj,e,bx⟩
    exact ⟨ay,k,b,kj.2.2.1,e.reverse,fun m => (ej.ray_apart ray s).out (.inr bx) (.inr m)⟩
  · intro o
    obtain ⟨k,b,e,kj,out⟩ := o.split rfl ray ej.reverse
    obtain one := kj.one_in ej
    have no := (ej.ray_apart ray s).symm.out (.inr o.inner)
    refine ⟨o.inner,k,b,kj,e.reverse,?_⟩
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact one.resolve_left (fun t => no (.inr t))
    · exact one.resolve_right (fun t => no (.inr t))

theorem DeepFork.other_contact (fork : DeepFork s j) (ej : Ends j x y)
    (cv : StrictFanContact s j x y v) :
    ∃ (d : Bool) (a : Column w), StrictFanContact s j x y a ∧ Flank s d v a := by
  have conv := fun {a} => strictFanContact_iff_outlet (s := s) (a := a) ej fork.ray
  have ov := conv.mp cv
  by_contra no
  have cmp {a} (oa : Outlet s y (j.val % 2) a) : Under s v a ∨ Under s a v := by
    by_cases l : Under s v a
    · exact .inl l
    by_cases r : Under s a v
    · exact .inr r
    obtain ⟨d,h⟩ := Separate.flank (show Separate s v a from ⟨l,r⟩)
    exact (no ⟨d,a,conv.mpr oa,h⟩).elim
  apply fork.fork
  apply ChainAt.linearBelow _ ej.reverse
  intro a b oa ob
  rcases cmp oa with va | av <;> rcases cmp ob with vb | bv
  · exact va.compare vb
  · exact .inr (bv.trans va)
  · exact .inl (av.trans vb)
  · exact fork.localChains ej.reverse oa ob ov av bv

theorem DeepFork.contact_interval (fork : DeepFork s j) (ej : Ends j x y)
    (cv : StrictFanContact s j x y v)
    (ca : StrictFanContact s j x y a) (cb : StrictFanContact s j x y b)
    (cc : StrictFanContact s j x y c) (fa : Flank s d v a) (fb : Flank s d v b)
    (fc : ¬ Flank s d v c) (l m n : Bool) :
    ¬ BetweenWalls (wallAt s l a) (wallAt s m b) (wallAt s n c) := by
  have conv := fun {a} => strictFanContact_iff_outlet (s := s) (a := a) ej fork.ray
  have loc := fork.localChains ej.reverse
  have ac := loc.side_order (conv.mp cv) (conv.mp ca) (conv.mp cc) fa fc
  have bc := loc.side_order (conv.mp cv) (conv.mp cb) (conv.mp cc) fb fc
  have oa := s.ordered a
  have ob := s.ordered b
  have oc := s.ordered c
  cases d <;> cases l <;> cases m <;> cases n <;>
    simp only [Flank, wallAt, BetweenWalls, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
      at ac bc oa ob oc ⊢ <;> omega

theorem PartialFan.slice_of_side (fan : PartialFan s j x y A) (fork : DeepFork s j)
    (cv : StrictFanContact s j x y v) (sub : ∀ ⦃a⦄, B a → A a) (ny : ¬ B y)
    (closed : ∀ ⦃k a b⦄, Ends k a b → B a → A b → B b)
    (side : ∀ ⦃a⦄, StrictFanContact s j x y a → (B a ↔ Flank s d v a)) :
    FanSlice s j x y B := by
  refine ⟨fan.step,fan.ray,fun m => fan.fixed (sub m),ny,fun _ m => fan.flank (sub m),?_,?_⟩
  · intro k a b e na mb
    have na' : ¬ A a := fun ma => na (closed e.reverse mb ma)
    obtain ⟨p,_,ax,by'⟩ := fan.bridge e na' (sub mb)
    have ib : Inner s b y := by'.resolve_left (fun eq => ny (eq ▸ mb))
    have out : ¬ Inner s a y := fun ay => (fan.step.ray_apart fan.ray s).out ax (.inr ay)
    have kj := split_of_exit e.reverse ib out fan.step.reverse p fan.ray
    refine ⟨kj,?_,ib⟩
    have h := kj.one_in fan.step
    have t := (fan.step.ray_apart fan.ray s).symm.out (.inr ib)
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.resolve_right (fun m => t (.inr m))
    · exact h.resolve_left (fun m => t (.inr m))
  · intro a b c ca ma cb mb cc nc
    exact fork.contact_interval fan.step cv ca cb cc ((side ca).mp ma)
      ((side cb).mp mb) (mt (side cc).mpr nc)

theorem FanCut.slice_of_side (fan : FanCut s j x y A) (fork : DeepFork s j)
    (cv : StrictFanContact s j x y v) (sub : ∀ ⦃a⦄, B a → A a) (ny : ¬ B y)
    (closed : ∀ ⦃k a b⦄, Ends k a b → B a → A b → B b)
    (side : ∀ ⦃a⦄, StrictFanContact s j x y a → (B a ↔ Flank s d v a)) :
    FanSlice s j x y B :=
  fan.partialFan.slice_of_side fork cv sub ny closed side

end MapFolding.RayDiagram.Sweep.Packed
