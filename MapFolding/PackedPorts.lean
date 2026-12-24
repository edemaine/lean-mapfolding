import MapFolding.PackedProfiles

/-! A port records where a link leaves a tunnel interior. In a nested
drawing the interior columns at one end form a chain. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {y : WordPoint w → Nat}

def Port (s : TunnelWallOrder first w.get) (g : Column w) (d : Bool) (a : Column w) :=
  Inner s a g ∧ ∃ i b, Ends i a b ∧ edge d a = markerPoint i ∧ ¬ Inner s b g

def LinearPorts (s : TunnelWallOrder first w.get) :=
  ∀ ⦃g d a b⦄, Port s g d a → Port s g d b → a ≠ b → Inner s a b ∨ Inner s b a

theorem Port.level_eq (p : Port s g d a) (levels : BoundaryLevels s) :
    level w a = level w g := by
  obtain ⟨inside,i,b,ends,_,out⟩ := p
  exact levels ends inside out

theorem Ends.reverse (h : Ends i a b) : Ends i b a := by
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inr ⟨r,l⟩
  · exact .inl ⟨r,l⟩

theorem Ends.ray_edges (h : Ends i a b) (ray : (w.get i).switchWalls = true)
    (m : edge d a = markerPoint i) : edge (!d) b = markerPoint i := by
  have aux : ∃ f, edge f a = markerPoint i ∧ edge (!f) b = markerPoint i := by
    obtain ⟨l,r⟩ := adjacent_ray_gaps i ray
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases dir : goingRight w i.val <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,↓reduceIte] at l r
    all_goals first | exact ⟨true,l,r⟩ | exact ⟨false,r,l⟩
  obtain ⟨f,l,r⟩ := aux
  rw [edge_injective a (m.trans l.symm)]
  exact r

theorem Ends.turn_edges (h : Ends i a b) (turn : (w.get i).switchWalls = false)
    (m : edge d a = markerPoint i) : edge d b = markerPoint i := by
  obtain ⟨l,r⟩ := Packed.turn_edges turn
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [edge_injective _ (m.trans l.symm)]; exact r
  · rw [edge_injective _ (m.trans r.symm)]; exact l

theorem Ends.turn_inner (h : Ends i a b) (turn : (w.get i).switchWalls = false)
    (s : TunnelWallOrder first w.get) : Inner s a b ∨ Inner s b a := by
  have step := s.step i
  generalize w.get i = l at turn step
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases l <;>
    simp [Junction.switchWalls,TunnelStep] at turn step
  all_goals first | exact .inl step | exact .inr step

theorem comparable (ne : b ≠ c) (ab : Inner s a b) (ac : Inner s a c) :
    Inner s b c ∨ Inner s c b :=
  LaminarTunnels.containers_comparable (s.laminar ne)
    (show (wallInterval s.wallRank a).1 ≤ (wallInterval s.wallRank a).2
      from Nat.le_of_lt (s.ordered _)) ab ac

theorem Port.at_end (p : Port s g d a) (h : Horizontal s y) :
    y (edge d a) = y (edge d g) := by
  obtain ⟨ag,i,b,ends,m,out⟩ := p
  cases ray : (w.get i).switchWalls
  · have ab := (ends.turn_inner ray s).resolve_right fun ba => out (ba.trans ag)
    have eq := congrArg y (m.trans (ends.turn_edges ray m).symm)
    by_cases gb : g = b
    · exact gb.symm ▸ eq
    have bg := h.nested ((comparable gb ag ab).resolve_right out)
    have ga := h.nested ag
    cases d <;> simp only [edge,Bool.false_eq_true,↓reduceIte] at eq ⊢ <;> omega
  · exact (h.contact ag (m.trans (ends.ray_edges ray m).symm)).mp out

theorem Horizontal.linear (h : Horizontal s y) : LinearPorts s := by
  intro g d a b pa pb ne
  have eq := (pa.at_end h).trans (pb.at_end h).symm
  have l := h.gaps a
  have r := h.gaps b
  apply h.chain ne
  cases d <;> simp only [edge,GapOverlap,Bool.false_eq_true,↓reduceIte] at eq ⊢ <;> omega

/-- Weak containment, including the root of the branch. -/
def Under (s : TunnelWallOrder first w.get) (x y : Column w) := x = y ∨ Inner s x y

theorem Under.low (h : Under s a u) : depth s u ≤ depth s a :=
  h.elim (fun e => e ▸ le_rfl) (fun l => (depth_lt l).le)

theorem Under.trans (h : Under s a b) (k : Under s b c) : Under s a c := by
  rcases h with rfl | l
  · exact k
  rcases k with rfl | r
  · exact .inr l
  · exact .inr (l.trans r)

theorem Under.inner (h : Under s a b) (k : Inner s b c) : Inner s a c :=
  h.elim (fun e => e.symm ▸ k) (fun l => l.trans k)

theorem Under.outer (h : Under s b c) (k : Inner s a b) : Inner s a c :=
  h.elim (fun e => e ▸ k) (fun l => k.trans l)

theorem Under.compare (l : Under s a b) (r : Under s a c) : Under s b c ∨ Under s c b := by
  rcases l with rfl | x
  · exact .inl r
  rcases r with rfl | y
  · exact .inr (.inr x)
  by_cases eq : b = c
  · exact .inl (.inl eq)
  exact (comparable eq x y).imp Or.inr Or.inr

theorem Ends.side (ends : Ends i a b) : ∃ d, edge d a = markerPoint i := by
  rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨goingRight w i.castSucc.val,by
      cases dir : goingRight w i.castSucc.val <;>
        simp only [edge,gapLeft,gapRight,dir,markerPoint,Bool.false_eq_true,↓reduceIte] <;> rfl⟩
  · exact ⟨!goingRight w i.succ.val,by
      cases dir : goingRight w i.succ.val <;>
        simp only [edge,gapLeft,gapRight,dir,markerPoint,Bool.not_true,Bool.not_false,
          Bool.false_eq_true,↓reduceIte]⟩

/-- A junction going from the branch rooted at g to its complement. -/
structure Departure (s : TunnelWallOrder first w.get) (g : Column w)
    (i : Fin w.length) (a b : Column w) : Prop where
  ends : Ends i a b
  inside : Under s a g
  outside : ¬ Under s b g

theorem Departure.level_eq (h : Departure s g i a b) (lev : BoundaryLevels s) :
    level w a = level w g :=
  h.inside.elim (fun e => congrArg _ e) (fun ag => lev h.ends ag fun bg => h.outside (.inr bg))

theorem Departure.same_end (l : Departure s g i a b) (r : Departure s g j u v)
    (lev : BoundaryLevels s) (page : i.val % 2 = j.val % 2)
    (m : edge d a = markerPoint i) (n : edge f u = markerPoint j) : d = f := by
  have x := edge_page m
  have z := edge_page n
  rw [l.level_eq lev] at x
  rw [r.level_eq lev] at z
  cases d <;> cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at x z <;>
    first | rfl | omega

theorem Departure.chain (l : Departure s g i a b) (r : Departure s g j u v)
    (lev : BoundaryLevels s) (linear : LinearPorts s) (page : i.val % 2 = j.val % 2) :
    Under s a u ∨ Under s u a := by
  obtain ⟨d,m⟩ := l.ends.side
  obtain ⟨f,n⟩ := r.ends.side
  have eq := l.same_end r lev page m n
  subst f
  rcases l.inside with e | ag
  · exact .inr (e.symm ▸ r.inside)
  rcases r.inside with e | ug
  · exact .inl (.inr (e.symm ▸ ag))
  by_cases same : a = u
  · exact .inl (.inl same)
  exact (linear (g := g) (d := d)
    ⟨ag,i,b,l.ends,m,fun h => l.outside (.inr h)⟩
    ⟨ug,j,v,r.ends,n,fun h => r.outside (.inr h)⟩ same).imp Or.inr Or.inr

theorem Departure.follows (l : Departure s g i a b) (r : Departure s g j u v)
    (ray : (w.get i).switchWalls = true) (page : i.val % 2 = j.val % 2)
    (sub : Under s u a) : Under s v b := by
  by_cases eq : j = i
  · subst j
    rcases l.ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases r.ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first | exact .inl rfl | exact (l.outside r.inside).elim
  have ne : u ≠ a := by
    intro same
    have sameJ := l.ends.reverse.unique page
      (show a = j.castSucc ∨ a = j.succ from same ▸ r.ends.imp And.left And.left)
    exact eq sameJ
  have ua := sub.resolve_left ne
  have va : ¬ Inner s v a := fun h => r.outside (.inr (l.inside.outer h))
  have link : (Inner s u a ∨ Inner s u b) ↔ (Inner s v a ∨ Inner s v b) := by
    have cross := ray_interiors_iff_of_noncrossing (Ne.symm eq) page ray s.ordered s.laminar
      (s.step i) (s.links _ _ (Ne.symm eq) page)
    rcases l.ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases r.ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact cross | exact cross.symm
            | simpa only [Inner,or_comm] using cross
            | simpa only [Inner,or_comm] using cross.symm
  exact .inr ((link.mp (.inl ua)).resolve_left va)

theorem Departure.targets (l : Departure s g i a b) (r : Departure s g j u v)
    (lev : BoundaryLevels s) (linear : LinearPorts s) (page : i.val % 2 = j.val % 2)
    (ri : (w.get i).switchWalls = true) (rj : (w.get j).switchWalls = true) :
    Under s b v ∨ Under s v b :=
  (l.chain r lev linear page).imp (r.follows l rj page.symm) (l.follows r ri page)

end MapFolding.RayDiagram.Sweep.Packed
