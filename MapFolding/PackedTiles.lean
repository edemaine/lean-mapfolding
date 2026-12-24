import MapFolding.PackedRegions

/-! Recursively place the maximal branches side by side, then wrap
their parent around them. Each tile remembers where it must meet
neighbouring columns outside the tile. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v g : Column w} {i j : Fin w.length} {d f : Bool}
    {D : Column w → Prop} {x y z : Column w} {S : Finset (Column w)}

open Packing

structure Tile (s : TunnelWallOrder first w.get) (D : Column w → Prop)
    (n : Nat) (X : Bool → Column w → Nat) : Prop where
  bounds : ∀ ⦃a⦄, D a → X false a < X true a ∧ X true a ≤ n
  nested : ∀ ⦃a b⦄, D a → D b → Inner s a b →
    X false b ≤ X false a ∧ X true a ≤ X true b
  apart : ∀ ⦃a b⦄, D a → D b → Separate s a b →
    X true a ≤ X false b ∨ X true b ≤ X false a
  meet : ∀ ⦃i a b d f⦄, D a → D b → Ends i a b → edge d a = markerPoint i →
    edge f b = markerPoint i → X d a = X f b
  pin : ∀ ⦃i a b d⦄, D a → ¬ D b → Ends i a b → edge d a = markerPoint i →
    X d a = border n d

def Tiled (s : TunnelWallOrder first w.get) (D : Column w → Prop) :=
  ∃ n X, Tile s D n X

theorem Roots.assemble (R : Roots s D S) (r : Region s D) (rules : Rules S (Join s) (Pin s D))
    (tiles : ∀ x ∈ S, Tiled s (fun a => Under s a x)) : Tiled s D := by
  classical
  have get (x) : ∃ n X, x ∈ S → Tile s (fun a => Under s a x) n X := by
    by_cases m : x ∈ S
    · obtain ⟨n,X,t⟩ := tiles x m
      exact ⟨n,X,fun _ => t⟩
    exact ⟨0,fun _ _ => 0,fun hx => (m hx).elim⟩
  choose W X t using get
  obtain ⟨n,pos,L⟩ := rules.pack W
  have pick (a) : ∃ x, D a → x ∈ S ∧ Under s a x := by
    by_cases ma : D a
    · obtain ⟨x,hx⟩ := R.cover ma
      exact ⟨x,fun _ => hx⟩
    exact ⟨a,fun h => (ma h).elim⟩
  choose root cert using pick
  let Y := fun d a => pos (root a) + X (root a) d a
  have atRoot {x a} (mx : x ∈ S) (ma : D a) (ax : Under s a x) (d : Bool) :
      Y d a = pos x + X x d a := by
    obtain ⟨m,r⟩ := cert a ma
    have eq : root a = x := by_contra fun ne => (R.ind m mx ne).out r ax
    simp only [Y,eq]
  refine ⟨n,Y,?_,?_,?_,?_,?_⟩
  · intro a ma
    obtain ⟨x,mx,ax⟩ := R.cover ma
    rw [atRoot mx ma ax,atRoot mx ma ax]
    have := (t x mx).bounds ax
    have := L.bound _ mx
    omega
  · intro a b ma mb ab
    obtain ⟨x,mx,bx⟩ := R.cover mb
    have ax : Under s a x := .inr (bx.outer ab)
    simp only [atRoot mx ma ax,atRoot mx mb bx]
    have := (t x mx).nested ax bx ab
    omega
  · intro a b ma mb sep
    obtain ⟨x,mx,ax⟩ := R.cover ma
    obtain ⟨y,my,by'⟩ := R.cover mb
    simp only [atRoot mx ma ax,atRoot my mb by']
    by_cases same : x = y
    · subst y
      have := (t x mx).apart ax by' sep
      omega
    have := (t x mx).bounds ax
    have := (t y my).bounds by'
    have := L.apart mx my same
    omega
  · intro i a b d f ma mb e m k
    obtain ⟨x,mx,ax⟩ := R.cover ma
    obtain ⟨y,my,by'⟩ := R.cover mb
    rw [atRoot mx ma ax,atRoot my mb by']
    by_cases same : x = y
    · subst y
      rw [(t x mx).meet ax by' e m k]
    have sep := R.ind mx my same
    have j : Join s d x y := ⟨sep,i,a,b,e,m,ax,by'⟩
    have ray := e.is_ray (sep.sub ax by')
    rw [(t x mx).pin ax (sep.symm.out by') e m,(t y my).pin by' (sep.out ax) e.reverse k,
      edge_injective b (k.trans (e.ray_edges ray m).symm)]
    exact L.link mx my j
  · intro i a b d ma out e m
    obtain ⟨x,mx,ax⟩ := R.cover ma
    have nb : ¬ Under s b x := by
      intro bx
      exact out (r.down (R.mem mx) bx)
    rw [atRoot mx ma ax,(t x mx).pin ax nb e m]
    exact L.pinned mx ⟨i,a,b,e,m,ax,out⟩

theorem Tiled.wrap (h : Tiled s (fun a => Inner s a g)) :
    Tiled s (fun a => Under s a g) := by
  obtain ⟨n,X,t⟩ := h
  let Y := fun d a => if a = g then border (max n 1) d else X d a
  have self (d) : Y d g = border (max n 1) d := by simp [Y]
  have child {a} (m : Inner s a g) (d) : Y d a = X d a := by
    have ne : a ≠ g := fun eq => (depth_lt m).ne (congrArg _ eq.symm)
    simp [Y,ne]
  have irr : ¬ Inner s g g := fun l => (depth_lt l).false
  have touch {i a d f} (m : Inner s a g) (e : Ends i a g) (l : edge d a = markerPoint i)
      (r : edge f g = markerPoint i) : Y d a = Y f g := by
    have turn : (w.get i).switchWalls = false := by
      cases k : (w.get i).switchWalls
      · rfl
      · exact ((e.ray_apart k s).1 (.inr m)).elim
    have eq := edge_injective g (r.trans (e.turn_edges turn l).symm)
    have := t.bounds m
    rw [child m,self,t.pin m irr e l,eq,max_eq_left (by omega)]
  refine ⟨max n 1,Y,?_,?_,?_,?_,?_⟩
  · intro a ma
    rcases ma with rfl | m
    · simp [self,border]
    · rw [child m,child m]
      have := t.bounds m
      omega
  · intro a b ma mb ab
    have ag := Under.outer mb ab
    rcases mb with rfl | bg
    · rw [child ag,child ag,self,self]
      exact ⟨Nat.zero_le _,(t.bounds ag).2.trans (le_max_left _ _)⟩
    · simp only [child ag,child bg]
      exact t.nested ag bg ab
  · intro a b ma mb sep
    have ag := Or.resolve_left ma (fun eq => sep.2 (eq.symm ▸ mb))
    have bg := Or.resolve_left mb (fun eq => sep.1 (eq.symm ▸ ma))
    simp only [child ag,child bg]
    exact t.apart ag bg sep
  · intro i a b d f ma mb e l r
    rcases ma with rfl | ag <;> rcases mb with rfl | bg
    · exact (e.different rfl).elim
    · exact (touch bg e.reverse r l).symm
    · exact touch ag e l r
    · rw [child ag,child bg,t.meet ag bg e l r]
  · intro i a b d ma out e l
    rcases ma with rfl | ag
    · exact self _
    have := t.bounds ag
    rw [child ag,t.pin ag (fun m => out (.inr m)) e l,max_eq_left (by omega)]

theorem Region.tile {s : TunnelWallOrder false w.get} (r : Region s D)
    (lev : BoundaryLevels s) (lin : LinearPorts s)
    (sub : ∀ g, D g → Tiled s (fun a => Under s a g)) : Tiled s D := by
  obtain ⟨S,R⟩ := roots_exist s D
  exact R.assemble r (R.rules r lev lin) fun x mx => sub x (R.mem mx)

theorem branch_tile {s : TunnelWallOrder false w.get} (lev : BoundaryLevels s)
    (lin : LinearPorts s) (g : Column w) : Tiled s (fun a => Under s a g) := by
  apply Tiled.wrap
  refine (Region.inside lin g).tile lev lin fun a ag => ?_
  exact branch_tile lev lin a
termination_by radius w - depth s g
decreasing_by
  have := bounded s a
  have := depth_lt ag
  omega

theorem Tiled.horizontal (t : Tiled s (fun _ => True)) :
    ∃ y, Horizontal s y := by
  obtain ⟨n,X,t⟩ := t
  choose side col incident using (fun p : WordPoint w => end_exists p)
  let y := fun p => X (side p) (col p)
  have atEdge (d : Bool) (a : Column w) : y (edge d a) = X d a := by
    let p := edge d a
    have eq : edge (side p) (col p) = edge d a := incident p
    change X (side p) (col p) = X d a
    by_cases same : col p = a
    · rw [same] at eq ⊢
      rw [edge_injective a eq]
    obtain ⟨i,m⟩ := marker_of_distinct same eq
    have k := eq.symm.trans m
    have e : Ends i (col p) a := by
      rcases at_marker m with l | l <;> rcases at_marker k with r | r
      · exact (same (l.trans r.symm)).elim
      · exact .inl ⟨l,r⟩
      · exact .inr ⟨l,r⟩
      · exact (same (l.trans r.symm)).elim
    exact t.meet trivial trivial e m k
  have left (a) : y (gapLeft w a) = X false a := atEdge false a
  have right (a) : y (gapRight w a) = X true a := atEdge true a
  refine ⟨y,?_,?_,?_⟩
  · intro a
    rw [left,right]
    exact (t.bounds trivial).1
  · intro a b ne overlap
    by_contra bad
    have sep : Separate s a b := ⟨fun l => bad (.inl (l.resolve_left ne)),
      fun l => bad (.inr (l.resolve_left ne.symm))⟩
    have := t.apart trivial trivial sep
    simp only [GapOverlap,left,right] at overlap
    omega
  · intro a b ab
    simp only [left,right]
    exact t.nested trivial trivial ab

/-- The local tests suffice on any stack with the normalized phase.
Neither the coordinate construction nor the acyclicity argument uses optimality. -/
theorem spans_iff_ports (s : TunnelWallOrder false w.get) :
    Spans s (walk s) ↔ LinearPorts s ∧ BoundaryLevels s := by
  refine ⟨fun h => ⟨h.horizontal.linear,h.boundaryLevels⟩,?_⟩
  rintro ⟨lin,lev⟩
  obtain ⟨y,h⟩ := ((Region.all s).tile lev lin (fun g _ => branch_tile lev lin g)).horizontal
  exact (h.spans lev).canonical

theorem solveAssignment_complete_of_ports
    (optimal : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, Best s → LinearPorts s ∧ BoundaryLevels s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_best ?_ mv folded
  intro w start finish east west s best
  exact (spans_iff_ports s).mpr (optimal w start finish east west s best)

end MapFolding.RayDiagram.Sweep.Packed
