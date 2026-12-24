import MapFolding.PackedBoundary

/-! A test on one stack alone. Move a block across the inner link
of a ray. For the smallest link block, closure on the ray's page
follows from noncrossing. Larger closed blocks are also allowed. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

variable {e : Swap w} {side : Bool}

instance (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool) :
    DecidablePred (member s e side) := fun _ => by unfold member; infer_instance

/-- The link block may extend beyond the facing walls of the ray. -/
structure Cut (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (j : Fin w.length) (u v : Column w) : Prop where
  ray : (w.get j).switchWalls = true
  ends : Ends j u v
  slide : Slide s e side u v
  link : ∀ {i : Fin w.length}, j.val % 2 = i.val % 2 → ∀ b : Bool,
    e.block (!side) (s.wallRank (b,i.castSucc)).val ↔
      e.block (!side) (s.wallRank (b ^^ (w.get i).switchWalls,i.succ)).val
  closed : ∀ i : Fin w.length, i.val % 2 ≠ j.val % 2 →
    (member s e side i.castSucc ↔ member s e side i.succ)

private theorem rank_ne {d f : Bool} (ne : a ≠ b) :
    (s.wallRank (d,a)).val ≠ (s.wallRank (f,b)).val :=
  fun h => ne (congrArg Prod.snd (s.distinct (Fin.ext h)))

private theorem band_link (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (ray : (w.get j).switchWalls = true) (d : Bool)
    (page : j.val % 2 = i.val % 2) (b : Bool) :
    let l := (s.wallRank (d,j.castSucc)).val
    let h := (s.wallRank (!d,j.succ)).val
    let P := fun x => x = l ∨ x = h ∨ BetweenWalls l h x
    P (s.wallRank (b,i.castSucc)).val ↔
      P (s.wallRank (b ^^ (w.get i).switchWalls,i.succ)).val := by
  dsimp only
  by_cases eq : j = i
  · subst i
    rw [ray,Bool.xor_true]
    have l := s.ordered j.castSucc
    have h := s.ordered j.succ
    have sep := s.disjoint_ray_columns j ray
    cases dir : goingRight w j.val <;> cases b <;> cases d <;>
      simp only [leftTunnelColumn,rightTunnelColumn,dir,↓reduceIte,Bool.false_eq_true,
        BelowTunnel,wallInterval,BetweenWalls,Fin.lt_def,Bool.not_true,Bool.not_false]
          at l h sep ⊢ <;> (try simp only [true_or,or_true,iff_self]) <;> omega
  obtain ⟨a,c,f,g⟩ := separated_cuts eq page
  have link := s.link_between_iff eq page d b
  simp only [ray,Bool.xor_true] at link
  simpa only [rank_ne a.symm,rank_ne c.symm,rank_ne f.symm,rank_ne g.symm,false_or]
    using link

theorem link_of_facing (ray : (w.get j).switchWalls = true) (ends : Ends j u v)
    (facing : ∀ x, e.block (!side) x ↔
      (x = (s.wallRank (!side,u)).val ∨ x = (s.wallRank (side,v)).val ∨
        BetweenWalls (s.wallRank (!side,u)).val (s.wallRank (side,v)).val x))
    (page : j.val % 2 = i.val % 2) (b : Bool) :
    e.block (!side) (s.wallRank (b,i.castSucc)).val ↔
      e.block (!side) (s.wallRank (b ^^ (w.get i).switchWalls,i.succ)).val := by
  rw [facing,facing]
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [Bool.not_not] using band_link s j ray (!side) page b
  · simpa only [BetweenWalls,or_comm,or_left_comm,or_assoc] using band_link s j ray side page b

private theorem Cut.moving (h : Cut s e side j u v) (a : Column w) (d : Bool) :
    e.block side (s.wallRank (d,a)).val ↔ member s e side a := by
  cases d
  · rfl
  · exact (h.slide.complete a).symm

private def pageOf (i : Fin w.length) : Side :=
  if i.val % 2 = 0 then .right else .left

private theorem page_eq : pageOf i = pageOf j ↔ i.val % 2 = j.val % 2 := by
  unfold pageOf
  split_ifs <;> simp <;> omega

theorem Cut.allowed (h : Cut s e side j u v) : e.Allowed s.toRank := by
  intro page
  refine ⟨if page = pageOf j then !side else side,?_⟩
  intro c ce
  subst page
  cases c with
  | seam a =>
    have ne : (Crease.seam a).side ≠ pageOf j := by simp [Crease.side,pageOf]; split <;> simp
    rw [ite_eq_right ne]
    exact (h.moving a _).trans (h.moving a _).symm
  | vertical r k =>
    let i : Fin w.length := ⟨k.val,by omega⟩
    change e.block (if pageOf i = pageOf j then !side else side)
        (s.wallRank ((r == 0) ^^ tunnelPhase first w.get i.castSucc,i.castSucc)).val ↔
      e.block (if pageOf i = pageOf j then !side else side)
        (s.wallRank ((r == 0) ^^ tunnelPhase first w.get i.succ,i.succ)).val
    simp only [page_eq, tunnelPhase_succ, ← Bool.xor_assoc]
    split
    · next same => exact h.link same.symm _
    · next diff => exact (h.moving _ _).trans ((h.closed i diff).trans (h.moving _ _).symm)

theorem Cut.exit_page (h : Cut s e side j u v) (i : Fin w.length)
    (out : ExitRay (member s e side) i) : i.val % 2 = j.val % 2 := by
  by_contra diff
  have eq := h.closed i diff
  exact out.2.2 (out.2.1.elim (fun l => ⟨l,eq.mp l⟩) (fun r => ⟨eq.mpr r,r⟩))

theorem Best.cut (best : Best s) (h : Cut s e side j u v) :
    2 * (crossing s (member s e side) j).card ≤ (exits (member s e side)).card :=
  best.boundary (h.slide.transfer h.allowed) h.ends h.exit_page

theorem Cut.split_bound (h : Cut s e side j u v) :
    splits (exchanged s e h.allowed) + 2 * (crossing s (member s e side) j).card ≤
      splits s + (exits (member s e side)).card :=
  (h.slide.transfer h.allowed).split_bound h.ends h.exit_page

/-- A balanced cut can be crossed without leaving the set of optima. -/
theorem Best.across (best : Best s) (h : Cut s e side j u v)
    (tie : 2 * (crossing s (member s e side) j).card = (exits (member s e side)).card) :
    Best (exchanged s e h.allowed) := by
  have equal := le_antisymm (h.slide.transfer h.allowed).nesting_le (best.primary _)
  apply best.neutral equal
  have := best.secondary _ equal
  have := h.split_bound
  omega

/-- A certificate of an improving cut, possibly after exposing it by
some neutral exchanges. The tests refer only to the current stack. -/
inductive Improvement : TunnelWallOrder first w.get → Prop where
  | bundle {s t : TunnelWallOrder first w.get} {A : Column w → Prop} [DecidablePred A]
      {J src dst} (tr : Bundle s t A J src dst)
      (gain : (exits A).card * J.card < 2 * (crossings s A J).card) : Improvement s
  | tieBundle {s t : TunnelWallOrder first w.get} {A : Column w → Prop} [DecidablePred A]
      {J src dst} (tr : Bundle s t A J src dst)
      (tie : 2 * (crossings s A J).card = (exits A).card * J.card)
      (next : Improvement t) : Improvement s
  | strict {s : TunnelWallOrder first w.get} {e : Swap w} {side j u v}
      (h : Cut s e side j u v)
      (gain : (exits (member s e side)).card < 2 * (crossing s (member s e side) j).card) :
      Improvement s
  | balanced {s : TunnelWallOrder first w.get} {e : Swap w} {side j u v}
      (h : Cut s e side j u v)
      (tie : 2 * (crossing s (member s e side) j).card = (exits (member s e side)).card)
      (next : Improvement (exchanged s e h.allowed)) : Improvement s
  | reorder {s : TunnelWallOrder first w.get} {e : Swap w}
      (ok : e.Allowed s.toRank) (full : ∀ d g, whole s e d g)
      (next : Improvement (exchanged s e ok)) : Improvement s

theorem Improvement.not_best (cert : Improvement s) : ¬ Best s := by
  induction cert with
  | bundle tr gain => exact fun best => gain.not_ge (best.bundle tr)
  | tieBundle tr tie _ ih =>
    intro best
    have equal := le_antisymm tr.nesting_le (best.primary _)
    have := best.secondary _ equal
    have := tr.split_bound
    exact ih (best.neutral equal (by omega))
  | strict h gain => exact fun best => gain.not_ge (best.cut h)
  | balanced h tie _ ih => exact fun best => ih (best.across h tie)
  | reorder ok full _ ih => exact fun best => ih (best.reorder ok full)

/-- It suffices to find an improving cut from each minimum-nesting
failure of the leaf walk. No minimality of the split count is assumed
in the remaining hypothesis. -/
theorem solveAssignment_complete_of_cuts
    (repair : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      ∀ s : TunnelWallOrder false w.get, (∀ t : TunnelWallOrder false w.get, nesting s ≤ nesting t) →
      ¬ Spans s (walk s) → Improvement s)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_of_best ?_ mv folded
  intro w start finish east west s best
  by_contra fail
  exact (repair w start finish east west s best.primary fail).not_best best

end MapFolding.RayDiagram.Sweep.Packed
