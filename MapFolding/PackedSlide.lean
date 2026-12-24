import MapFolding.PackedTransfer
import MapFolding.StackExchange

/-! Transfer a consecutive block of complete tunnels past the inner
link between two sibling tunnels. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

abbrev Swap (w : List Junction) := Exchange (2*(w.length+1))

variable {e : Swap w} {side : Bool}

def exchanged (s : TunnelWallOrder first w.get) (e : Swap w) (ok : e.Allowed s.toRank) :
    TunnelWallOrder first w.get :=
  ofStack (e.valid _ s.toRank_valid ok)

theorem exchanged_wall (ok : e.Allowed s.toRank) (b : Bool) (a : Column w) :
    ((exchanged s e ok).wallRank (b,a)).val = e.move (s.wallRank (b,a)).val := by
  change (e.swap s.toRank (_,a)).val = _
  cases b <;> cases ph : tunnelPhase first w.get a <;>
    simp [Exchange.swap,toRank,ph,Exchange.perm]

def member (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (a : Column w) := e.block side (s.wallRank (false,a)).val

def whole (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (a : Column w) := member s e side a ↔ e.block side (s.wallRank (true,a)).val

theorem unchanged (ok : e.Allowed s.toRank) (ha : whole s e side a)
    (hb : whole s e side b) (same : member s e side a ↔ member s e side b) :
    Inner (exchanged s e ok) a b ↔ Inner s a b := by
  simp only [Inner,InsideTunnel,wallInterval,exchanged_wall]
  exact and_congr (e.order same.symm) (e.order (ha.symm.trans (same.trans hb)))

theorem outside (ok : e.Allowed s.toRank) (hb : whole s e side b)
    (mb : member s e side b) (ma : ¬ member s e side a) :
    ¬ Inner (exchanged s e ok) a b := by
  have sep := e.separates mb (hb.mp mb) ma
  have pos : ((exchanged s e ok).wallRank (false,a)).val <
      ((exchanged s e ok).wallRank (true,a)).val := (exchanged s e ok).ordered a
  simp only [Inner,InsideTunnel,wallInterval,exchanged_wall] at pos ⊢
  omega

structure Passes (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (u v : Column w) : Prop where
  source : ∀ a, member s e side a → Inner s a u
  target : ∀ a, member s e side a →
    e.move (s.wallRank (false,v)).val < e.move (s.wallRank (false,a)).val ∧
    e.move (s.wallRank (true,a)).val < e.move (s.wallRank (true,v)).val
  leave : ∀ a, member s e side a →
    ¬ (e.move (s.wallRank (false,u)).val < e.move (s.wallRank (false,a)).val ∧
       e.move (s.wallRank (true,a)).val < e.move (s.wallRank (true,u)).val)

structure Slide (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (u v : Column w) : Prop extends Passes s e side u v where
  complete : ∀ g, whole s e side g
  barrier : ∀ g, g ≠ u → g ≠ v → whole s e (!side) g

theorem Passes.lost (h : Passes s e side u v) (ok : e.Allowed s.toRank)
    (m : member s e side a) : Inner s a u ∧ ¬ Inner (exchanged s e ok) a u := by
  refine ⟨h.source _ m,?_⟩
  simp only [Inner,InsideTunnel,wallInterval,exchanged_wall]
  exact h.leave a m

theorem Passes.placed (h : Passes s e side u v) (ok : e.Allowed s.toRank)
    (m : member s e side a) : Inner (exchanged s e ok) a v := by
  simp only [Inner,InsideTunnel,wallInterval,exchanged_wall]
  exact h.target a m

theorem new_container (ok : e.Allowed s.toRank) (complete : ∀ g, whole s e side g)
    (ab : Inner (exchanged s e ok) a b) :
    Inner s a b ∨ (member s e side a ∧ ¬ whole s e (!side) b) := by
  by_cases mb : member s e side b
  · have ma : member s e side a := by_contra fun no => outside ok (complete b) mb no ab
    exact .inl ((unchanged ok (complete a) (complete b) (iff_of_true ma mb)).mp ab)
  by_cases ma : member s e side a
  · by_cases n : ¬ whole s e (!side) b
    · exact .inr ⟨ma,n⟩
    have wh := not_not.mp n
    have no (x : Nat) (hx : e.block side x) : ¬ e.block (!side) x := by
      cases side <;> simp [Exchange.block] at hx ⊢ <;> omega
    have low := no _ ma
    have high := no _ ((complete a).mp ma)
    have mid : ¬ member s e (!side) b := by
      intro yes
      exact outside ok wh yes low ab
    exact .inl ((unchanged ok (iff_of_false low high) wh
      (iff_of_false low mid)).mp ab)
  · exact .inl ((unchanged ok (complete a) (complete b) (iff_of_false ma mb)).mp ab)

theorem Slide.transfer (h : Slide s e side u v) (ok : e.Allowed s.toRank) :
    Transfer s (exchanged s e ok) (member s e side) u v := by
  refine ⟨?_,h.lost ok,h.placed ok⟩
  intro a b ab
  refine (new_container ok h.complete ab).imp_right fun ⟨ma,n⟩ => ⟨ma,?_⟩
  have bu : b ≠ u := by rintro rfl; exact (h.lost ok ma).2 ab
  exact by_contra fun bv => n (h.barrier b bu bv)

def Facing (s : TunnelWallOrder first w.get) (e : Swap w) (side : Bool)
    (u v : Column w) :=
  if side then
        (s.wallRank (false,v)).val < e.lo ∧
        e.lo ≤ (s.wallRank (true,v)).val ∧ (s.wallRank (true,v)).val < e.mid ∧
        e.lo ≤ (s.wallRank (false,u)).val ∧ (s.wallRank (false,u)).val < e.mid ∧
        e.hi ≤ (s.wallRank (true,u)).val
      else
        (s.wallRank (false,u)).val < e.lo ∧
        e.mid ≤ (s.wallRank (true,u)).val ∧ (s.wallRank (true,u)).val < e.hi ∧
        e.mid ≤ (s.wallRank (false,v)).val ∧ (s.wallRank (false,v)).val < e.hi ∧
        e.hi ≤ (s.wallRank (true,v)).val

theorem passes_of_bounds
    (complete : ∀ g, whole s e side g)
    (ends : Facing s e side u v) :
    Passes s e side u v := by
  unfold Facing at ends
  refine ⟨?_,?_,?_⟩
  · intro a mem
    have top := (complete a).mp mem
    cases side <;> simp only [member,Exchange.block,Inner,InsideTunnel,wallInterval,
      Bool.false_eq_true,↓reduceIte] at ends mem top ⊢ <;> omega
  · intro a mem
    have top := (complete a).mp mem
    cases side
    · simp only [Bool.false_eq_true,↓reduceIte] at ends
      refine ⟨e.reverse_blocks mem ⟨ends.2.2.2.1,ends.2.2.2.2.1⟩,?_⟩
      have lt := e.within top.1 (top.2.trans e.right)
      have ge := ends.2.2.2.2.2
      have m : e.move (s.wallRank (true,v)).val = (s.wallRank (true,v)).val := by
        have := e.left
        have := e.right
        unfold Exchange.move; split_ifs <;> omega
      exact lt.2.trans_le (ge.trans_eq m.symm)
    · simp only [↓reduceIte] at ends
      refine ⟨?_,e.reverse_blocks ⟨ends.2.1,ends.2.2.1⟩ top⟩
      have lt := e.within (e.left.le.trans mem.1) mem.2
      rw [show e.move (s.wallRank (false,v)).val = (s.wallRank (false,v)).val from
        ite_eq_left ends.1]
      exact ends.1.trans_le lt.1
  · intro a mem
    have top := (complete a).mp mem
    cases side
    · simp only [Bool.false_eq_true,↓reduceIte] at ends
      exact fun h => (e.reverse_blocks top ⟨ends.2.1,ends.2.2.1⟩).not_ge h.2.le
    · simp only [↓reduceIte] at ends
      exact fun h => (e.reverse_blocks ⟨ends.2.2.2.1,ends.2.2.2.2.1⟩ mem).not_ge h.1.le

theorem slide_of_bounds
    (complete : ∀ g, whole s e side g)
    (barrier : ∀ g, g ≠ u → g ≠ v → whole s e (!side) g)
    (ends : Facing s e side u v) :
    Slide s e side u v := by
  exact ⟨passes_of_bounds complete ends,complete,barrier⟩

/-- Test contacts before moving. Every ray touching the block either
stays within the block or already has its partner inside the destination. -/
def Outlets (s : TunnelWallOrder first w.get) (A : Column w → Prop) (v : Column w) :=
  ∀ i : Fin w.length, (w.get i).switchWalls = true → Touches A i →
    (A i.castSucc ∨ Inner s i.castSucc v) ∧ (A i.succ ∨ Inner s i.succ v)

theorem Best.no_slide (best : Best s) (h : Slide s e side u v) (ok : e.Allowed s.toRank)
    (outlets : Outlets s (member s e side) v)
    (split : Split s i j) (touch : Touches (member s e side) i)
    (endpt : v = j.castSucc ∨ v = j.succ) : False := by
  have tr := h.transfer ok
  have nv : ¬ member s e side v := fun m => (tr.placed m).asymm (tr.placed m)
  have into {g : Column w} (dest : member s e side g ∨ Inner s g v) :
      Inner (exchanged s e ok) g v := by
    by_cases m : member s e side g
    · exact tr.placed m
    · exact (unchanged ok (h.complete g) (h.complete v) (iff_of_false m nv)).mpr
        (dest.resolve_left m)
  apply best.no_transfer tr _ split touch endpt
  intro k ray hit
  obtain ⟨l,r⟩ := outlets k ray hit
  exact ⟨into l,into r⟩

/-- A cost-neutral exchange preserves both optimality statements. -/
theorem Best.neutral (best : Best s) (equal : nesting t = nesting s)
    (tie : splits t = splits s) : Best t :=
  ⟨fun r => equal.trans_le (best.primary r),
   fun r hr => tie.trans_le (best.secondary r (hr.trans equal))⟩

/-- Permuting two consecutive blocks of whole tunnels preserves every
containment, even when there are links between the blocks and the rest
of the stack. -/
theorem reorder_inner (ok : e.Allowed s.toRank) (full : ∀ d g, whole s e d g) :
    Inner (exchanged s e ok) a b ↔ Inner s a b := by
  by_cases same : member s e false a ↔ member s e false b
  · exact unchanged ok (full _ a) (full _ b) same
  by_cases same' : member s e true a ↔ member s e true b
  · exact unchanged ok (full _ a) (full _ b) same'
  have diff : ∃ d, member s e d b ∧ ¬ member s e d a := by
    by_cases l : member s e false b
    · exact ⟨false,l,fun m => same (iff_of_true m l)⟩
    have m : member s e false a := by_contra fun n => same (iff_of_false n l)
    have n : ¬ member s e true a := fun h => Nat.not_lt_of_le h.1 m.2
    exact ⟨true,by_contra fun r => same' (iff_of_false n r),n⟩
  obtain ⟨d,inB,outA⟩ := diff
  refine iff_of_false (outside ok (full d b) inB outA) ?_
  intro ab
  have hi := (full d b).mp inB
  have ord := s.ordered a
  cases d <;> simp only [member,Exchange.block,Bool.false_eq_true,↓reduceIte,Inner,
    InsideTunnel,wallInterval,Fin.lt_def] at inB outA hi ord ab <;> omega

theorem reorder_cost (ok : e.Allowed s.toRank) (full : ∀ d g, whole s e d g) :
    nesting (exchanged s e ok) = nesting s ∧ splits (exchanged s e ok) = splits s := by
  constructor
  · unfold nesting
    congr 1
    ext p
    simp only [Finset.mem_filter,reorder_inner ok full]
  · unfold splits
    congr 1
    ext p
    simp only [Finset.mem_filter]
    simp only [Split,reorder_inner ok full]

theorem Best.reorder (best : Best s) (ok : e.Allowed s.toRank) (full : ∀ d g, whole s e d g) :
    Best (exchanged s e ok) :=
  best.neutral (reorder_cost ok full).1 (reorder_cost ok full).2

end MapFolding.RayDiagram.Sweep.Packed
