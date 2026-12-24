import MapFolding.PackedChoice

/-! A dominance rule for the extremal stack. Moving a set of tunnels
from one container to another can eliminate split pairs without paying
for any additional nesting. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder

variable {w : List Junction} {first : Bool} {s t : TunnelWallOrder first w.get}
    {u v a b : Column w} {i j : Fin w.length}

local instance (s : TunnelWallOrder first w.get) (i j : Column w) : Decidable (Inner s i j) := by
  unfold Inner InsideTunnel
  infer_instance

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Decidable (Split s i j) := by
  unfold Split
  infer_instance

/-- New containments have the form a inside v with a in the moved block.
The old containment of a in u has been removed. -/
structure Transfer (s t : TunnelWallOrder first w.get) (A : Column w → Prop)
    (u v : Column w) : Prop where
  gain : ∀ {a b}, Inner t a b → Inner s a b ∨ (A a ∧ b = v)
  lost : ∀ {a}, A a → Inner s a u ∧ ¬ Inner t a u
  placed : ∀ {a}, A a → Inner t a v

variable {A : Column w → Prop}

theorem Transfer.nesting_le (h : Transfer s t A u v) : nesting t ≤ nesting s := by
  classical
  let f (p : Column w × Column w) := if Inner s p.1 p.2 then p else (p.1,u)
  unfold nesting
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have ht := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases old : Inner s p.1 p.2
    · simp only [f,old,↓reduceIte]
    · have moved := ((h.gain ht).resolve_left old).1
      simpa only [f,old,↓reduceIte] using (h.lost moved).1
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    have ab : Inner t a b := (Finset.mem_filter.mp hp).2
    have cd : Inner t c d := (Finset.mem_filter.mp hq).2
    simp only [f] at eq
    split_ifs at eq with old other other <;> simp only [Prod.mk.injEq] at eq
    · exact Prod.ext eq.1 eq.2
    · have moved := ((h.gain cd).resolve_left other).1
      exact False.elim ((h.lost moved).2 (eq.1 ▸ eq.2 ▸ ab))
    · have moved := ((h.gain ab).resolve_left old).1
      rw [← eq.1,← eq.2] at cd
      exact False.elim ((h.lost moved).2 cd)
    · have eb := ((h.gain ab).resolve_left old).2
      have ed := ((h.gain cd).resolve_left other).2
      exact Prod.ext eq.1 (eb.trans ed.symm)

def Touches (A : Column w → Prop) (i : Fin w.length) := A i.castSucc ∨ A i.succ

/-- No ray leaving the moved block goes outside the destination
after the move. -/
def Lands (t : TunnelWallOrder first w.get) (A : Column w → Prop) (v : Column w) :=
  ∀ i : Fin w.length, (w.get i).switchWalls = true → Touches A i →
    Inner t i.castSucc v ∧ Inner t i.succ v

private theorem exclusive (ray : (w.get j).switchWalls = true)
    (left : Inner t a j.castSucc) (right : Inner t a j.succ) : False := by
  have disj := t.disjoint_ray_columns j ray
  have ordered : (wallInterval t.wallRank a).1 < (wallInterval t.wallRank a).2 := t.ordered a
  cases d : goingRight w j.val <;>
    simp only [leftTunnelColumn,rightTunnelColumn,d,Bool.false_eq_true,↓reduceIte,
      BelowTunnel,Inner,InsideTunnel] at disj left right <;> omega

theorem Split.not_both (h : Split t i j)
    (endpt : v = j.castSucc ∨ v = j.succ) (one : Inner t i.castSucc v)
    (two : Inner t i.succ v) : False := by
  rcases endpt with rfl | rfl <;>
    rcases h.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact exclusive h.2.1 two r
  · exact exclusive h.2.1 one l
  · exact exclusive h.2.1 l one
  · exact exclusive h.2.1 r two

theorem Transfer.old_split (h : Transfer s t A u v) (lands : Lands t A v)
    (split : Split t i j) : Split s i j := by
  have exclude (touch : Touches A i) (endpt : v = j.castSucc ∨ v = j.succ) : False :=
    split.not_both endpt (lands i split.1 touch).1 (lands i split.1 touch).2
  refine ⟨split.1,split.2.1,split.2.2.1,?_⟩
  rcases split.2.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨(h.gain l).resolve_right fun e => exclude (.inl e.1) (.inl e.2.symm),
      (h.gain r).resolve_right fun e => exclude (.inr e.1) (.inr e.2.symm)⟩
  · exact .inr ⟨(h.gain l).resolve_right fun e => exclude (.inl e.1) (.inr e.2.symm),
      (h.gain r).resolve_right fun e => exclude (.inr e.1) (.inl e.2.symm)⟩

theorem Best.no_transfer (best : Best s) (h : Transfer s t A u v) (lands : Lands t A v)
    (split : Split s i j) (touch : Touches A i) (endpt : v = j.castSucc ∨ v = j.succ) : False := by
  have strict : splits t < splits s := by
    unfold splits
    apply Finset.card_lt_card
    constructor
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.old_split lands (Finset.mem_filter.mp hp).2⟩
    · intro sub
      have after : Split t i j :=
        (Finset.mem_filter.mp (sub (x := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,split⟩))).2
      exact after.not_both endpt (lands i split.1 touch).1 (lands i split.1 touch).2
  exact strict.not_ge (best.secondary t (le_antisymm h.nesting_le (best.primary t)))

end MapFolding.RayDiagram.Sweep.Packed
