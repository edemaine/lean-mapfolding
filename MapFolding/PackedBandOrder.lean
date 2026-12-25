import MapFolding.PackedBandCross
import MapFolding.PackedBandEscape

/-! Along the edge of a band the two pages give two separate orders.
Descendants are compared only on the page of their parent.
Two visits with a common boundary step are the same visit. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m l : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w}
    {n : Fin w.length} {z : Column w}

/-- Contacts on opposite pages are always disjoint on the band boundary. -/
def BandApart (s : TunnelWallOrder first w.get) (j : Fin w.length) (y : Column w)
    (m : Fin w.length) (v : Column w) : Prop :=
  j.val % 2 = m.val % 2 → Separate s y v

theorem BandApart.symm (h : BandApart s j y m v) : BandApart s m v j y :=
  fun eq => (h eq.symm).symm

theorem BandApart.exclusive (h : BandApart s j y m v) (a1 : BandUnder s k a j y) :
    ¬ BandUnder s k a m v := fun a2 =>
  (h (a1.1.symm.trans a2.1)).out (.inr a1.2) (.inr a2.2)

theorem BandApart.below (h : BandApart s j y m v) (a1 : BandUnder s k a j y)
    (b1 : BandUnder s l b m v) : BandApart s k a l b := fun eq =>
  (h (a1.1.symm.trans (eq.trans b1.1))).sub (.inr a1.2) (.inr b1.2)

theorem BandGate.distinct (h : BandGate B j y) (g : BandGate B m v) (ne : j ≠ m)
    (p : j.val % 2 = m.val % 2) : y ≠ v := by
  rintro rfl
  obtain ⟨x,e,_⟩ := h.exit
  obtain ⟨u,f,_⟩ := g.exit
  exact ne (e.reverse.unique p (f.imp And.left And.left)).symm

theorem BandPair.same_stop (h : BandPair B j m y v) (g : BandPair B j n y z) : m = n := by
  have no : ∀ {p q : Fin w.length} {b c : Column w}, BandPair B j p y b →
      BandPair B j q y c → p.val < q.val → False := by
    intro p q b c f e lt
    have hjp := Fin.val_injective.ne f.ne
    have hjq := Fin.val_injective.ne e.ne
    rcases lt_or_gt_of_ne hjp with jp | pj
    · obtain ⟨yj,_,_,np,_⟩ := f.canonical_of_lt jp
      obtain ⟨_,zq,_,_,_⟩ := e.canonical_of_lt (jp.trans lt)
      apply np
      apply e.seg <;> rw [yj,zq] <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega
    · rcases lt_or_gt_of_ne hjq with jq | qj
      · have eq := (f.symm.canonical_of_lt pj).2.1.symm.trans (e.canonical_of_lt jq).1
        have := congrArg Fin.val eq
        simp at this
      · obtain ⟨_,_,nq,_,_⟩ := e.symm.canonical_of_lt qj
        obtain ⟨bp,yj,_,_,_⟩ := f.symm.canonical_of_lt pj
        apply nq
        apply f.seg <;> rw [yj,bp] <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega
  exact Fin.ext (le_antisymm (le_of_not_gt (no g h)) (le_of_not_gt (no h g)))

theorem BandPair.possible_mates (h : BandPair B j m y v) (g : BandPair B k l a b)
    (jk : j ≠ k) (mk : m ≠ k) : j ≠ l ∧ m ≠ l := by
  constructor
  · rintro rfl
    obtain rfl := h.left.unique_col g.right
    exact mk (h.same_stop g.symm)
  · rintro rfl
    obtain rfl := h.right.unique_col g.right
    exact jk (h.symm.same_stop g.symm)

end MapFolding.RayDiagram.Sweep.Packed
