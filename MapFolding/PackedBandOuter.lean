import MapFolding.PackedInsideStep
import MapFolding.PackedContactOpposite

/-! Simultaneous nonzero events at an internal-crossing site `j` and an
external site `m` in one side of a `ChildBands` split force `P` and `Q` to pair
split descendants of `j` with separated contacts strictly below `m`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g : Column w} {B : Bool → Column w → Prop} {d : Bool}

theorem ChildBands.external_contacts (h : ChildBands s g B) {j m : Site (B d)}
    {P Q : Site (B d) × Site (B d)}
    (hj : InsideStep B j.step) (hm : ¬ InsideStep B m.step)
    (p : (h.band d).tree.mate P.1 P.2) (q : (h.band d).tree.mate Q.1 Q.2)
    (ej : (h.band d).tree.event j P Q ≠ 0) (em : (h.band d).tree.event m P Q ≠ 0) :
    ∃ a b c e : Site (B d),
      (h.band d).tree.mate a b ∧ (h.band d).tree.mate c e ∧
      Split s a.step j.step ∧ Split s c.step j.step ∧
      (h.band d).tree.below b m ∧ (h.band d).tree.below e m ∧
      Separate s b.col e.col := by
  have hray : (w.get j.step).switchWalls = true := hj.ray h
  have njm : ¬ (h.band d).tree.under j m := fun u => hm (h.inside_of_under hj u)
  have nmj : ¬ (h.band d).tree.under m j := by
    rintro (rfl | mj)
    · exact hm hj
    · exact hm (hj.descend h (((h.band d).below_iff_split_of_ray m j hray).mp mj))
  obtain ⟨a, b, c, e, hP, hQ, haj, hbm, hcj, hem, nbe, neb⟩ :=
    (h.band d).tree.event_opposite njm nmj ej em
  have hab : (h.band d).tree.mate a b := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p
    · exact (h.band d).tree.rev p
  have hce : (h.band d).tree.mate c e := by
    rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact q
    · exact (h.band d).tree.rev q
  have spA : Split s a.step j.step := ((h.band d).below_iff_split_of_ray a j hray).mp haj
  have spC : Split s c.step j.step := ((h.band d).below_iff_split_of_ray c j hray).mp hcj
  have hpg : b.step.val % 2 = e.step.val % 2 := hbm.1.trans hem.1.symm
  have hsep : Separate s b.col e.col :=
    ⟨fun u => nbe (((h.band d).tree_under_iff b e).mpr ⟨hpg, u⟩),
     fun u => neb (((h.band d).tree_under_iff e b).mpr ⟨hpg.symm, u⟩)⟩
  exact ⟨a, b, c, e, hab, hce, spA, spC, hbm, hem, hsep⟩

end MapFolding.RayDiagram.Sweep.Packed
