import MapFolding.PackedBandParity

/-! A visit entering a band at a deepest fork also branches where it
leaves the band. More precisely the departing step has two disjoint
outlets in the band on its page, even when the step is a turn. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m l : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w}

/-- Two more visits connect strict subcontacts of the incoming and
outgoing gates. Their ends are disjoint on each side. -/
theorem DeepFork.band_passages (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (h : BandPair B j m y v) (ap : BandApart s j y m v) :
    ∃ k a l b i c n z,
      BandChild s B k a j y ∧ BandPair B k l a b ∧ BandChild s B l b m v ∧
      BandChild s B i c j y ∧ BandPair B i n c z ∧ BandChild s B n z m v ∧
      Separate s a c ∧ Separate s b z := by
  obtain ⟨k,a,l,b,ca,g,nb⟩ := fork.band_escape minim ej band h.left nx fl
  have cb := (h.transport g band ap ca.2).resolve_left nb
  obtain ⟨d,r,cr,ar⟩ :=
    fork.other_contact ej (ca.strictFanContact ej fork.ray band h.left.mem)
  obtain ⟨q,qr⟩ :=
    (strictFanContact_iff_exists_bandChild ej fork.ray band h.left.mem fl).mp cr
  obtain ⟨i,c,n,z,cc,ac,e,nz⟩ :=
    fork.band_escape_side minim ej band h.left nx fl ca d ⟨q,r,qr,ar⟩
  have cz := (h.transport e band ap cc.2).resolve_left fun zy =>
    nz ⟨zy,g.return_side e band ap ca.2 cb cc.2 zy ac⟩
  exact ⟨k,a,l,b,i,c,n,z,ca,g,⟨g.right,cb⟩,cc,e,⟨e.right,cz⟩,ac.apart,
    g.across_side e band ap ca.2 cb cc.2 cz ac⟩

theorem DeepFork.not_band_child (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (nx : ¬ B x)
    (fl : ∀ ⦃c⦄, B c → OnFlank s x y c) (h : BandPair B j m y v) :
    ¬ BandUnder s m v j y := by
  intro vy
  have c : BandChild s B m v j y := ⟨h.right,vy⟩
  exact fork.no_contact_segment_to_y minim ej nx fl
    (c.strictFanContact ej fork.ray band h.left.mem) h.seg.symm

/-- A return through an enclosing contact carries the original
branches with it. In all other cases two additional visits carry them. -/
theorem DeepFork.band_outlets (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (h : BandPair B j m y v) :
    ∃ l b n z, BandChild s B l b m v ∧ BandChild s B n z m v ∧ Separate s b z := by
  by_cases ap : BandApart s j y m v
  · obtain ⟨_,_,l,b,_,_,n,z,_,_,cb,_,_,cz,_,bz⟩ :=
      fork.band_passages minim ej band nx fl h ap
    exact ⟨l,b,n,z,cb,cz,bz⟩
  have ancestor : BandUnder s j y m v := by
    by_contra no
    apply ap
    intro pg
    have diff := h.left.distinct h.right h.ne pg
    exact ⟨fun sub => no ⟨pg,sub.resolve_left diff⟩,fun sub =>
      fork.not_band_child minim ej band nx fl h ⟨pg.symm,sub.resolve_left diff.symm⟩⟩
  obtain ⟨k,a,_,_,ca,_,_⟩ := fork.band_escape minim ej band h.left nx fl
  obtain ⟨d,c,cc,ac⟩ :=
    fork.other_contact ej (ca.strictFanContact ej fork.ray band h.left.mem)
  obtain ⟨i,ic⟩ :=
    (strictFanContact_iff_exists_bandChild ej fork.ray band h.left.mem fl).mp cc
  exact ⟨k,a,i,c,⟨ca.1,ca.2.1.trans ancestor.1,ca.2.2.trans ancestor.2⟩,
    ⟨ic.1,ic.2.1.trans ancestor.1,ic.2.2.trans ancestor.2⟩,ac.apart⟩

theorem DeepFork.band_nonchain (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (h : BandPair B j m y v) : ¬ ChainAt s v (m.val % 2) := by
  intro ch
  obtain ⟨_,_,_,_,cb,cz,bz⟩ := fork.band_outlets minim ej band nx fl h
  exact (ch (cb.outlet band h.right) (cz.outlet band h.right)).elim bz.1 bz.2

theorem DeepFork.band_next (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (h : BandPair B j m y v) (ray : (w.get m).switchWalls = true) :
    ¬ LinearBelow s m := by
  obtain ⟨_,em,_⟩ := h.right.exit
  exact fun lin => fork.band_nonchain minim ej band nx fl h (lin.chain rfl ray em)

end MapFolding.RayDiagram.Sweep.Packed
