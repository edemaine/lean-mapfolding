import MapFolding.PackedRelay
import MapFolding.PackedPeakCut

/-! Connect outward prefixes/suffixes and `Spanned` to exposed-piece
propagation. Outward pieces serve as base cases before turns. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {x y : Column w} {i j : Fin w.length} {A : Column w → Prop}

theorem ExposedPiece.of_outward {age : Column w → Nat}
    (walk : Outward s A x age) (cut : WordCut i x y A) :
    ∃ r, ExposedPiece s A i x r := by
  obtain ⟨r,_,growth⟩ := grow_exists s A 0 age
  refine ⟨r,growth.inj,growth.fits walk cut,?_⟩
  have empty {j a b c} (e : Ends j a b) (ray : (w.get j).switchWalls = true)
      (ma : A a) (mb : A b) (lt : age a < age b) (mc : A c) :
      ¬ InsideTunnel (wallInterval r c) (wallInterval r b) := by
    intro cb
    have ne : c ≠ b := by
      rintro rfl
      simp only [InsideTunnel,wallInterval] at cb
      omega
    rcases lt_or_gt_of_ne (walk.inj.ne ne) with l | l
    · have low := (growth.rev mc mb l false false).mp cb.1
      have high := (growth.cmp mc mb l true true).mp cb.2
      have ab : InsideTunnel (wallInterval r a) (wallInterval r b) :=
        ⟨(growth.rev ma mb lt false false).mpr low,(growth.cmp ma mb lt true true).mpr high⟩
      have abs : Inner s a b :=
        ⟨(growth.both walk e.reverse mb ma false false).mp ab.1,
         (growth.both walk e ma mb true true).mp ab.2⟩
      exact (e.ray_apart ray s).1 (.inr abs)
    · exact growth.apart mb mc l cb
  intro k m sp ma mb mu mv
  exfalso
  have e : Ends m m.castSucc m.succ := .inl ⟨rfl,rfl⟩
  rcases lt_or_gt_of_ne (walk.inj.ne e.different) with l | l
  · rcases sp.2.2.2 with ⟨_,h⟩ | ⟨h,_⟩
    · exact empty e sp.2.1 mu mv l mb h
    · exact empty e sp.2.1 mu mv l ma h
  · rcases sp.2.2.2 with ⟨h,_⟩ | ⟨_,h⟩
    · exact empty e.reverse sp.2.1 mv mu l ma h
    · exact empty e.reverse sp.2.1 mv mu l mb h

theorem ExposedPrefix.of_no_east
    (no : ∀ k : Fin w.length, k.val < i.val → w.get k ≠ .east) :
    ExposedPrefix s i :=
  ExposedPiece.of_outward (Outward.prefix s no) (WordCut.prefix i)

theorem ExposedSuffix.of_no_west
    (no : ∀ k : Fin w.length, i.val < k.val → w.get k ≠ .west) :
    ExposedSuffix s i :=
  ExposedPiece.of_outward (Outward.suffix s no) (WordCut.prefix i).reverse

theorem ExposedPrefix.not_spanned (h : ExposedPrefix s j) (term : TerminalRay s j)
    (minim : FewestSplits s) : ¬ Spanned s j := by
  rintro ⟨_,_,pair,span⟩
  exact h.no_straddle term minim pair span

theorem ExposedSuffix.not_spanned (h : ExposedSuffix s i) (term : TerminalRay s i)
    (minim : FewestSplits s) : ¬ Spanned s i := by
  rintro ⟨_,_,pair,span⟩
  exact h.no_straddle term minim pair span

end MapFolding.RayDiagram.Sweep.Packed
