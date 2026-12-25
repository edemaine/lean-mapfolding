import MapFolding.SweepWithin
import MapFolding.SweepDraw
import MapFolding.SweepSlots

/-! Death and stop rules at the top of an active suffix in a `Chain`:
1. `Chain.stop` drops the top zero-counter frame `(a, 0)`.
2. `Chain.death` pairs the top two zero-counter frames `(a, 0)` and `(b, 0)` by
   adding the two outer links `(a.lo, b.lo)` and `(a.hi, b.hi)` on `a.page`,
   producing `Within B C f`, `Turned C a b a.page`, and `Chain C f n L`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B C : Pages} {f g u v z a b : Frame} {n k : Int} {r : Ray}
    {L : List (Frame × Int)}

/-- Transitivity of `Child` along nested frames on the same page. -/
theorem Child.trans (h₁ : Child B f g) (h₂ : Child B g u) : Child B f u where
  inner := h₂.inner.trans h₁.inner
  page := h₂.page.trans h₁.page
  access := h₁.access.trans (h₁.page ▸ h₂.access)

/-- Dropping a zero-counter frame at the head of a `Chain`. -/
theorem Chain.stop (ch : Chain B f n ((a, 0) :: L)) : Chain B f n L := by
  cases ch with
  | cons credit childA _ tail =>
    cases tail with
    | nil => exact .nil
    | cons credit0 childG readyG tail' =>
      obtain rfl := credit0.zero
      exact .cons credit (childA.trans childG) readyG tail'

/-- A page extension adding no new pins or seams and only links disjoint from
and never straddling any point strictly inside `b`. -/
structure OuterLinks (B C : Pages) (b : Frame) : Prop extends Grows B C where
  pins_eq : C.pins = B.pins
  seam_eq : ∀ ⦃x y⦄, C.seam x y → B.seam x y
  link_out : ∀ p ⦃x y⦄, C.link p x y → ¬ B.link p x y →
    ∀ ⦃w⦄, b.Has w → w ≠ x ∧ w ≠ y ∧ ¬ Between x y w

namespace OuterLinks

theorem free_of_has (h : OuterLinks B C b) {p : Bool} {x : ℚ}
    (hx : b.Has x) (hf : Free (B.link p) x) : Free (C.link p) x := by
  intro c d hcd
  by_cases hbcd : B.link p c d
  · exact hf hbcd
  · obtain ⟨h1, h2, _⟩ := h.link_out p hcd hbcd hx
    exact ⟨h1, h2⟩

theorem face_of_has (h : OuterLinks B C b) {p : Bool} {x y : ℚ}
    (hx : b.Has x) (hy : b.Has y) (hf : Face (B.link p) x y) : Face (C.link p) x y := by
  intro c d hcd
  by_cases hbcd : B.link p c d
  · exact hf hbcd
  · exact iff_of_false (h.link_out p hcd hbcd hx).2.2 (h.link_out p hcd hbcd hy).2.2

theorem ready (h : OuterLinks B C b) (ig : Inset g b) (rg : Ready B g) : Ready C g where
  seam _ _ hxy := rg.seam (h.seam_eq hxy)
  free d := h.free_of_has (ig.tip d) (rg.free d)
  face := h.face_of_has (ig.tip false) (ig.tip true) rg.face

theorem child (h : OuterLinks B C b) (iu : Inset u b) (iv : Inset v b)
    (c : Child B u v) : Child C u v where
  inner := c.inner
  page := c.page
  access := h.face_of_has (iu.tip false) (iv.tip false) c.access

theorem reserve (h : OuterLinks B C b) (iu : Inset u b)
    (res : Reserve B u r v) : Reserve C u r v where
  inner := res.inner
  page := res.page
  unused d := h.pins_eq ▸ res.unused d
  ready := h.ready (res.inner.trans iu) res.ready
  access := h.face_of_has (iu.tip false) ((res.inner.trans iu).tip _) res.access

theorem credit (h : OuterLinks B C b) (iu : Inset u b) (c : Credit B u k v) :
    Credit C u k v ∧ Inset v b := by
  induction c with
  | nil => exact ⟨.nil, iu⟩
  | push _ sign res ih =>
    obtain ⟨c', ig⟩ := ih
    exact ⟨.push c' sign (h.reserve ig res), res.inner.trans ig⟩

theorem chain (h : OuterLinks B C b) (ig : Inset g b) (ch : Chain B g k L) :
    Chain C g k L := by
  induction ch with
  | nil => exact .nil
  | cons cr chd rd _ ih =>
    obtain ⟨cr', iz⟩ := h.credit ig cr
    have ig' := chd.inner.trans iz
    exact .cons cr' (h.child iz ig' chd) (h.ready ig' rd) (ih ig')

end OuterLinks

/-- Pairing and closing the top two zero-counter frames `(a, 0)` and `(b, 0)`
of a `Chain` by adding the two links `(a.lo, b.lo)` and `(a.hi, b.hi)` on
`a.page`. -/
theorem Chain.death (h : Ready B f) (ch : Chain B f n ((a, 0) :: (b, 0) :: L))
    (ha : B.seam a.lo a.hi) (hb : B.seam b.lo b.hi) :
    ∃ C, Within B C f ∧ Turned C a b a.page ∧ Chain C f n L := by
  have _ := h
  cases ch with
  | @cons _ _ z _ _ _ credit childA readyA tail1 =>
    cases tail1 with
    | @cons _ _ z' _ _ _ credit0 childB readyB tail2 =>
      have hza : z' = a := credit0.zero
      subst z'
      have hlo : a.lo < b.lo := childB.inner.1
      have hhi : b.hi < a.hi := childB.inner.2
      have hord : b.lo < b.hi := b.ord
      let N : Sheet := fun x y => (x = a.lo ∧ y = b.lo) ∨ (x = a.hi ∧ y = b.hi)
      have hFlatN : Flat N := by
        intro x y hxy u v huv
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          unfold Between <;> grind
      have hFaceHi : Face (B.link a.page) a.hi b.hi :=
        readyA.face.symm.trans (childB.access.trans (childB.page ▸ readyB.face))
      have hOk : ∀ ⦃x y⦄, N x y →
          Free (B.link a.page) x ∧ Free (B.link a.page) y ∧ Face (B.link a.page) x y := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨readyA.free false, childB.page ▸ readyB.free false, childB.access⟩
        · exact ⟨readyA.free true, childB.page ▸ readyB.free true, hFaceHi⟩
      have hFlatAdd : Flat (fun x y => B.link a.page x y ∨ N x y) :=
        Flat.add (B.links a.page) hFlatN hOk
      let C : Pages :=
        { pins := B.pins
          seam := B.seam
          link := fun p x y => B.link p x y ∨ (p = a.page ∧ N x y)
          seams := B.seams
          links := fun p => by
            by_cases hp : p = a.page
            · subst hp
              simpa only [true_and] using hFlatAdd
            · simpa only [hp, false_and, or_false] using B.links p
          seam_mem := B.seam_mem
          link_mem := fun p x y hxy => by
            rcases hxy with hxy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact B.link_mem p hxy
            · exact ⟨(B.seam_mem ha).1, (B.seam_mem hb).1⟩
            · exact ⟨(B.seam_mem ha).2, (B.seam_mem hb).2⟩ }
      have hWithinZ : Within B C z :=
        { pins := Finset.Subset.refl _
          seam := fun _ _ e => e
          link := fun _ _ _ e => Or.inl e
          pins_in := fun _ m n => (n m).elim
          seam_in := fun _ _ m n => (n m).elim
          link_in := fun p x y hxy hnb => by
            rcases hxy with hxy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact (hnb hxy).elim
            · exact ⟨childA.inner.tip false, (childB.inner.trans childA.inner).tip false⟩
            · exact ⟨childA.inner.tip true, (childB.inner.trans childA.inner).tip true⟩ }
      obtain ⟨hWithinF, hCreditC⟩ := credit.lift hWithinZ
      have hTurned : Turned C a b a.page :=
        { inner := childB.inner
          page := childB.page
          links := fun d => by
            cases d
            · exact Or.inl (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) }
      have hOuter : OuterLinks B C b :=
        { toGrows := hWithinZ.toGrows
          pins_eq := rfl
          seam_eq := fun _ _ e => e
          link_out := fun p x y hxy hnb w hw => by
            rcases hxy with hxy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact (hnb hxy).elim
            · have hw1 := hw.1
              have hw2 := hw.2
              unfold Between
              grind
            · have hw1 := hw.1
              have hw2 := hw.2
              unfold Between
              grind }
      have hChainC : Chain C f n L := by
        cases tail2 with
        | nil => exact .nil
        | @cons _ _ z'' g' k' L' credit0' childG readyG tail3 =>
          have hzb : z'' = b := credit0'.zero
          subst z''
          have hChildZG : Child B z g' := (childA.trans childB).trans childG
          have hChildZG_C : Child C z g' :=
            { inner := hChildZG.inner
              page := hChildZG.page
              access := fun x y hxy => by
                rcases hxy with hxy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact hChildZG.access hxy
                · have hzlo : z.lo < a.lo := childA.inner.1
                  have hglo1 : b.lo < g'.lo := childG.inner.1
                  have hglo2 : g'.lo < b.hi := g'.ord.trans childG.inner.2
                  unfold Between
                  grind
                · have hzlo : z.lo < a.lo := childA.inner.1
                  have hglo1 : b.lo < g'.lo := childG.inner.1
                  have hglo2 : g'.lo < b.hi := g'.ord.trans childG.inner.2
                  unfold Between
                  grind }
          exact .cons hCreditC hChildZG_C
            (hOuter.ready childG.inner readyG)
            (hOuter.chain childG.inner tail3)
      exact ⟨C, hWithinF, hTurned, hChainC⟩

end MapFolding.RayDiagram.Sweep.Book
