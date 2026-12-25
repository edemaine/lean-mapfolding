import MapFolding.SweepBook
import MapFolding.SweepSlots
import MapFolding.SweepDraw
import MapFolding.SweepWithin

/-! Core birth constructions for `Book`:
1. `Outside B C g`: monotonicity of `Ready`, `Child`, `Reserve`, `Credit`, and
   `Chain` when all new pins, seams, and links lie strictly outside `[g.lo, g.hi]`.
2. `insert_frame_at_ready`: inserts a single fresh frame `a` just inside a
   `Ready` frame `z` (and strictly outside any child `g` of `z` in `Chain B z 0 L`),
   leaving `Slot C z.lo a.lo` and `Slot C a.hi z.hi` empty and preserving all links.
3. `add_turn_links`: adds the two turn links `(a.lo, b.lo)` and `(a.hi, b.hi)` on
   page `!a.page` across empty flank slots.
4. `start_from_credit` and `birth_from_credit`: the `Credit`-factored versions of
   `Chain.start` and `Chain.birth`, ready to combine with `Ready.preload`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B C : Pages} {f g z a b : Frame} {n : Int} {L : List (Frame × Int)}

/-- All new pins, seams, and links lie strictly outside the closed interval
`[g.lo, g.hi]`, and no new link straddles `[g.lo, g.hi]`. -/
structure Outside (B C : Pages) (g : Frame) : Prop extends Grows B C where
  pins_out : ∀ ⦃x⦄, x ∈ C.pins → x ∉ B.pins → x < g.lo ∨ g.hi < x
  seam_out : ∀ ⦃u v⦄, C.seam u v → ¬ B.seam u v → (u < g.lo ∨ g.hi < u) ∧ (v < g.lo ∨ g.hi < v)
  link_out : ∀ p, ∀ ⦃u v⦄, C.link p u v → ¬ B.link p u v →
    (u < g.lo ∧ v < g.lo) ∨ (g.hi < u ∧ g.hi < v)

namespace Outside

theorem inner (h : Outside B C g) (k : Inset f g) : Outside B C f where
  toGrows := h.toGrows
  pins_out _ m nb := (h.pins_out m nb).imp (fun l => l.trans k.1) (fun r => k.2.trans r)
  seam_out _ _ m nb :=
    (h.seam_out m nb).imp
      (fun hu => hu.imp (fun l => l.trans k.1) (fun r => k.2.trans r))
      (fun hv => hv.imp (fun l => l.trans k.1) (fun r => k.2.trans r))
  link_out p _ _ m nb :=
    (h.link_out p m nb).imp
      (fun hl => ⟨hl.1.trans k.1, hl.2.trans k.1⟩)
      (fun hr => ⟨k.2.trans hr.1, k.2.trans hr.2⟩)

private theorem not_between_of_out {u v x : ℚ}
    (huv : (u < g.lo ∧ v < g.lo) ∨ (g.hi < u ∧ g.hi < v))
    (hx : g.lo ≤ x ∧ x ≤ g.hi) : ¬ Between u v x := by
  unfold Between
  grind

private theorem face_in (h : Outside B C g) {p : Bool} {x y : ℚ}
    (hx : g.lo ≤ x ∧ x ≤ g.hi) (hy : g.lo ≤ y ∧ y ≤ g.hi)
    (hf : Face (B.link p) x y) : Face (C.link p) x y := by
  intro u v cuv
  by_cases buv : B.link p u v
  · exact hf buv
  · have hout := h.link_out p cuv buv
    exact iff_of_false (not_between_of_out hout hx) (not_between_of_out hout hy)

private theorem free_in (h : Outside B C g) {p : Bool} {x : ℚ}
    (hx : g.lo ≤ x ∧ x ≤ g.hi) (hf : Free (B.link p) x) : Free (C.link p) x := by
  intro u v cuv
  by_cases buv : B.link p u v
  · exact hf buv
  · rcases h.link_out p cuv buv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨fun eq => (hu.trans_le hx.1).ne' eq, fun eq => (hv.trans_le hx.1).ne' eq⟩
    · exact ⟨fun eq => (hx.2.trans_lt hu).ne eq, fun eq => (hx.2.trans_lt hv).ne eq⟩

theorem ready (h : Outside B C g) (r : Ready B g) : Ready C g where
  seam u v cuv := by
    by_cases buv : B.seam u v
    · exact r.seam buv
    · obtain ⟨hu, hv⟩ := h.seam_out cuv buv
      have hnu : ¬ g.Has u := fun h' => hu.elim (fun l => l.not_gt h'.1) (fun r => r.not_gt h'.2)
      have hnv : ¬ g.Has v := fun h' => hv.elim (fun l => l.not_gt h'.1) (fun r => r.not_gt h'.2)
      exact iff_of_false hnu hnv
  free d := by
    have hd : g.lo ≤ g.tip d ∧ g.tip d ≤ g.hi := by
      cases d
      · exact ⟨le_rfl, g.ord.le⟩
      · exact ⟨g.ord.le, le_rfl⟩
    exact h.free_in hd (r.free d)
  face := h.face_in ⟨le_rfl, g.ord.le⟩ ⟨g.ord.le, le_rfl⟩ r.face

theorem child (h : Outside B C f) (c : Child B f g) : Child C f g where
  inner := c.inner
  page := c.page
  access := h.face_in ⟨le_rfl, f.ord.le⟩ ⟨c.inner.1.le, (g.ord.trans c.inner.2).le⟩ c.access

theorem reserve (h : Outside B C f) {r : Ray} (c : Reserve B f r g) : Reserve C f r g where
  inner := c.inner
  page := c.page
  unused d mem := by
    have hd := c.inner.tip d
    exact (h.pins_out mem (c.unused d)).elim (fun l => l.not_gt hd.1) (fun r => r.not_gt hd.2)
  ready := (h.inner c.inner).ready c.ready
  access :=
    have hd := c.inner.tip (highSide f.page r)
    h.face_in ⟨le_rfl, f.ord.le⟩ ⟨hd.1.le, hd.2.le⟩ c.access

theorem credit (h : Outside B C f) (c : Credit B f n z) :
    Credit C f n z ∧ Outside B C z := by
  induction c with
  | nil => exact ⟨.nil, h⟩
  | push _ sign res ih =>
    obtain ⟨hprev, hout⟩ := ih
    exact ⟨.push hprev sign (hout.reserve res), hout.inner res.inner⟩

theorem chain (h : Outside B C f) (ch : Chain B f n L) : Chain C f n L := by
  induction ch with
  | nil => exact .nil
  | cons cr chd rd _ ih =>
    obtain ⟨hcr, hout⟩ := h.credit cr
    exact .cons hcr (hout.child chd) ((hout.inner chd.inner).ready rd) (ih (hout.inner chd.inner))

end Outside

private def addSeam (B : Pages) (a : Frame)
    (hlo : a.lo ∉ B.pins) (hhi : a.hi ∉ B.pins)
    (hface : Face B.seam a.lo a.hi) : Pages where
  pins := insert a.lo (insert a.hi B.pins)
  seam u v := B.seam u v ∨ (u = a.lo ∧ v = a.hi)
  link := B.link
  seams := Flat.add B.seams
    (by
      intro u v huv x y hxy
      rcases huv with ⟨rfl, rfl⟩
      rcases hxy with ⟨rfl, rfl⟩
      unfold Between
      grind)
    (by
      intro u v huv
      rcases huv with ⟨rfl, rfl⟩
      exact ⟨bounded_free B.seam_mem hlo, bounded_free B.seam_mem hhi, hface⟩)
  links := B.links
  seam_mem := by
    intro u v huv
    rcases huv with huv | ⟨rfl, rfl⟩
    · obtain ⟨mu, mv⟩ := B.seam_mem huv
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mu),
             Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mv)⟩
    · exact ⟨Finset.mem_insert_self _ _,
             Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  link_mem p := by
    intro u v huv
    obtain ⟨mu, mv⟩ := B.link_mem p huv
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mu),
           Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mv)⟩

private theorem addSeam_within (B : Pages) (z a : Frame)
    (hin : Inset a z) (hlo : a.lo ∉ B.pins) (hhi : a.hi ∉ B.pins)
    (hface : Face B.seam a.lo a.hi) :
    Within B (addSeam B a hlo hhi hface) z where
  pins := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  seam _ _ h := .inl h
  link _ _ _ h := h
  pins_in x mx nb := by
    rcases Finset.mem_insert.mp mx with rfl | mx
    · exact hin.tip false
    · rcases Finset.mem_insert.mp mx with rfl | mx
      · exact hin.tip true
      · exact (nb mx).elim
  seam_in u v huv nb := by
    rcases huv with huv | ⟨rfl, rfl⟩
    · exact (nb huv).elim
    · exact ⟨hin.tip false, hin.tip true⟩
  link_in _ _ _ h nb := (nb h).elim

private theorem addSeam_outside (B : Pages) (a g : Frame)
    (hin : Inset g a) (hlo : a.lo ∉ B.pins) (hhi : a.hi ∉ B.pins)
    (hface : Face B.seam a.lo a.hi) :
    Outside B (addSeam B a hlo hhi hface) g where
  pins := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  seam _ _ h := .inl h
  link _ _ _ h := h
  pins_out x mx nb := by
    rcases Finset.mem_insert.mp mx with rfl | mx
    · exact .inl hin.1
    · rcases Finset.mem_insert.mp mx with rfl | mx
      · exact .inr hin.2
      · exact (nb mx).elim
  seam_out u v huv nb := by
    rcases huv with huv | ⟨rfl, rfl⟩
    · exact (nb huv).elim
    · exact ⟨.inl hin.1, .inr hin.2⟩
  link_out _ _ _ h nb := (nb h).elim

/-- Insert a single fresh frame `a` just inside a `Ready` frame `z` (and outside
the head child of `L`, if any), keeping all links unchanged and leaving empty
flank slots `(z.lo, a.lo)` and `(a.hi, z.hi)`. -/
theorem insert_frame_at_ready (hz : Ready B z) (ch : Chain B z 0 L) :
    ∃ C a, Within B C z ∧ Fresh B C a ∧ Child C z a ∧ Ready C a ∧
      Chain C a 0 L ∧ C.link = B.link ∧ Slot C z.lo a.lo ∧ Slot C a.hi z.hi := by
  have make : ∀ (rLo lHi : ℚ), z.lo < rLo → lHi < z.hi →
      (∀ (lo hi : ℚ), z.lo < lo → lo < rLo → lHi < hi → hi < z.hi → lo < hi) →
      ∃ C a, Within B C z ∧ Fresh B C a ∧ Child C z a ∧ Ready C a ∧
        a.lo < rLo ∧ lHi < a.hi ∧ C.link = B.link ∧ Slot C z.lo a.lo ∧ Slot C a.hi z.hi ∧
        (∀ g, Inset g a → Outside B C g) := by
    intro rLo lHi hltLo hltHi hord
    obtain ⟨uL, huL, sL⟩ := Slot.left B hltLo
    obtain ⟨uR, huR, sR⟩ := Slot.right B hltHi
    obtain ⟨alo, halo1, halo2⟩ := exists_between sL.lt
    obtain ⟨ahi, hahi1, hahi2⟩ := exists_between sR.lt
    have hlo_lt_hi : alo < ahi := hord alo ahi halo1 (halo2.trans_le huL) (huR.trans_lt hahi1) hahi2
    let a : Frame := ⟨fun d => if d then ahi else alo, z.page, hlo_lt_hi⟩
    have halo_eq : a.lo = alo := rfl
    have hahi_eq : a.hi = ahi := rfl
    have hlo_unused : a.lo ∉ B.pins := sL.unused halo1 halo2
    have hhi_unused : a.hi ∉ B.pins := sR.unused hahi1 hahi2
    have hin : Inset a z := ⟨halo1, hahi2⟩
    have hhas_iff : ∀ p ∈ B.pins, a.Has p ↔ z.Has p := by
      intro p hp
      have eL := sL.empty hp
      have eR := sR.empty hp
      unfold Frame.Has
      grind
    have hface_seam : Face B.seam a.lo a.hi := by
      intro u v huv
      obtain ⟨mu, mv⟩ := B.seam_mem huv
      have hsame : a.Has u ↔ a.Has v := (hhas_iff u mu).trans ((hz.seam huv).trans (hhas_iff v mv).symm)
      have hu_ne_lo : u ≠ a.lo := fun eq => hlo_unused (eq ▸ mu)
      have hu_ne_hi : u ≠ a.hi := fun eq => hhi_unused (eq ▸ mu)
      have hv_ne_lo : v ≠ a.lo := fun eq => hlo_unused (eq ▸ mv)
      have hv_ne_hi : v ≠ a.hi := fun eq => hhi_unused (eq ▸ mv)
      have hordA := a.ord
      unfold Frame.Has at hsame
      unfold Between
      grind
    let C := addSeam B a hlo_unused hhi_unused hface_seam
    have hwithin : Within B C z := addSeam_within B z a hin hlo_unused hhi_unused hface_seam
    have hfresh : Fresh B C a :=
      ⟨.inr ⟨rfl, rfl⟩, fun d => by cases d; exact hlo_unused; exact hhi_unused⟩
    have hacc_z_a : Face (B.link z.page) z.lo a.lo :=
      sL.from_left (B.link_mem z.page) (hz.free false) halo1 halo2
    have hacc_z_ahi : Face (B.link z.page) z.hi a.hi :=
      sR.from_right (B.link_mem z.page) (hz.free true) hahi1 hahi2
    have hchild : Child C z a := ⟨hin, rfl, hacc_z_a⟩
    have hready : Ready C a := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v cuv
        rcases cuv with buv | ⟨rfl, rfl⟩
        · obtain ⟨mu, mv⟩ := B.seam_mem buv
          exact (hhas_iff u mu).trans ((hz.seam buv).trans (hhas_iff v mv).symm)
        · exact iff_of_false (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.2)
      · intro d
        cases d
        · exact bounded_free (B.link_mem z.page) hlo_unused
        · exact bounded_free (B.link_mem z.page) hhi_unused
      · exact (hacc_z_a.symm.trans hz.face).trans hacc_z_ahi
    have hsL : Slot C z.lo a.lo := by
      refine ⟨halo1, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact .inr le_rfl
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact .inr a.ord.le
        · exact (sL.empty hp).imp id (fun h => halo2.le.trans h)
    have hsR : Slot C a.hi z.hi := by
      refine ⟨hahi2, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact .inl a.ord.le
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact .inl le_rfl
        · exact (sR.empty hp).imp (fun h => h.trans hahi1.le) id
    exact ⟨C, a, hwithin, hfresh, hchild, hready, halo2.trans_le huL, huR.trans_lt hahi1, rfl,
      hsL, hsR, fun g hg => addSeam_outside B a g hg hlo_unused hhi_unused hface_seam⟩
  cases ch with
  | nil =>
    obtain ⟨mid, hm1, hm2⟩ := exists_between z.ord
    obtain ⟨C, a, hwithin, hfresh, hchild, hready, _, _, hlink, hsL, hsR, _⟩ :=
      make mid mid hm1 hm2 (fun _ _ _ h1 h2 _ => h1.trans h2)
    exact ⟨C, a, hwithin, hfresh, hchild, hready, .nil, hlink, hsL, hsR⟩
  | @cons _ _ _ g _ _ cr hch hg htail =>
    obtain rfl := cr.zero
    obtain ⟨C, a, hwithin, hfresh, hchild, hready, halog, haghi, hlink, hsL, hsR, hout⟩ :=
      make g.lo g.hi hch.inner.1 hch.inner.2 (fun _ _ _ h1 h2 _ => (h1.trans g.ord).trans h2)
    have hing : Inset g a := ⟨halog, haghi⟩
    have houtG : Outside B C g := hout g hing
    have hch_ag : Child C a g :=
      ⟨hing, hch.page.trans hchild.page.symm, by
        rw [hchild.page]; exact hchild.access.symm.trans (hlink ▸ hch.access)⟩
    exact ⟨C, a, hwithin, hfresh, hchild, hready,
      .cons .nil hch_ag (houtG.ready hg) (houtG.chain htail), hlink, hsL, hsR⟩

/-- Add the two turn links `(a.lo, b.lo)` and `(a.hi, b.hi)` on page `!a.page`
across empty flank slots `Slot B a.lo b.lo` and `Slot B b.hi a.hi`. -/
private def addTurnLinks (B : Pages) (a b : Frame) (hin : Inset b a)
    (haL : a.lo ∈ B.pins) (haR : a.hi ∈ B.pins)
    (hbL : b.lo ∈ B.pins) (hbR : b.hi ∈ B.pins)
    (sL : Slot B a.lo b.lo) (sR : Slot B b.hi a.hi)
    (faL : Free (B.link (!a.page)) a.lo) (faR : Free (B.link (!a.page)) a.hi)
    (fbL : Free (B.link (!a.page)) b.lo) (fbR : Free (B.link (!a.page)) b.hi) : Pages where
  pins := B.pins
  seam := B.seam
  link p u v :=
    if p = !a.page then B.link p u v ∨ (u = a.lo ∧ v = b.lo) ∨ (u = a.hi ∧ v = b.hi)
    else B.link p u v
  seams := B.seams
  links p := by
    by_cases hp : p = !a.page
    · subst hp
      simp only [↓reduceIte]
      apply Flat.add (B.links (!a.page))
      · intro u v huv x y hxy
        have h1 : a.lo < b.lo := hin.1
        have h2 : b.lo < b.hi := b.ord
        have h3 : b.hi < a.hi := hin.2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          unfold Between <;> grind
      · intro u v huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨faL, fbL, sL.face (B.link_mem _) le_rfl sL.lt.le faL sL.lt.le le_rfl fbL⟩
        · exact ⟨faR, fbR, (sR.face (B.link_mem _) le_rfl sR.lt.le fbR sR.lt.le le_rfl faR).symm⟩
    · simp only [hp, ↓reduceIte]
      exact B.links p
  seam_mem := B.seam_mem
  link_mem p := by
    intro u v huv
    by_cases hp : p = !a.page
    · subst hp
      simp only [↓reduceIte] at huv
      rcases huv with buv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact B.link_mem (!a.page) buv
      · exact ⟨haL, hbL⟩
      · exact ⟨haR, hbR⟩
    · simp only [hp, ↓reduceIte] at huv
      exact B.link_mem p huv

/-- `Credit`-factored single-frame start rule. -/
theorem start_from_credit (hr : Ready B f) (cr : Credit B f n z) (ch : Chain B z 0 L) :
    ∃ C a, Within B C f ∧ Fresh B C a ∧ Chain C f n ((a, 0) :: L) := by
  obtain ⟨C, a, hwithinZ, hfresh, hchild, hready, htail, _, _, _⟩ :=
    insert_frame_at_ready (cr.ready hr) ch
  obtain ⟨hwithinF, hcrC⟩ := cr.lift hwithinZ
  exact ⟨C, a, hwithinF, hfresh, .cons hcrC hchild hready htail⟩

/-- `Credit`-factored turn birth rule (two nested fresh frames joined by turn
links on `!a.page`). -/
theorem birth_from_credit (hr : Ready B f) (cr : Credit B f n z) (ch : Chain B z 0 L) :
    ∃ C a b, Within B C f ∧ Fresh B C a ∧ Fresh B C b ∧
      Turned C a b (!a.page) ∧ Chain C f n ((a, 0) :: (b, 0) :: L) := by
  have hz : Ready B z := cr.ready hr
  obtain ⟨B₁, a, hW1, hFrA, hChZA, hRdA, hCh1, hLink1, _, _⟩ :=
    insert_frame_at_ready hz ch
  obtain ⟨B₂, b, hW2, hFrB, hChAB, hRdB, hCh2, hLink2, hsL, hsR⟩ :=
    insert_frame_at_ready hRdA hCh1
  have hLink2B : B₂.link = B.link := hLink2.trans hLink1
  have hFrB_B : Fresh B B₂ b := ⟨hFrB.1, fun d mem => hFrB.2 d (hW1.pins mem)⟩
  have hFrA_B2 : Fresh B B₂ a := ⟨hW2.seam hFrA.1, hFrA.2⟩
  have haL_mem : a.lo ∈ B₂.pins := (B₂.seam_mem hFrA_B2.1).1
  have haR_mem : a.hi ∈ B₂.pins := (B₂.seam_mem hFrA_B2.1).2
  have hbL_mem : b.lo ∈ B₂.pins := (B₂.seam_mem hFrB_B.1).1
  have hbR_mem : b.hi ∈ B₂.pins := (B₂.seam_mem hFrB_B.1).2
  have hfree_tip : ∀ {x : ℚ}, x ∉ B.pins → Free (B₂.link (!a.page)) x := fun hx => by
    rw [hLink2B]
    exact bounded_free (B.link_mem (!a.page)) hx
  let C := addTurnLinks B₂ a b hChAB.inner haL_mem haR_mem hbL_mem hbR_mem hsL hsR
    (hfree_tip (hFrA.2 false)) (hfree_tip (hFrA.2 true))
    (hfree_tip (hFrB_B.2 false)) (hfree_tip (hFrB_B.2 true))
  have hne_page : a.page ≠ !a.page := by cases a.page <;> decide
  have hlink_same : C.link a.page = B₂.link a.page := by
    funext u v
    change (if a.page = !a.page then _ else B₂.link a.page u v) = B₂.link a.page u v
    simp [hne_page]
  have hW3 : Within B₂ C z := by
    refine ⟨⟨Finset.Subset.refl _, fun _ _ h => h, ?_⟩,
      fun _ m n => (n m).elim, fun _ _ m n => (n m).elim, ?_⟩
    · intro p u v huv
      change if p = !a.page then _ else B₂.link p u v
      split_ifs
      · exact .inl huv
      · exact huv
    · intro p u v huv nb
      change (if p = !a.page then _ else B₂.link p u v) at huv
      split_ifs at huv with hp
      · rcases huv with buv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (nb buv).elim
        · exact ⟨hChZA.inner.tip false, (hChAB.inner.trans hChZA.inner).tip false⟩
        · exact ⟨hChZA.inner.tip true, (hChAB.inner.trans hChZA.inner).tip true⟩
      · exact (nb huv).elim
  have hWZ : Within B C z := (hW1.trans (hW2.outer hChZA.inner)).trans hW3
  obtain ⟨hWF, hcrC⟩ := cr.lift hWZ
  have hChZA2 : Child B₂ z a := hW2.child hChZA
  have hRdA2 : Ready B₂ a := hW2.ready hRdA
  have hChZA_C : Child C z a :=
    ⟨hChZA2.inner, hChZA2.page, by rw [← hChZA2.page, hlink_same, hChZA2.page]; exact hChZA2.access⟩
  have hRdA_C : Ready C a :=
    ⟨hRdA2.seam, fun d => by rw [hlink_same]; exact hRdA2.free d,
     by rw [hlink_same]; exact hRdA2.face⟩
  have hChAB_C : Child C a b :=
    ⟨hChAB.inner, hChAB.page, by rw [hlink_same]; exact hChAB.access⟩
  have hRdB_C : Ready C b :=
    ⟨hRdB.seam, fun d => by rw [hChAB.page, hlink_same]; exact hChAB.page ▸ hRdB.free d,
     by rw [hChAB.page, hlink_same]; exact hChAB.page ▸ hRdB.face⟩
  have hTurn : Turned C a b (!a.page) := by
    refine ⟨hChAB.inner, hChAB.page, fun d => ?_⟩
    cases d
    · exact .inl (by change if (!a.page) = (!a.page) then _ else _; simp)
    · exact .inl (by change if (!a.page) = (!a.page) then _ else _; simp)
  have hCh_b_C : Chain C b 0 L := by
    cases hCh2 with
    | nil => exact .nil
    | @cons _ _ _ g _ _ cr2 hch2 hg2 htail2 =>
      obtain rfl := cr2.zero.symm
      have houtG : Outside B₂ C g := by
        refine ⟨hW3.toGrows, fun _ m n => (n m).elim, fun _ _ m n => (n m).elim, ?_⟩
        intro p u v huv nb
        change (if p = !a.page then _ else B₂.link p u v) at huv
        split_ifs at huv with hp
        · rcases huv with buv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (nb buv).elim
          · exact .inl ⟨hChAB.inner.1.trans hch2.inner.1, hch2.inner.1⟩
          · exact .inr ⟨hch2.inner.2.trans hChAB.inner.2, hch2.inner.2⟩
        · exact (nb huv).elim
      have hch2_C : Child C b g :=
        ⟨hch2.inner, hch2.page, by rw [hChAB.page, hlink_same]; exact hChAB.page ▸ hch2.access⟩
      exact .cons .nil hch2_C (houtG.ready hg2) (houtG.chain htail2)
  exact ⟨C, a, b, hWF, ⟨hW3.seam hFrA_B2.1, hFrA.2⟩, ⟨hW3.seam hFrB_B.1, hFrB_B.2⟩, hTurn,
    .cons hcrC hChZA_C hRdA_C (.cons .nil hChAB_C hRdB_C hCh_b_C)⟩

end MapFolding.RayDiagram.Sweep.Book
