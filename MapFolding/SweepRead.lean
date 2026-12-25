import MapFolding.SweepDraw

/-! Read a flat folding from a completed sweep book. Compressing the rational
frame tips to finite ranks yields a `TunnelWallOrder` whose initial seam sign
is `(F 0).page`, and `flatFoldable_iff_word` normalizes the first seam to
`false`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction} {B : Pages} {F : Column w → Frame}

private theorem switchWalls_of_toRay {j : Junction} {r : Ray} (hr : toRay j = some r) :
    j.switchWalls = true := by
  cases j <;> simp [toRay, Junction.switchWalls] at hr ⊢

private theorem between_symm {a b x : ℚ} : Between a b x ↔ Between b a x := by
  unfold Between
  exact or_comm

private theorem Drawn.symm {H : Sheet} {x y : ℚ} (h : Drawn H x y) : Drawn H y x :=
  Or.symm h

private theorem Flat.drawn_between {H : Sheet} (hH : Flat H) {a b x y : ℚ}
    (hab : Drawn H a b) (hxy : Drawn H x y) :
    Between a b x ↔ Between a b y := by
  rcases hab with hab | hba <;> rcases hxy with hxy | hyx
  · exact hH hxy hab
  · exact (hH hyx hab).symm
  · simpa only [between_symm] using hH hxy hba
  · simpa only [between_symm] using (hH hyx hba).symm

private def compress (q : Bool × Column w → ℚ) (x : Bool × Column w) :
    Fin (2 * (w.length + 1)) :=
  ⟨(Finset.univ.filter fun y : Bool × Column w => q y < q x).card, by
    have hlt : (Finset.univ.filter fun y : Bool × Column w => q y < q x) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hx : x ∈ Finset.univ.filter fun y : Bool × Column w => q y < q x := by
        rw [heq]
        exact Finset.mem_univ x
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    have hcard := Finset.card_lt_card hlt
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using hcard⟩

private theorem compress_lt_iff {q : Bool × Column w → ℚ} (inj : Function.Injective q)
    (x y : Bool × Column w) :
    (compress q x).val < (compress q y).val ↔ q x < q y := by
  have mono : ∀ {a b : Bool × Column w}, q a < q b →
      (compress q a).val < (compress q b).val := by
    intro a b hab
    change (Finset.univ.filter fun z : Bool × Column w => q z < q a).card <
      (Finset.univ.filter fun z : Bool × Column w => q z < q b).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans hab
    · have ha : a ∈ Finset.univ.filter fun z : Bool × Column w => q z < q b := by
        simp [hab]
      rw [← heq] at ha
      exact lt_irrefl _ (Finset.mem_filter.mp ha).2
  refine ⟨fun h => ?_, mono⟩
  rcases lt_trichotomy (q x) (q y) with hlt | heq | hgt
  · exact hlt
  · cases inj heq
    exact (lt_irrefl _ h).elim
  · exact ((mono hgt).asymm h).elim

private theorem compress_injective {q : Bool × Column w → ℚ} (inj : Function.Injective q) :
    Function.Injective (compress q) := by
  intro x y h
  rcases lt_trichotomy (q x) (q y) with hlt | heq | hgt
  · have hlt' := (compress_lt_iff inj x y).mpr hlt
    rw [h] at hlt'
    exact (lt_irrefl _ hlt').elim
  · exact inj heq
  · have hgt' := (compress_lt_iff inj y x).mpr hgt
    rw [h] at hgt'
    exact (lt_irrefl _ hgt').elim

private theorem laminar_of_between_rat {a b x y : ℚ}
    (hxy : x < y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hbet : Between x y a ↔ Between x y b) :
    b < x ∨ y < a ∨ (x < a ∧ b < y) ∨ (a < x ∧ y < b) := by
  rcases lt_or_gt_of_ne hax with ax | xa
  · have hna : ¬ Between x y a := by
      unfold Between
      intro h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (ax.trans h1).false
      · exact (ax.trans (hxy.trans h1)).false
    have hnb : ¬ Between x y b := fun hb => hna (hbet.mpr hb)
    rcases lt_or_gt_of_ne hbx with bx | xb
    · exact Or.inl bx
    · rcases lt_or_gt_of_ne hby with by_ | yb
      · exact (hnb (Or.inl ⟨xb, by_⟩)).elim
      · exact Or.inr (Or.inr (Or.inr ⟨ax, yb⟩))
  · rcases lt_or_gt_of_ne hay with ay | ya
    · have hb : Between x y b := hbet.mp (Or.inl ⟨xa, ay⟩)
      rcases hb with ⟨_, by_⟩ | ⟨yb, bx⟩
      · exact Or.inr (Or.inr (Or.inl ⟨xa, by_⟩))
      · exact (hxy.trans (yb.trans bx)).false.elim
    · exact Or.inr (Or.inl ya)

private theorem not_alternates_of_between_nat {a b x y : Nat}
    (h : ((a < x ∧ x < b) ∨ (b < x ∧ x < a)) ↔ ((a < y ∧ y < b) ∨ (b < y ∧ y < a))) :
    ¬ Alternates a b x y := by
  unfold Alternates
  intro alt
  by_cases ab : a ≤ b <;> by_cases xy : x ≤ y <;>
    simp only [Nat.min_def, Nat.max_def, ab, xy, ↓reduceIte] at alt
  · rcases alt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := h.mp (Or.inl ⟨h1, h2⟩); omega
    · have := h.mpr (Or.inl ⟨h2, h3⟩); omega
  · rcases alt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := h.mpr (Or.inl ⟨h1, h2⟩); omega
    · have := h.mp (Or.inl ⟨h2, h3⟩); omega
  · rcases alt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := h.mp (Or.inr ⟨h1, h2⟩); omega
    · have := h.mpr (Or.inr ⟨h2, h3⟩); omega
  · rcases alt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := h.mpr (Or.inr ⟨h1, h2⟩); omega
    · have := h.mp (Or.inr ⟨h2, h3⟩); omega

/-- The outgoing pages of a completed book follow `PageSteps`. -/
theorem Complete.pageSteps (c : Complete B F) : PageSteps (fun g => (F g).page) := by
  intro i
  rcases c.step i with ⟨r, hr, sh⟩ | ⟨a, b, pair, t⟩
  · have hray := switchWalls_of_toRay hr
    rw [hray, Bool.xor_true]
    have hpage := sh.page
    unfold leftTunnelColumn rightTunnelColumn at hpage
    cases dir : goingRight w i.val
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at hpage
      dsimp only
      rw [hpage, Bool.not_not]
    · simpa [dir] using hpage
  · rcases pair with ⟨he, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
    · rw [he]
      simpa [Junction.switchWalls] using t.page
    · rw [hw]
      simpa [Junction.switchWalls] using t.page.symm

/-- Every step link of a completed book is drawn on the junction's geometric page. -/
theorem Complete.drawn_link (c : Complete B F) (i : Fin w.length) (d : Bool) :
    Drawn (B.link (geometricPage w (fun g => (F g).page) i))
      ((F i.castSucc).tip d) ((F i.succ).tip (d ^^ (w.get i).switchWalls)) := by
  rcases c.step i with ⟨r, hr, sh⟩ | ⟨a, b, pair, t⟩
  · have hray := switchWalls_of_toRay hr
    rw [ray_page c.pageSteps i hray, hray, Bool.xor_true]
    cases dir : goingRight w i.val
    · have hlink := Drawn.symm (sh.links (!d))
      simpa [leftTunnelColumn, rightTunnelColumn, dir] using hlink
    · simpa [leftTunnelColumn, rightTunnelColumn, dir] using sh.links d
  · rcases pair with ⟨he, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
    · rw [he]
      simpa [Junction.switchWalls, geometricPage] using t.links d
    · rw [hw]
      have hpage : geometricPage w (fun g => (F g).page) i =
          if goingRight w i.val then (F i.succ).page else !(F i.succ).page := by
        unfold geometricPage
        dsimp only
        rw [t.page]
      rw [hpage]
      simpa [Junction.switchWalls] using Drawn.symm (t.links d)

/-- Compress a completed sweep book into a `TunnelWallOrder` whose first seam sign
is `(F 0).page`. -/
def Complete.wallOrder (c : Complete B F) : TunnelWallOrder (F 0).page w.get where
  wallRank := compress (fun x : Bool × Column w => (F x.2).tip x.1)
  distinct := compress_injective c.inj
  ordered g := (compress_lt_iff c.inj (false, g) (true, g)).mpr (F g).ord
  laminar {i j} ne := by
    let q : Bool × Column w → ℚ := fun x => (F x.2).tip x.1
    have qne : ∀ a b : Bool, q (a, i) ≠ q (b, j) := fun a b h =>
      ne (congrArg Prod.snd (c.inj h))
    have hbet : Between (F j).lo (F j).hi (F i).lo ↔ Between (F j).lo (F j).hi (F i).hi :=
      B.seams (c.seam i) (c.seam j)
    rcases laminar_of_between_rat (F j).ord
        (qne false false) (qne false true) (qne true false) (qne true true) hbet with
      h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((compress_lt_iff c.inj (true, i) (false, j)).mpr h)
    · exact Or.inr (Or.inl ((compress_lt_iff c.inj (true, j) (false, i)).mpr h))
    · exact Or.inr (Or.inr (Or.inl
        ⟨(compress_lt_iff c.inj (false, j) (false, i)).mpr h1,
         (compress_lt_iff c.inj (true, i) (true, j)).mpr h2⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨(compress_lt_iff c.inj (false, i) (false, j)).mpr h1,
         (compress_lt_iff c.inj (true, j) (true, i)).mpr h2⟩))
  step i := by
    rcases c.step i with ⟨r, hr, sh⟩ | ⟨a, b, pair, t⟩
    · have hray := switchWalls_of_toRay hr
      apply RayStationStack.step_of_ray_order (F 0).page hray
      have hside := sh.side
      have hs : highSide (F (leftTunnelColumn w i)).page r =
          RayStationStack.leftBelow (F 0).page w i := by
        rw [ray_side c.pageSteps hr]
        simp [RayStationStack.leftBelow]
      rw [hs] at hside
      cases hb : RayStationStack.leftBelow (F 0).page w i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hside ⊢
        exact (compress_lt_iff c.inj (true, rightTunnelColumn w i) (false, leftTunnelColumn w i)).mpr hside
      · simp only [hb, ↓reduceIte] at hside ⊢
        exact (compress_lt_iff c.inj (true, leftTunnelColumn w i) (false, rightTunnelColumn w i)).mpr hside
    · rcases pair with ⟨he, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
      · rw [he]
        exact ⟨(compress_lt_iff c.inj (false, i.castSucc) (false, i.succ)).mpr t.inner.1,
          (compress_lt_iff c.inj (true, i.succ) (true, i.castSucc)).mpr t.inner.2⟩
      · rw [hw]
        exact ⟨(compress_lt_iff c.inj (false, i.succ) (false, i.castSucc)).mpr t.inner.1,
          (compress_lt_iff c.inj (true, i.castSucc) (true, i.succ)).mpr t.inner.2⟩
  links j k _ parity a b := by
    have hpage : geometricPage w (fun g => (F g).page) j =
        geometricPage w (fun g => (F g).page) k := by
      rw [page_index c.pageSteps j, page_index c.pageSteps k, parity]
    have hj := c.drawn_link j a
    have hk := c.drawn_link k b
    rw [← hpage] at hk
    have hbet := (B.links _).drawn_between hj hk
    apply not_alternates_of_between_nat
    simpa only [Between, compress_lt_iff c.inj] using hbet

/-- A completed sweep book witnesses flat foldability of the word. -/
theorem Complete.folded (c : Complete B F) :
    FlatFoldable (Assignment.fromJunctions false w.get) := by
  have h : FlatFoldable (Assignment.fromJunctions (F 0).page w.get) :=
    (flatFoldable_iff_tunnelWallOrder (F 0).page w.get).mpr ⟨c.wallOrder⟩
  exact (flatFoldable_iff_word _ w.get (Assignment.fromJunctions_decode (F 0).page w.get)).mp h

/-- Compression preserves the direction of strict containment. -/
theorem Complete.inside (c : Complete B F) {a b : Column w} (ab : Inset (F a) (F b)) :
    InsideTunnel (wallInterval c.wallOrder.wallRank a) (wallInterval c.wallOrder.wallRank b) :=
  ⟨(compress_lt_iff c.inj (false, b) (false, a)).mpr ab.1,
   (compress_lt_iff c.inj (true, a) (true, b)).mpr ab.2⟩

end MapFolding.RayDiagram.Sweep.Book
