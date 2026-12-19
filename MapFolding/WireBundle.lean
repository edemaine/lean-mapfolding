import MapFolding.WireColumns

/-! Move wires ending at a splice to the column of the next connector.
The order within the moving group is preserved. At their last old level,
each moving wire must be on the same side as the next connector of every
other wire that can continue across the splice. -/

namespace MapFolding.WireColumns

variable {n : Nat}

namespace Layout

/-- Above a splice, members of a moving group have the horizontal position
of the next connector relative to other wires. Their internal order is the
old column order. -/
def bundleOrder (column : Fin n → Nat) (bundle : Finset (Fin n)) (anchor : Fin n)
    (i j : Fin n) : Prop :=
  if i ∈ bundle then
    if j ∈ bundle then column i < column j else column anchor < column j
  else
    if j ∈ bundle then column i < column anchor else column i < column j

private theorem slot_lt_slot {width a b c d : Nat} (hc : c < width) (hd : d < width) :
    a * width + c < b * width + d ↔ a < b ∨ a = b ∧ c < d := by
  have before {p q u v : Nat} (lt : p < q) (hu : u < width) : p * width + u < q * width + v := by
    calc
      p * width + u < (p + 1) * width := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ q * width := Nat.mul_le_mul_right _ lt
      _ ≤ q * width + v := Nat.le_add_right _ _
  rcases lt_trichotomy a b with lt | eq | gt
  · simp [lt, before (v := d) lt hc]
  · subst b; simp
  · simp [gt.not_gt, gt.ne', (before (v := c) gt hd).not_gt]

/-- Splice at a level where the moving wires end. They continue as a group
beside the next connector, with individually chosen new upper endpoints.
The anchor wire itself is removed from the layout. -/
theorem exists_bundle_splice (layout : Layout (Fin n)) (column : Fin n → Nat)
    (distinct : Function.Injective column) (bundle : Finset (Fin n)) (anchor : Fin n)
    (notMember : anchor ∉ bundle) (cut : Nat) (tops : Fin n → Nat)
    (ends : ∀ i ∈ bundle, layout.high i = cut) (longer : ∀ i ∈ bundle, cut ≤ tops i)
    (compatible : ∀ i ∈ bundle, ∀ j, j ∉ bundle → j ≠ anchor → layout.Active j cut →
      (column i < column j ↔ column anchor < column j)) :
    ∃ fused : Layout (Fin n),
      (∀ y, ¬ fused.Active anchor y) ∧
      (∀ i, i ≠ anchor → fused.low i = layout.low i) ∧
      (∀ i, i ≠ anchor → fused.high i = if i ∈ bundle then tops i else layout.high i) ∧
      (∀ i y, i ≠ anchor → y ≤ cut → (fused.Active i y ↔ layout.Active i y)) ∧
      ∀ i j y, fused.Active i y → fused.Active j y →
        (fused.x i y < fused.x j y ↔ if y ≤ cut then column i < column j
          else bundleOrder column bundle anchor i j) := by
  let low i := if i = anchor then 1 else layout.low i
  let high i := if i = anchor then 0 else if i ∈ bundle then tops i else layout.high i
  let active i y := low i ≤ y ∧ y ≤ high i
  let width := Finset.univ.sup column + 1
  have bounded (i : Fin n) : column i < width :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  let key i := if i ∈ bundle then column anchor else column i
  let offset i := if i ∈ bundle then column i else 0
  let upper i := key i * width + offset i
  let x i y := if y ≤ cut then column i else upper i
  have inactive (y : Nat) : ¬ active anchor y := by simp [active, low, high]; omega
  have away {i y} (live : active i y) : i ≠ anchor := fun h => inactive y (h ▸ live)
  have boundsOut {i y} (live : active i y) (outside : i ∉ bundle) : layout.Active i y := by
    simpa [active, low, high, Active, away live, outside] using live
  have offsetBound (i : Fin n) : offset i < width := by
    unfold offset
    split
    · exact bounded i
    · dsimp [width]; omega
  have upperOrder {i j : Fin n} (ia : i ≠ anchor) (ja : j ≠ anchor) :
      upper i < upper j ↔ bundleOrder column bundle anchor i j := by
    have iApart : column i ≠ column anchor := fun eq => ia (distinct eq)
    have jApart : column anchor ≠ column j := fun eq => ja (distinct eq.symm)
    rw [show upper i < upper j ↔ key i < key j ∨ key i = key j ∧ offset i < offset j from
      slot_lt_slot (offsetBound i) (offsetBound j)]
    by_cases im : i ∈ bundle <;> by_cases jm : j ∈ bundle <;>
      simp [key, offset, bundleOrder, im, jm, iApart, jApart]
  have upperDistinct {i j : Fin n} (ne : i ≠ j) (ia : i ≠ anchor) (ja : j ≠ anchor) :
      upper i ≠ upper j := by
    have distinctOr (p q : Fin n) (hne : p ≠ q) :
        column p < column q ∨ column q < column p := lt_or_gt_of_ne (fun e => hne (distinct e))
    suffices h : bundleOrder column bundle anchor i j ∨ bundleOrder column bundle anchor j i by
      rw [← upperOrder ia ja, ← upperOrder ja ia] at h
      exact h.elim (fun lt => lt.ne) (fun gt => gt.ne')
    by_cases im : i ∈ bundle <;> by_cases jm : j ∈ bundle
    · simpa [bundleOrder, im, jm] using distinctOr i j ne
    · simpa [bundleOrder, im, jm] using distinctOr anchor j ja.symm
    · simpa [bundleOrder, im, jm] using distinctOr i anchor ia
    · simpa [bundleOrder, im, jm] using distinctOr i j ne
  have crosses {i j y z} (below : y ≤ cut) (above : cut < z) (iy : active i y) (iz : active i z)
      (jy : active j y) (jz : active j z) : column i < column j ↔ bundleOrder column bundle anchor i j := by
    have atCut {k : Fin n} (out : k ∉ bundle) (ky : active k y) (kz : active k z) :
        layout.Active k cut :=
      ⟨(boundsOut ky out).1.trans below, above.le.trans (boundsOut kz out).2⟩
    by_cases im : i ∈ bundle <;> by_cases jm : j ∈ bundle
    · simp [bundleOrder, im, jm]
    · simpa [bundleOrder, im, jm] using compatible i im j jm (away jy) (atCut jm jy jz)
    · have h := compatible j jm i im (away iy) (atCut im iy iz)
      have apart : column i ≠ column j := fun eq => im ((distinct eq).symm ▸ jm)
      have other : column i ≠ column anchor := fun eq => away iy (distinct eq)
      simp only [bundleOrder, im, jm, ↓reduceIte]
      omega
    · simp [bundleOrder, im, jm]
  let fused : Layout (Fin n) :=
    { low := low
      high := high
      x := x
      distinct := by
        intro i j y ne il ih jl jh
        change x i y ≠ x j y
        by_cases below : y ≤ cut
        · simpa [x, below] using fun eq => ne (distinct eq)
        · simpa [x, below] using upperDistinct ne (away ⟨il, ih⟩) (away ⟨jl, jh⟩)
      consistent := by
        intro i j y z il ih jl jh il' ih' jl' jh' lt
        change x i y < x j y at lt
        change x i z < x j z
        by_cases belowY : y ≤ cut <;> by_cases belowZ : z ≤ cut
        · simpa only [x, belowY, belowZ, ↓reduceIte] using lt
        · simp only [x, belowY, belowZ, ↓reduceIte] at lt ⊢
          exact (upperOrder (away ⟨il, ih⟩) (away ⟨jl, jh⟩)).mpr
            ((crosses belowY (Nat.lt_of_not_ge belowZ) ⟨il, ih⟩ ⟨il', ih'⟩ ⟨jl, jh⟩ ⟨jl', jh'⟩).mp lt)
        · simp only [x, belowY, belowZ, ↓reduceIte] at lt ⊢
          exact (crosses belowZ (Nat.lt_of_not_ge belowY) ⟨il', ih'⟩ ⟨il, ih⟩ ⟨jl', jh'⟩ ⟨jl, jh⟩).mpr
            ((upperOrder (away ⟨il, ih⟩) (away ⟨jl, jh⟩)).mp lt)
        · simpa only [x, belowY, belowZ, ↓reduceIte] using lt }
  refine ⟨fused, inactive, fun i ne => by simp [fused, low, ne],
    fun i ne => by simp [fused, high, ne], ?_, ?_⟩
  · intro i y ne below
    change active i y ↔ layout.Active i y
    by_cases member : i ∈ bundle
    · have old := ends i member
      have new := below.trans (longer i member)
      simp [active, low, high, ne, member, Active, old, below, new]
    · simp [active, low, high, ne, member, Active]
  · intro i j y hi hj
    change x i y < x j y ↔ _
    by_cases below : y ≤ cut
    · simp [x, below]
    · simpa [x, below] using upperOrder (away hi) (away hj)

/-- The order above two splices. Both groups occupy a single interval
beside the final anchor. Among the moving wires, the order at the second
splice is inherited from the first splice. -/
def twoBundleOrder (column : Fin n → Nat) (first arrivals : Finset (Fin n))
    (b c i j : Fin n) : Prop :=
  if i ∈ first ∪ arrivals then
    if j ∈ first ∪ arrivals then bundleOrder column first b i j else column c < column j
  else
    if j ∈ first ∪ arrivals then column i < column c else column i < column j

/-- Carry the first group into the second splice, where another group
joins it. At each splice the continuing wires must see the entire moving
group and the next connector on the same side. -/
theorem exists_two_bundle_splices (layout : Layout (Fin n)) (column : Fin n → Nat)
    (distinct : Function.Injective column) (first arrivals : Finset (Fin n)) (b c : Fin n)
    (bc : b ≠ c) (bFirst : b ∉ first) (cFirst : c ∉ first) (bArrival : b ∉ arrivals) (cArrival : c ∉ arrivals)
    (separate : Disjoint first arrivals) (lo hi : Nat) (levels : lo < hi)
    (startsFirst : ∀ i ∈ first, layout.low i ≤ lo)
    (startsArrival : ∀ i ∈ arrivals, layout.low i ≤ hi)
    (endsFirst : ∀ i ∈ first, layout.high i = lo)
    (endsArrival : ∀ i ∈ arrivals, layout.high i = hi)
    (cActive : layout.Active c hi)
    (firstClear : ∀ i ∈ first, ∀ j, j ∉ first → j ≠ b → layout.Active j lo →
      (column i < column j ↔ column b < column j))
    (secondClear : ∀ i, i = b ∨ i ∈ arrivals → ∀ j, j ∉ first → j ∉ arrivals → j ≠ b → j ≠ c →
      layout.Active j hi → (column i < column j ↔ column c < column j)) :
    ∃ fused : Layout (Fin n),
      (∀ y, ¬ fused.Active b y ∧ ¬ fused.Active c y) ∧
      (∀ i, i ≠ b → i ≠ c → fused.low i = layout.low i) ∧
      (∀ i, i ≠ b → i ≠ c →
        fused.high i = if i ∈ first ∪ arrivals then layout.high c else layout.high i) ∧
      ∀ i j y, fused.Active i y → fused.Active j y →
        (fused.x i y < fused.x j y ↔ if y ≤ lo then column i < column j
          else if y ≤ hi then bundleOrder column first b i j else twoBundleOrder column first arrivals b c i j) := by
  obtain ⟨mid, offB, midLow, midHigh, _, midOrder⟩ :=
    layout.exists_bundle_splice column distinct first b bFirst lo (fun _ => hi)
      endsFirst (fun _ _ => levels.le) firstClear
  obtain ⟨ranks, ranksInj, _, order⟩ := mid.exists_fixed_columns
  let group := first ∪ arrivals
  have offB' : b ∉ group := by simp [group, bFirst, bArrival]
  have offC' : c ∉ group := by simp [group, cFirst, cArrival]
  have midOther (i : Fin n) (ib : i ≠ b) (outside : i ∉ first) :
      mid.high i = layout.high i := by simp [midHigh i ib, outside]
  have midC : mid.Active c hi := by simpa [Active, midLow c bc.symm, midOther c bc.symm cFirst] using cActive
  have groupMid {i : Fin n} (member : i ∈ group) : mid.Active i hi := by
    have ib : i ≠ b := fun eq => offB' (eq ▸ member)
    rcases Finset.mem_union.mp member with f | a
    · exact ⟨midLow i ib ▸ (startsFirst i f).trans levels.le, by simp [midHigh i ib, f]⟩
    · have no : i ∉ first := fun h => Finset.disjoint_left.mp separate h a
      exact ⟨midLow i ib ▸ startsArrival i a, by simp [midOther i ib no, endsArrival i a]⟩
  have ends (i : Fin n) (member : i ∈ group) : mid.high i = hi := by
    have ib : i ≠ b := fun eq => offB' (eq ▸ member)
    rcases Finset.mem_union.mp member with f | a
    · simp [midHigh i ib, f]
    · rw [midOther i ib (fun h => Finset.disjoint_left.mp separate h a), endsArrival i a]
  have compatible (i : Fin n) (im : i ∈ group) (j : Fin n) (jm : j ∉ group) (jc : j ≠ c)
      (atJ : mid.Active j hi) : ranks i < ranks j ↔ ranks c < ranks j := by
    have jb : j ≠ b := fun eq => offB hi (eq ▸ atJ)
    have jf : j ∉ first := fun h => jm (Finset.mem_union_left _ h)
    have ja : j ∉ arrivals := fun h => jm (Finset.mem_union_right _ h)
    have oldJ : layout.Active j hi := by simpa [Active, midLow j jb, midOther j jb jf] using atJ
    rw [order i j _ (groupMid im) atJ, order c j _ midC atJ,
      midOrder i j _ (groupMid im) atJ, midOrder c j _ midC atJ]
    have above : ¬ hi ≤ lo := levels.not_ge
    rcases Finset.mem_union.mp im with f | a
    · simpa [above, bundleOrder, f, jf, cFirst] using secondClear b (Or.inl rfl) j jf ja jb jc oldJ
    · have no : i ∉ first := fun h => Finset.disjoint_left.mp separate h a
      simpa [above, bundleOrder, no, jf, cFirst] using secondClear i (Or.inr a) j jf ja jb jc oldJ
  have midCap : mid.high c = layout.high c := midOther c bc.symm cFirst
  obtain ⟨fused, offC, fusedLow, fusedHigh, atOrBelow, fusedOrder⟩ :=
    mid.exists_bundle_splice ranks ranksInj group c offC' hi (fun _ => layout.high c)
      ends (fun _ _ => cActive.2) compatible
  have offBLast (y : Nat) : ¬ fused.Active b y := by
    intro live
    apply offB y
    simpa [Active, fusedLow b bc, fusedHigh b bc, offB', midLow, midHigh] using live
  refine ⟨fused, fun y => ⟨offBLast y, offC y⟩,
    fun i ib ic => (fusedLow i ic).trans (midLow i ib), ?_, ?_⟩
  · intro i ib ic
    rw [fusedHigh _ ic]
    change (if i ∈ group then layout.high c else mid.high i) = _
    by_cases h : i ∈ group
    · simp [group, h]
    · have notFirst : i ∉ first := fun f => h (Finset.mem_union_left _ f)
      simp [h, midOther i ib notFirst, ← show group = first ∪ arrivals from rfl]
  · intro i j y liveI liveJ
    have ib : i ≠ b := fun eq => offBLast y (eq ▸ liveI)
    have ic : i ≠ c := fun eq => offC y (eq ▸ liveI)
    have jb : j ≠ b := fun eq => offBLast y (eq ▸ liveJ)
    have jc : j ≠ c := fun eq => offC y (eq ▸ liveJ)
    rw [fusedOrder i j y liveI liveJ]
    by_cases below : y ≤ hi
    · have midI := (atOrBelow i y ic below).mp liveI
      have midJ := (atOrBelow j y jc below).mp liveJ
      rw [ite_eq_left below, order i j y midI midJ, midOrder i j y midI midJ]
      simp [below]
    · have above : hi < y := Nat.lt_of_not_ge below
      have aboveLo : ¬ y ≤ lo := (levels.trans above).not_ge
      rw [ite_eq_right below, ite_eq_right aboveLo, ite_eq_right below]
      have outside {k : Fin n} (kc : k ≠ c) (live : fused.Active k y) (out : k ∉ group) :
          mid.Active k y := by
        simpa [Active, fusedLow k kc, fusedHigh k kc, out] using live
      have fromC {k : Fin n} (kc : k ≠ c) (live : fused.Active k y) (member : k ∈ group) :
          mid.Active c y := by
        have reaches : y ≤ layout.high c := by
          simpa [fusedHigh k kc, member] using live.2
        exact ⟨midLow c bc.symm ▸ cActive.1.trans above.le, midCap ▸ reaches⟩
      change bundleOrder ranks group c i j ↔ twoBundleOrder column first arrivals b c i j
      by_cases im : i ∈ group <;> by_cases jm : j ∈ group
      · have h := (order i j hi (groupMid im) (groupMid jm)).trans
          (midOrder i j hi (groupMid im) (groupMid jm))
        simpa only [bundleOrder, twoBundleOrder, ← show group = first ∪ arrivals from rfl,
          im, jm, ↓reduceIte, levels.not_ge] using h
      · have atC := fromC ic liveI im
        have atJ := outside jc liveJ jm
        have jf : j ∉ first := fun h => jm (Finset.mem_union_left _ h)
        have h := (order c j y atC atJ).trans (midOrder c j y atC atJ)
        simpa only [bundleOrder, twoBundleOrder, ← show group = first ∪ arrivals from rfl,
          im, jm, ↓reduceIte, aboveLo, cFirst, jf] using h
      · have atI := outside ic liveI im
        have atC := fromC jc liveJ jm
        have iFirst : i ∉ first := fun h => im (Finset.mem_union_left _ h)
        have h := (order i c y atI atC).trans (midOrder i c y atI atC)
        simpa only [bundleOrder, twoBundleOrder, ← show group = first ∪ arrivals from rfl,
          im, jm, ↓reduceIte, aboveLo, cFirst, iFirst] using h
      · have atI := outside ic liveI im
        have atJ := outside jc liveJ jm
        have iFirst : i ∉ first := fun h => im (Finset.mem_union_left _ h)
        have jFirst : j ∉ first := fun h => jm (Finset.mem_union_left _ h)
        have h := (order i j y atI atJ).trans (midOrder i j y atI atJ)
        simpa only [bundleOrder, twoBundleOrder, ← show group = first ∪ arrivals from rfl,
          im, jm, ↓reduceIte, aboveLo, iFirst, jFirst] using h

end Layout
end MapFolding.WireColumns
