import MapFolding.ExteriorRayGeometry

/-! The two intervals of a terminal exterior separated by one ray. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity StackAssembly TunnelInsertion TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- Two exterior blocks joined by one ray, with the ceilings in the
block next to the interior. -/
structure ExteriorRayPartition (exterior : Finset (Gap w))
    (inner outer : Gap w) where
  near : Finset (Gap w)
  far : Finset (Gap w)
  ray : Fin w.length
  nearPort : Gap w
  farPort : Gap w
  nearMem : nearPort ∈ near
  farMem : farPort ∈ far
  innerMem : inner ∈ near
  portDifferent : nearPort ≠ inner
  outerAbsent : outer ∉ near ∪ far
  apart : Disjoint near far
  partition : insert outer near ∪ far = exterior
  rayKind : (w.get ray).switchWalls = true
  ports : (ray.castSucc = nearPort ∧ ray.succ = farPort) ∨
    (ray.castSucc = farPort ∧ ray.succ = nearPort)
  classify : ∀ k, RetainedCut exterior k → k = ray ∨ RetainedCut (insert outer near) k ∨ RetainedCut far k

structure ExteriorRaySplit (x : WordPoint w → Nat) (exterior : Finset (Gap w))
    (inner outer : Gap w) where
  near : Finset (Gap w)
  far : Finset (Gap w)
  ray : Fin w.length
  nearPort : Gap w
  farPort : Gap w
  nearMem : nearPort ∈ near
  farMem : farPort ∈ far
  innerMem : inner ∈ near
  portDifferent : nearPort ≠ inner
  outerAbsent : outer ∉ near ∪ far
  apart : Disjoint near far
  partition : insert outer near ∪ far = exterior
  rayKind : (w.get ray).switchWalls = true
  ports : (ray.castSucc = nearPort ∧ ray.succ = farPort) ∨
    (ray.castSucc = farPort ∧ ray.succ = nearPort)
  retainedNear : ∀ k, RetainedCut (insert outer near) k → RetainedCut near k
  classify : ∀ k, RetainedCut exterior k → k = ray ∨ RetainedCut near k ∨ RetainedCut far k
  nearRetained : ∀ k : Fin w.length, RetainedCut near k →
    (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) ∧ k ≠ ray ∧
      (if inner.val ≤ ray.val then k < ray else ray < k)
  nearIndices : ∀ p : Gap w, p ∈ near ↔
    if inner.val ≤ ray.val then inner.val ≤ p.val ∧ p.val ≤ ray.val else ray.val < p.val ∧ p.val ≤ inner.val
  farIndices : ∀ p : Gap w, p ∈ far ↔ if inner.val ≤ ray.val then ray.val < p.val else p.val ≤ ray.val
  farRetained : ∀ k : Fin w.length, RetainedCut far k →
    (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) ∧ k ≠ ray
  nearPhase : (∀ k, RetainedCut near k → (w.get k).switchWalls = false) →
    ∀ p ∈ near, rightEndParity w p = rightEndParity w nearPort
  farPhase : (∀ k, RetainedCut far k → (w.get k).switchWalls = false) →
    ∀ p ∈ far, rightEndParity w p = rightEndParity w farPort
  farSide : ∀ p ∈ far, OnRaySide x (x (markerPoint ray))
    (if inner.val ≤ ray.val then goingRight w ray.val else !goingRight w ray.val) p
  separated : ∀ {p q : Gap w}, p ∈ near → p ≠ inner → q ∈ far → ¬ GapOverlap x p q
  nearClear : ∀ {k}, RetainedCut near k →
    (gapLeft w nearPort = markerPoint ray → x (markerPoint ray) ≤ x (markerPoint k)) ∧
    (gapRight w nearPort = markerPoint ray → x (markerPoint k) ≤ x (markerPoint ray))
  farClear : ∀ {k}, RetainedCut far k →
    (gapLeft w farPort = markerPoint ray → x (markerPoint ray) ≤ x (markerPoint k)) ∧
    (gapRight w farPort = markerPoint ray → x (markerPoint k) ≤ x (markerPoint ray))

def ExteriorRaySplit.toExteriorRayPartition {exterior : Finset (Gap w)} {inner outer : Gap w}
    (split : ExteriorRaySplit x exterior inner outer) : ExteriorRayPartition (w := w) exterior inner outer where
  near := split.near
  far := split.far
  ray := split.ray
  nearPort := split.nearPort
  farPort := split.farPort
  nearMem := split.nearMem
  farMem := split.farMem
  innerMem := split.innerMem
  portDifferent := split.portDifferent
  outerAbsent := split.outerAbsent
  apart := split.apart
  partition := split.partition
  rayKind := split.rayKind
  ports := split.ports
  classify k kept := (split.classify k kept).imp_right (Or.imp_left (fun nk =>
    ⟨Finset.mem_insert_of_mem nk.1, Finset.mem_insert_of_mem nk.2⟩))

private theorem in_phase {columns : Finset (Gap w)} {p q : Gap w}
    (interval : ∀ {a b c : Gap w}, a ∈ columns → c ∈ columns → a ≤ b → b ≤ c → b ∈ columns)
    (turns : ∀ k, RetainedCut columns k → (w.get k).switchWalls = false)
    (hp : p ∈ columns) (hq : q ∈ columns) :
    rightEndParity w p = rightEndParity w q := by
  have along {a c : Gap w} (ha : a ∈ columns) (hc : c ∈ columns) (le : a ≤ c) :=
    phase_of_turn_interval le (fun k lo hi => turns k
      ⟨interval ha hc lo (k.castSucc_le_succ.trans hi), interval ha hc (lo.trans k.castSucc_le_succ) hi⟩)
  exact (le_total p q).elim (along hp hq) (fun le => (along hq hp le).symm)

private theorem side_in_interval {columns : Finset (Gap w)} (order : WordDrawingOrder x h)
    {j : Fin w.length}
    (interval : ∀ {a b c : Gap w}, a ∈ columns → c ∈ columns → a ≤ b → b ≤ c → b ∈ columns)
    (distinct : ∀ k, RetainedCut columns k → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ a ∈ columns, ¬ InGap x (markerPoint j) a)
    {p q : Gap w} (hp : p ∈ columns) (hq : q ∈ columns) {right : Bool}
    (side : OnRaySide x (x (markerPoint j)) right p) :
    OnRaySide x (x (markerPoint j)) right q := by
  have along {a c : Gap w} (ha : a ∈ columns) (hc : c ∈ columns) (le : a ≤ c) :=
    onRaySide_iff_of_interval order le right
      (fun m lo hi => noThrough m (interval ha hc lo hi))
      (fun k lo hi => distinct k
        ⟨interval ha hc lo (k.castSucc_le_succ.trans hi), interval ha hc (lo.trans k.castSucc_le_succ) hi⟩)
  exact (le_total p q).elim (fun le => (along hp hq le).mp side) (fun le => (along hq hp le).mpr side)

theorem clear_of_side {j k : Fin w.length} {p q : Gap w} {right : Bool}
    (order : WordDrawingOrder x h) (incident : GapIncident q k)
    (portSide : OnRaySide x (x (markerPoint j)) right p)
    (gapSide : OnRaySide x (x (markerPoint j)) right q) :
    (gapLeft w p = markerPoint j → x (markerPoint j) ≤ x (markerPoint k)) ∧
    (gapRight w p = markerPoint j → x (markerPoint k) ≤ x (markerPoint j)) := by
  have atEnds := portSide.direction_at_port order
  have marker := gapSide.at_incident order incident
  exact ⟨fun eq => by simpa only [atEnds.1 eq, ↓reduceIte] using marker,
    fun eq => by simpa only [atEnds.2 eq, Bool.false_eq_true, ↓reduceIte] using marker⟩

theorem exists_exterior_ray_split_at {a b inner outer : Gap w}
    (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (before : a.val + 1 < b.val)
    (ports : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (terminal : outer.val = 0 ∨ outer.val = w.length) {j : Fin w.length}
    (whereJ : j.val < min outer.val inner.val ∨ max outer.val inner.val ≤ j.val)
    (ray : (w.get j).switchWalls = true) (noIncident : ¬ GapIncident inner j)
    (uniqueX : ∀ k : Fin w.length, (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) →
      k ≠ j → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ p : Gap w, (p.val < min outer.val inner.val ∨ max outer.val inner.val < p.val) →
      ¬ InGap x (markerPoint j) p) :
    ∃ split : ExteriorRaySplit x (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)) inner outer, split.ray = j := by
  classical
  let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) (!goingRight w a.val)
  have outside (p : Gap w) : p ∈ exterior ↔ p.val ≤ a.val ∨ b.val ≤ p.val := by
    have other : (!goingRight w a.val) ≠ goingRight w a.val := by cases goingRight w a.val <;> decide
    rw [DiagramCut.mem_pieceColumns, cut.doubled_hasGap_iff order (Nat.lt_of_succ_lt before),
      ite_eq_right other]
  have ends : min outer.val inner.val = a.val ∧ max outer.val inner.val = b.val := by
    rcases ports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨min_eq_right (by omega), max_eq_left (by omega)⟩
    · exact ⟨min_eq_left (by omega), max_eq_right (by omega)⟩
  rw [ends.1, ends.2] at whereJ noThrough
  let kept := exterior.erase outer
  let after := decide (inner.val ≤ j.val)
  have keptIff (p : Gap w) :
      p ∈ kept ↔ if after then inner.val ≤ p.val else p.val ≤ inner.val := by
    have boundB := b.isLt
    have boundP := p.isLt
    have boundJ := j.isLt
    change p ∈ exterior.erase outer ↔ _
    have diff : p ≠ outer ↔ p.val ≠ outer.val := Fin.val_injective.ne_iff.symm
    rw [Finset.mem_erase, outside, diff]
    rcases ports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have last := terminal.resolve_left (by omega)
      have jBefore : ¬ inner.val ≤ j.val := by omega
      simp only [after, jBefore, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have start := terminal.resolve_right (by omega)
      have jAfter : inner.val ≤ j.val := by omega
      simp only [after, jAfter, decide_true, ↓reduceIte]
      omega
  have onlyPrivate {p : Gap w} (mem : p ∈ kept) (ne : p ≠ inner) :
      p.val < a.val ∨ b.val < p.val := by
    have ⟨po, pm⟩ := Finset.mem_erase.mp mem
    have atP := (outside p).mp pm
    have outVal := Fin.val_injective.ne po
    have inVal := Fin.val_injective.ne ne
    rcases ports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have retainedKept {k : Fin w.length} (mem : RetainedCut exterior k) : RetainedCut kept k := by
    have first := (outside _).mp mem.1
    have second := (outside _).mp mem.2
    change k.val ≤ a.val ∨ b.val ≤ k.val at first
    change k.val + 1 ≤ a.val ∨ b.val ≤ k.val + 1 at second
    have kBound := k.isLt
    have bBound := b.isLt
    refine ⟨Finset.mem_erase.mpr ⟨?_, mem.1⟩, Finset.mem_erase.mpr ⟨?_, mem.2⟩⟩
    all_goals
      intro eq
      have atOuter := congrArg Fin.val eq
      simp only [Fin.val_castSucc, Fin.val_succ] at atOuter
      rcases ports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have outsideCut {k : Fin w.length} (mem : RetainedCut kept k) :
      k.val < a.val ∨ b.val ≤ k.val := by
    have first := (outside _).mp (Finset.mem_erase.mp mem.1).2
    have second := (outside _).mp (Finset.mem_erase.mp mem.2).2
    change k.val ≤ a.val ∨ b.val ≤ k.val at first
    change k.val + 1 ≤ a.val ∨ b.val ≤ k.val + 1 at second
    omega
  let near := kept.filter (fun p => (decide (p.val ≤ j.val)) = after)
  let far := kept.filter (fun p => (decide (p.val ≤ j.val)) ≠ after)
  let nearPort := if after then j.castSucc else j.succ
  let farPort := if after then j.succ else j.castSucc
  have nearIff (p : Gap w) : p ∈ near ↔
      if after then inner.val ≤ p.val ∧ p.val ≤ j.val else j.val < p.val ∧ p.val ≤ inner.val := by
    rw [Finset.mem_filter, keptIff]
    cases after <;> simp [and_comm]
  have farIff (p : Gap w) : p ∈ far ↔
      if after then j.val < p.val else p.val ≤ j.val := by
    rw [Finset.mem_filter, keptIff]
    have index : after = true ↔ inner.val ≤ j.val := decide_eq_true_iff
    cases hs : after <;> simp [hs] at index ⊢ <;> omega
  have inNear : inner ∈ near := by
    rw [nearIff]
    have index : after = true ↔ inner.val ≤ j.val := decide_eq_true_iff
    cases hs : after <;> simp_all
  have memNearPort : nearPort ∈ near := by
    rw [nearIff]
    have index : after = true ↔ inner.val ≤ j.val := decide_eq_true_iff
    cases hs : after <;> simp only [nearPort, hs, Bool.false_eq_true, ↓reduceIte,
      Fin.val_castSucc, Fin.val_succ, false_iff, true_iff] at index ⊢ <;> omega
  have memFarPort : farPort ∈ far := by
    rw [farIff]
    cases hs : after <;> simp [farPort, hs]
  have nearNotInner : nearPort ≠ inner := fun same => noIncident (by
    cases hs : after
    · exact Or.inr (by simpa [nearPort, hs] using same.symm)
    · exact Or.inl (by simpa [nearPort, hs] using same.symm))
  have apart : Disjoint near far := Finset.disjoint_left.mpr (fun _ np fp =>
    (Finset.mem_filter.mp fp).2 (Finset.mem_filter.mp np).2)
  have partition : insert outer near ∪ far = exterior := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, near, far, kept]
    have outerMem := (outside outer).mpr (ports.elim (fun pair => Or.inr (by rw [pair.2]))
      (fun pair => Or.inl (by rw [pair.2])))
    by_cases hp : p = outer
    · subst p
      exact iff_of_true (Or.inl (Or.inl rfl)) outerMem
    · simp only [hp, false_or]
      tauto
  have splitCuts {k : Fin w.length} (mem : RetainedCut exterior k) :
      k = j ∨ RetainedCut near k ∨ RetainedCut far k := by
    rcases eq_or_ne k j with rfl | ne
    · exact Or.inl rfl
    have notIndex := Fin.val_injective.ne ne
    obtain ⟨atL, atR⟩ := retainedKept mem
    have left := (keptIff _).mp atL
    have right := (keptIff _).mp atR
    change k.val ≠ j.val at notIndex
    refine Or.inr ?_
    simp only [RetainedCut, nearIff, farIff, Fin.val_castSucc, Fin.val_succ]
    cases hs : after <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at left right ⊢ <;> omega
  have nearConvex {p q r : Gap w} (hp : p ∈ near) (hr : r ∈ near) (lo : p ≤ q) (hi : q ≤ r) : q ∈ near := by
    rw [nearIff] at hp hr ⊢
    change p.val ≤ q.val at lo
    change q.val ≤ r.val at hi
    cases hs : after <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp hr ⊢ <;> omega
  have farConvex {p q r : Gap w} (hp : p ∈ far) (hr : r ∈ far) (lo : p ≤ q) (hi : q ≤ r) : q ∈ far := by
    rw [farIff] at hp hr ⊢
    change p.val ≤ q.val at lo
    change q.val ≤ r.val at hi
    cases hs : after <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp hr ⊢ <;> omega
  have innerExtreme {p q r : Gap w} (hp : p ∈ near) (hr : r ∈ near) (pNe : p ≠ inner) (rNe : r ≠ inner)
      (lo : p ≤ q) (hi : q ≤ r) : q ≠ inner := by
    rw [nearIff] at hp hr
    have pDiff : p.val ≠ inner.val := fun eq => pNe (Fin.ext eq)
    have rDiff : r.val ≠ inner.val := fun eq => rNe (Fin.ext eq)
    change p.val ≤ q.val at lo
    change q.val ≤ r.val at hi
    intro eq
    rw [eq] at lo hi
    cases hs : after <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp hr <;> omega
  have nearRetained (k : Fin w.length) (mem : RetainedCut near k) :
      (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) ∧ k ≠ j ∧
        (if inner.val ≤ j.val then k < j else j < k) := by
    have atK := outsideCut ⟨(Finset.mem_filter.mp mem.1).1, (Finset.mem_filter.mp mem.2).1⟩
    have separate : (if inner.val ≤ j.val then k < j else j < k) := by
      have lo := (nearIff _).mp mem.1
      have hi := (nearIff _).mp mem.2
      change (if inner.val ≤ j.val then k.val < j.val else j.val < k.val)
      by_cases earlier : inner.val ≤ j.val <;> simp [after, earlier] at lo hi ⊢ <;> omega
    refine ⟨by simpa only [ends.1, ends.2] using atK, ?_, separate⟩
    rintro rfl
    split at separate <;> exact (lt_irrefl _) separate
  have farRetained (k : Fin w.length) (mem : RetainedCut far k) :
      (k.val < min outer.val inner.val ∨ max outer.val inner.val ≤ k.val) ∧ k ≠ j := by
    refine ⟨?_, ?_⟩
    · rw [ends.1, ends.2]
      exact outsideCut ⟨(Finset.mem_filter.mp mem.1).1, (Finset.mem_filter.mp mem.2).1⟩
    rintro rfl
    have no : nearPort ∉ far := Finset.disjoint_left.mp apart memNearPort
    cases hs : after
    · exact no (by simpa [nearPort, hs] using mem.2)
    · exact no (by simpa [nearPort, hs] using mem.1)
  let right := if after then !goingRight w j.val else goingRight w j.val
  have sides : OnRaySide x (x (markerPoint j)) right nearPort ∧
      OnRaySide x (x (markerPoint j)) (!right) farPort := by
    have side := sides_at_exterior_ray (x := x) ray
    cases hs : after
    · simpa [right, nearPort, farPort, hs, and_comm] using side
    · simpa [right, nearPort, farPort, hs] using side
  have nearSide {p : Gap w} (mem : p ∈ near) (ne : p ≠ inner) :
      OnRaySide x (x (markerPoint j)) right p := by
    let privateNear := near.erase inner
    have conv {a b c : Gap w} (ha : a ∈ privateNear) (hc : c ∈ privateNear) (lo : a ≤ b) (hi : b ≤ c) :
        b ∈ privateNear := by
      obtain ⟨an, am⟩ := Finset.mem_erase.mp ha
      obtain ⟨cn, cm⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_erase.mpr ⟨innerExtreme am cm an cn lo hi, nearConvex am cm lo hi⟩
    exact side_in_interval order (fun {_ _ _} => conv)
      (fun k kept => by
        have atK := nearRetained k ⟨(Finset.mem_erase.mp kept.1).2, (Finset.mem_erase.mp kept.2).2⟩
        exact uniqueX k atK.1 atK.2.1)
      (fun _ hm => noThrough _ (onlyPrivate (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
        (Finset.mem_erase.mp hm).1))
      (Finset.mem_erase.mpr ⟨nearNotInner, memNearPort⟩) (Finset.mem_erase.mpr ⟨ne, mem⟩) sides.1
  have farSide {p : Gap w} (mem : p ∈ far) : OnRaySide x (x (markerPoint j)) (!right) p :=
    side_in_interval order (fun {_ _ _} => farConvex)
      (fun k kept => uniqueX k (farRetained k kept).1 (farRetained k kept).2)
      (fun _ hm => noThrough _ (onlyPrivate (Finset.mem_filter.mp hm).1
        (fun eq => Finset.disjoint_left.mp apart inNear (eq ▸ hm)))) memFarPort mem sides.2
  refine ⟨{
    near := near
    far := far
    ray := j
    nearPort := nearPort
    farPort := farPort
    nearMem := memNearPort
    farMem := memFarPort
    innerMem := inNear
    portDifferent := nearNotInner
    outerAbsent := fun hm => (Finset.mem_erase.mp ((Finset.mem_union.mp hm).elim
      (fun hn => (Finset.mem_filter.mp hn).1) (fun hf => (Finset.mem_filter.mp hf).1))).1 rfl
    apart := apart
    partition := partition
    rayKind := ray
    ports := by cases hs : after <;> simp [nearPort, farPort, hs]
    retainedNear := ?_
    classify := fun _ => splitCuts
    nearRetained := nearRetained
    nearIndices := fun p => by simpa only [after, decide_eq_true_iff] using nearIff p
    farIndices := fun p => by simpa only [after, decide_eq_true_iff] using farIff p
    farRetained := farRetained
    nearPhase := fun turns _ pm => in_phase (fun {_ _ _} => nearConvex) turns pm memNearPort
    farPhase := fun turns _ pm => in_phase (fun {_ _ _} => farConvex) turns pm memFarPort
    farSide := fun p pm => by
      have directions : (!right) = (if inner.val ≤ j.val then goingRight w j.val else !goingRight w j.val) := by
        by_cases h : inner.val ≤ j.val <;> simp [right, after, h]
      exact directions ▸ farSide pm
    separated := fun pn ne pf => (nearSide pn ne).no_overlap (farSide pf)
    nearClear := ?_
    farClear := fun hk => clear_of_side order (Or.inl rfl) sides.2 (farSide hk.1)
  }, rfl⟩
  · intro k hk
    have sub : insert outer near ⊆ exterior := fun _ hm => partition ▸ Finset.mem_union.mpr (Or.inl hm)
    obtain ⟨atL, atR⟩ := retainedKept ⟨sub hk.1, sub hk.2⟩
    exact ⟨(Finset.mem_insert.mp hk.1).resolve_left (Finset.mem_erase.mp atL).1,
      (Finset.mem_insert.mp hk.2).resolve_left (Finset.mem_erase.mp atR).1⟩
  · intro k hk
    by_cases atInner : k.castSucc = inner
    · have other : k.succ ≠ inner := fun eq => by
        have cmp := congrArg Fin.val (atInner.trans eq.symm)
        change k.val = k.val + 1 at cmp
        omega
      exact clear_of_side order (Or.inr rfl) sides.1 (nearSide hk.2 other)
    · exact clear_of_side order (Or.inl rfl) sides.1 (nearSide hk.1 atInner)

end MapFolding.ComponentAssembly.TwoCeilingCut
