import MapFolding.CoordinateOrder

/-!
For straightening vertical connectors, a wire is active on a closed
interval of levels. Two wires that are active together have a consistent
left-to-right order. Their common order can be realized by a single
abscissa for each wire. -/

namespace MapFolding.WireColumns

variable {α : Type*}

/-- The wires alive at a height are ordered by the indicated abscissas.
The order of two wires cannot change during their common lifetime. -/
structure Layout (α : Type*) where
  low : α → Nat
  high : α → Nat
  x : α → Nat → Nat
  distinct : ∀ {a b y}, a ≠ b → low a ≤ y → y ≤ high a → low b ≤ y → y ≤ high b → x a y ≠ x b y
  consistent : ∀ {a b y z}, low a ≤ y → y ≤ high a → low b ≤ y → y ≤ high b →
    low a ≤ z → z ≤ high a → low b ≤ z → z ≤ high b → x a y < x b y → x a z < x b z

namespace Layout

variable (layout : Layout α)

def Active (a : α) (y : Nat) : Prop := layout.low a ≤ y ∧ y ≤ layout.high a

def Before (a b : α) : Prop :=
  ∃ y, layout.Active a y ∧ layout.Active b y ∧ layout.x a y < layout.x b y

theorem before_at {a b : α} {y : Nat} (aActive : layout.Active a y) (bActive : layout.Active b y) :
    layout.Before a b ↔ layout.x a y < layout.x b y := by
  constructor
  · rintro ⟨z, aAt, bAt, lt⟩
    exact layout.consistent aAt.1 aAt.2 bAt.1 bAt.2 aActive.1 aActive.2 bActive.1 bActive.2 lt
  · exact fun lt => ⟨y, aActive, bActive, lt⟩

private theorem before_irrefl (a : α) : ¬ layout.Before a a :=
  fun ⟨_, _, _, lt⟩ => Nat.lt_irrefl _ lt

/-- A wire whose lower endpoint is above both its neighbors can be
removed from a directed walk. All three are alive at that endpoint. -/
private theorem skip_at_max_lower {a b c : α}
    (left : layout.Before a b) (right : layout.Before b c)
    (leftLow : layout.low a ≤ layout.low b) (rightLow : layout.low c ≤ layout.low b) :
    layout.Before a c := by
  obtain ⟨y, aAt, bAt, lt⟩ := left
  obtain ⟨z, bAt', cAt, gt⟩ := right
  have aLive : layout.Active a (layout.low b) := ⟨leftLow, bAt.1.trans aAt.2⟩
  have bLive : layout.Active b (layout.low b) := ⟨le_rfl, bAt.1.trans bAt.2⟩
  have cLive : layout.Active c (layout.low b) := ⟨rightLow, bAt'.1.trans cAt.2⟩
  exact ⟨_, aLive, cLive, ((layout.before_at aLive bLive).mp ⟨y, aAt, bAt, lt⟩).trans
    ((layout.before_at bLive cLive).mp ⟨z, bAt', cAt, gt⟩)⟩

/-- The joint-height order of wires is acyclic. In a purported cycle,
the wire beginning highest can be bypassed at its first active level. -/
theorem acyclic_before : Relation.Acyclic layout.Before := by
  classical
  apply Cslib.ForMathlib.Relation.acyclic_iff_forall_nodup_not_cycle_chain.mpr
  intro c
  induction c using (measure List.length).wf.induction with
  | h c ih =>
    intro nonempty nodup chain
    have existsMem : c.toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c nonempty
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    obtain ⟨v, hv, largest⟩ := Finset.exists_max_image c.toFinset layout.low existsMem
    obtain ⟨before, after, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hv)
    have rot : (before ++ v :: after : Cycle α) = (v :: (after ++ before) : List α) := by
      rw [Cycle.coe_eq_coe]
      exact List.isRotated_append
    have rotated : (v :: (after ++ before) : List α).Nodup :=
      (Cycle.coe_eq_coe.mp rot).perm.nodup_iff.mp nodup
    let rest := after ++ before
    have walk : (v :: (rest ++ [v])).IsChain layout.Before := by
      exact (Cycle.chain_coe_cons _ _ _).mp (rot ▸ chain)
    have length : rest.length < (before ++ v :: after).length := by simp [rest]; omega
    by_cases empty : rest = []
    · rw [empty] at walk
      exact layout.before_irrefl v ((List.isChain_cons_cons.mp walk).1)
    obtain ⟨b, tail, read⟩ := List.exists_cons_of_ne_nil empty
    have first : layout.Before v b := by
      rw [read] at walk
      exact (List.isChain_cons_cons.mp walk).1
    have tailWalk := List.isChain_append.mp (show (rest ++ [v]).IsChain layout.Before from walk.tail)
    let last := rest.getLast empty
    have lastStep : layout.Before last v := tailWalk.2.2 last
      (by simp [last, List.getLast?_eq_some_getLast empty]) v (by simp)
    have low (a : α) (ha : a ∈ rest) : layout.low a ≤ layout.low v := by
      apply largest a
      apply List.mem_toFinset.mpr
      rcases List.mem_append.mp ha with inAfter | inBefore
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem v inAfter))
      · exact List.mem_append.mpr (Or.inl inBefore)
    have hb : b ∈ rest := by simp [read]
    have link := layout.skip_at_max_lower lastStep first (low _ (List.getLast_mem empty)) (low _ hb)
    have shortCycle : (rest : Cycle α).Chain layout.Before := by
      rw [read, Cycle.chain_coe_cons]
      change (b :: tail ++ [b]).IsChain layout.Before
      rw [List.isChain_append]
      refine ⟨read ▸ tailWalk.1, .singleton _, ?_⟩
      intro a ha t ht
      have eq : a = last := by
        rw [← read, List.getLast?_eq_some_getLast empty, Option.mem_some_iff] at ha
        exact ha.symm
      have firstEq : t = b := by simpa using ht.symm
      rwa [eq, firstEq]
    exact ih rest length empty rotated.tail shortCycle

/-- Every wire has a constant abscissa that preserves all of its
left-to-right comparisons with other wires active at the same level. -/
theorem exists_fixed_columns {n : Nat} (layout : Layout (Fin n)) :
    ∃ column : Fin n → Nat, Function.Injective column ∧ (∀ j, column j < n * n) ∧
      ∀ a b y, layout.Active a y → layout.Active b y → (column a < column b ↔ layout.x a y < layout.x b y) := by
  obtain ⟨column, distinct, bounded, order⟩ := (GluingCandidate.exists_injective_rank_iff layout.Before).mp layout.acyclic_before
  refine ⟨column, distinct, bounded, fun a b y ha hb => ?_⟩
  refine ⟨fun ab => ?_, fun lt => order a b ((layout.before_at ha hb).mpr lt)⟩
  have ne : a ≠ b := fun eq => ab.ne (congrArg column eq)
  rcases lt_or_gt_of_ne (layout.distinct ne ha.1 ha.2 hb.1 hb.2) with lt | gt
  · exact lt
  · exact (Nat.not_lt_of_ge ab.le (order b a ((layout.before_at hb ha).mpr gt))).elim

/-- Splice consecutive connector lifetimes. At their common level no
other active wire may lie between the two connectors. The representative
is the lower wire, with the coordinate of the upper wire after the join. -/
theorem exists_splice {a b : α} (different : a ≠ b) (join : layout.high a = layout.low b)
    (aLive : layout.low a ≤ layout.high a) (bLive : layout.low b ≤ layout.high b)
    (clear : ∀ c, c ≠ a → c ≠ b → layout.Active c (layout.high a) →
      (layout.x a (layout.high a) < layout.x c (layout.high a) ↔
        layout.x b (layout.high a) < layout.x c (layout.high a))) :
    ∃ fused : Layout α,
      fused.low a = layout.low a ∧ fused.high a = layout.high b ∧
      (∀ y, ¬ fused.Active b y) ∧
      (∀ c, c ≠ a → c ≠ b → fused.low c = layout.low c ∧ fused.high c = layout.high c ∧
        ∀ y, fused.x c y = layout.x c y) ∧
      (∀ y, fused.x a y = if y ≤ layout.high a then layout.x a y else layout.x b y) := by
  classical
  let low c := if c = b then 1 else layout.low c
  let high c := if c = a then layout.high b else if c = b then 0 else layout.high c
  let abscissa c y := if c = a ∧ layout.high a < y then layout.x b y else layout.x c y
  let active c y := low c ≤ y ∧ y ≤ high c
  have activeA (y) : active a y ↔ layout.low a ≤ y ∧ y ≤ layout.high b := by
    simp [active, low, high, different]
  have inactiveB (y) : ¬ active b y := by simp [active, low, high, different.symm]; omega
  have activeOther {c y} (ca : c ≠ a) (cb : c ≠ b) : active c y ↔ layout.Active c y := by
    simp [active, low, high, Active, ca, cb]
  have columnOther {c y} (ca : c ≠ a) : abscissa c y = layout.x c y := by simp [abscissa, ca]
  have columnA {y} (lo : y ≤ layout.high a) : abscissa a y = layout.x a y := by simp [abscissa, not_lt_of_ge lo]
  have columnB {y} (hi : layout.high a < y) : abscissa a y = layout.x b y := by simp [abscissa, hi]
  have lowerActive {y} (act : active a y) (lo : y ≤ layout.high a) : layout.Active a y :=
    ⟨((activeA y).mp act).1, lo⟩
  have upperActive {y} (act : active a y) (hi : layout.high a < y) : layout.Active b y :=
    ⟨join ▸ hi.le, ((activeA y).mp act).2⟩
  have apartFromA {c y} (ca : c ≠ a) (cb : c ≠ b) (atA : active a y) (atC : layout.Active c y) :
      abscissa a y ≠ layout.x c y := by
    rcases le_or_gt y (layout.high a) with lo | hi
    · rw [columnA lo]
      exact layout.distinct ca.symm (lowerActive atA lo).1 lo atC.1 atC.2
    · rw [columnB hi]
      have atB := upperActive atA hi
      exact layout.distinct cb.symm atB.1 atB.2 atC.1 atC.2
  have orderedAcross {c y z} (ca : c ≠ a) (cb : c ≠ b) (ay : active a y) (az : active a z)
      (cy : layout.Active c y) (cz : layout.Active c z) :
      abscissa a y < layout.x c y ↔ abscissa a z < layout.x c z := by
    have yCut (lower : y ≤ layout.high a) (upper : layout.high a < z) :
        layout.Active c (layout.high a) := ⟨cy.1.trans lower, upper.le.trans cz.2⟩
    have zCut (upper : layout.high a < y) (lower : z ≤ layout.high a) :
        layout.Active c (layout.high a) := ⟨cz.1.trans lower, upper.le.trans cy.2⟩
    have joinA : layout.Active a (layout.high a) := ⟨aLive, le_rfl⟩
    have joinB : layout.Active b (layout.high a) := ⟨join.ge, join ▸ bLive⟩
    have equiv {f u v} (fu : layout.Active f u) (fv : layout.Active f v)
        (cu : layout.Active c u) (cv : layout.Active c v) :
        layout.x f u < layout.x c u ↔ layout.x f v < layout.x c v :=
      ⟨layout.consistent fu.1 fu.2 cu.1 cu.2 fv.1 fv.2 cv.1 cv.2,
        layout.consistent fv.1 fv.2 cv.1 cv.2 fu.1 fu.2 cu.1 cu.2⟩
    rcases le_or_gt y (layout.high a) with yl | yu <;> rcases le_or_gt z (layout.high a) with zl | zu
    · rw [columnA yl, columnA zl]
      exact equiv (lowerActive ay yl) (lowerActive az zl) cy cz
    · rw [columnA yl, columnB zu]
      exact (equiv (lowerActive ay yl) joinA cy (yCut yl zu)).trans
        ((clear c ca cb (yCut yl zu)).trans (equiv joinB (upperActive az zu) (yCut yl zu) cz))
    · rw [columnB yu, columnA zl]
      exact (equiv (upperActive ay yu) joinB cy (zCut yu zl)).trans
        ((clear c ca cb (zCut yu zl)).symm.trans (equiv joinA (lowerActive az zl) (zCut yu zl) cz))
    · rw [columnB yu, columnB zu]
      exact equiv (upperActive ay yu) (upperActive az zu) cy cz
  let fused : Layout α := {
    low, high, x := abscissa
    distinct := by
      intro p q y ne pL pH qL qH
      have pActive : active p y := ⟨pL, pH⟩
      have qActive : active q y := ⟨qL, qH⟩
      have pb : p ≠ b := fun eq => inactiveB y (eq ▸ pActive)
      have qb : q ≠ b := fun eq => inactiveB y (eq ▸ qActive)
      by_cases pa : p = a
      · subst p
        rw [columnOther ne.symm]
        exact apartFromA ne.symm qb pActive ((activeOther ne.symm qb).mp qActive)
      · rw [columnOther pa]
        by_cases qa : q = a
        · subst q
          exact (apartFromA pa pb qActive ((activeOther pa pb).mp pActive)).symm
        · rw [columnOther qa]
          have pOld := (activeOther pa pb).mp pActive
          have qOld := (activeOther qa qb).mp qActive
          exact layout.distinct ne pOld.1 pOld.2 qOld.1 qOld.2
    consistent := by
      intro p q y z pLy pHy qLy qHy pLz pHz qLz qHz lt
      have py : active p y := ⟨pLy, pHy⟩
      have qy : active q y := ⟨qLy, qHy⟩
      have pz : active p z := ⟨pLz, pHz⟩
      have qz : active q z := ⟨qLz, qHz⟩
      have pb : p ≠ b := fun eq => inactiveB y (eq ▸ py)
      have qb : q ≠ b := fun eq => inactiveB y (eq ▸ qy)
      have ne : p ≠ q := fun eq => (Nat.lt_irrefl _) (eq ▸ lt)
      by_cases pa : p = a
      · subst p
        rw [columnOther ne.symm] at lt ⊢
        exact (orderedAcross ne.symm qb py pz ((activeOther ne.symm qb).mp qy)
          ((activeOther ne.symm qb).mp qz)).mp lt
      · rw [columnOther pa] at lt ⊢
        have pyOld := (activeOther pa pb).mp py
        have pzOld := (activeOther pa pb).mp pz
        by_cases qa : q = a
        · subst q
          apply lt_of_le_of_ne _ (apartFromA pa pb qz pzOld).symm
          by_contra! opposite
          exact (Nat.lt_asymm lt) ((orderedAcross pa pb qy qz pyOld pzOld).mpr opposite)
        · rw [columnOther qa] at lt ⊢
          have qyOld := (activeOther qa qb).mp qy
          have qzOld := (activeOther qa qb).mp qz
          exact layout.consistent pyOld.1 pyOld.2 qyOld.1 qyOld.2 pzOld.1 pzOld.2 qzOld.1 qzOld.2 lt
  }
  refine ⟨fused, by simp [fused, low, different], by simp [fused, high], inactiveB, ?_, fun y => ?_⟩
  · exact fun c ca cb => ⟨by simp [fused, low, cb], by simp [fused, high, ca, cb], fun _ => columnOther ca⟩
  · by_cases lo : y ≤ layout.high a
    · simpa only [lo, ↓reduceIte] using columnA lo
    · simpa only [lo, ↓reduceIte] using columnB (Nat.lt_of_not_ge lo)

/-- Three successive connectors can be replaced by one fixed column
when each joining run is clear. The remaining columns can change to keep
their orders at every surviving level. -/
theorem exists_columns_after_three_splices {n : Nat} (layout : Layout (Fin n))
    {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (joinAB : layout.high a = layout.low b) (joinBC : layout.high b = layout.low c)
    (aLive : layout.low a ≤ layout.high a) (bLive : layout.low b < layout.high b)
    (cLive : layout.low c ≤ layout.high c)
    (clearAB : ∀ d, d ≠ a → d ≠ b → d ≠ c → layout.Active d (layout.high a) →
      (layout.x a (layout.high a) < layout.x d (layout.high a) ↔
        layout.x b (layout.high a) < layout.x d (layout.high a)))
    (clearBC : ∀ d, d ≠ a → d ≠ b → d ≠ c → layout.Active d (layout.high b) →
      (layout.x b (layout.high b) < layout.x d (layout.high b) ↔
        layout.x c (layout.high b) < layout.x d (layout.high b))) :
    ∃ columns : Fin n → Nat, Function.Injective columns ∧ (∀ j, columns j < n * n) ∧
      (∀ i j y, i ≠ a → i ≠ b → i ≠ c → j ≠ a → j ≠ b → j ≠ c →
        layout.Active i y → layout.Active j y → (columns i < columns j ↔ layout.x i y < layout.x j y)) ∧
      (∀ j y, j ≠ a → j ≠ b → j ≠ c → layout.Active j y →
        layout.low a ≤ y → y ≤ layout.high c →
        (columns a < columns j ↔
          (if y ≤ layout.high a then layout.x a y else if y ≤ layout.high b then layout.x b y else layout.x c y)
            < layout.x j y)) := by
  have below : layout.high a < layout.high b := joinAB.trans_lt bLive
  have clearFirst (d) (da : d ≠ a) (db : d ≠ b) (atD : layout.Active d (layout.high a)) :
      layout.x a (layout.high a) < layout.x d (layout.high a) ↔
        layout.x b (layout.high a) < layout.x d (layout.high a) := by
    have dc : d ≠ c := fun eq => (Nat.not_le_of_gt (below.trans_eq joinBC)) (eq ▸ atD.1)
    exact clearAB d da db dc atD
  obtain ⟨first, firstLo, firstHi, offB, otherFirst, firstX⟩ :=
    layout.exists_splice ab joinAB aLive bLive.le clearFirst
  obtain ⟨cLo, cHi, cX⟩ := otherFirst c ac.symm bc.symm
  have clearSecond (d) (da : d ≠ a) (dc : d ≠ c) (atD : first.Active d (first.high a)) :
      first.x a (first.high a) < first.x d (first.high a) ↔
        first.x c (first.high a) < first.x d (first.high a) := by
    have db : d ≠ b := fun eq => offB _ (eq ▸ atD)
    obtain ⟨dLo, dHi, dX⟩ := otherFirst d da db
    have oldAt : layout.Active d (layout.high b) := by
      simpa only [Active, firstHi, dLo, dHi] using atD
    rw [firstHi, firstX, dX, cX]
    simpa only [Nat.not_le_of_gt below, ↓reduceIte] using clearBC d da db dc oldAt
  obtain ⟨fused, fusedLo, fusedHi, _, otherFused, fusedX⟩ := first.exists_splice ac
    (firstHi.trans (joinBC.trans cLo.symm)) (by rw [firstLo, firstHi]; exact aLive.trans below.le)
    (by rw [cLo, cHi]; exact cLive) clearSecond
  obtain ⟨columns, injective, bounded, ranks⟩ := exists_fixed_columns fused
  have retained {j y} (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c) (live : layout.Active j y) :
      fused.Active j y ∧ fused.x j y = layout.x j y := by
    obtain ⟨lo, hi, xx⟩ := otherFirst j ja jb
    obtain ⟨lo', hi', xx'⟩ := otherFused j ja jc
    exact ⟨by simpa only [Active, lo', hi', lo, hi], (xx' y).trans (xx y)⟩
  refine ⟨columns, injective, bounded, ?_, ?_⟩
  · intro i j y ia ib ic ja jb jc hi hj
    obtain ⟨iLive, ix⟩ := retained ia ib ic hi
    obtain ⟨jLive, jx⟩ := retained ja jb jc hj
    simpa only [ix, jx] using ranks i j y iLive jLive
  · intro j y ja jb jc hj lo hi
    obtain ⟨jLive, jx⟩ := retained ja jb jc hj
    have atA : fused.Active a y := by
      simpa only [Active, fusedLo, fusedHi, firstLo, cHi] using And.intro lo hi
    have xEq : fused.x a y =
        if y ≤ layout.high a then layout.x a y else if y ≤ layout.high b then layout.x b y else layout.x c y := by
      rw [fusedX, firstHi, firstX, cX]
      by_cases atFirst : y ≤ layout.high a
      · have atSecond := atFirst.trans below.le
        simp [atFirst, atSecond]
      · simp [atFirst]
    simpa only [xEq, jx] using ranks a j y atA jLive

end Layout
end MapFolding.WireColumns
