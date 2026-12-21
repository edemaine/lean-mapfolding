import MapFolding.TerminalTurn

/-! Place a new enclosing tunnel beside the walls of an old anchor
tunnel. An attaching port can lie inside the anchor when its walls
have the same relation to every retained link on the page. -/

namespace MapFolding.TunnelInsertion

open StackAssembly TunnelWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
variable {columns : Finset (Column n)} {g : Column n}

/-- A link contains the slot immediately outside a tunnel wall. -/
def BetweenOuterSlot (a b wall : Nat) (upper : Bool) : Prop :=
  if upper then (a ≤ wall ∧ wall < b) ∨ (b ≤ wall ∧ wall < a)
  else (a < wall ∧ wall ≤ b) ∨ (b < wall ∧ wall ≤ a)

theorem betweenOuterSlot_iff_of_ne {a b wall : Nat} (upper : Bool)
    (neA : a ≠ wall) (neB : b ≠ wall) :
    BetweenOuterSlot a b wall upper ↔ BetweenWalls a b wall := by
  cases upper <;> simp only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- An anchor supplies the slots for an enclosing tunnel whenever it
contains the ports and its walls agree with theirs on incident pages. -/
theorem InsertionSlots.around_anchor (old : PartialWallOrder first word columns)
    {q : Column n} (qm : q ∈ columns)
    (ports : ∀ j, IncidentCut columns g j → portColumn g j = q ∨
      InsideTunnel (coordinateInterval old.coord (portColumn g j)) (coordinateInterval old.coord q))
    (agree : ∀ j k, IncidentCut columns g j → RetainedCut columns k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
          BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j)))
    {required : Finset (Column n)}
    (inside : ∀ i ∈ required, i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
    InsertionSlots old g required (old.coord (false, q)) (old.coord (true, q) + 1) := by
  have width := old.ordered q qm
  have bounds {i : Column n} (box : i = q ∨
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord q)) :
      old.coord (false, q) ≤ old.coord (false, i) ∧ old.coord (true, i) < old.coord (true, q) + 1 := by
    rcases box with rfl | contained
    · exact ⟨le_rfl, Nat.lt_succ_self _⟩
    · exact ⟨contained.1.le, contained.2.trans_le (Nat.le_succ _)⟩
  refine ⟨by omega, ?_, fun i hi => bounds (inside i hi), fun j inc => bounds (ports j inc), ?_⟩
  · intro i im
    have iWidth := old.ordered i im
    by_cases eq : i = q
    · subst i
      unfold BetweenSlot
      omega
    · rcases old.laminar im qm eq with apart | apart | nest | nest <;>
        unfold BelowTunnel InsideTunnel coordinateInterval BetweenSlot at * <;> omega
  · intro j k inc kept side a b
    let e := link word k b
    change BetweenSlot (old.coord e.1) (old.coord e.2)
        (if a then old.coord (true, q) + 1 else old.coord (false, q)) ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))
    refine Iff.trans ?_ (agree j k inc kept side a b)
    change BetweenSlot (old.coord (link word k b).1) (old.coord (link word k b).2)
      (if a then old.coord (true, q) + 1 else old.coord (false, q)) ↔
      BetweenOuterSlot (old.coord (link word k b).1) (old.coord (link word k b).2) (old.coord (a, q)) a
    cases a
    · rfl
    · simp only [BetweenSlot, BetweenOuterSlot, ite_true]
      omega

end MapFolding.TunnelInsertion

namespace MapFolding.TunnelWallOrder

open StackAssembly TunnelInsertion

variable {n : Nat} {first : Bool} {word : Fin (n + 1) → Junction}

/-- A final west turn can enclose an anchor and the tunnels inside
it while preserving the order of all prefix walls. -/
theorem exists_layout_after_terminal_west_around_anchor
    (old : TunnelWallOrder first (word ∘ Fin.castSucc)) (west : word (Fin.last n) = .west)
    (q : Fin (n + 1))
    (port : Fin.last n = q ∨
      InsideTunnel (wallInterval old.wallRank (Fin.last n)) (wallInterval old.wallRank q))
    (agree : ∀ k : Fin n, k.val % 2 = n % 2 → ∀ a b,
      let e := link (word ∘ Fin.castSucc) k b
      BetweenOuterSlot (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, q)).val a ↔
        BetweenWalls (old.wallRank e.1).val (old.wallRank e.2).val (old.wallRank (a, Fin.last n)).val) :
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc) < full.wallRank (b.1, b.2.castSucc) ↔
        old.wallRank a < old.wallRank b) ∧
      ∀ i : Fin (n + 1), (i = q ∨ InsideTunnel (wallInterval old.wallRank i) (wallInterval old.wallRank q)) →
        InsideTunnel (wallInterval full.wallRank i.castSucc) (wallInterval full.wallRank (Fin.last (n + 1))) := by
  classical
  obtain ⟨prior, prefixCmp, _⟩ := old.exists_layout_after_terminal_turn false west
  let g := Fin.last (n + 1)
  let cols := (Finset.univ : Finset (Column (n + 1))).erase g
  let base := PartialWallOrder.restrict prior cols
  let lift (a : Wall n) : Wall (n + 1) := (a.1, a.2.castSucc)
  let copies := Finset.univ.filter (fun i : Fin (n + 1) =>
    i = q ∨ InsideTunnel (wallInterval old.wallRank i) (wallInterval old.wallRank q))
  let required := copies.image Fin.castSucc
  have keep (p : Fin (n + 1)) : p.castSucc ∈ cols := by simp [cols, g, Fin.castSucc_ne_last]
  have kept : required ⊆ cols := by
    intro i m
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp m
    exact keep p
  have absent : g ∉ cols := by simp [cols]
  have endCut {j : Fin (n + 1)} (inc : IncidentCut cols g j) : j = Fin.last n := by
    rcases inc with ⟨bad, _⟩ | ⟨atLast, _⟩
    · exact (Fin.castSucc_ne_last j bad).elim
    · exact Fin.succ_injective _ atLast
  have castCut {k : Fin (n + 1)} (retained : RetainedCut cols k) :
      ∃ j : Fin n, k = j.castSucc := by
    induction k using Fin.lastCases with
    | last => exact (absent retained.2).elim
    | cast j => exact ⟨j, rfl⟩
  have endPort {j : Fin (n + 1)} (inc : IncidentCut cols g j) :
      portColumn g j = (Fin.last n).castSucc := by
    rw [endCut inc, portColumn, ite_eq_right (Fin.castSucc_ne_last _)]
  have turns : EnclosingTurns cols g word := by
    intro j inc
    rw [endCut inc, ite_eq_right (Fin.castSucc_ne_last _)]
    exact west
  have cmp (a b : Wall n) : base.coord (lift a) < base.coord (lift b) ↔ old.wallRank a < old.wallRank b :=
    prefixCmp a b
  have box (i : Fin (n + 1)) (fits : InsideTunnel (wallInterval old.wallRank i) (wallInterval old.wallRank q)) :
      InsideTunnel (coordinateInterval base.coord i.castSucc) (coordinateInterval base.coord q.castSucc) :=
    ⟨(cmp (false, q) (false, i)).mpr fits.1, (cmp (true, i) (true, q)).mpr fits.2⟩
  have slots : InsertionSlots base g required (base.coord (false, q.castSucc))
      (base.coord (true, q.castSucc) + 1) := by
    apply InsertionSlots.around_anchor base (keep q)
      (fun j inc => by rw [endPort inc]; exact port.imp (congrArg Fin.castSucc) (box _))
    · intro j k inc keptCut same a b
      obtain ⟨t, rfl⟩ := castCut keptCut
      have region := agree t (by simpa only [endCut inc, Fin.val_last, Fin.val_castSucc] using same.symm) a b
      rw [endPort inc]
      let e := link (word ∘ Fin.castSucc) t b
      change BetweenOuterSlot (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (a, q))) a ↔
        BetweenWalls (base.coord (lift e.1)) (base.coord (lift e.2)) (base.coord (lift (a, Fin.last n)))
      cases a <;> simpa only [BetweenOuterSlot, BetweenWalls, Bool.false_eq_true, ite_false, ite_true,
        ← not_lt, cmp, ← Fin.lt_def, e] using region
    · intro i hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      exact ((Finset.mem_filter.mp hp).2).imp (congrArg Fin.castSucc) (box p)
  obtain ⟨next, preserves, encloses⟩ := (exists_extension_iff_slots base absent turns kept).mpr ⟨_, _, slots⟩
  have all (i : Column (n + 1)) : i ∈ insert g cols := by simp [cols]
  obtain ⟨full, fullCmp⟩ := next.complete all
  refine ⟨full, ?_, fun i fits => ?_⟩
  · intro a b
    exact (fullCmp (all _) (all _)).trans
      ((preserves (keep a.2) (keep b.2)).trans (cmp a b))
  · have req : i.castSucc ∈ required :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fits⟩, rfl⟩
    have wrapped := encloses _ req
    exact ⟨(fullCmp (all _) (all _)).mpr wrapped.1, (fullCmp (all _) (all _)).mpr wrapped.2⟩

/-- Walls inside the same tunnel at a ray meet the same link intervals.
The slots just outside either contained tunnel meet those intervals too. -/
theorem betweenOuterSlot_iff_at_ray_of_inside {short : List Junction}
    (layout : TunnelWallOrder first short.get) {k : Fin short.length} (ray : (short.get k).switchWalls = true)
    {p q host : Fin (short.length + 1)} (incident : host = k.castSucc ∨ host = k.succ)
    (pInside : InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host))
    (qInside : InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank host))
    (a b : Bool) :
    let e := link short.get k b
    BetweenOuterSlot (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a, q)).val a ↔
      BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a, p)).val := by
  have separated := layout.disjoint_ray_columns k ray
  have left := layout.ordered k.castSucc
  have right := layout.ordered k.succ
  have port := layout.ordered p
  have anchor := layout.ordered q
  cases direction : GluingCandidate.goingRight short k.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ite_false, ite_true] at separated <;>
    rcases separated with below | below <;> rcases incident with rfl | rfl <;>
    cases a <;> cases b <;>
    simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
      BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [BelowTunnel, InsideTunnel, wallInterval] at below pInside qInside <;> omega

end MapFolding.TunnelWallOrder
