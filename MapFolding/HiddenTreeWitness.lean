import MapFolding.HiddenTree

/-! Realizing the hidden-tree recurrence as an actual tree with distinct
candidate vertices, using the nesting property of the separation oracle. -/

namespace MapFolding.HiddenTree

variable {vertices ports : Nat}

/-- A rooted tree with at most one child assigned to each port. -/
inductive Tree (vertices ports : Nat) where
  | node (label : Fin vertices) (child : Fin ports → Option (Tree vertices ports))

/-- A candidate label occurs at a node of the rooted tree. -/
inductive Tree.Contains : Tree vertices ports → Fin vertices → Prop where
  | root {v : Fin vertices} {child : Fin ports → Option (Tree vertices ports)} :
      Contains (.node v child) v
  | child {v w : Fin vertices} {next : Fin ports → Option (Tree vertices ports)}
      {p : Fin ports} {t : Tree vertices ports} :
      next p = some t → Contains t w → Contains (.node v next) w

/-- An edge of the rooted tree records its parent port and the label
of the child at that port. -/
inductive Tree.Edge : Tree vertices ports → Fin vertices → Fin ports → Fin vertices → Prop where
  | direct {v u : Fin vertices} {child next : Fin ports → Option (Tree vertices ports)} {p : Fin ports} :
      child p = some (.node u next) → Edge (.node v child) v p u
  | descendant {root v u : Fin vertices} {child : Fin ports → Option (Tree vertices ports)}
      {k p : Fin ports} {t : Tree vertices ports} :
      child k = some t → Edge t v p u → Edge (.node root child) v p u

theorem Tree.Edge.endpoints {t : Tree vertices ports} {v u : Fin vertices} {p : Fin ports}
    (h : t.Edge v p u) : t.Contains v ∧ t.Contains u := by
  induction h with
  | direct atPort => exact ⟨.root, .child atPort .root⟩
  | descendant atPort _ ih => exact ⟨.child atPort ih.1, .child atPort ih.2⟩

/-- Every label occurs at most once. In particular, different child trees can
be joined at the parent without identifying any other vertices. -/
inductive Tree.Distinct : Tree vertices ports → Prop where
  | node {v : Fin vertices} {child : Fin ports → Option (Tree vertices ports)} :
      (∀ p t, child p = some t → Distinct t) →
      (∀ p t, child p = some t → ¬ t.Contains v) →
      (∀ p q t u w, p ≠ q → child p = some t → child q = some u →
        t.Contains w → ¬ u.Contains w) →
      Distinct (.node v child)

private theorem Tree.Distinct.same_branch {root v : Fin vertices}
    {child : Fin ports → Option (Tree vertices ports)} (h : (.node root child : Tree vertices ports).Distinct)
    {p q : Fin ports} {a b : Tree vertices ports}
    (atP : child p = some a) (atQ : child q = some b) (inA : a.Contains v) (inB : b.Contains v) :
    p = q := by
  cases h with
  | node _ _ disjoint =>
    by_contra ne
    exact disjoint p q a b v ne atP atQ inA inB

private theorem Tree.Distinct.edge_from_root {root u : Fin vertices}
    {child : Fin ports → Option (Tree vertices ports)} (h : (.node root child : Tree vertices ports).Distinct)
    {p : Fin ports} (edge : (Tree.node root child).Edge root p u) :
    ∃ next, child p = some (.node u next) := by
  cases h with
  | node _ excludes _ =>
    cases edge with
    | direct atPort => exact ⟨_, atPort⟩
    | descendant atPort below => exact (excludes _ _ atPort below.endpoints.1).elim

private theorem Tree.Distinct.no_edge_into_root {root v : Fin vertices}
    {child : Fin ports → Option (Tree vertices ports)} (h : (.node root child : Tree vertices ports).Distinct)
    {p : Fin ports} : ¬ (Tree.node root child).Edge v p root := by
  cases h with
  | node _ excludes _ =>
    intro edge
    cases edge with
    | direct atPort => exact excludes _ _ atPort .root
    | descendant atPort below => exact excludes _ _ atPort below.endpoints.2

/-- A vertex has at most one child at any given port in a distinct tree. -/
theorem Tree.Distinct.child_unique {t : Tree vertices ports} (h : t.Distinct)
    {v u z : Fin vertices} {p : Fin ports} (edge : t.Edge v p u) (other : t.Edge v p z) : u = z := by
  induction edge with
  | direct atPort =>
    obtain ⟨_, atSame⟩ := h.edge_from_root other
    exact Tree.node.inj (Option.some.inj (atPort.symm.trans atSame)) |>.1
  | descendant atPort below ih =>
    cases other with
    | direct _ =>
      cases h with
      | node _ excludes _ => exact (excludes _ _ atPort below.endpoints.1).elim
    | descendant otherPort otherBelow =>
      have same := h.same_branch atPort otherPort below.endpoints.1 otherBelow.endpoints.1
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      cases h with
      | node distinct _ _ => exact ih (distinct _ _ atPort) otherBelow

/-- The parent and its port are unique for an incoming edge of a distinct tree. -/
theorem Tree.Distinct.parent_unique {t : Tree vertices ports} (h : t.Distinct)
    {v u z : Fin vertices} {p q : Fin ports} (edge : t.Edge u p v) (other : t.Edge z q v) :
    u = z ∧ p = q := by
  induction edge generalizing z q with
  | direct atPort =>
    cases other with
    | direct otherPort =>
      exact ⟨rfl, h.same_branch atPort otherPort .root .root⟩
    | descendant otherPort below =>
      have same := h.same_branch atPort otherPort .root below.endpoints.2
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      cases h with
      | node distinct _ _ => exact ((distinct _ _ atPort).no_edge_into_root below).elim
  | descendant atPort below ih =>
    cases other with
    | direct otherPort =>
      have same := h.same_branch atPort otherPort below.endpoints.2 .root
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      cases h with
      | node distinct _ _ => exact ((distinct _ _ atPort).no_edge_into_root below).elim
    | descendant otherPort otherBelow =>
      have same := h.same_branch atPort otherPort below.endpoints.2 otherBelow.endpoints.2
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      cases h with
      | node distinct _ _ => exact ih (distinct _ _ atPort) otherBelow

/-- The children fill the ports required by the oracle. For a nonroot node
these ports exclude the one connected to its parent. -/
def Tree.Fills (required : Fin ports → Prop) (child : Fin ports → Option (Tree vertices ports)) :
    Prop :=
  ∀ p, (∃ t, child p = some t) ↔ required p

/-- The branch at a parent port is realized by a tree whose top node is the
neighbour, with valid local edge data and subtrees at all required ports. -/
inductive Realizes (o : Oracles vertices ports) : State vertices ports → Tree vertices ports → Prop where
  | leaf {v u : Fin vertices} {p q : Fin ports} :
      o.separate v u = some p → o.separate u v = some q →
      o.active u q = true → (∀ r, r ≠ q → o.active u r = false) →
      o.leafEdge v u = true → Realizes o (v, p) (.node u fun _ => none)
  | join {v u : Fin vertices} {p q : Fin ports} {child : Fin ports → Option (Tree vertices ports)} :
      o.separate v u = some p → o.separate u v = some q →
      o.active u q = true → o.openEdge v u = true →
      (∃ r, r ≠ q ∧ o.active u r = true) →
      Tree.Fills (fun r => r ≠ q ∧ o.active u r = true) child →
      (∀ r t, child r = some t → Realizes o (u, r) t) →
      Realizes o (v, p) (.node u child)

private theorem choose_children {required : Fin ports → Prop}
    {valid : Fin ports → Tree vertices ports → Prop}
    (h : ∀ r, required r → ∃ t, valid r t) :
    ∃ child, Tree.Fills required child ∧ ∀ r t, child r = some t → valid r t := by
  classical
  let child := fun r => if hr : required r then some (Classical.choose (h r hr)) else none
  refine ⟨child, ?_, ?_⟩
  · intro r
    by_cases hr : required r <;> simp [child, hr]
  · intro r t ht
    by_cases hr : required r
    · have eq : Classical.choose (h r hr) = t := by simpa [child, hr] using ht
      exact eq ▸ Classical.choose_spec (h r hr)
    · simp [child, hr] at ht

theorem branch_iff_realizes (o : Oracles vertices ports) (s : State vertices ports) :
    Branch o s ↔ ∃ t, Realizes o s t := by
  constructor
  · intro h
    induction h with
    | leaf out back active closed edge => exact ⟨_, .leaf out back active closed edge⟩
    | join out back active edge nonempty _ ih =>
      obtain ⟨child, fills, valid⟩ := choose_children (required := fun r => r ≠ _ ∧ o.active _ r = true)
        (fun r hr => ih r hr.1 hr.2)
      exact ⟨.node _ child, .join out back active edge nonempty fills valid⟩
  · rintro ⟨t, h⟩
    induction h with
    | leaf out back active closed edge => exact .leaf out back active closed edge
    | join out back active edge nonempty fills _ ih =>
      apply Branch.join out back active edge nonempty
      intro r ne ar
      obtain ⟨t, ht⟩ := (fills r).mpr ⟨ne, ar⟩
      exact ih r t ht


variable {sep : Separation vertices ports}
variable {active : Fin vertices → Fin ports → Bool}
variable {leafEdge openEdge : Fin vertices → Fin vertices → Bool}
variable {rootOK : Fin vertices → Bool}

private theorem Realizes.in_region {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t) :
    ∀ w, t.Contains w → sep.portOf s.1 w = some s.2 := by
  induction h with
  | leaf out _ _ _ _ =>
    intro w occurs
    cases occurs with
    | root => exact out
    | child absent _ => contradiction
  | join out back _ _ _ fills _ ih =>
    intro w occurs
    cases occurs with
    | root => exact out
    | child present contains =>
      have atPort := (fills _).mp ⟨_, present⟩
      exact sep.nested out back atPort.1 (ih _ _ present w contains)

/-- A vertex outside a branch is reached through an active return
port at every vertex of the branch. -/
private theorem Realizes.active_separates_external {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t)
    {w : Fin vertices} (outside : w = s.1 ∨ ∃ r, r ≠ s.2 ∧ sep.portOf s.1 w = some r) :
    ∀ v, t.Contains v → ∃ p, active v p = true ∧ sep.portOf v w = some p := by
  induction h with
  | @leaf v u p q out back on _ _ =>
    have atReturn : sep.portOf u w = some q := by
      rcases outside with rfl | ⟨r, other, hw⟩
      · exact back
      · exact sep.nested back out other hw
    intro z mem
    cases mem with
    | root => exact ⟨q, on, atReturn⟩
    | child absent _ => contradiction
  | @join v u p q child out back on _ _ fills valid ih =>
    have atReturn : sep.portOf u w = some q := by
      rcases outside with rfl | ⟨r, other, hw⟩
      · exact back
      · exact sep.nested back out other hw
    intro z mem
    cases mem with
    | root => exact ⟨q, on, atReturn⟩
    | child present inChild =>
      exact ih _ _ present (Or.inr ⟨q, ((fills _).mp ⟨_, present⟩).1.symm, atReturn⟩) z inChild

private theorem active_separates_at_node (root : Fin vertices)
    (child : Fin ports → Option (Tree vertices ports))
    (valid : ∀ p t, child p = some t →
      Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) (root, p) t)
    (childActive : ∀ p t, child p = some t → active root p = true)
    (recursive : ∀ p t, child p = some t → ∀ ⦃v w⦄, t.Contains v → t.Contains w → v ≠ w →
      ∃ k, active v k = true ∧ sep.portOf v w = some k)
    {v w : Fin vertices} (vMem : (Tree.node root child).Contains v)
    (wMem : (Tree.node root child).Contains w) (different : v ≠ w) :
    ∃ k, active v k = true ∧ sep.portOf v w = some k := by
  cases vMem with
  | root =>
    cases wMem with
    | root => exact (different rfl).elim
    | @child _ _ _ p t located inside =>
      exact ⟨p, childActive p t located, (valid p t located).in_region _ inside⟩
  | @child _ _ _ p t located vInside =>
    cases wMem with
    | root => exact (valid p t located).active_separates_external (Or.inl rfl) _ vInside
    | @child _ _ _ q other found wInside =>
      by_cases same : p = q
      · subst q
        have subEq := Option.some.inj (found.symm.trans located)
        subst other
        exact recursive p t located vInside wInside different
      · exact (valid p t located).active_separates_external
          (Or.inr ⟨q, Ne.symm same, (valid q other found).in_region _ wInside⟩) _ vInside

private theorem Realizes.active_separates_internal {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t) :
    ∀ ⦃v w⦄, t.Contains v → t.Contains w → v ≠ w → ∃ p, active v p = true ∧ sep.portOf v w = some p := by
  induction h with
  | leaf =>
    intro v w hv hw different
    cases hv with
    | root =>
      cases hw with
      | root => exact (different rfl).elim
      | child absent _ => contradiction
    | child absent _ => contradiction
  | join _ _ _ _ _ fills valid ih =>
    intro v w vMem wMem different
    exact active_separates_at_node _ _ valid
      (fun p t located => ((fills p).mp ⟨t, located⟩).2) ih vMem wMem different

private theorem distinct_at_node (v : Fin vertices) (child : Fin ports → Option (Tree vertices ports))
    (valid : ∀ p t, child p = some t →
      Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) (v, p) t)
    (distinct : ∀ p t, child p = some t → t.Distinct) :
    (Tree.node v child).Distinct := by
  apply Tree.Distinct.node distinct
  · intro p t ht hv
    have eq := (valid p t ht).in_region v hv
    rw [sep.noSelf] at eq
    contradiction
  · intro p q t u w ne ht hu wt wu
    have hp := (valid p t ht).in_region w wt
    have hq := (valid q u hu).in_region w wu
    exact ne (Option.some.inj (hp.symm.trans hq))

private theorem Realizes.distinct {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t) : t.Distinct := by
  induction h with
  | leaf =>
    apply Tree.Distinct.node <;> simp
  | join _ _ _ _ _ _ valid ih => exact distinct_at_node _ _ valid ih

/-- The root meets its own validity test and has a valid branch at every
required port. -/
def ValidTree (o : Oracles vertices ports) : Tree vertices ports → Prop
  | .node v child =>
    o.rootOK v = true ∧ Tree.Fills (fun p => o.active v p = true) child ∧
      ∀ p t, child p = some t → Realizes o (v, p) t

/-- Every other vertex of a valid tree lies in an active port at the
split vertex. This also accounts for the port leading to its parent. -/
theorem ValidTree.active_separates {t : Tree vertices ports}
    (h : ValidTree (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t)
    {v w : Fin vertices} (vMem : t.Contains v) (wMem : t.Contains w) (different : v ≠ w) :
    ∃ k, active v k = true ∧ sep.portOf v w = some k := by
  cases t with
  | node root child =>
    obtain ⟨_, fills, valid⟩ := h
    exact active_separates_at_node root child valid
      (fun p t located => (fills p).mp ⟨t, located⟩)
      (fun p t located => (valid p t located).active_separates_internal)
      vMem wMem different

/-- The two active ports and the local edge check at either orientation
of a realized tree edge. -/
structure Connection (o : Oracles vertices ports) (v : Fin vertices) (p : Fin ports)
    (u : Fin vertices) (q : Fin ports) : Prop where
  out : o.separate v u = some p
  back : o.separate u v = some q
  active : o.active v p = true
  otherActive : o.active u q = true
  checked : (o.leafEdge v u = true ∨ o.openEdge v u = true) ∨
    (o.leafEdge u v = true ∨ o.openEdge u v = true)

theorem Connection.symm {o : Oracles vertices ports} {v u : Fin vertices} {p q : Fin ports}
    (h : Connection o v p u q) : Connection o u q v p :=
  ⟨h.back, h.out, h.otherActive, h.active, h.checked.symm⟩

private theorem Realizes.top_connection {o : Oracles vertices ports} {s : State vertices ports}
    {t : Tree vertices ports} (h : Realizes o s t) (active : o.active s.1 s.2 = true) :
    ∃ u q child, t = .node u child ∧ Connection o s.1 s.2 u q := by
  cases h with
  | leaf out back on _ edge => exact ⟨_, _, _, rfl, out, back, active, on, Or.inl (Or.inl edge)⟩
  | join out back on edge _ _ _ => exact ⟨_, _, _, rfl, out, back, active, on, Or.inl (Or.inr edge)⟩

private theorem edge_connection_at_node {o : Oracles vertices ports} {v : Fin vertices}
    {child : Fin ports → Option (Tree vertices ports)}
    (branches : ∀ k t, child k = some t → Realizes o (v, k) t)
    (active : ∀ k t, child k = some t → o.active v k = true)
    (internal : ∀ k t, child k = some t →
      ∀ ⦃a p b⦄, t.Edge a p b → ∃ q, Connection o a p b q)
    {a b : Fin vertices} {p : Fin ports} (edge : (Tree.node v child).Edge a p b) :
    ∃ q, Connection o a p b q := by
  cases edge with
  | direct found =>
    obtain ⟨_, q, _, eq, connection⟩ := (branches _ _ found).top_connection (active _ _ found)
    cases eq
    exact ⟨q, connection⟩
  | descendant found edge => exact internal _ _ found edge

private theorem Realizes.edge_connection {o : Oracles vertices ports} {s : State vertices ports}
    {t : Tree vertices ports} (h : Realizes o s t) :
    ∀ ⦃a p b⦄, t.Edge a p b → ∃ q, Connection o a p b q := by
  induction h with
  | leaf =>
    intro a p b edge
    cases edge with
    | direct found | descendant found => contradiction
  | join _ _ _ _ _ fills branches ih =>
    intro a p b edge
    exact edge_connection_at_node branches (fun k t found => ((fills k).mp ⟨t, found⟩).2) ih edge

/-- Every rooted edge of a valid tree has a checked return port. -/
theorem ValidTree.edge_connection {o : Oracles vertices ports} {t : Tree vertices ports}
    (h : ValidTree o t) {a b : Fin vertices} {p : Fin ports} (edge : t.Edge a p b) :
    ∃ q, Connection o a p b q := by
  cases t with
  | node v child =>
    exact edge_connection_at_node h.2.2 (fun k t found => (h.2.1 k).mp ⟨t, found⟩)
      (fun k t found => (h.2.2 k t found).edge_connection) edge

/-- A valid root and its realized branches have distinct labels. -/
theorem ValidTree.distinct {t : Tree vertices ports}
    (h : ValidTree (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t) : t.Distinct := by
  cases t with
  | node root child =>
    obtain ⟨_, _, branches⟩ := h
    exact distinct_at_node root child branches fun p sub located => (branches p sub located).distinct

private theorem Realizes.neighbor {o : Oracles vertices ports} {s : State vertices ports}
    {t : Tree vertices ports} (h : Realizes o s t) (parentActive : o.active s.1 s.2 = true)
    {v : Fin vertices} (vMem : t.Contains v) (k : Fin ports) (on : o.active v k = true) :
    ∃ u q, (t.Edge v k u ∨ t.Edge u q v ∨
      (u = s.1 ∧ q = s.2 ∧ ∃ child, t = .node v child)) ∧ Connection o v k u q := by
  induction h with
  | @leaf parent root p q out back active closed edge =>
    cases vMem with
    | root =>
      have eq : k = q := by
        by_contra different
        rw [closed k different] at on
        contradiction
      subst k
      exact ⟨parent, p, Or.inr (Or.inr ⟨rfl, rfl, _, rfl⟩),
        back, out, active, parentActive, Or.inr (Or.inl edge)⟩
    | child impossible _ => contradiction
  | @join parent root p q child out back active edge _ fills branches ih =>
    cases vMem with
    | root =>
      by_cases same : k = q
      · subst k
        exact ⟨parent, p, Or.inr (Or.inr ⟨rfl, rfl, _, rfl⟩),
          back, out, active, parentActive, Or.inr (Or.inr edge)⟩
      · obtain ⟨t, ht⟩ := (fills k).mpr ⟨same, on⟩
        obtain ⟨u, r, next, rfl, pair⟩ := (branches k t ht).top_connection on
        exact ⟨u, r, Or.inl (.direct ht), pair⟩
    | child ht occurs =>
      have childActive := ((fills _).mp ⟨_, ht⟩).2
      obtain ⟨u, r, origin, pair⟩ := ih _ _ ht childActive occurs
      rcases origin with forward | backward | ⟨rfl, rfl, next, eq⟩
      · exact ⟨u, r, Or.inl (.descendant ht forward), pair⟩
      · exact ⟨u, r, Or.inr (Or.inl (.descendant ht backward)), pair⟩
      · rw [eq] at ht
        exact ⟨_, _, Or.inr (Or.inl (.direct ht)), pair⟩

/-- Every active port of a valid tree leads to an adjacent vertex
of the same tree through a checked connection. -/
theorem ValidTree.neighbor {o : Oracles vertices ports} {t : Tree vertices ports}
    (h : ValidTree o t) {v : Fin vertices} (vMem : t.Contains v) (k : Fin ports) (on : o.active v k = true) :
    ∃ u q, (t.Edge v k u ∨ t.Edge u q v) ∧ Connection o v k u q := by
  cases t with
  | node root child =>
    obtain ⟨_, fills, branch⟩ := h
    cases vMem with
    | root =>
      obtain ⟨t, ht⟩ := (fills k).mpr on
      obtain ⟨u, r, next, rfl, pair⟩ := (branch k t ht).top_connection on
      exact ⟨u, r, Or.inl (.direct ht), pair⟩
    | child ht occurs =>
      have childActive := (fills _).mp ⟨_, ht⟩
      obtain ⟨u, r, origin, pair⟩ := (branch _ _ ht).neighbor childActive occurs k on
      rcases origin with forward | backward | ⟨rfl, rfl, next, eq⟩
      · exact ⟨u, r, Or.inl (.descendant ht forward), pair⟩
      · exact ⟨u, r, Or.inr (.descendant ht backward), pair⟩
      · rw [eq] at ht
        exact ⟨_, _, Or.inr (.direct ht), pair⟩

private theorem Realizes.no_child_on_return {o : Oracles vertices ports}
    {parent root : Fin vertices} {q p : Fin ports} {child : Fin ports → Option (Tree vertices ports)}
    (h : Realizes o (parent, q) (.node root child)) (back : o.separate root parent = some p) :
    child p = none := by
  cases h with
  | leaf => rfl
  | join _ innerBack _ _ _ fills _ =>
    have same := Option.some.inj (back.symm.trans innerBack)
    subst p
    cases atPort : child _ with
    | none => rfl
    | some t => exact (((fills _).mp ⟨t, atPort⟩).1 rfl).elim

private def NoExitOnReturn (o : Oracles vertices ports) (t : Tree vertices ports) : Prop :=
  ∀ ⦃u v w q p⦄, t.Edge u q v → t.Edge v p w → o.separate v u = some p → False

private theorem no_exit_on_return_at_node {o : Oracles vertices ports} {root : Fin vertices}
    {child : Fin ports → Option (Tree vertices ports)}
    (distinct : (.node root child : Tree vertices ports).Distinct)
    (realizes : ∀ q t, child q = some t → Realizes o (root, q) t)
    (recursive : ∀ q t, child q = some t → NoExitOnReturn o t) :
    NoExitOnReturn o (.node root child) := by
  intro u v w q p incoming outgoing back
  cases incoming with
  | direct atPort =>
    cases outgoing with
    | direct otherPort =>
      exact distinct.no_edge_into_root (.direct atPort)
    | descendant otherPort below =>
      have same := distinct.same_branch atPort otherPort .root below.endpoints.1
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      cases distinct with
      | node subDistinct _ _ =>
        obtain ⟨_, filled⟩ := (subDistinct _ _ atPort).edge_from_root below
        rw [(realizes _ _ atPort).no_child_on_return back] at filled
        contradiction
  | descendant atPort below =>
    cases outgoing with
    | direct _ =>
      cases distinct with
      | node _ excludes _ => exact excludes _ _ atPort below.endpoints.2
    | descendant otherPort otherBelow =>
      have same := distinct.same_branch atPort otherPort below.endpoints.2 otherBelow.endpoints.1
      subst same
      cases Option.some.inj (atPort.symm.trans otherPort)
      exact recursive _ _ atPort below otherBelow back

private theorem Realizes.no_exit_on_return {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t) :
    NoExitOnReturn (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t := by
  induction h with
  | leaf =>
    intro u v w q p incoming
    cases incoming with
    | direct absent | descendant absent => contradiction
  | @join parent root p q child out back on checked nontrivial fills realizes ih =>
    exact no_exit_on_return_at_node (Realizes.join out back on checked nontrivial fills realizes).distinct
      realizes ih

/-- Every active port has exactly one checked adjacent port, with uniqueness
across both directions of the underlying rooted edge. -/
theorem ValidTree.unique_neighbor {t : Tree vertices ports}
    (h : ValidTree (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t)
    {v : Fin vertices} (vMem : t.Contains v) (p : Fin ports) (on : active v p = true) :
    ∃! b : State vertices ports, (t.Edge v p b.1 ∨ t.Edge b.1 b.2 v) ∧
      Connection (Oracles.ofSeparation sep active leafEdge openEdge rootOK) v p b.1 b.2 := by
  have noExit : NoExitOnReturn (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t := by
    cases t with
    | node root child =>
      exact no_exit_on_return_at_node h.distinct h.2.2 (fun q b atPort => (h.2.2 q b atPort).no_exit_on_return)
  obtain ⟨u, q, joined, pair⟩ := h.neighbor vMem p on
  refine ⟨(u, q), ⟨joined, pair⟩, ?_⟩
  rintro ⟨w, k⟩ ⟨other, linked⟩
  rcases other with forward | backward <;> rcases joined with direct | incoming
  · have same := h.distinct.child_unique forward direct
    change w = u at same
    subst w
    exact Prod.ext rfl (Option.some.inj (linked.back.symm.trans pair.back))
  · exact (noExit incoming forward pair.out).elim
  · exact (noExit backward direct linked.out).elim
  · obtain ⟨vertex, port⟩ := h.distinct.parent_unique backward incoming
    exact Prod.ext vertex port

private theorem Realizes.incoming_check {o : Oracles vertices ports} {s : State vertices ports}
    {t : Tree vertices ports} (h : Realizes o s t) {v : Fin vertices} (mem : t.Contains v) :
    ∃ u, o.leafEdge u v = true ∨ o.openEdge u v = true := by
  induction h with
  | leaf _ _ _ _ edge =>
    cases mem with
    | root => exact ⟨_, Or.inl edge⟩
    | child impossible _ => contradiction
  | join _ _ _ edge _ _ _ ih =>
    cases mem with
    | root => exact ⟨_, Or.inr edge⟩
    | child present childMem => exact ih _ _ present childMem

/-- The root check or an incoming edge check verifies the local
conditions at every vertex in a valid tree. -/
theorem ValidTree.checked_vertex {o : Oracles vertices ports} {t : Tree vertices ports}
    (h : ValidTree o t) {v : Fin vertices} (mem : t.Contains v) :
    o.rootOK v = true ∨ ∃ u, o.leafEdge u v = true ∨ o.openEdge u v = true := by
  cases t with
  | node root child =>
    obtain ⟨checked, _, branches⟩ := h
    cases mem with
    | root => exact Or.inl checked
    | child present childMem => exact Or.inr ((branches _ _ present).incoming_check childMem)

/-- With nested separation regions, the decision procedure finds a tree whose
candidate labels are all distinct. -/
theorem solve_iff_validTree (sep : Separation vertices ports)
    (active : Fin vertices → Fin ports → Bool)
    (leafEdge openEdge : Fin vertices → Fin vertices → Bool)
    (rootOK : Fin vertices → Bool) :
    let o := Oracles.ofSeparation sep active leafEdge openEdge rootOK
    solve o = true ↔ ∃ t, ValidTree o t ∧ t.Distinct := by
  let o := Oracles.ofSeparation sep active leafEdge openEdge rootOK
  change solve o = true ↔ _
  rw [solve_iff]
  constructor
  · rintro ⟨v, root, branches⟩
    obtain ⟨child, fills, valid⟩ :=
      choose_children (fun p hp => (branch_iff_realizes o (v, p)).mp (branches p hp))
    exact ⟨.node v child, ⟨root, fills, valid⟩,
      distinct_at_node v child valid (fun p t ht => (valid p t ht).distinct)⟩
  · rintro ⟨⟨v, child⟩, ⟨root, fills, valid⟩, _⟩
    refine ⟨v, root, fun p hp => (branch_iff_realizes o (v, p)).mpr ?_⟩
    obtain ⟨t, ht⟩ := (fills p).mpr hp
    exact ⟨t, valid p t ht⟩


/-- In addition to the candidate labels, a tree can be required to use every
underlying station at most once. -/
inductive Tree.DistinctBy {α : Type} (station : Fin vertices → α) :
    Tree vertices ports → Prop where
  | node {v : Fin vertices} {child : Fin ports → Option (Tree vertices ports)} :
      (∀ p t, child p = some t → DistinctBy station t) →
      (∀ p t w, child p = some t → t.Contains w → station w ≠ station v) →
      (∀ p q t u w z, p ≠ q → child p = some t → child q = some u →
        t.Contains w → u.Contains z → station w ≠ station z) →
      DistinctBy station (.node v child)

/-- A station label names at most one candidate of a tree whose
stations are distinct. -/
theorem Tree.DistinctBy.label_injective {α : Type} {tag : Fin vertices → α} {t : Tree vertices ports}
    (h : t.DistinctBy tag) : Function.Injective (fun v : {v // t.Contains v} => tag v.val) := by
  suffices unique : ∀ {v w}, t.Contains v → t.Contains w → tag v = tag w → v = w by
    intro v w eq
    exact Subtype.ext (unique v.property w.property eq)
  induction h with
  | @node root children _ disjoint separated ih =>
    intro v w vMem wMem eq
    cases vMem with
    | root =>
      cases wMem with
      | root => rfl
      | child wh wm => exact (disjoint _ _ _ wh wm eq.symm).elim
    | @child _ _ _ vPort vSub vh vm =>
      cases wMem with
      | root => exact (disjoint _ _ _ vh vm eq).elim
      | @child _ _ _ wPort wSub wh wm =>
        by_cases same : vPort = wPort
        · subst wPort
          obtain rfl : vSub = wSub := Option.some.inj (vh.symm.trans wh)
          exact ih _ _ vh vm wm eq
        · exact (separated _ _ _ _ _ _ same vh wh vm wm eq).elim

/-- The separation oracle distributes station labels disjointly and excludes
the split vertex's station from all its ports. -/
structure Separation.Distinguishes {α : Type} (sep : Separation vertices ports)
    (station : Fin vertices → α) : Prop where
  other : ∀ {v u p}, sep.portOf v u = some p → station u ≠ station v
  uniquePort : ∀ {v u w p q}, sep.portOf v u = some p → sep.portOf v w = some q →
    station u = station w → p = q

variable {α : Type} {station : Fin vertices → α}

private theorem distinctBy_at_node (d : sep.Distinguishes station)
    (v : Fin vertices) (child : Fin ports → Option (Tree vertices ports))
    (branches : ∀ p t, child p = some t →
      Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) (v, p) t)
    (recursive : ∀ p t, child p = some t → t.DistinctBy station) :
    (Tree.node v child).DistinctBy station := by
  apply Tree.DistinctBy.node recursive
  · intro p t w ht hw
    exact d.other ((branches p t ht).in_region w hw)
  · intro p q t u w z neq ht hu hw hz same
    exact neq (d.uniquePort ((branches p t ht).in_region w hw)
      ((branches q u hu).in_region z hz) same)

private theorem Realizes.distinctBy (d : sep.Distinguishes station)
    {s : State vertices ports} {t : Tree vertices ports}
    (h : Realizes (Oracles.ofSeparation sep active leafEdge openEdge rootOK) s t) :
    t.DistinctBy station := by
  induction h with
  | leaf =>
    apply Tree.DistinctBy.node <;> simp
  | join _ _ _ _ _ _ valid ih =>
    exact distinctBy_at_node d _ _ valid ih

theorem ValidTree.distinctBy (d : sep.Distinguishes station) {t : Tree vertices ports}
    (h : ValidTree (Oracles.ofSeparation sep active leafEdge openEdge rootOK) t) :
    t.DistinctBy station := by
  cases t with
  | node v child =>
    have branches := h.2.2
    exact distinctBy_at_node d v child branches (fun p t ht => (branches p t ht).distinctBy d)


/-- Local coverage obligations for station labels. A branch must account for
every station in its port. An edge assigns each such station either to the
new vertex itself or to one of that vertex's remaining active ports. -/
structure AccountsFor (o : Oracles vertices ports) {σ : Type} (station : Fin vertices → σ)
    (region : Fin vertices → Fin ports → σ → Prop) (required : σ → Prop) : Prop where
  root : ∀ {v s}, o.rootOK v = true → required s →
    station v = s ∨ ∃ p, o.active v p = true ∧ region v p s
  edge : ∀ {v u p q s}, o.separate v u = some p → o.separate u v = some q →
    (o.leafEdge v u = true ∨ o.openEdge v u = true) → region v p s →
    station u = s ∨ ∃ r, r ≠ q ∧ o.active u r = true ∧ region u r s

variable {σ : Type} {o : Oracles vertices ports} {tag : Fin vertices → σ}
variable {region : Fin vertices → Fin ports → σ → Prop} {required : σ → Prop}

/-- The local accounting checks imply that all stations in a realized branch
occur in its tree. -/
theorem Realizes.covers (account : AccountsFor o tag region required)
    {state : State vertices ports} {t : Tree vertices ports}
    (h : Realizes o state t) :
    ∀ s, region state.1 state.2 s → ∃ w, t.Contains w ∧ tag w = s := by
  induction h with
  | leaf out back _ closed edge =>
    intro s hs
    rcases account.edge out back (Or.inl edge) hs with eq | ⟨r, ne, active, _⟩
    · exact ⟨_, .root, eq⟩
    · rw [closed r ne] at active
      contradiction
  | join out back _ edge _ fills _ ih =>
    intro s hs
    rcases account.edge out back (Or.inr edge) hs with eq | ⟨r, ne, active, sub⟩
    · exact ⟨_, .root, eq⟩
    · obtain ⟨t, ht⟩ := (fills r).mpr ⟨ne, active⟩
      obtain ⟨w, occ, eq⟩ := ih r t ht s sub
      exact ⟨w, .child ht occ, eq⟩

/-- A complete tree accounts for every required station. -/
theorem ValidTree.covers (account : AccountsFor o tag region required) {t : Tree vertices ports}
    (h : ValidTree o t) {s : σ} (hs : required s) :
    ∃ w, t.Contains w ∧ tag w = s := by
  cases t with
  | node v child =>
    obtain ⟨root, fills, branches⟩ := h
    rcases account.root root hs with eq | ⟨p, active, inside⟩
    · exact ⟨v, .root, eq⟩
    · obtain ⟨t, ht⟩ := (fills p).mpr active
      obtain ⟨w, occ, eq⟩ := (branches p t ht).covers account s inside
      exact ⟨w, .child ht occ, eq⟩

end MapFolding.HiddenTree
