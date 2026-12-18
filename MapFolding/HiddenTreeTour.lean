import MapFolding.HiddenTreeWitness
import Init.Data.List.Pairwise

/-! Traversing the three ports of each vertex of a checked hidden tree. -/

namespace MapFolding.HiddenTree.Boundary

variable {vertices : Nat}

/-- The next port in the cyclic boundary order. -/
def nextPort (p : Fin 3) : Fin 3 := p + 1

private theorem nextPort_thrice (p : Fin 3) : nextPort (nextPort (nextPort p)) = p := by decide +revert
private theorem nextPort_first_ne (p : Fin 3) : nextPort p ≠ p := by decide +revert
private theorem nextPort_second_ne (p : Fin 3) : nextPort (nextPort p) ≠ p := by decide +revert
private theorem nextPort_ne_second (p : Fin 3) : nextPort p ≠ nextPort (nextPort p) := by decide +revert

private theorem three_ports (p q : Fin 3) : q = p ∨ q = nextPort p ∨ q = nextPort (nextPort p) := by
  decide +revert

/-- Leaving one port crosses its checked edge, or closes locally at a
cap. On arrival the walk departs through the next port at that vertex. -/
inductive Step (o : Oracles vertices 3) (t : Tree vertices 3) :
    State vertices 3 → State vertices 3 → Prop
  | cap {v p} (mem : t.Contains v) (off : o.active v p = false) :
      Step o t (v, p) (v, nextPort p)
  | descend {v u p q} (edge : t.Edge v p u) (checked : Connection o v p u q) :
      Step o t (v, p) (u, nextPort q)
  | ascend {v u p q} (edge : t.Edge v p u) (checked : Connection o v p u q) :
      Step o t (u, q) (v, nextPort p)

/-- A finite segment of a walk records each departure. Its terminal
point is the next departure of the adjoining segment. -/
inductive Trail {α : Type} (step : α → α → Prop) : α → List α → α → Prop
  | nil (a : α) : Trail step a [] a
  | cons {a b c : α} {tail : List α} (move : step a b) (rest : Trail step b tail c) :
      Trail step a (a :: tail) c

namespace Trail

variable {α : Type} {step : α → α → Prop}

theorem single {a b : α} (move : step a b) : Trail step a [a] b :=
  .cons move (.nil b)

theorem append {a b c : α} {left right : List α}
    (first : Trail step a left b) (second : Trail step b right c) : Trail step a (left ++ right) c := by
  induction first with
  | nil => exact second
  | cons move _ ih => exact .cons move (ih second)

theorem isChain {a b : α} {visits : List α} (walk : Trail step a visits b) :
    (visits ++ [b]).IsChain step ∧ (visits ++ [b]).head? = some a := by
  induction walk with
  | nil => simp
  | @cons a b c tail move _ ih =>
    refine ⟨List.isChain_cons.mpr ⟨?_, ih.1⟩, rfl⟩
    change ∀ y ∈ (tail ++ [c]).head?, step a y
    rw [ih.2]
    simpa using move

/-- Split off the final step of a nonempty trail. -/
theorem lastStep {a b : α} {visits : List α} (walk : Trail step a visits b) (nonempty : visits ≠ []) :
    ∃ init last, visits = init ++ [last] ∧ Trail step a init last ∧ step last b := by
  induction walk with
  | nil => exact (nonempty rfl).elim
  | @cons a middle b tail move rest ih =>
    cases tail with
    | nil =>
      cases rest
      exact ⟨[], a, rfl, .nil a, move⟩
    | cons next restStates =>
      obtain ⟨init, last, eq, prefixWalk, lastMove⟩ := ih (by simp)
      exact ⟨a :: init, last, by simp [eq], .cons move prefixWalk, lastMove⟩

/-- Monotone steps give a weakly ordered list of coordinates, including
the terminal point. -/
theorem pairwise_of_le {a b : α} {visits : List α} (walk : Trail step a visits b)
    (coordinate : α → Nat)
    (increases : ∀ {x y}, step x y → x ∈ visits → coordinate x ≤ coordinate y) :
    (visits ++ [b]).Pairwise (fun x y => coordinate x ≤ coordinate y) := by
  induction walk with
  | nil => simp
  | @cons a b c visits move rest ih =>
    have ordered := ih (fun h mem => increases h (List.mem_cons_of_mem _ mem))
    have first := rest.isChain.2
    change (visits ++ [c]).head? = some b at first
    cases suffix : visits ++ [c] with
    | nil => simp [suffix] at first
    | cons head tail =>
      have eq : head = b := by simpa [suffix] using first
      subst head
      rw [suffix] at ordered
      change (a :: (visits ++ [c])).Pairwise _
      rw [suffix, List.pairwise_cons]
      refine ⟨?_, ordered⟩
      have next := increases move (List.mem_cons_self)
      intro y inTail
      rcases List.mem_cons.mp inTail with rfl | later
      · exact next
      · exact next.trans ((List.pairwise_cons.mp ordered).1 y later)

/-- A finite trail from at or below a coordinate to strictly above it
has a consecutive pair whose half-open interval contains the coordinate. -/
theorem crosses_coordinate {a b : α} {visits : List α} (walk : Trail step a visits b)
    (coordinate : α → Nat) {x : Nat} (lo : coordinate a ≤ x) (hi : x < coordinate b) :
    ∃ i : Fin visits.length,
      let points := visits ++ [b]
      have leftBound : i.val < points.length := by
        have bound := i.isLt
        simp only [points, List.length_append, List.length_singleton]
        omega
      have rightBound : i.val + 1 < points.length := by
        simpa only [points, List.length_append, List.length_singleton] using Nat.succ_lt_succ i.isLt
      let u := points[i.val]'leftBound
      let v := points[i.val + 1]'rightBound
      step u v ∧ coordinate u ≤ x ∧ x < coordinate v := by
  induction walk with
  | nil => omega
  | @cons a middle b visits move rest ih =>
    by_cases now : x < coordinate middle
    · have bound : 0 < (visits ++ [b]).length := by simp
      have head : (visits ++ [b])[0]'bound = middle := by
        simpa only [List.head?_eq_getElem?, List.getElem?_eq_getElem bound, Option.some.injEq] using rest.isChain.2
      refine ⟨⟨0, by simp⟩, ?_⟩
      change step a ((visits ++ [b])[0]'bound) ∧ coordinate a ≤ x ∧ x < coordinate ((visits ++ [b])[0]'bound)
      rw [head]
      exact ⟨move, lo, now⟩
    · obtain ⟨i, item⟩ := ih (Nat.le_of_not_gt now) hi
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simpa [Nat.add_assoc] using item⟩

end Trail

/-- Distinct cuts do not appear in alternating order in the boundary tour. -/
def Nonalternating {α : Type} (labels : List α) : Prop :=
  ∀ ⦃a b⦄, a ≠ b → ¬ [a, b, a, b].Sublist labels

private structure NestedAt {α : Type} (root : α) (labels : List α) : Prop where
  nonalternating : Nonalternating labels
  consecutive : ∀ ⦃a⦄, a ≠ root → ¬ [a, root, a].Sublist labels

private theorem sublist_split {α : Type} {items left right : List α}
    (sub : items.Sublist (left ++ right)) :
    ∃ n ≤ items.length, (items.take n).Sublist left ∧ (items.drop n).Sublist right := by
  obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp sub
  exact ⟨a.length, by simp, by simpa only [List.take_left] using ha, by simpa only [List.drop_left] using hb⟩

private theorem NestedAt.append {α : Type} {root : α} {left right : List α}
    (a : NestedAt root left) (b : NestedAt root right)
    (shared : ∀ x, x ∈ left → x ∈ right → x = root) : NestedAt root (left ++ right) := by
  constructor
  · intro u v different crosses
    obtain ⟨n, bound, leftPart, rightPart⟩ := sublist_split crosses
    have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
      simp only [List.length_cons, List.length_nil] at bound
      omega
    rcases index with rfl | rfl | rfl | rfl | rfl
    · exact b.nonalternating different rightPart
    · have eq := shared u (leftPart.subset (by simp)) (rightPart.subset (by simp))
      subst u
      exact b.consecutive different.symm rightPart
    · have eqU := shared u (leftPart.subset (by simp)) (rightPart.subset (by simp))
      have eqV := shared v (leftPart.subset (by simp)) (rightPart.subset (by simp))
      exact different (eqU.trans eqV.symm)
    · have eq := shared v (leftPart.subset (by simp)) (rightPart.subset (by simp))
      subst v
      exact a.consecutive different leftPart
    · exact a.nonalternating different leftPart
  · intro v different repeats
    obtain ⟨n, bound, leftPart, rightPart⟩ := sublist_split repeats
    have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      simp only [List.length_cons, List.length_nil] at bound
      omega
    rcases index with rfl | rfl | rfl | rfl
    · exact b.consecutive different rightPart
    · exact different (shared v (leftPart.subset (by simp)) (rightPart.subset (by simp)))
    · exact different (shared v (leftPart.subset (by simp)) (rightPart.subset (by simp)))
    · exact a.consecutive different leftPart

private theorem NestedAt.cons_root {α : Type} {root : α} {labels : List α}
    (clean : Nonalternating labels) (away : root ∉ labels) : NestedAt root (root :: labels) := by
  constructor
  · intro a b different sub
    rcases List.sublist_cons_iff.mp sub with after | ⟨rest, eq, after⟩
    · exact clean different after
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact away (after.subset (by simp))
  · intro a different sub
    rcases List.sublist_cons_iff.mp sub with after | ⟨_, eq, _⟩
    · exact away (after.subset (by simp))
    · exact different (List.cons.inj eq).1

private theorem NestedAt.singleton {α : Type} (root : α) : NestedAt root [root] := by
  apply NestedAt.cons_root
  · intro a b _ h
    have impossible := h.length_le
    simp at impossible
  · simp

private def PortMember (v : Fin vertices) (p : Fin 3) (child : Option (Tree vertices 3))
    (s : State vertices 3) : Prop :=
  s = (v, p) ∨ ∃ t, child = some t ∧ t.Contains s.1

private theorem portMember_iff_contains {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    {s : State vertices 3} : (∃ p, PortMember v p (child p) s) ↔ (Tree.node v child).Contains s.1 := by
  constructor
  · rintro ⟨p, eq | ⟨sub, located, mem⟩⟩
    · rw [eq]
      exact .root
    · exact .child located mem
  · intro h
    generalize eq : s.1 = w at h
    cases h with
    | root =>
      exact ⟨s.2, Or.inl (Prod.ext eq rfl)⟩
    | @child _ _ _ p sub located mem =>
      exact ⟨p, Or.inr ⟨sub, located, eq ▸ mem⟩⟩

private theorem portMembers_disjoint {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (distinct : (Tree.node v child).Distinct) {p q : Fin 3} (ne : p ≠ q)
    {s : State vertices 3} (hp : PortMember v p (child p) s) (hq : PortMember v q (child q) s) : False := by
  cases distinct with
  | node _ excludes separate =>
    rcases hp with rfl | ⟨left, foundL, insideL⟩
    · rcases hq with eq | ⟨right, foundR, insideR⟩
      · exact ne (congrArg Prod.snd eq)
      · exact excludes q right foundR insideR
    · rcases hq with rfl | ⟨right, foundR, insideR⟩
      · exact excludes p left foundL insideL
      · exact separate p q left right s.1 ne foundL foundR insideL insideR

private def PortTour (o : Oracles vertices 3) (whole : Tree vertices 3)
    (v : Fin vertices) (p : Fin 3) (child : Option (Tree vertices 3)) : Prop :=
  ∃ visits, Trail (Step o whole) (v, p) visits (v, nextPort p) ∧
    visits.Nodup ∧ (∀ s, s ∈ visits ↔ PortMember v p child s) ∧ NestedAt v (visits.map Prod.fst)

private theorem cap_tour {o : Oracles vertices 3} {whole : Tree vertices 3}
    {v : Fin vertices} {p : Fin 3} (mem : whole.Contains v) (off : o.active v p = false) :
    PortTour o whole v p none := by
  exact ⟨[(v, p)], Trail.single (.cap mem off), by simp, by simp [PortMember], NestedAt.singleton v⟩

private theorem segment_disjoint {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (distinct : (Tree.node v child).Distinct) {p q : Fin 3} (ne : p ≠ q)
    {a b : List (State vertices 3)}
    (aMem : ∀ s, s ∈ a ↔ PortMember v p (child p) s)
    (bMem : ∀ s, s ∈ b ↔ PortMember v q (child q) s) : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := by
  rintro x hx _ hy rfl
  exact portMembers_disjoint distinct ne ((aMem _).mp hx) ((bMem _).mp hy)

private theorem three_segments {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    {p : Fin 3} {a b c : List (State vertices 3)}
    (aMem : ∀ s, s ∈ a ↔ PortMember v p (child p) s)
    (bMem : ∀ s, s ∈ b ↔ PortMember v (nextPort p) (child (nextPort p)) s)
    (cMem : ∀ s, s ∈ c ↔ PortMember v (nextPort (nextPort p)) (child (nextPort (nextPort p))) s) :
    ∀ s, s ∈ a ++ b ++ c ↔ (Tree.node v child).Contains s.1 := by
  intro s
  rw [← portMember_iff_contains, List.mem_append, List.mem_append, aMem, bMem, cMem]
  constructor
  · rintro ((h | h) | h) <;> exact ⟨_, h⟩
  · rintro ⟨q, h⟩
    rcases three_ports p q with rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem three_segments_nodup {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (distinct : (Tree.node v child).Distinct) {p : Fin 3} {a b c : List (State vertices 3)}
    (aMem : ∀ s, s ∈ a ↔ PortMember v p (child p) s)
    (bMem : ∀ s, s ∈ b ↔ PortMember v (nextPort p) (child (nextPort p)) s)
    (cMem : ∀ s, s ∈ c ↔ PortMember v (nextPort (nextPort p)) (child (nextPort (nextPort p))) s)
    (aUnique : a.Nodup) (bUnique : b.Nodup) (cUnique : c.Nodup) : (a ++ b ++ c).Nodup := by
  have ab := segment_disjoint distinct (nextPort_first_ne p).symm aMem bMem
  have ac := segment_disjoint distinct (nextPort_second_ne p).symm aMem cMem
  have bc := segment_disjoint distinct (nextPort_ne_second p) bMem cMem
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨aUnique, bUnique, ab⟩, cUnique, ?_⟩
  intro x inBoth y inC
  rcases List.mem_append.mp inBoth with inA | inB
  · exact ac x inA y inC
  · exact bc x inB y inC

private theorem port_labels_shared {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (distinct : (Tree.node v child).Distinct) {p q : Fin 3} (different : p ≠ q)
    {a b : List (State vertices 3)}
    (aMem : ∀ s, s ∈ a ↔ PortMember v p (child p) s)
    (bMem : ∀ s, s ∈ b ↔ PortMember v q (child q) s) :
    ∀ w, w ∈ a.map Prod.fst → w ∈ b.map Prod.fst → w = v := by
  intro w ha hb
  obtain ⟨s, sm, sl⟩ := List.mem_map.mp ha
  obtain ⟨t, tm, tl⟩ := List.mem_map.mp hb
  rcases (aMem s).mp sm with rfl | ⟨left, atP, inL⟩
  · exact sl.symm
  rcases (bMem t).mp tm with rfl | ⟨right, atQ, inR⟩
  · exact tl.symm
  cases distinct with
  | node _ _ disjoint =>
    exact (disjoint p q left right w different atP atQ (sl ▸ inL) (tl ▸ inR)).elim

private theorem three_segments_nested {v : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (distinct : (Tree.node v child).Distinct) {p : Fin 3} {a b c : List (State vertices 3)}
    (aMem : ∀ s, s ∈ a ↔ PortMember v p (child p) s)
    (bMem : ∀ s, s ∈ b ↔ PortMember v (nextPort p) (child (nextPort p)) s)
    (cMem : ∀ s, s ∈ c ↔ PortMember v (nextPort (nextPort p)) (child (nextPort (nextPort p))) s)
    (na : NestedAt v (a.map Prod.fst)) (nb : NestedAt v (b.map Prod.fst)) (nc : NestedAt v (c.map Prod.fst)) :
    NestedAt v ((a ++ b ++ c).map Prod.fst) := by
  have ab := port_labels_shared distinct (nextPort_first_ne p).symm aMem bMem
  have ac := port_labels_shared distinct (nextPort_second_ne p).symm aMem cMem
  have bc := port_labels_shared distinct (nextPort_ne_second p) bMem cMem
  simp only [List.map_append]
  refine (na.append nb ab).append nc ?_
  intro w left right
  exact (List.mem_append.mp left).elim (fun h => ac w h right) (fun h => bc w h right)

private theorem assemble_branch {o : Oracles vertices 3} {whole : Tree vertices 3}
    {parent root : Fin vertices} {p q : Fin 3} {child : Fin 3 → Option (Tree vertices 3)}
    (edge : whole.Edge parent p root) (check : Connection o parent p root q)
    (distinct : (Tree.node root child).Distinct) (away : ¬ (Tree.node root child).Contains parent)
    (returnPort : child q = none)
    (otherPorts : ∀ r, r ≠ q → PortTour o whole root r (child r)) :
    PortTour o whole parent p (some (.node root child)) := by
  obtain ⟨a, wa, ad, am, an⟩ := otherPorts (nextPort q) (nextPort_first_ne q)
  obtain ⟨b, wb, bd, bm, bn⟩ := otherPorts (nextPort (nextPort q)) (nextPort_second_ne q)
  rw [nextPort_thrice] at wb
  have cm : ∀ s, s ∈ [(root, q)] ↔ PortMember root (nextPort (nextPort (nextPort q)))
      (child (nextPort (nextPort (nextPort q)))) s := by
    simp [nextPort_thrice, PortMember, returnPort]
  have cover := three_segments am bm cm
  have unique := three_segments_nodup distinct am bm cm ad bd (by simp)
  have tail := (wa.append wb).append (Trail.single (.ascend edge check))
  refine ⟨(parent, p) :: (a ++ b ++ [(root, q)]), .cons (.descend edge check) tail, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun repeated => away ((cover _).mp repeated), unique⟩
  · intro s
    rw [List.mem_cons, cover]
    simp [PortMember]
  · have inside := three_segments_nested distinct am bm cm an bn (NestedAt.singleton root)
    apply NestedAt.cons_root inside.nonalternating
    intro atChild
    obtain ⟨s, sm, sl⟩ := List.mem_map.mp atChild
    exact away (sl ▸ (cover s).mp sm)

private def rootLabel (t : Tree vertices 3) : Fin vertices :=
  match t with | .node v _ => v

private theorem branch_tour {o : Oracles vertices 3} {state : State vertices 3} {branch : Tree vertices 3}
    (realized : Realizes o state branch) :
    ∀ {whole : Tree vertices 3}, branch.Distinct → ¬ branch.Contains state.1 →
      (∀ {v}, branch.Contains v → whole.Contains v) →
      (∀ {v p u}, branch.Edge v p u → whole.Edge v p u) →
      whole.Edge state.1 state.2 (rootLabel branch) → o.active state.1 state.2 = true →
      PortTour o whole state.1 state.2 (some branch) := by
  induction realized with
  | @leaf parent root p q out back on closed checked =>
    intro whole distinct away mem _ edge active
    have pair : Connection o parent p root q := ⟨out, back, active, on, Or.inl (Or.inl checked)⟩
    exact assemble_branch edge pair distinct away rfl (fun r ne => cap_tour (mem .root) (closed r ne))
  | @join parent root p q child out back on checked _ fills valid ih =>
    intro whole distinct away mem lift edge active
    have pair : Connection o parent p root q := ⟨out, back, active, on, Or.inl (Or.inr checked)⟩
    have noReturn : child q = none := by
      cases located : child q with
      | none => rfl
      | some sub => exact (((fills q).mp ⟨sub, located⟩).1 rfl).elim
    refine assemble_branch edge pair distinct away noReturn ?_
    intro r other
    cases located : child r with
    | none =>
      have off : o.active root r = false := Bool.eq_false_iff.mpr fun yes => by
        obtain ⟨sub, found⟩ := (fills r).mpr ⟨other, yes⟩
        rw [located] at found
        contradiction
      exact cap_tour (mem .root) off
    | some sub =>
      have childOn := ((fills r).mp ⟨sub, located⟩).2
      cases distinct with
      | node subDistinct excludes _ =>
        have direct : whole.Edge root r (rootLabel sub) := by
          cases sub
          exact lift (.direct located)
        exact ih r sub located (subDistinct r sub located) (excludes r sub located)
          (fun h => mem (.child located h)) (fun h => lift (.descendant located h)) direct childOn

/-- A full boundary tour leaves port zero of the root, visits every
port of every vertex exactly once, and returns to its starting point.
An edge contributes one crossing in each direction. -/
theorem tour {o : Oracles vertices 3} {root : Fin vertices} {child : Fin 3 → Option (Tree vertices 3)}
    (valid : ValidTree o (.node root child)) (distinct : (Tree.node root child).Distinct) :
    ∃ visits, Trail (Step o (.node root child)) (root, 0) visits (root, 0) ∧
      visits.Nodup ∧ (∀ s, s ∈ visits ↔ (Tree.node root child).Contains s.1) ∧
        Nonalternating (visits.map Prod.fst) := by
  obtain ⟨_, fills, branches⟩ := valid
  have portTour (p : Fin 3) : PortTour o (.node root child) root p (child p) := by
    cases located : child p with
    | none =>
      have off : o.active root p = false := Bool.eq_false_iff.mpr fun yes => by
        obtain ⟨sub, found⟩ := (fills p).mpr yes
        rw [located] at found
        contradiction
      exact cap_tour .root off
    | some sub =>
      cases distinct with
      | node allDistinct excludes _ =>
        have link : (Tree.node root child).Edge root p (rootLabel sub) := by
          cases sub
          exact .direct located
        exact branch_tour (branches p sub located) (allDistinct p sub located) (excludes p sub located)
          (fun h => .child located h) (fun h => .descendant located h) link ((fills p).mp ⟨sub, located⟩)
  obtain ⟨a, wa, ad, am, an⟩ := portTour 0
  obtain ⟨b, wb, bd, bm, bn⟩ := portTour (nextPort 0)
  obtain ⟨c, wc, cd, cm, cn⟩ := portTour (nextPort (nextPort 0))
  rw [nextPort_thrice] at wc
  exact ⟨a ++ b ++ c, (wa.append wb).append wc, three_segments_nodup distinct am bm cm ad bd cd,
    three_segments am bm cm, (three_segments_nested distinct am bm cm an bn cn).nonalternating⟩

end MapFolding.HiddenTree.Boundary
