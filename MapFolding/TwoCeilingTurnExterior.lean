import MapFolding.TwoCeilingCutAssembly
import MapFolding.TurnSweepAssembly

/-! A terminal upper ceiling has no links on the exterior side of a
two-ceiling cut. When all exterior junctions are turns, a turn sweep
can enclose the exterior in the lower ceiling. With opposite port
parities the sweep can include both exterior pieces. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity StackAssembly TunnelInsertion TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- The parity at the right end of a tunnel is constant through turns. -/
theorem phase_of_turn_interval {p q : Gap w} (before : p ≤ q)
    (turns : ∀ j : Fin w.length, p ≤ j.castSucc → j.succ ≤ q →
      (w.get j).switchWalls = false) :
    rightEndParity w p = rightEndParity w q := by
  induction q using Fin.induction with
  | zero => rw [le_antisymm before (Fin.zero_le _)]
  | succ j ih =>
    by_cases same : p = j.succ
    · rw [same]
    · have earlier : p ≤ j.castSucc := by
        have ne := Fin.val_injective.ne same
        change p.val ≤ j.val + 1 at before
        change p.val ≠ j.val + 1 at ne
        exact show p.val ≤ j.val by omega
      exact (ih earlier (fun k lo hi => turns k lo (hi.trans (Fin.castSucc_le_succ j)))).trans
        (rightEndParity_eq_of_turn (turns j earlier le_rfl))

/-- Make the designated tunnel enclose all other tunnels. -/
def add_outer_tunnel (old : TunnelForest (Gap w)) (outer : Gap w) : TunnelForest (Gap w) where
  inside a b := a ≠ outer ∧ (b = outer ∨ old.inside a b)
  irrefl a := fun ⟨different, loc⟩ => loc.elim different (old.irrefl a)
  trans := by
    rintro a b c ⟨aNe, mid⟩ ⟨bNe, far⟩
    exact ⟨aNe, far.imp_right (old.trans (mid.resolve_left bNe))⟩
  chain := by
    rintro a b c ⟨_, near⟩ ⟨_, far⟩
    by_cases bOuter : b = outer
    · by_cases cOuter : c = outer
      · exact Or.inl (bOuter.trans cOuter.symm)
      · exact Or.inr (Or.inr ⟨cOuter, Or.inl bOuter⟩)
    · by_cases cOuter : c = outer
      · exact Or.inr (Or.inl ⟨bOuter, Or.inl cOuter⟩)
      · exact (old.chain (near.resolve_left bOuter) (far.resolve_left cOuter)).imp_right
          (fun rel => rel.imp (fun l => ⟨bOuter, Or.inr l⟩) (fun r => ⟨cOuter, Or.inr r⟩))

private theorem bounded_order_of_turn_containments {columns : Finset (Gap w)} {first : Bool}
    {forest : TunnelForest (Gap w)}
    (contains : TurnContainments x h columns (fun _ => False) forest.inside)
    (turns : ∀ j, RetainedCut columns j → (w.get j).switchWalls = false) :
    ∃ out : PartialWallOrder first w.get columns,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      ∀ p q, forest.inside p q →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q) := by
  obtain ⟨raw, _⟩ := TunnelForest.exists_coordinates_of_priority (forest := forest)
    (priority := Fin.val) Fin.val_injective
  obtain ⟨rank, injective, comparisons⟩ := exists_rank_of_coordinates
    (n := 2 * (w.length + 1)) (by simp [Fintype.card_prod]) raw.distinct
  let coord (p : Wall w.length) := (rank p).val
  have less (p q : Wall w.length) : coord p < coord q ↔ raw.wall p < raw.wall q := comparisons p q
  have ordered (p : Gap w) : coord (false, p) < coord (true, p) := (less ..).mpr (raw.ordered p)
  have nested (p q : Gap w) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) ↔ forest.inside p q := by
    simpa only [InsideTunnel, coordinateInterval, TunnelForest.interval, ← less] using raw.inside_iff p q
  have laminar {p q : Gap w} (ne : p ≠ q) :
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q) := by
    simpa only [LaminarTunnels, InsideTunnel, BelowTunnel, coordinateInterval, TunnelForest.interval, ← less]
      using raw.laminar ne
  have steps {j : Fin w.length} (kept : RetainedCut columns j) :
      InsideTunnel (coordinateInterval coord (turnInner w.get j)) (coordinateInterval coord (turnOuter w.get j)) :=
    (nested ..).mpr (contains.turns kept)
  let out : PartialWallOrder first w.get columns :=
    { coord := coord
      distinct := fun {_ _} _ _ eq => injective (Fin.ext eq)
      ordered := fun p _ => ordered p
      laminar := fun _ _ => laminar
      step := fun j kept => (Blocks.turn_step_iff (turns j kept) coord).mpr (steps kept)
      links := by
        intro j k jj kk ne side
        apply (TunnelForest.turn_links_noncrossing_iff coord (turns j jj) (turns k kk)
          (steps jj) (steps kk) (ordered _) (ordered _)
          (fun atJ atK => laminar (TunnelForest.separate_turn_columns ne side atJ atK))).mpr
        exact ⟨fun outer inner => (nested ..).mpr
          (contains.sameSide jj kk ne side ((nested ..).mp outer) ((nested ..).mp inner)),
          fun outer inner => (nested ..).mpr
          (contains.sameSide kk jj ne.symm side.symm ((nested ..).mp outer) ((nested ..).mp inner))⟩ }
  exact ⟨out, fun p => (rank p).isLt, fun p q => (nested p q).mpr⟩

/-- Sweep a retained turn piece with two common ceilings and optional
exposed ray ports. -/
theorem exists_turn_forest_enclosing_two_ceilings {columns : Finset (Gap w)}
    {leaves : Fin w.length → Prop} {inner outer : Gap w}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (onlyTurns : ∀ k, RetainedCut columns k → (w.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j)
    {v : Nat} (phase : ∀ p ∈ columns, rightEndParity w p = v)
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (overlap : GapOverlap x inner outer)
    (ports : ∀ {j p k}, leaves j → p ∈ columns → GapIncident p j →
      RetainedCut columns k → j.val % 2 = k.val % 2 →
      (gapLeft w p = markerPoint j → x (markerPoint j) ≤ x (markerPoint k)) ∧
      (gapRight w p = markerPoint j → x (markerPoint k) ≤ x (markerPoint j))) :
    ∃ forest : TunnelForest (Gap w), TurnContainments x h columns leaves forest.inside ∧
      (∀ {p}, p ∈ columns → p ≠ outer → p ≠ inner → inner ∈ columns → forest.inside p inner) ∧
      (∀ {p}, p ∈ columns → p ≠ outer → outer ∈ columns → forest.inside p outer) := by
  let ceilings : Finset (Gap w) := {inner, outer}
  have isPrivate {p : Gap w} : p ∉ ceilings ↔ p ≠ outer ∧ p ≠ inner := by
    simp [ceilings, and_comm]
  have roofHeight (g : Gap w) (top : g ∈ ceilings) (p : Gap w) (_ : p ∈ columns) (priv : p ∉ ceilings) :
      h (gapRun w p) < h (gapRun w g) := by
    have belowInner := below p (isPrivate.mp priv).1 (isPrivate.mp priv).2
    rcases (show g = inner ∨ g = outer by simpa [ceilings] using top) with rfl | rfl
    · exact belowInner
    · exact belowInner.trans low
  have roofsOverlap (p : Gap w) (hp : p ∈ ceilings) (q : Gap w) (hq : q ∈ ceilings) (ne : p ≠ q) :
      GapOverlap x p q := by
    simp only [ceilings, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (ne rfl).elim
    · exact overlap
    · exact overlap.symm
    · exact (ne rfl).elim
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  obtain ⟨forest, contains, encloses⟩ := exists_turn_forest_with_ceilings_of_ports_clear_of_same_page_turns
    order injective (fun {_ _} => stations) checked onlyTurns notRetained phase ceilings roofHeight roofsOverlap ports
  refine ⟨forest, contains,
    fun {_} pm po pi innerMem => encloses (by simp [ceilings]) innerMem pm (isPrivate.mpr ⟨po, pi⟩), ?_⟩
  intro p pm po outerMem
  by_cases pi : p = inner
  · subst p
    exact contains.overlaps pm outerMem overlap low
  · exact encloses (by simp [ceilings]) outerMem pm (isPrivate.mpr ⟨po, pi⟩)

/-- Opposite port parities give the two exterior turn chains the same
phase. Their two ceilings can enclose all private gaps in a common order. -/
theorem enclosed_exterior_order_of_two_turn_chains {a b inner outer : Gap w}
    (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (before : a < b) (parity : a.val % 2 ≠ b.val % 2)
    (ports : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (onlyTurns : ∀ j, RetainedCut (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)) j → (w.get j).switchWalls = false)
    (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  let direction := !goingRight w a.val
  let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) direction
  have outside (p : Gap w) : p ∈ exterior ↔ p.val ≤ a.val ∨ b.val ≤ p.val := by
    have other : direction ≠ goingRight w a.val := by unfold direction; cases goingRight w a.val <;> decide
    rw [DiagramCut.mem_pieceColumns, cut.doubled_hasGap_iff order before, ite_eq_right other]
  have same : rightEndParity w a = rightEndParity w b := by
    have opposite := cut.opposite_directions order
    cases left : goingRight w a.val <;> cases right : goingRight w b.val <;>
      simp [rightEndParity, left, right] at opposite ⊢ <;> omega
  have phase (p : Gap w) (pm : p ∈ exterior) : rightEndParity w p = rightEndParity w a := by
    rcases (outside p).mp pm with front | back
    · exact phase_of_turn_interval front
        (fun j _ hj => onlyTurns j ⟨(outside _).mpr (Or.inl (j.castSucc_le_succ.trans hj)),
          (outside _).mpr (Or.inl hj)⟩)
    · exact (phase_of_turn_interval back
        (fun j hj _ => onlyTurns j ⟨(outside _).mpr (Or.inr hj),
          (outside _).mpr (Or.inr (hj.trans j.castSucc_le_succ))⟩)).symm.trans same.symm
  have roofOverlap : GapOverlap x inner outer := by
    rcases ports with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cut.overlap
    · exact cut.overlap.symm
  have innerMem : inner ∈ exterior := by
    rcases ports with ⟨atA, _⟩ | ⟨atB, _⟩
    · exact atA ▸ (outside a).mpr (Or.inl le_rfl)
    · exact atB ▸ (outside b).mpr (Or.inr le_rfl)
  obtain ⟨forest, contains, encloses, _⟩ := exists_turn_forest_enclosing_two_ceilings
    (leaves := fun _ => False) order injective checked onlyTurns (fun _ no => no.elim)
    phase low below roofOverlap (fun no => no.elim)
  obtain ⟨out, bounded, realizes⟩ := bounded_order_of_turn_containments (first := first) contains onlyTurns
  exact ⟨out, bounded, fun p q pm qm lt ov => realizes p q (contains.overlaps pm qm ov lt),
    fun p pm po pi => realizes p inner (encloses pm po pi innerMem)⟩

/-- If the upper port is terminal and the exterior has only turns,
its order can place every exterior private gap inside the lower port. -/
theorem enclosed_exterior_order_of_turns {a b inner outer : Gap w}
    (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h)
    (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (before : a.val + 1 < b.val)
    (ports : (inner = a ∧ outer = b) ∨ (inner = b ∧ outer = a))
    (terminal : outer.val = 0 ∨ outer.val = w.length)
    (low : h (gapRun w inner) < h (gapRun w outer))
    (below : ∀ p : Gap w, p ≠ outer → p ≠ inner → h (gapRun w p) < h (gapRun w inner))
    (onlyTurns : ∀ j, RetainedCut (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)) j → (w.get j).switchWalls = false)
    (first : Bool) :
    let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w a.val)
    ∃ out : PartialWallOrder first w.get exterior,
      (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
      (∀ p q, p ∈ exterior → q ∈ exterior → h (gapRun w p) < h (gapRun w q) →
        GapOverlap x p q → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)) ∧
      ∀ p ∈ exterior, p ≠ outer → p ≠ inner →
        InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner) := by
  classical
  let direction := !goingRight w a.val
  let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) direction
  let kept := exterior.erase outer
  have rightMost : b.val ≤ w.length := Nat.le_of_lt_succ b.isLt
  have outerHere : (outer = b ∧ b.val = w.length) ∨ (outer = a ∧ a.val = 0) := by
    rcases ports with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases terminal with zero | last
    · omega
    · exact Or.inl ⟨rfl, last⟩
    · exact Or.inr ⟨rfl, zero⟩
    · omega
  have outside (p : Gap w) : p ∈ exterior ↔ p.val ≤ a.val ∨ b.val ≤ p.val := by
    have other : direction ≠ goingRight w a.val := by unfold direction; cases goingRight w a.val <;> decide
    rw [DiagramCut.mem_pieceColumns, cut.doubled_hasGap_iff order (by exact Nat.lt_of_succ_lt before),
      ite_eq_right other]
  have keptOnPrefix (eq : outer = b) (last : b.val = w.length) (p : Gap w) :
      p ∈ kept ↔ p.val ≤ a.val := by
    rw [Finset.mem_erase, outside, eq]
    have bound := p.isLt
    have diff : p ≠ b ↔ p.val ≠ b.val := Fin.val_injective.ne_iff.symm
    rw [diff]
    omega
  have keptOnSuffix (eq : outer = a) (zero : a.val = 0) (p : Gap w) :
      p ∈ kept ↔ b.val ≤ p.val := by
    rw [Finset.mem_erase, outside, eq]
    have diff : p ≠ a ↔ p.val ≠ a.val := Fin.val_injective.ne_iff.symm
    rw [diff]
    omega
  have keepJunction (j : Fin w.length) (jExt : RetainedCut exterior j) : RetainedCut kept j := by
    obtain ⟨first, second⟩ := jExt
    have lo := (outside j.castSucc).mp first
    have hi := (outside j.succ).mp second
    change j.val ≤ a.val ∨ b.val ≤ j.val at lo
    change j.val + 1 ≤ a.val ∨ b.val ≤ j.val + 1 at hi
    have jb := j.isLt
    rcases outerHere with ⟨eq, last⟩ | ⟨eq, zero⟩
    · exact ⟨(keptOnPrefix eq last _).mpr (by change j.val ≤ a.val; omega),
        (keptOnPrefix eq last _).mpr (by change j.val + 1 ≤ a.val; omega)⟩
    · exact ⟨(keptOnSuffix eq zero _).mpr (by change b.val ≤ j.val; omega),
        (keptOnSuffix eq zero _).mpr (by change b.val ≤ j.val + 1; omega)⟩
  have turns (j : Fin w.length) (both : RetainedCut kept j) : (w.get j).switchWalls = false :=
    onlyTurns j ⟨(Finset.mem_erase.mp both.1).2, (Finset.mem_erase.mp both.2).2⟩
  have phase (p : Gap w) (pm : p ∈ kept) : rightEndParity w p = rightEndParity w inner := by
    rcases ports with ⟨atA, outerB⟩ | ⟨atB, outerA⟩
    · rw [atA]
      have last : b.val = w.length := by rw [outerB] at terminal; exact terminal.resolve_left (by omega)
      have member := keptOnPrefix outerB last
      exact phase_of_turn_interval (Fin.le_def.mpr ((member p).mp pm))
        (fun j _ hi => turns j ⟨(member _).mpr (Fin.le_def.mp (j.castSucc_le_succ.trans hi)),
          (member _).mpr (Fin.le_def.mp hi)⟩)
    · rw [atB]
      have zero : a.val = 0 := by rw [outerA] at terminal; exact terminal.resolve_right (by omega)
      have member := keptOnSuffix outerA zero
      exact (phase_of_turn_interval (Fin.le_def.mpr ((member p).mp pm))
        (fun j lo _ => turns j ⟨(member _).mpr (Fin.le_def.mp lo),
          (member _).mpr (Fin.le_def.mp (lo.trans j.castSucc_le_succ))⟩)).symm
  have innerMem : inner ∈ kept := by
    rcases ports with ⟨atA, outerB⟩ | ⟨atB, outerA⟩
    · rw [atA]
      have last : b.val = w.length := by rw [outerB] at terminal; exact terminal.resolve_left (by omega)
      exact (keptOnPrefix outerB last _).mpr le_rfl
    · rw [atB]
      have zero : a.val = 0 := by rw [outerA] at terminal; exact terminal.resolve_right (by omega)
      exact (keptOnSuffix outerA zero _).mpr le_rfl
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  obtain ⟨forest, contains, encloses⟩ := exists_turn_forest_of_ports_clear_of_same_page_turns
    (leaves := fun _ => False) order injective (fun {_ _} => stations) checked turns
    (fun _ no => no.elim) phase (some inner)
    (fun eq p mem different =>
      (Option.some.inj eq) ▸ below p (Finset.mem_erase.mp mem).1 (fun same => different (same.trans (Option.some.inj eq))))
    (fun no => no.elim)
  let full := add_outer_tunnel forest outer
  have inFull {p q} (pm : p ∈ kept) (qm : q ∈ kept) : full.inside p q ↔ forest.inside p q := by
    change p ≠ outer ∧ (q = outer ∨ forest.inside p q) ↔ forest.inside p q
    simp [(Finset.mem_erase.mp pm).1, (Finset.mem_erase.mp qm).1]
  have fullContains : TurnContainments x h exterior (fun _ => False) full.inside := by
    have turnMem {j : Fin w.length} (jExt : RetainedCut exterior j) :
        turnInner w.get j ∈ kept ∧ turnOuter w.get j ∈ kept := by
      obtain ⟨left, right⟩ := keepJunction j jExt
      refine ⟨?_, ?_⟩
      · rcases turnInner_mem w.get j with eq | eq
        · exact eq ▸ left
        · exact eq ▸ right
      · rcases turnOuter_mem w.get j with eq | eq
        · exact eq ▸ left
        · exact eq ▸ right
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p r pm rm overlap lt
      have pNot : p ≠ outer := by
        intro pIs
        rw [pIs] at lt
        by_cases eq : r = inner
        · exact (eq ▸ lt).not_gt low
        · have rn : r ≠ outer := fun eq => (eq ▸ lt).false
          exact (lt.trans ((below r rn eq).trans low)).false
      refine ⟨pNot, ?_⟩
      by_cases rIs : r = outer
      · exact Or.inl rIs
      · exact Or.inr (contains.overlaps (Finset.mem_erase.mpr ⟨pNot, pm⟩)
          (Finset.mem_erase.mpr ⟨rIs, rm⟩) overlap lt)
    · intro j atJ
      exact (inFull (turnMem atJ).1 (turnMem atJ).2).mpr (contains.turns (keepJunction j atJ))
    · intro j k atJ atK ne same h1 h2
      obtain ⟨innerJ, outerJ⟩ := turnMem atJ
      obtain ⟨innerK, outerK⟩ := turnMem atK
      exact (inFull innerJ innerK).mpr
        (contains.sameSide (keepJunction j atJ) (keepJunction k atK) ne same
          ((inFull outerK outerJ).mp h1) ((inFull innerJ outerK).mp h2))
    · rintro _ _ _ _ ⟨_, impossible, _⟩
      exact impossible.elim
  obtain ⟨out, bounded, realizes⟩ := bounded_order_of_turn_containments (first := first) fullContains onlyTurns
  exact ⟨out, bounded, fun _ _ pm qm lt ov => realizes _ _ (fullContains.overlaps pm qm ov lt),
    fun p pm po pi => realizes _ _ ((inFull (Finset.mem_erase.mpr ⟨po, pm⟩) innerMem).mpr
      (encloses rfl innerMem (Finset.mem_erase.mpr ⟨po, pm⟩) pi))⟩

end MapFolding.ComponentAssembly.TwoCeilingCut
