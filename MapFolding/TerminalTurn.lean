import MapFolding.TunnelInsertion
import MapFolding.RayExtension
import MapFolding.RayReversal
import MapFolding.BoundaryFiniteCaps

/-! A terminal east or west crease adds no restriction to static
foldability. Its new walls can hug the old terminal walls. -/

namespace MapFolding

open StackAssembly TunnelWallOrder TunnelInsertion

variable {n : Nat} {first : Bool} {word : Fin (n + 1) → Junction}

private def prefixWall (p : Wall n) : Wall (n + 1) :=
  (p.1, p.2.castSucc)

private theorem prefix_phase (i : Fin (n + 1)) :
    tunnelPhase first word i.castSucc = tunnelPhase first (word ∘ Fin.castSucc) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change tunnelPhase first word j.castSucc.succ =
      tunnelPhase first (word ∘ Fin.castSucc) j.succ
    rw [tunnelPhase_succ, tunnelPhase_succ, ih]
    rfl

private theorem prefix_link (j : Fin n) (a : Bool) :
    link word j.castSucc a = Prod.map prefixWall prefixWall (link (word ∘ Fin.castSucc) j a) :=
  rfl

private theorem exists_layout_before_terminal_with_comparisons (layout : TunnelWallOrder first word) :
    ∃ earlier : TunnelWallOrder first (word ∘ Fin.castSucc), ∀ p q,
      earlier.wallRank p < earlier.wallRank q ↔ layout.wallRank (prefixWall p) < layout.wallRank (prefixWall q) := by
  let coord (p : Wall n) := (layout.wallRank (prefixWall p)).val
  have distinct : Function.Injective coord := by
    intro p q eq
    have same := layout.distinct (Fin.ext eq)
    exact Prod.ext (congrArg (fun p : Wall (n + 1) => p.1) same)
      (Fin.ext (congrArg (fun p : Wall (n + 1) => p.2.val) same))
  have laminar {i j : Fin (n + 1)} (ne : i ≠ j) :
      LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j) :=
    layout.laminar (fun eq => ne (Fin.ext (congrArg (fun k : Fin (n + 2) => k.val) eq)))
  have step (j : Fin n) : TunnelStep ((word ∘ Fin.castSucc) j)
      (tunnelPhase first (word ∘ Fin.castSucc) j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) := by
    rw [← prefix_phase]
    exact layout.step j.castSucc
  have links (j k : Fin n) (ne : j ≠ k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link (word ∘ Fin.castSucc) j a) (link (word ∘ Fin.castSucc) k b) := by
    have different : j.castSucc ≠ k.castSucc :=
      fun eq => ne (Fin.ext (congrArg (fun t : Fin (n + 1) => t.val) eq))
    exact layout.links j.castSucc k.castSucc different side a b
  exact exists_wall_order_of_coordinates (first := first)
    (word := word ∘ Fin.castSucc) coord distinct (fun i => layout.ordered i.castSucc) laminar step links

private theorem exists_layout_before_terminal (layout : TunnelWallOrder first word) :
    Nonempty (TunnelWallOrder first (word ∘ Fin.castSucc)) := by
  obtain ⟨result,_⟩ := exists_layout_before_terminal_with_comparisons layout
  exact ⟨result⟩

/-- The new terminal walls can lie next to the old ones, preserving
the order of the prefix and the nesting of every other tunnel in the old port. -/
theorem TunnelWallOrder.exists_layout_after_terminal_turn_with_nesting
    (layout : TunnelWallOrder first (word ∘ Fin.castSucc))
    (east : Bool) (kind : word (Fin.last n) = if east then .east else .west) :
    ∃ result : TunnelWallOrder first word,
      (∀ p q : Wall n, result.wallRank (p.1, p.2.castSucc) < result.wallRank (q.1, q.2.castSucc) ↔
        layout.wallRank p < layout.wallRank q) ∧
      ∀ i : Fin (n + 1), i ≠ Fin.last n →
        ((InsideTunnel (wallInterval result.wallRank i.castSucc)
          (wallInterval result.wallRank (Fin.last (n + 1))) ↔
          InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last n))) ∧
        (InsideTunnel (wallInterval result.wallRank (Fin.last (n + 1)))
          (wallInterval result.wallRank i.castSucc) ↔
          InsideTunnel (wallInterval layout.wallRank (Fin.last n)) (wallInterval layout.wallRank i))) := by
  let rank (p : Wall n) := (layout.wallRank p).val
  let port := Fin.last n
  let new := Fin.last (n + 1)
  let coord (p : Wall (n + 1)) : Nat :=
    Fin.lastCases (if p.1 = east then 3 * rank (p.1, port) + 2 else 3 * rank (p.1, port) + 4)
      (fun i => 3 * rank (p.1, i) + 3) p.2
  have oldCoord (p : Wall n) : coord (prefixWall p) = 3 * rank p + 3 := by
    simp [coord, prefixWall]
  have newCoord (a : Bool) : coord (a, new) =
      if a = east then 3 * rank (a, port) + 2 else 3 * rank (a, port) + 4 := by
    simp [coord, new]
  have oldLt (p q : Wall n) :
      coord (prefixWall p) < coord (prefixWall q) ↔ rank p < rank q := by
    rw [oldCoord, oldCoord]
    omega
  have bounds (a : Bool) : 3 * rank (a, port) + 2 ≤ coord (a, new) ∧
      coord (a, new) ≤ 3 * rank (a, port) + 4 := by
    rw [newCoord]
    split <;> omega
  have rankDistinct : Function.Injective rank := fun _ _ eq => layout.distinct (Fin.ext eq)
  have near (a : Bool) {p : Wall n} (away : p.2 ≠ port) :
      (coord (a, new) < coord (prefixWall p) ↔ rank (a, port) < rank p) ∧
      (coord (prefixWall p) < coord (a, new) ↔ rank p < rank (a, port)) := by
    have ne : rank p ≠ rank (a, port) := fun eq => away (congrArg Prod.snd (rankDistinct eq))
    have h := bounds a
    rw [oldCoord]
    omega
  have newOrdered : coord (false, new) < coord (true, new) := by
    have a := bounds false
    have b := bounds true
    have order : rank (false, port) < rank (true, port) := layout.ordered port
    omega
  have distinct : Function.Injective coord := by
    rintro ⟨a, i⟩ ⟨b, j⟩ eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · cases a <;> cases b
      · rfl
      · exact (newOrdered.ne eq).elim
      · exact (newOrdered.ne eq.symm).elim
      · rfl
    · change coord (a, new) = coord (prefixWall (b, _)) at eq
      rw [newCoord, oldCoord] at eq
      split at eq <;> omega
    · change coord (prefixWall (a, _)) = coord (b, new) at eq
      rw [oldCoord, newCoord] at eq
      split at eq <;> omega
    · rename_i i j
      change coord (prefixWall (a, i)) = coord (prefixWall (b, j)) at eq
      rw [oldCoord, oldCoord] at eq
      exact congrArg prefixWall (rankDistinct (by omega : rank (a, i) = rank (b, j)))
  have ordered (i : Fin (n + 2)) : coord (false, i) < coord (true, i) := by
    induction i using Fin.lastCases with
    | last => exact newOrdered
    | cast i => exact (oldLt (false, i) (true, i)).mpr (layout.ordered i)
  have terminalStep : TunnelStep (word (Fin.last n)) (tunnelPhase first word port.castSucc)
      (coordinateInterval coord port.castSucc) (coordinateInterval coord new) := by
    rw [kind]
    change TunnelStep (if east then .east else .west) _
      (coord (prefixWall (false, port)), coord (prefixWall (true, port)))
      (coord (false, new), coord (true, new))
    simp only [oldCoord, newCoord]
    cases east <;> simp [TunnelStep, InsideTunnel]
  have laminarNew (i : Fin (n + 1)) :
      LaminarTunnels (coordinateInterval coord new) (coordinateInterval coord i.castSucc) := by
    by_cases away : i = port
    · subst i
      rw [kind] at terminalStep
      cases east
      · exact Or.inr (Or.inr (Or.inr terminalStep))
      · exact Or.inr (Or.inr (Or.inl terminalStep))
    change LaminarTunnels (coord (false, new), coord (true, new))
      (coord (prefixWall (false, i)), coord (prefixWall (true, i)))
    have cmp (a b : Bool) := near a (p := (b, i)) away
    simpa only [LaminarTunnels, BelowTunnel, InsideTunnel, wallInterval,
      (cmp _ _).1, (cmp _ _).2] using (layout.laminar (i := port) (j := i) (Ne.symm away))
  have laminar {i j : Fin (n + 2)} (ne : i ≠ j) :
      LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j) := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (ne rfl).elim
    · exact laminarNew _
    · exact (laminarNew _).symm
    · rename_i i j
      change LaminarTunnels (coord (prefixWall (false, i)), coord (prefixWall (true, i)))
        (coord (prefixWall (false, j)), coord (prefixWall (true, j)))
      simpa only [LaminarTunnels, InsideTunnel, BelowTunnel, oldLt, wallInterval] using
        layout.laminar (fun eq => ne (congrArg Fin.castSucc eq))
  have step (j : Fin (n + 1)) :
      TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) := by
    induction j using Fin.lastCases with
    | last => exact terminalStep
    | cast j =>
      rw [prefix_phase]
      change TunnelStep ((word ∘ Fin.castSucc) j) (tunnelPhase first (word ∘ Fin.castSucc) j.castSucc)
        (coord (prefixWall (false, j.castSucc)), coord (prefixWall (true, j.castSucc)))
        (coord (prefixWall (false, j.succ)), coord (prefixWall (true, j.succ)))
      cases label : (word ∘ Fin.castSucc) j <;>
        cases phase : tunnelPhase first (word ∘ Fin.castSucc) j.castSucc <;>
        simpa only [label, phase, TunnelStep, InsideTunnel, BelowTunnel, oldLt, wallInterval,
          Bool.false_eq_true, ↓reduceIte] using layout.step j
  have terminalLink (a : Bool) : link word (Fin.last n) a = (prefixWall (a, port), (a, new)) := by
    cases east <;> simp [link, kind, prefixWall, Junction.switchWalls, port, new]
  have terminalClear (k : Fin n) (side : (Fin.last n).val % 2 = k.castSucc.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word (Fin.last n) a) (link word k.castSucc b) := by
    have different : Fin.last n ≠ k.castSucc := fun eq => k.isLt.ne' (congrArg Fin.val eq)
    obtain ⟨left, right, _, _⟩ := separated_cuts different side
    let l := link (word ∘ Fin.castSucc) k b
    have lLeft : l.1.2 ≠ port := fun eq => left (congrArg Fin.castSucc eq.symm)
    have lRight : l.2.2 ≠ port := fun eq => right (congrArg Fin.castSucc eq.symm)
    let x := prefixWall l.1
    let y := prefixWall l.2
    let p := prefixWall (a, port)
    let q : Wall (n + 1) := (a, new)
    have px : coord x ≠ coord p := fun eq =>
      lLeft (Fin.ext (congrArg (fun w : Wall (n + 1) => w.2.val) (distinct eq)))
    have py : coord y ≠ coord p := fun eq =>
      lRight (Fin.ext (congrArg (fun w : Wall (n + 1) => w.2.val) (distinct eq)))
    have qx : coord x ≠ coord q := fun eq => by
      have impossible := congrArg (fun w : Wall (n + 1) => (w.2 : Nat)) (distinct eq)
      change (l.1.2 : Nat) = n + 1 at impossible
      exact (l.1.2.isLt.ne impossible).elim
    have qy : coord y ≠ coord q := fun eq => by
      have impossible := congrArg (fun w : Wall (n + 1) => (w.2 : Nat)) (distinct eq)
      change (l.2.2 : Nat) = n + 1 at impossible
      exact (l.2.2.isLt.ne impossible).elim
    rw [terminalLink, prefix_link]
    change ¬ Alternates (coord p) (coord q) (coord x) (coord y)
    have avoids : ¬ Alternates (coord x) (coord y) (coord p) (coord q) := by
      apply (not_alternates_iff_between_walls px qx py qy).mpr
      simp only [BetweenWalls, x, y, p, q, oldLt, (near a lLeft).1, (near a lLeft).2,
        (near a lRight).1, (near a lRight).2]
    exact fun cross => avoids (Or.symm cross)
  have links (j k : Fin (n + 1)) (different : j ≠ k) (side : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word j a) (link word k b) := by
    induction j using Fin.lastCases <;> induction k using Fin.lastCases
    · exact (different rfl).elim
    · exact terminalClear _ side a b
    · exact fun crossing => terminalClear _ side.symm b a (Or.symm crossing)
    · rename_i j k
      have ne : j ≠ k := fun eq => different (congrArg Fin.castSucc eq)
      rw [prefix_link, prefix_link]
      exact fun crossing => layout.links j k ne side a b
        ((alternates_of_comparisons oldLt _ _ _ _).mp crossing)
  obtain ⟨result, compare⟩ := exists_wall_order_of_coordinates coord distinct ordered laminar step links
  refine ⟨result, fun p q => (compare (prefixWall p) (prefixWall q)).trans (oldLt p q), fun i away => ?_⟩
  constructor
  · exact and_congr ((compare (false, new) (prefixWall (false, i))).trans (near false away).1)
      ((compare (prefixWall (true, i)) (true, new)).trans (near true away).2)
  · exact and_congr ((compare (prefixWall (false, i)) (false, new)).trans (near false away).2)
      ((compare (true, new) (prefixWall (true, i))).trans (near true away).1)

/-- Appending a turn preserves the prefix order and which old tunnels
lie inside the terminal tunnel. -/
theorem TunnelWallOrder.exists_layout_after_terminal_turn
    (layout : TunnelWallOrder first (word ∘ Fin.castSucc))
    (east : Bool) (kind : word (Fin.last n) = if east then .east else .west) :
    ∃ result : TunnelWallOrder first word,
      (∀ p q : Wall n, result.wallRank (p.1, p.2.castSucc) < result.wallRank (q.1, q.2.castSucc) ↔
        layout.wallRank p < layout.wallRank q) ∧
      ∀ i : Fin (n + 1), i ≠ Fin.last n →
        (InsideTunnel (wallInterval result.wallRank i.castSucc)
          (wallInterval result.wallRank (Fin.last (n + 1))) ↔
          InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last n))) := by
  obtain ⟨out, compare, nested⟩ := layout.exists_layout_after_terminal_turn_with_nesting east kind
  exact ⟨out, compare, fun i ne => (nested i ne).1⟩

/-- If both terminal walls are exposed, append an outermost west turn
while preserving the order of all the prefix walls. -/
theorem TunnelWallOrder.exists_enclosing_terminal_west_preserving_order
    (west : word (Fin.last n) = .west)
    (layout : TunnelWallOrder first (word ∘ Fin.castSucc))
    (expose : layout.TerminalPageExposed) :
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc) < full.wallRank (b.1, b.2.castSucc) ↔
        layout.wallRank a < layout.wallRank b) ∧
      ∀ i : Fin (n + 2), i ≠ Fin.last (n + 1) →
        InsideTunnel (wallInterval full.wallRank i) (wallInterval full.wallRank (Fin.last (n + 1))) := by
  classical
  let new := Fin.last (n + 1)
  let port := Fin.last n
  let columns := (Finset.univ : Finset (Fin (n + 2))).erase new
  have absent : new ∉ columns := by simp [columns]
  have inside (i : Fin (n + 1)) : i.castSucc ∈ columns := by
    simp [columns, new, Fin.castSucc_ne_last]
  have oldColumn {i : Fin (n + 2)} (mem : i ∈ columns) : ∃ p : Fin (n + 1), i = p.castSucc := by
    induction i using Fin.lastCases with
    | last => exact (absent mem).elim
    | cast i => exact ⟨i,rfl⟩
  have oldCut {k : Fin (n + 1)} (kept : RetainedCut columns k) : ∃ j : Fin n, k = j.castSucc := by
    induction k using Fin.lastCases with
    | last => exact (absent kept.2).elim
    | cast j => exact ⟨j,rfl⟩
  have onlyEnd {j : Fin (n + 1)} (inc : IncidentCut columns new j) : j = Fin.last n := by
    rcases inc with ⟨wrong,_⟩ | ⟨last,_⟩
    · exact (Fin.castSucc_ne_last j wrong).elim
    · exact Fin.succ_injective _ last
  have turns : EnclosingTurns columns new word := by
    intro j incident
    rw [onlyEnd incident,ite_eq_right (Fin.castSucc_ne_last _)]
    exact west
  have atNew : portColumn new (Fin.last n) = port.castSucc :=
    ite_eq_right (Fin.castSucc_ne_last _)
  let condition (p : PartialWallOrder first word columns) :=
    ∀ j k : Fin (n + 1), IncidentCut columns new j → RetainedCut columns k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word k b
        ¬ BetweenWalls (p.coord e.1) (p.coord e.2) (p.coord (a, portColumn new j))
  let coord (p : Wall (n + 1)) : Nat :=
    Fin.lastCases 0 (fun i => (layout.wallRank (p.1, i)).val) p.2
  have oldCoord (p : Wall n) : coord (prefixWall p) = (layout.wallRank p).val := by
    simp [coord,prefixWall]
  have oldInterval (i : Fin (n + 1)) :
      coordinateInterval coord i.castSucc = wallInterval layout.wallRank i :=
    Prod.ext (oldCoord (false,i)) (oldCoord (true,i))
  have distinct : Set.InjOn coord {p | p.2 ∈ columns} := by
    intro p pm q qm eq
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    change i ∈ columns at pm
    change j ∈ columns at qm
    obtain ⟨u,iu⟩ := @oldColumn i pm
    obtain ⟨v,jv⟩ := @oldColumn j qm
    rw [iu,jv] at eq ⊢
    change coord (prefixWall (a,u)) = coord (prefixWall (b,v)) at eq
    rw [oldCoord,oldCoord] at eq
    exact congrArg prefixWall (layout.distinct (Fin.ext eq))
  let p : PartialWallOrder first word columns := {
    coord := coord
    distinct := distinct
    ordered := fun i mem => by
      obtain ⟨q,rfl⟩ := oldColumn mem
      change coord (prefixWall (false,q)) < coord (prefixWall (true,q))
      rw [oldCoord,oldCoord]
      exact layout.ordered q
    laminar := by
      intro i j im jm ne
      obtain ⟨p,rfl⟩ := oldColumn im
      obtain ⟨q,rfl⟩ := oldColumn jm
      rw [oldInterval,oldInterval]
      exact layout.laminar (fun same => ne (congrArg Fin.castSucc same))
    step := by
      intro k kept
      obtain ⟨j,rfl⟩ := oldCut kept
      rw [prefix_phase]
      change TunnelStep ((word ∘ Fin.castSucc) j) (tunnelPhase first (word ∘ Fin.castSucc) j.castSucc)
        (coordinateInterval coord j.castSucc.castSucc) (coordinateInterval coord j.succ.castSucc)
      rw [oldInterval,oldInterval]
      exact layout.step j
    links := by
      intro k l km lm ne side a b
      obtain ⟨j,rfl⟩ := oldCut km
      obtain ⟨t,rfl⟩ := oldCut lm
      rw [prefix_link,prefix_link]
      simpa only [linkCrosses, Prod.map_fst, Prod.map_snd, oldCoord, link] using
        layout.links j t (fun same => ne (congrArg Fin.castSucc same)) side a b
  }
  have free : condition p := by
    intro j k incident kept side a b
    rw [onlyEnd incident] at side ⊢
    obtain ⟨t,rfl⟩ := oldCut kept
    rw [atNew, prefix_link]
    let e := link (word ∘ Fin.castSucc) t b
    change ¬ BetweenWalls (coord (prefixWall e.1)) (coord (prefixWall e.2)) (coord (prefixWall (a,port)))
    simpa only [oldCoord, e, port] using expose t side.symm a b
  obtain ⟨q,agrees,encloses⟩ := (outermost_extension_iff_exposed p absent turns).mpr free
  have all (i : Fin (n + 2)) : i ∈ insert new columns := by
    by_cases eq : i = new <;> simp [columns, eq]
  obtain ⟨full,compare⟩ := q.complete all
  refine ⟨full, ?_, fun i ne => ?_⟩
  · intro a b
    exact (compare (all _) (all _)).trans ((agrees (inside a.2) (inside b.2)).trans (by
      change coord (prefixWall a) < coord (prefixWall b) ↔ layout.wallRank a < layout.wallRank b
      rw [oldCoord, oldCoord]
      exact Iff.rfl))
  · have box := encloses i (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ i⟩)
    exact ⟨(compare (all _) (all _)).mpr box.1,(compare (all _) (all _)).mpr box.2⟩

/-- The new tunnel at a final west turn can enclose the entire stack
exactly when the prefix admits a layout with both terminal walls
exposed on the new turn's folded side. -/
theorem exists_enclosing_terminal_west_iff (west : word (Fin.last n) = .west) :
    (∃ layout : TunnelWallOrder first word, ∀ i : Fin (n + 2), i ≠ Fin.last (n + 1) →
      InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last (n + 1)))) ↔
    (∃ layout : TunnelWallOrder first (word ∘ Fin.castSucc), layout.TerminalPageExposed) := by
  constructor
  · rintro ⟨layout, encloses⟩
    obtain ⟨earlier, compare⟩ := exists_layout_before_terminal_with_comparisons layout
    refine ⟨earlier, fun k side a b => ?_⟩
    have distinct : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
    have transport := layout.link_endpoints_between_iff distinct side b a
    have left := encloses k.castSucc.castSucc (Fin.castSucc_ne_last _)
    have right := encloses k.succ.castSucc (Fin.castSucc_ne_last _)
    have lower := layout.ordered k.castSucc.castSucc
    have upper := layout.ordered k.succ.castSucc
    have outside : ¬ BetweenWalls (layout.wallRank (b, k.castSucc.castSucc)).val
        (layout.wallRank (b ^^ (word k.castSucc).switchWalls, k.succ.castSucc)).val
        (layout.wallRank (a, Fin.last (n + 1))).val := by
      cases a <;> cases b <;> cases (word k.castSucc).switchWalls <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          InsideTunnel, wallInterval, BetweenWalls] at left right ⊢ <;> omega
    have rightIndex : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    have lastIndex : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [rightIndex, lastIndex] at transport
    have free := mt transport.mp (by simpa only [west, Junction.switchWalls, Bool.xor_false] using outside)
    simpa only [link, Function.comp_apply, BetweenWalls, ← Fin.lt_def, compare, prefixWall] using free
  · rintro ⟨layout, exposed⟩
    obtain ⟨full, _, encloses⟩ := TunnelWallOrder.exists_enclosing_terminal_west_preserving_order west layout exposed
    exact ⟨full, encloses⟩

/-- Appending an east or west crease preserves and reflects static flat
foldability. Restricting a stack to the prefix needs no condition on
the final crease. -/
theorem flatFoldable_iff_before_terminal_turn (first : Bool) (word : Fin (n + 1) → Junction)
    (turn : word (Fin.last n) = .east ∨ word (Fin.last n) = .west) :
    FlatFoldable (Assignment.fromJunctions first word) ↔
      FlatFoldable (Assignment.fromJunctions first (word ∘ Fin.castSucc)) := by
  rw [flatFoldable_iff_tunnelWallOrder, flatFoldable_iff_tunnelWallOrder]
  refine ⟨fun ⟨layout⟩ => exists_layout_before_terminal layout, fun ⟨layout⟩ => ?_⟩
  rcases turn with east | west
  · obtain ⟨out, _, _⟩ := layout.exists_layout_after_terminal_turn true east
    exact ⟨out⟩
  · obtain ⟨out, _, _⟩ := layout.exists_layout_after_terminal_turn false west
    exact ⟨out⟩

/-- Static flat foldability of a compass word is unchanged by appending
an east or west turn. -/
theorem flatFoldable_iff_append_terminal_turn (first : Bool) (w : List Junction) (east : Bool) :
    FlatFoldable (Assignment.fromJunctions first (w ++ [if east then Junction.east else .west]).get) ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  let turn := if east then Junction.east else .west
  let post := w ++ [turn]
  have length : post.length = w.length + 1 := by simp [post]
  let extended (j : Fin (w.length + 1)) : Junction := post.get (j.cast length.symm)
  have castLength (m : Nat) (eq : post.length = m) :
      FlatFoldable (Assignment.fromJunctions first post.get) ↔
        FlatFoldable (Assignment.fromJunctions first (fun j : Fin m => post.get (j.cast eq.symm))) := by
    subst m
    rfl
  have prefixEq : extended ∘ Fin.castSucc = w.get := by
    funext j
    change (w ++ [turn]).get _ = w.get j
    simp [List.get_eq_getElem, List.getElem_append_left, j.isLt]
  have lastEq : extended (Fin.last w.length) = turn := by
    change (w ++ [turn]).get _ = turn
    simp [List.get_eq_getElem, List.getElem_append_right]
  have lastTurn : extended (Fin.last w.length) = .east ∨ extended (Fin.last w.length) = .west := by
    rw [lastEq]
    cases east <;> simp [turn]
  have result := flatFoldable_iff_before_terminal_turn first extended lastTurn
  rw [prefixEq] at result
  exact (castLength _ length).trans result

/-- Restrict a flat stack to the columns of a prefix. -/
theorem flatFoldable_of_append (first : Bool) (w suffix : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first (w ++ suffix).get)) :
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  have removeLast (u : List Junction) (k : Junction)
      (full : FlatFoldable (Assignment.fromJunctions first (u ++ [k]).get)) :
      FlatFoldable (Assignment.fromJunctions first u.get) := by
    let post := u ++ [k]
    let extended (m : Nat) (eq : post.length = m) (j : Fin m) := post.get (j.cast eq.symm)
    have castFolded (m : Nat) (eq : post.length = m) :
        FlatFoldable (Assignment.fromJunctions first (extended m eq)) := by
      subst m
      exact full
    let length : post.length = u.length + 1 := by simp [post]
    have prefixEq : extended (u.length + 1) length ∘ Fin.castSucc = u.get := by
      funext j
      simp [extended, post, List.get_eq_getElem, List.getElem_append_left, j.isLt]
    obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first _).mp (castFolded _ length)
    apply (flatFoldable_iff_tunnelWallOrder first _).mpr
    rw [← prefixEq]
    exact exists_layout_before_terminal layout
  let foldable (v : List Junction) := FlatFoldable (Assignment.fromJunctions first v.get)
  change foldable w
  change foldable (w ++ suffix) at folded
  induction suffix generalizing w with
  | nil => simpa only [List.append_nil] using folded
  | cons k suffix ih =>
    have reassoc : w ++ k :: suffix = (w ++ [k]) ++ suffix := by simp
    rw [reassoc] at folded
    exact removeLast w k (ih (w ++ [k]) folded)

/-- A contiguous factor inherits static foldability from the full word. -/
theorem flatFoldable_of_factor (first : Bool) (leading w trailing : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get)) :
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  let foldable (v : List Junction) := FlatFoldable (Assignment.fromJunctions first v.get)
  change foldable (leading ++ (w ++ trailing)) at folded
  have trimmed := flatFoldable_of_append first (leading ++ w) trailing
    (by simpa only [List.append_assoc] using folded : foldable ((leading ++ w) ++ trailing))
  have reversed := (flatFoldable_iff_reverseWord first (leading ++ w)).mp trimmed
  change foldable (reverseWord (leading ++ w)) at reversed
  rw [reverseWord_append] at reversed
  exact (flatFoldable_iff_reverseWord first w).mpr
    (flatFoldable_of_append first (reverseWord w) (reverseWord leading) reversed)

/-- A suffix consisting entirely of east and west turns can be omitted
when testing static flat foldability. -/
theorem flatFoldable_iff_append_terminal_turns (first : Bool) (w suffix : List Junction)
    (turns : ∀ j ∈ suffix, j = .east ∨ j = .west) :
    FlatFoldable (Assignment.fromJunctions first (w ++ suffix).get) ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  let foldable (v : List Junction) := FlatFoldable (Assignment.fromJunctions first v.get)
  change foldable (w ++ suffix) ↔ foldable w
  induction suffix generalizing w with
  | nil => exact Iff.of_eq (congrArg foldable (List.append_nil w))
  | cons j suffix ih =>
    have head : FlatFoldable (Assignment.fromJunctions first (w ++ [j]).get) ↔
        FlatFoldable (Assignment.fromJunctions first w.get) := by
      rcases turns j List.mem_cons_self with rfl | rfl
      · exact flatFoldable_iff_append_terminal_turn first w true
      · exact flatFoldable_iff_append_terminal_turn first w false
    have tail := ih (w ++ [j]) (fun k mem => turns k (List.mem_cons_of_mem _ mem))
    exact (Iff.of_eq (congrArg foldable (List.append_assoc w [j] suffix).symm)).trans (tail.trans head)

/-- Every accepted prefix remains accepted after adding an east or
west turn at its free endpoint. -/
theorem GluingCandidate.solveWordCached_append_turn {w : List Junction}
    (accepted : GluingCandidate.solveWordCached w = true) (east : Bool) :
    GluingCandidate.solveWordCached (w ++ [if east then .east else .west]) = true := by
  obtain ⟨runs, rfl, valid⟩ := (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram w).mp accepted
  exact (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_append_turn valid east)

/-- An accepted word remains accepted after any suffix of east and
west turns. -/
theorem GluingCandidate.solveWordCached_append_turns {w suffix : List Junction}
    (accepted : GluingCandidate.solveWordCached w = true)
    (turns : ∀ j ∈ suffix, j = .east ∨ j = .west) :
    GluingCandidate.solveWordCached (w ++ suffix) = true := by
  induction suffix generalizing w with
  | nil => simpa using accepted
  | cons j suffix ih =>
    have head : GluingCandidate.solveWordCached (w ++ [j]) = true := by
      rcases turns j List.mem_cons_self with rfl | rfl
      · exact GluingCandidate.solveWordCached_append_turn accepted true
      · exact GluingCandidate.solveWordCached_append_turn accepted false
    simpa only [List.append_assoc, List.singleton_append] using
      ih head (fun k mem => turns k (List.mem_cons_of_mem _ mem))

/-- The cached solver gives the same result when a compass word is read
from the other endpoint. -/
theorem GluingCandidate.solveWordCached_reverseWord (w : List Junction) :
    GluingCandidate.solveWordCached (reverseWord w) = GluingCandidate.solveWordCached w := by
  have accepts (v : List Junction) (yes : GluingCandidate.solveWordCached v = true) :
      GluingCandidate.solveWordCached (reverseWord v) = true := by
    obtain ⟨runs, rfl, checked⟩ := (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram v).mp yes
    exact (GluingCandidate.AcceptedGap.solveWordCached_iff_diagram _).mpr
      (RayDiagram.exists_check_reverseWord checked)
  exact Bool.eq_iff_iff.mpr
    ⟨fun yes => by simpa only [reverseWord_reverseWord] using accepts (reverseWord w) yes, accepts w⟩

private theorem turns_reverseWord {w : List Junction} (turns : ∀ j ∈ w, j = .east ∨ j = .west) :
    ∀ j ∈ reverseWord w, j = .east ∨ j = .west := by
  intro j mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  rcases turns k (List.mem_reverse.mp hk) with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A prefix consisting entirely of east and west turns can be omitted
when testing static flat foldability. -/
theorem flatFoldable_iff_prepend_terminal_turns (first : Bool) (leading w : List Junction)
    (turns : ∀ j ∈ leading, j = .east ∨ j = .west) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ w).get) ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  let folded (v : List Junction) := FlatFoldable (Assignment.fromJunctions first v.get)
  calc
    folded (leading ++ w) ↔ folded (reverseWord (leading ++ w)) :=
      flatFoldable_iff_reverseWord first _
    _ ↔ folded (reverseWord w ++ reverseWord leading) :=
      Iff.of_eq (congrArg folded (reverseWord_append leading w))
    _ ↔ folded (reverseWord w) :=
      flatFoldable_iff_append_terminal_turns first _ _ (turns_reverseWord turns)
    _ ↔ folded w := (flatFoldable_iff_reverseWord first w).symm

/-- An accepted word remains accepted after prepending east and west turns. -/
theorem GluingCandidate.solveWordCached_prepend_turns {w leading : List Junction}
    (accepted : GluingCandidate.solveWordCached w = true)
    (turns : ∀ j ∈ leading, j = .east ∨ j = .west) :
    GluingCandidate.solveWordCached (leading ++ w) = true := by
  rw [← solveWordCached_reverseWord (leading ++ w), reverseWord_append]
  exact solveWordCached_append_turns (by rwa [solveWordCached_reverseWord]) (turns_reverseWord turns)

private def nwePrefix : List RayDiagram.Run :=
  [⟨2, 8, 0, [(5, .north)]⟩, ⟨8, 4, 3, []⟩, ⟨4, 6, 2, []⟩]

/-- The last unmarked run of this NWEE diagram hides a marker from an
earlier constrained segment. Deleting it exposes the imbalance. -/
theorem terminal_turn_deletion_can_lose_balance :
    RayDiagram.word nwePrefix = [.north, .west, .east] ∧
    RayDiagram.balancedSegments nwePrefix = false ∧
    RayDiagram.check (nwePrefix ++ [⟨6, 0, 1, []⟩]) = true ∧
    RayDiagram.word (nwePrefix ++ [⟨6, 0, 1, []⟩]) = [.north, .west, .east, .east] := by
  decide

/-- Two terminal turns can add nested tunnels inside a terminal roof.
Every old tunnel inside the roof lies inside both new tunnels. -/
theorem TunnelWallOrder.exists_layout_after_terminal_east_west
    {n : Nat} {first : Bool} {word : Fin (n + 2) → Junction}
    (base : TunnelWallOrder first (word ∘ Fin.castSucc ∘ Fin.castSucc))
    (east : word (Fin.last n).castSucc = .east) (west : word (Fin.last (n + 1)) = .west) :
    let outer : Fin (n + 3) := (Fin.last n).castSucc.castSucc
    let trough : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    let tip : Fin (n + 3) := Fin.last (n + 2)
    ∃ full : TunnelWallOrder first word,
      (∀ a b : Wall n, full.wallRank (a.1, a.2.castSucc.castSucc) <
        full.wallRank (b.1, b.2.castSucc.castSucc) ↔ base.wallRank a < base.wallRank b) ∧
      InsideTunnel (wallInterval full.wallRank trough) (wallInterval full.wallRank tip) ∧
      InsideTunnel (wallInterval full.wallRank tip) (wallInterval full.wallRank outer) ∧
      ∀ p : Fin (n + 1), p ≠ Fin.last n →
        InsideTunnel (wallInterval base.wallRank p) (wallInterval base.wallRank (Fin.last n)) →
        InsideTunnel (wallInterval full.wallRank p.castSucc.castSucc) (wallInterval full.wallRank trough) ∧
        InsideTunnel (wallInterval full.wallRank p.castSucc.castSucc) (wallInterval full.wallRank tip) := by
  obtain ⟨middle, firstOrder, firstIn⟩ :=
    exists_layout_after_terminal_turn (word := word ∘ Fin.castSucc) base true east
  obtain ⟨full, secondOrder, secondIn⟩ := exists_layout_after_terminal_turn (word := word) middle false west
  let outer := (Fin.last n).castSucc.castSucc
  let trough := (Fin.last (n + 1)).castSucc
  let tip := Fin.last (n + 2)
  let I := wallInterval full.wallRank
  have middleIn : InsideTunnel (wallInterval middle.wallRank (Fin.last (n + 1)))
      (wallInterval middle.wallRank (Fin.last n).castSucc) := by
    have step := middle.step (Fin.last n)
    change TunnelStep (word (Fin.last n).castSucc) _ _ _ at step
    rw [east] at step
    exact step
  have westTurn : InsideTunnel (I trough) (I tip) := by
    have step := full.step (Fin.last (n + 1))
    rw [west] at step
    exact step
  have underOuter : InsideTunnel (I trough) (I outer) :=
    ⟨(secondOrder (false,(Fin.last n).castSucc) (false,Fin.last (n + 1))).mpr middleIn.1,
      (secondOrder (true,Fin.last (n + 1)) (true,(Fin.last n).castSucc)).mpr middleIn.2⟩
  have underTip : InsideTunnel (I tip) (I outer) := by
    have ne : tip ≠ outer := (Fin.castSucc_ne_last (Fin.last n).castSucc).symm
    rcases full.laminar ne with separate | separate | inside | contains
    · have valid := full.ordered trough
      simp only [I, InsideTunnel, BelowTunnel, wallInterval] at underOuter westTurn separate ⊢
      omega
    · have valid := full.ordered trough
      simp only [I, InsideTunnel, BelowTunnel, wallInterval] at underOuter westTurn separate ⊢
      omega
    · exact inside
    · have middleContains := (secondIn (Fin.last n).castSucc (Fin.castSucc_ne_last _)).mp contains
      exact (Nat.lt_asymm middleContains.1 middleIn.1).elim
  refine ⟨full, fun a b => (secondOrder (a.1,a.2.castSucc) (b.1,b.2.castSucc)).trans (firstOrder a b),
    westTurn, underTip, ?_⟩
  intro p ne under
  have inMiddle := (firstIn p ne).mpr under
  exact ⟨⟨(secondOrder (false,Fin.last (n + 1)) (false,p.castSucc)).mpr inMiddle.1,
    (secondOrder (true,p.castSucc) (true,Fin.last (n + 1))).mpr inMiddle.2⟩,
    (secondIn p.castSucc (Fin.castSucc_ne_last _)).mpr inMiddle⟩

end MapFolding
