import MapFolding.EnclosedTwoCeilingAssembly
import MapFolding.SeparatedExteriorOrders

/-! Join a rooted exterior at a ray before two ceilings. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram DiagramSeparator StackAssembly TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- A ray before the lower ceiling joins two exterior blocks. Each
block rises to its root. A later private gap meeting the initial block
also receives a rising path from the near ray port. -/
def HasRootedExteriorBeforeCeilings (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  q.val + 1 < g.val ∧ ∃ j : Fin w.length,
    j.val + 1 < q.val ∧ (w.get j).switchWalls = true ∧
    (∀ p s : Gap w, p ≤ j.castSucc → (j.succ ≤ s ∧ s < q) ∨ g < s → GapOverlap x p s →
      Rising x h j.succ s) ∧
    (∀ p : Gap w, (j.succ ≤ p ∧ p < q) ∨ g < p → Rising x h p q) ∧
    (∀ p : Gap w, p < j.castSucc → Rising x h p j.castSucc)

def prefixRayPartition (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (space : q.val + 1 < g.val) (j : Fin w.length) (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true) :
    ExteriorRayPartition (w := w) (DiagramCut.pieceColumns (x := fun p => 2 * x p)
      (cut := 2 * cut.left + 1) (!goingRight w q.val)) q g := by
  classical
  let outside := DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.left + 1) (!goingRight w q.val)
  let near := Finset.univ.filter fun p : Gap w => (j.succ ≤ p ∧ p ≤ q) ∨ g < p
  let far := Finset.Iic j.castSucc
  have outsideIff (p : Gap w) : p ∈ outside ↔ p.val ≤ q.val ∨ g.val ≤ p.val := by
    have side : (!goingRight w q.val) ≠ goingRight w q.val := by cases goingRight w q.val <;> decide
    have earlier : q < g := Nat.lt_of_succ_lt space
    change p ∈ DiagramCut.pieceColumns (x := fun p => 2 * x p) (cut := 2 * cut.swap.left + 1) (!goingRight w q.val) ↔ _
    rw [DiagramCut.mem_pieceColumns, cut.swap.doubled_hasGap_iff order earlier, ite_eq_right side]
  have nearIff (p : Gap w) : p ∈ near ↔ (j.val + 1 ≤ p.val ∧ p.val ≤ q.val) ∨ g.val < p.val := by
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have farIff (p : Gap w) : p ∈ far ↔ p.val ≤ j.val := Finset.mem_Iic
  have mainIff (p : Gap w) : p ∈ insert g near ↔
      j.val < p.val ∧ (p.val ≤ q.val ∨ g.val ≤ p.val) := by
    rw [Finset.mem_insert, nearIff, ← Fin.val_inj]
    omega
  have union : insert g near ∪ far = outside := by
    ext p
    rw [Finset.mem_union, mainIff, farIff, outsideIff]
    omega
  refine {
    near := near
    far := far
    ray := j
    nearPort := j.succ
    farPort := j.castSucc
    nearMem := (nearIff _).mpr (Or.inl ⟨le_rfl, before.le⟩)
    farMem := (farIff _).mpr le_rfl
    innerMem := (nearIff _).mpr (Or.inl ⟨before.le, le_rfl⟩)
    portDifferent := fun eq => before.ne (congrArg Fin.val eq)
    outerAbsent := ?_
    apart := ?_
    partition := union
    rayKind := ray
    ports := Or.inr ⟨rfl, rfl⟩
    classify := ?_
  }
  · intro mem
    rw [Finset.mem_union, nearIff, farIff] at mem
    omega
  · refine Finset.disjoint_left.mpr (fun p np fp => ?_)
    have n := (nearIff p).mp np
    have f := (farIff p).mp fp
    omega
  · intro k kept
    rcases eq_or_ne k j with rfl | different
    · exact Or.inl rfl
    have left := (outsideIff k.castSucc).mp kept.1
    have right := (outsideIff k.succ).mp kept.2
    have unequal : k.val ≠ j.val := Fin.val_injective.ne different
    by_cases early : k < j
    · have index : k.val < j.val := early
      exact Or.inr (Or.inr ⟨(farIff _).mpr index.le, (farIff _).mpr index⟩)
    · have index : j.val < k.val := lt_of_le_of_ne (Fin.le_def.mp (le_of_not_gt early)) unequal.symm
      exact Or.inr (Or.inl ⟨(mainIff _).mpr ⟨index, left⟩,
        (mainIff _).mpr ⟨index.trans_le (Nat.le_succ _), right⟩⟩)

/-- A rising cut needs two exterior junctions for a single cap at a
terminal upper ceiling, and three for two caps at an interior one. -/
theorem exists_layout_of_rising_cut_with_exterior_room (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (fits : HasExteriorWallOrder e x h g q short) (before : q < g)
    (room : 2 ≤ q.val ∨ (0 < q.val ∧ g.val + 2 ≤ w.length))
    (cover : goingRight w q.val = e.entering.forward → cut.HasEnclosedExteriorWallOrder h e)
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have details := fits
  obtain ⟨words, prefixRead, suffixRead, _, _, _, ports, _, leftHeight, rightHeight, head, _⟩ := details
  have atPorts : words.leftPort = q ∧ words.rightPort = g := by
    rcases ports with ⟨left, right⟩ | ports
    · have ordered : words.leftPort.val ≤ words.rightPort.val := by
        change words.before.length ≤ words.before.length + words.excursion.length
        omega
      rw [left, right] at ordered
      exact ((show q.val < g.val from before).not_ge ordered).elim
    · exact ports
  have rise : e.entering.height < e.leaving.height := by
    rw [atPorts.1] at leftHeight
    rw [atPorts.2] at rightHeight
    rwa [← leftHeight, ← rightHeight]
  have heading : goingRight w q.val = e.entering.forward := by rwa [atPorts.1] at head
  have count (runs : List Run) : (runs.map (fun r => r.marks.length + 1)).sum ≤
      runs.length + 4 * (runs.map (fun r => r.marks.length)).sum := by
    induction runs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have prefixLength : words.before.length = q.val := congrArg Fin.val atPorts.1
  have suffixLength : words.before.length + words.excursion.length + words.after.length = w.length := by
    simpa only [List.length_append] using (congrArg List.length words.originalRead).symm
  have rightIndex : words.before.length + words.excursion.length = g.val := congrArg Fin.val atPorts.2
  have pre := count e.pre
  have post := count e.post
  by_cases last : g.val = w.length
  · have budget : InteriorCapsFit e .initial := by
      left
      simp only [ReturnCaps.cost, List.length_append, List.map_append, List.sum_append]
      omega
    exact cut.exists_layout_of_rising_exterior_order order injective low below fits rise budget
      (Or.inr last) (cover heading) first
  · have beforeLast := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) last
    have budget : InteriorCapsFit e .both := by
      left
      simp only [ReturnCaps.cost, List.length_append, List.map_append, List.sum_append]
      omega
    exact cut.exists_layout_of_double_capped_interior_and_enclosed_exterior order injective low fits rise budget
      (cover heading) first

/-- Enclose a rooted exterior and join it to the rising interior. -/
theorem exists_layout_of_rooted_prefix_at_ceilings (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (exterior : ∃ (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
      (short : List Junction), HasExteriorWallOrder e x h g q short)
    (shape : HasRootedExteriorBeforeCeilings x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨space, j, before, ray, cross, near, far⟩ := shape
  obtain ⟨e, short, fits⟩ := exterior
  let split := cut.prefixRayPartition order space j before ray
  have nearLocation (p : Gap w) (mem : p ∈ split.near) (neq : p ≠ q) : (j.succ ≤ p ∧ p < q) ∨ g < p := by
    have idx : (j.val + 1 ≤ p.val ∧ p.val ≤ q.val) ∨ g.val < p.val := by
      simpa only [split, prefixRayPartition, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def,
        Fin.val_succ] using mem
    have different : p.val ≠ q.val := Fin.val_injective.ne neq
    change (j.val + 1 ≤ p.val ∧ p.val < q.val) ∨ g.val < p.val
    omega
  have nearPaths (p : Gap w) (mem : p ∈ split.near) (neq : p ≠ q) : Rising x h p q :=
    near p (nearLocation p mem neq)
  have farPaths (p : Gap w) (mem : p ∈ split.far) (neq : p ≠ split.farPort) : Rising x h p split.farPort :=
    far p (lt_of_le_of_ne (Finset.mem_Iic.mp mem) neq)
  have crossPaths (p : Gap w) (pm : p ∈ split.near) (neq : p ≠ q) (s : Gap w) (sm : s ∈ split.far)
      (overlap : GapOverlap x p s) : Rising x h split.nearPort p :=
    cross s p (Finset.mem_Iic.mp sm) (nearLocation p pm neq) overlap.symm
  exact cut.exists_layout_of_rising_cut_with_exterior_room order injective low below fits
    (Nat.lt_of_succ_lt space) (Or.inl (by omega))
    (cut.enclosed_exterior_of_rooted_partition split low below nearPaths farPaths crossPaths fits) first

end MapFolding.ComponentAssembly.TwoCeilingCut
