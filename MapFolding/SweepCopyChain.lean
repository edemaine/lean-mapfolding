import MapFolding.SweepMirror

/-! Restoring a `Chain` on a reflected copy `L.map m.copy` placed inside an
empty slot `(l, u)` after a ray-batch update `Added B C a z.page l u`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B C : Pages} {a g z f : Frame} {n : Int} {r : Ray} {l u : ℚ}
    {L : List Frame}

private theorem copy_ready {p : Bool} (m : Mirror a l u) (slot : Slot B l u)
    (e : Added B C a p l u) {b : Frame} (hbp : b.page = p)
    (hloc : ∀ d, l < (m.copy b).tip d ∧ (m.copy b).tip d < u)
    (hfresh : Fresh B C (m.copy b)) : Ready C (m.copy b) := by
  have hne : (m.copy b).page ≠ p := by
    change (!b.page) ≠ p
    rw [hbp]
    cases p <;> decide
  have hlink : C.link (m.copy b).page = B.link (m.copy b).page := e.other hne
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hface := C.seams hxy hfresh.1
    have hord := (m.copy b).ord
    unfold Between at hface
    unfold Frame.Has
    grind
  · intro d
    rw [hlink]
    exact slot.free (B.link_mem _) (hloc d).1 (hloc d).2
  · rw [hlink]
    exact slot.middle (B.link_mem _) (hloc false).1 (hloc false).2 (hloc true).1 (hloc true).2

private theorem restore_tail {p : Bool} (m : Mirror a l u) (slot : Slot B l u)
    (e : Added B C a p l u) {b : Frame} {L' : List Frame}
    (old : Chain B b 0 (plain L'))
    (hbp : b.page = p)
    (hloc_b : ∀ d, l < (m.copy b).tip d ∧ (m.copy b).tip d < u)
    (hpage : ∀ c ∈ L', c.page = p)
    (hloc : ∀ c ∈ L', ∀ d, l < (m.copy c).tip d ∧ (m.copy c).tip d < u)
    (draw : ∀ c ∈ L', Fresh B C (m.copy c)) :
    Chain C (m.copy b) 0 (plain (L'.map m.copy)) := by
  induction L' generalizing b with
  | nil => exact .nil
  | cons c rest ih =>
    cases old with
    | cons c₀ kid₀ _ tail₀ =>
      obtain rfl := c₀.zero.symm
      have hcp : c.page = p := hpage c List.mem_cons_self
      have hloc_c := hloc c List.mem_cons_self
      have hne : (m.copy b).page ≠ p := by
        change (!b.page) ≠ p
        rw [hbp]
        cases p <;> decide
      have hchild : Child C (m.copy b) (m.copy c) :=
        { inner := m.inner kid₀.inner
          page := by change (!c.page) = (!b.page); rw [hcp, hbp]
          access := by
            rw [e.other hne]
            exact slot.middle (B.link_mem _)
              (hloc_b false).1 (hloc_b false).2 (hloc_c false).1 (hloc_c false).2 }
      have hready : Ready C (m.copy c) :=
        copy_ready m slot e hcp hloc_c (draw c List.mem_cons_self)
      have htail := ih tail₀ hcp hloc_c
        (fun d hd => hpage d (List.mem_cons_of_mem _ hd))
        (fun d hd => hloc d (List.mem_cons_of_mem _ hd))
        (fun d hd => draw d (List.mem_cons_of_mem _ hd))
      exact .cons .nil hchild hready htail

theorem Mirror.restore (m : Mirror a l u) (mv : Moving B z a L)
    (old : Chain B z 0 (plain L)) (slot : Slot B l u) (e : Added B C a z.page l u)
    (draw : ∀ b ∈ L, Fresh B C (m.copy b))
    (credit : Credit C f n g) (pg : g.page = !z.page)
    (place : ∀ ⦃x⦄, l < x → x < u → g.Has x ∧ Face (C.link g.page) g.lo x) :
    Chain C f n (plain (L.map m.copy)) := by
  cases L with
  | nil => exact .nil
  | cons b L' =>
    cases old with
    | cons c₀ _ _ tail₀ =>
      obtain rfl := c₀.zero.symm
      have hbp : b.page = z.page := mv.page b List.mem_cons_self
      have hloc_b := m.loc mv List.mem_cons_self
      have hlo := place (hloc_b false).1 (hloc_b false).2
      have hhi := place (hloc_b true).1 (hloc_b true).2
      have hchild : Child C g (m.copy b) :=
        { inner := ⟨hlo.1.1, hhi.1.2⟩
          page := by change (!b.page) = g.page; rw [hbp, pg]
          access := hlo.2 }
      have hready : Ready C (m.copy b) :=
        copy_ready m slot e hbp hloc_b (draw b List.mem_cons_self)
      have htail := restore_tail m slot e tail₀ hbp hloc_b
        (fun c hc => mv.page c (List.mem_cons_of_mem _ hc))
        (fun c hc => m.loc mv (List.mem_cons_of_mem _ hc))
        (fun c hc => draw c (List.mem_cons_of_mem _ hc))
      exact .cons credit hchild hready htail

end MapFolding.RayDiagram.Sweep.Book
