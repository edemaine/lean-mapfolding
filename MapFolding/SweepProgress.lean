import MapFolding.SweepHistory

/-! Inductive step, empty initial state, and completion for the book sweep
`History` invariant. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R : List (Column w)} {B C : Pages} {F G : Column w → Frame}
    {f : Frame} {n : Int} {k : Column w → Int}

private theorem tip_ne_of_inset {u v : Frame} (huv : Inset u v) (d e : Bool) :
    u.tip d ≠ v.tip e := by
  have hlo : v.tip false < u.tip false := huv.1
  have hhi : u.tip true < v.tip true := huv.2
  have ou : u.tip false < u.tip true := u.ord
  cases d <;> cases e <;> intro eq
  · exact lt_irrefl _ (eq ▸ hlo)
  · exact lt_irrefl _ (eq ▸ (ou.trans hhi))
  · exact lt_irrefl _ (eq ▸ (hlo.trans ou))
  · exact lt_irrefl _ (eq ▸ hhi)

private theorem chain_inset_of_ne {M : List (Column w)} {a b : Column w}
    (ch : Chain C f n (nodes G k M)) (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    Inset (G a) (G b) ∨ Inset (G b) (G a) := by
  induction M generalizing f n with
  | nil => exact (List.not_mem_nil ha).elim
  | cons c M ih =>
    obtain ⟨_, _, chM⟩ := ch.first
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · exact .inr (chM.all_inside (List.mem_map_of_mem hb'))
    · exact .inl (chM.all_inside (List.mem_map_of_mem ha'))
    · exact ih chM ha' hb'

private theorem gapLeft_le_markerPoint_castSucc (D : Scene x h) (i : Fin w.length) :
    x (gapLeft w i.castSucc) ≤ x (markerPoint i) := by
  have hord := D.order.gaps i.castSucc
  cases dir : goingRight w i.castSucc.val
  · simp only [gapLeft, dir, Bool.false_eq_true, ↓reduceIte]
    exact le_rfl
  · simp only [gapRight, dir, ↓reduceIte] at hord
    exact hord.le

private theorem gapLeft_le_markerPoint_succ (D : Scene x h) (i : Fin w.length) :
    x (gapLeft w i.succ) ≤ x (markerPoint i) := by
  have hord := D.order.gaps i.succ
  cases dir : goingRight w i.succ.val
  · simp only [gapRight, dir, Bool.false_eq_true, ↓reduceIte] at hord
    exact hord.le
  · simp only [gapLeft, dir, ↓reduceIte]
    exact le_rfl

private theorem tip_mem_pins_of_seam {a : Column w} (hs : B.seam (F a).lo (F a).hi) (d : Bool) :
    (F a).tip d ∈ B.pins := by
  cases d
  · exact (B.seam_mem hs).1
  · exact (B.seam_mem hs).2

/-- Advance `History` from abscissa `t` to `t + 1` across any sweep event. -/
theorem History.advance (D : Scene x h) (prev : History x t B F)
    (m : Slab x h (t+1) R) (ext : Grows B C)
    (same : ∀ g, x (gapLeft w g) < t → G g = F g)
    (make : ∀ g, x (gapLeft w g) = t → Fresh B C (G g))
    (done : ∀ i, AtColumn x t i → Recorded C G i)
    (ch : Chain C f n (nodes G k R)) : History x (t+1) C G where
  seam g hg := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt | heq
    · rw [same g hlt]
      exact ext.seam (prev.seam hlt)
    · exact (make g heq).1
  inj a b ha hb d e htip := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha' <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
    · rw [same a ha', same b hb'] at htip
      exact prev.inj ha' hb' d e htip
    · rw [same a ha'] at htip
      exact ((make b hb').2 e (htip ▸ tip_mem_pins_of_seam (prev.seam ha') d)).elim
    · rw [same b hb'] at htip
      exact ((make a ha').2 d (htip.symm ▸ tip_mem_pins_of_seam (prev.seam hb') e)).elim
    · by_cases hab : a = b
      · subst hab
        refine ⟨rfl, ?_⟩
        have oa := (G a).ord
        cases d <;> cases e
        · rfl
        · exact (lt_irrefl _ (htip ▸ oa)).elim
        · exact (lt_irrefl _ (htip.symm ▸ oa)).elim
        · rfl
      · have haR : a ∈ R := (m.mem a).mpr ⟨ha, by have := D.order.gaps a; omega⟩
        have hbR : b ∈ R := (m.mem b).mpr ⟨hb, by have := D.order.gaps b; omega⟩
        rcases chain_inset_of_ne ch haR hbR hab with huv | hvu
        · exact (tip_ne_of_inset huv d e htip).elim
        · exact (tip_ne_of_inset hvu e d htip.symm).elim
  step i hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hc : G i.castSucc = F i.castSucc :=
        same i.castSucc ((gapLeft_le_markerPoint_castSucc D i).trans_lt hlt)
      have hs : G i.succ = F i.succ :=
        same i.succ ((gapLeft_le_markerPoint_succ D i).trans_lt hlt)
      rcases prev.step hlt with ⟨r, hr, hsh⟩ | ⟨a, b, htp, hturn⟩
      · left
        refine ⟨r, hr, ?_⟩
        have hl : G (leftTunnelColumn w i) = F (leftTunnelColumn w i) := by
          unfold leftTunnelColumn
          split <;> assumption
        have hr' : G (rightTunnelColumn w i) = F (rightTunnelColumn w i) := by
          unfold rightTunnelColumn
          split <;> assumption
        rw [hl, hr']
        exact hsh.grow ext
      · right
        refine ⟨a, b, htp, ?_⟩
        rcases htp with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · rw [hc, hs]
          exact hturn.grow ext
        · rw [hs, hc]
          exact hturn.grow ext
    · exact done i heq

/-- The empty initial book satisfies `Built` at abscissa `0` with an empty slab. -/
theorem Built.zero (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Built x h 0 [] := by
  let B₀ : Pages :=
    { pins := ∅
      seam := fun _ _ => False
      link := fun _ _ _ => False
      seams := fun _ _ e => e.elim
      links := fun _ _ _ e => e.elim
      seam_mem := fun _ _ e => e.elim
      link_mem := fun _ _ _ e => e.elim }
  let f₀ : Frame := ⟨fun d => if d then 1 else 0, false, zero_lt_one⟩
  refine ⟨B₀, fun _ => f₀, f₀, 0,
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
     fun _ _ h => (Nat.not_lt_zero _ h).elim,
     fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    ⟨fun _ _ e => e.elim, fun _ _ _ e => e.elim, fun _ _ e => e.elim⟩,
    Chain.nil⟩

/-- Once the sweep passes all word points, `History` yields a `Complete` book. -/
theorem History.complete (hist : History x t B F) (past : ∀ p, x p < t) : Complete B F where
  seam g := hist.seam (past (gapLeft w g))
  inj := by
    rintro ⟨d, a⟩ ⟨e, b⟩ heq
    obtain ⟨rfl, rfl⟩ := hist.inj (past (gapLeft w a)) (past (gapLeft w b)) d e heq
    rfl
  step i := hist.step (past (markerPoint i))

end MapFolding.RayDiagram.Sweep.Book
