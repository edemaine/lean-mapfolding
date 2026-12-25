import MapFolding.SweepWithin
import MapFolding.SweepSlots

/-! Preloading arbitrary reservations inside a ready frame, and splitting and
inspecting live `Chain`s. -/

namespace MapFolding.RayDiagram.Sweep.Book

open RayMatching

variable {B : Pages} {f g z : Frame} {n : Int} {L : List (Frame × Int)}

theorem Credit.inner (c : Credit B f n z) : z = f ∨ Inset z f := by
  induction c with
  | nil => exact .inl rfl
  | push _ _ res ih =>
    rcases ih with rfl | h
    · exact .inr res.inner
    · exact .inr (res.inner.trans h)

private theorem Ready.reserve (h : Ready B f) (r : Ray) : ∃ g, Reserve B f r g := by
  obtain ⟨u, huf, slot⟩ := Slot.left B f.ord
  obtain ⟨a, b, hla, hab, hbu⟩ := slot.pair
  let g : Frame := ⟨fun d => if d then b else a, !f.page, hab⟩
  have htip : ∀ d : Bool, f.lo < g.tip d ∧ g.tip d < u := by
    intro d
    cases d
    · exact ⟨hla, hab.trans hbu⟩
    · exact ⟨hla.trans hab, hbu⟩
  have hnoPin : ∀ x ∈ B.pins, ¬ g.Has x := by
    intro x hx hgx
    rcases slot.empty hx with hxl | hux
    · exact lt_irrefl _ ((hxl.trans_lt hla).trans hgx.1)
    · exact lt_irrefl _ (hgx.2.trans (hbu.trans_le hux))
  refine ⟨g, ⟨hla, hbu.trans_le huf⟩, rfl,
    fun d => slot.unused (htip d).1 (htip d).2,
    ⟨fun x y hxy => iff_of_false (hnoPin x (B.seam_mem hxy).1) (hnoPin y (B.seam_mem hxy).2),
     fun d => slot.free (B.link_mem _) (htip d).1 (htip d).2,
     slot.middle (B.link_mem _) hla (hab.trans hbu) (hla.trans hab) hbu⟩,
    slot.from_left (B.link_mem f.page) (h.free false)
      (htip (highSide f.page r)).1 (htip (highSide f.page r)).2⟩

private theorem Ready.preload_ray (h : Ready B f) (r : Ray) (k : Nat) :
    ∃ z, Credit B f ((k : Int) * r.turn) z := by
  induction k with
  | zero => exact ⟨f, by simpa using Credit.nil⟩
  | succ k ih =>
    obtain ⟨g, cg⟩ := ih
    obtain ⟨z, res⟩ := (cg.ready h).reserve r
    have hsign : 0 ≤ ((k : Int) * r.turn) * r.turn := by
      cases r <;> simp [Ray.turn]
    have heq : (k : Int) * r.turn + r.turn = ((k + 1 : Nat) : Int) * r.turn := by
      cases r <;> simp [Ray.turn]
      omega
    exact ⟨z, heq ▸ Credit.push cg hsign res⟩

theorem Ready.preload (h : Ready B f) (n : Int) : ∃ z, Credit B f n z := by
  cases n with
  | ofNat k =>
    obtain ⟨z, cz⟩ := h.preload_ray .north k
    have heq : (k : Int) * Ray.north.turn = Int.ofNat k := by simp [Ray.turn]
    exact ⟨z, heq ▸ cz⟩
  | negSucc k =>
    obtain ⟨z, cz⟩ := h.preload_ray .south (k + 1)
    have heq : ((k + 1 : Nat) : Int) * Ray.south.turn = Int.negSucc k := by
      simp [Ray.turn]; omega
    exact ⟨z, heq ▸ cz⟩

theorem Chain.split {P S : List (Frame × Int)} (ch : Chain B f n (P ++ S)) (h : Ready B f) :
    ∃ g k, Ready B g ∧ Chain B g k S ∧
      ∀ {C : Pages} {T : List (Frame × Int)}, Within B C g → Chain C g k T →
        Within B C f ∧ Chain C f n (P ++ T) := by
  induction P generalizing f n with
  | nil => exact ⟨f, n, h, ch, fun w ct => ⟨w, ct⟩⟩
  | cons p P ih =>
    rcases p with ⟨g₀, k₀⟩
    cases ch with
    | cons cred child rg tail =>
      obtain ⟨g, k, rg', chS, lift⟩ := ih tail rg
      refine ⟨g, k, rg', chS, fun w ct => ?_⟩
      obtain ⟨wg₀, chPT⟩ := lift w ct
      obtain ⟨wf, credC⟩ := cred.lift (wg₀.outer child.inner)
      exact ⟨wf, .cons credC (wg₀.child child) (wg₀.ready rg) chPT⟩

theorem Chain.first {g : Frame} {k : Int} {S : List (Frame × Int)}
    (ch : Chain B f n ((g, k) :: S)) : Inset g f ∧ Ready B g ∧ Chain B g k S := by
  cases ch with
  | cons cred child rg tail =>
    rcases cred.inner with rfl | hzf
    · exact ⟨child.inner, rg, tail⟩
    · exact ⟨child.inner.trans hzf, rg, tail⟩

theorem Chain.all_inside (ch : Chain B f n L) {g : Frame} {k : Int} (mem : (g, k) ∈ L) :
    Inset g f := by
  induction ch with
  | nil => exact (List.not_mem_nil mem).elim
  | @cons f' _ _ g' _ _ cred child _ _ ih =>
    have hinner : Inset g' f' := by
      rcases cred.inner with rfl | hzf
      · exact child.inner
      · exact child.inner.trans hzf
    rcases List.mem_cons.mp mem with eq | tailMem
    · cases eq
      exact hinner
    · exact (ih tailMem).trans hinner

end MapFolding.RayDiagram.Sweep.Book
