import MapFolding.SweepUpdate
import MapFolding.SweepMirror

/-! Lifting a local ray-batch move across an arbitrary duplicate-free prefix
of unchanged gaps in a `Chain`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {F : Column w → Frame} {P : List (Column w)}
    {B : Pages} {f : Frame} {n : Int} {A : List Frame} {r : Ray}

theorem Chain.lift_ray (root : Ready B f)
    (ch : Chain B f n (nodes F (counter x h t) P ++ plain A))
    (nodup : P.Nodup)
    (move : ∀ {g k}, Ready B g → Chain B g k (plain A) →
      ∃ (C : Pages) (M : Frame → Frame), Within B C g ∧
        (∀ a ∈ A, Fresh B C (M a) ∧ Shifted C r a (M a)) ∧
        Chain C g (k + r.turn) (plain (A.map M))) :
    ∃ (C : Pages) (M : Frame → Frame) (n' : Int), Within B C f ∧
      (∀ a ∈ A, Fresh B C (M a) ∧ Shifted C r a (M a)) ∧
      Chain C f n' (nodes F (nextRay x h t P r) P ++ plain (A.map M)) := by
  refine P.reverseRecOn ?_ ?_ ch nodup
  · intro ch _
    obtain ⟨C, M, wf, hM, ch'⟩ := move root ch
    exact ⟨C, M, n + r.turn, wf, hM, ch'⟩
  · intro P' b _ ch nodup
    have hch : Chain B f n
        (nodes F (counter x h t) P' ++ ((F b, counter x h t b) :: plain A)) := by
      simpa only [nodes_append, nodes_cons, nodes_nil, List.append_assoc, List.cons_append,
        List.nil_append] using ch
    obtain ⟨g, k, _, chS, lift⟩ := hch.split root
    cases chS with
    | cons cred child rFb tail =>
      obtain ⟨C, M, wFb, hM, tail'⟩ := move rFb tail
      obtain ⟨wg, credC⟩ := cred.lift (wFb.outer child.inner)
      have chS' : Chain C g k ((F b, counter x h t b + r.turn) :: plain (A.map M)) :=
        .cons credC (wFb.child child) (wFb.ready rFb) tail'
      obtain ⟨wf, chFull⟩ := lift wg chS'
      have hb_not : b ∉ P' := by
        intro hb
        exact (List.nodup_append.mp nodup).2.2 b hb b List.mem_cons_self rfl
      have hlast : (P' ++ [b]).getLast? = some b := by simp
      have hpref : nodes F (counter x h t) P' =
          nodes F (nextRay x h t (P' ++ [b]) r) P' := by
        refine nodes_congr (fun _ _ => rfl) fun u hu => ?_
        have hub : b ≠ u := fun eq => hb_not (eq ▸ hu)
        simp only [nextRay, List.mem_append_left _ hu, ↓reduceIte, hlast, Option.some.injEq,
          hub, ↓reduceIte]
      have hlast_val : nextRay x h t (P' ++ [b]) r b = counter x h t b + r.turn := by
        simp only [nextRay, List.mem_append_right _ List.mem_cons_self, ↓reduceIte, hlast]
      have hlist :
          nodes F (counter x h t) P' ++ ((F b, counter x h t b + r.turn) :: plain (A.map M)) =
          nodes F (nextRay x h t (P' ++ [b]) r) (P' ++ [b]) ++ plain (A.map M) := by
        rw [hpref, ← hlast_val]
        simp only [nodes_append, nodes_cons, nodes_nil, List.append_assoc, List.cons_append,
          List.nil_append]
      exact ⟨C, M, n, wf, hM, hlist ▸ chFull⟩

end MapFolding.RayDiagram.Sweep.Book
