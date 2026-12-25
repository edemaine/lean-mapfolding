import MapFolding.SweepEvents
import MapFolding.SweepCounter

/-! Basic structural properties of `Slab`: existence at every abscissa, the
empty initial slab at zero, endpoint identification on arrival/departure, and
occupation below non-last or prefix elements. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R : List (Column w)}

private def insertDesc (h : RunIndex w → Nat) (a : Column w) :
    List (Column w) → List (Column w)
  | [] => [a]
  | b :: bs => if altitude h b < altitude h a then a :: b :: bs else b :: insertDesc h a bs

private theorem mem_insertDesc (a c : Column w) (xs : List (Column w)) :
    c ∈ insertDesc h a xs ↔ c = a ∨ c ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons b bs ih =>
    simp only [insertDesc]
    split
    · simp
    · simp only [List.mem_cons, ih]
      tauto

private theorem pairwise_insertDesc {a : Column w} {xs : List (Column w)}
    (hs : xs.Pairwise (fun u v => altitude h v < altitude h u))
    (hne : ∀ b ∈ xs, altitude h a ≠ altitude h b) :
    (insertDesc h a xs).Pairwise (fun u v => altitude h v < altitude h u) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons b bs ih =>
    simp only [insertDesc]
    obtain ⟨hb_bs, hbs⟩ := List.pairwise_cons.mp hs
    split
    · rename_i hba
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcb
      · exact hba
      · exact Nat.lt_trans (hb_bs c hcb) hba
    · rename_i hnlt
      have hab : altitude h a < altitude h b :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnlt) (hne b List.mem_cons_self)
      refine List.pairwise_cons.mpr ⟨?_, ih hbs fun c hc => hne c (List.mem_cons_of_mem _ hc)⟩
      intro c hc
      rcases (mem_insertDesc a c bs).mp hc with rfl | hcb
      · exact hab
      · exact hb_bs c hcb

private theorem active_eq_of_altitude (D : Scene x h) {a b : Column w}
    (ha : Active x t a) (hb : Active x t b) (same : altitude h a = altitude h b) : a = b := by
  cases t with
  | zero => exact (Nat.not_lt_zero _ ha.1).elim
  | succ u =>
    exact Live.eq_of_altitude D.order D.inj (active_succ.mp ha) (active_succ.mp hb) same

theorem Slab.zero (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Slab x h 0 [] :=
  ⟨fun g => by simp [Active], List.Pairwise.nil⟩

theorem Scene.slab (D : Scene x h) (t : Nat) : ∃ L, Slab x h t L := by
  classical
  let xs : List (Column w) := (Finset.univ.filter (fun g => Active x t g)).toList
  have hnodup : xs.Nodup := Finset.nodup_toList _
  have hmem : ∀ g, g ∈ xs ↔ Active x t g := fun g => by
    simp [xs]
  suffices ∀ ys : List (Column w), ys.Nodup → (∀ g ∈ ys, Active x t g) →
      ∃ L : List (Column w), (∀ g, g ∈ L ↔ g ∈ ys) ∧
        L.Pairwise (fun a b => altitude h b < altitude h a) by
    obtain ⟨L, hLmem, hLsort⟩ := this xs hnodup fun g hg => (hmem g).mp hg
    exact ⟨L, fun g => (hLmem g).trans (hmem g), hLsort⟩
  intro ys
  induction ys with
  | nil =>
    intro _ _
    exact ⟨[], fun _ => Iff.rfl, List.Pairwise.nil⟩
  | cons a ys ih =>
    intro hnd hact
    obtain ⟨ha_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    obtain ⟨L, hLmem, hLsort⟩ := ih hnd_ys fun g hg => hact g (List.mem_cons_of_mem _ hg)
    refine ⟨insertDesc h a L, fun g => ?_, pairwise_insertDesc hLsort ?_⟩
    · rw [mem_insertDesc, hLmem, List.mem_cons]
    · intro b hb heq
      have hb_ys : b ∈ ys := (hLmem b).mp hb
      have hab : a = b := active_eq_of_altitude D (hact a List.mem_cons_self)
        (hact b (List.mem_cons_of_mem _ hb_ys)) heq
      exact ha_not (hab ▸ hb_ys)

theorem Slab.occupied (s : Slab x h t L) {g : Column w}
    (hg : g ∈ L) (notlast : L.getLast? ≠ some g) : Occupied x h t g := by
  suffices ∀ M : List (Column w), M.Pairwise (fun a b => altitude h b < altitude h a) →
      g ∈ M → M.getLast? ≠ some g → ∃ a ∈ M, altitude h a < altitude h g by
    obtain ⟨a, haM, hlt⟩ := this L s.sorted hg notlast
    exact ⟨a, (s.mem a).mp haM, hlt⟩
  intro M
  induction M with
  | nil =>
    intro _ hmem _
    exact (List.not_mem_nil hmem).elim
  | cons u M ih =>
    intro hsort hmem hnl
    cases M with
    | nil =>
      rcases List.mem_singleton.mp hmem with rfl
      exact (hnl rfl).elim
    | cons v vs =>
      obtain ⟨hu, hrest⟩ := List.pairwise_cons.mp hsort
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨v, List.mem_cons_of_mem _ List.mem_cons_self, hu v List.mem_cons_self⟩
      · have hnl' : (v :: vs).getLast? ≠ some g := by
          simpa [List.getLast?_cons_cons] using hnl
        obtain ⟨a, ha, hlt⟩ := ih hrest hmem' hnl'
        exact ⟨a, List.mem_cons_of_mem _ ha, hlt⟩

theorem Slab.start_eq (l : Slab x h t L) (m : Slab x h (t + 1) R) {g : Column w}
    (out : g ∉ L) (mem : g ∈ R) : x (gapLeft w g) = t := by
  have h1 : ¬ Active x t g := fun h => out ((l.mem g).mpr h)
  have h2 : Active x (t + 1) g := (m.mem g).mp mem
  unfold Active at h1 h2
  omega

theorem Slab.end_eq (l : Slab x h t L) (m : Slab x h (t + 1) R) {g : Column w}
    (mem : g ∈ L) (out : g ∉ R) : x (gapRight w g) = t := by
  have h1 : Active x t g := (l.mem g).mp mem
  have h2 : ¬ Active x (t + 1) g := fun h => out ((m.mem g).mpr h)
  unfold Active at h1 h2
  omega

theorem Slab.occupied_prefix {P S : List (Column w)}
    (s : Slab x h t (P ++ S)) (ne : S ≠ []) {g : Column w} (mem : g ∈ P) :
    Occupied x h t g := by
  cases S with
  | nil => exact (ne rfl).elim
  | cons a S' =>
    have ha : a ∈ P ++ (a :: S') := List.mem_append_right P List.mem_cons_self
    have hlt : altitude h a < altitude h g :=
      (List.pairwise_append.mp s.sorted).2.2 g mem a List.mem_cons_self
    exact ⟨a, (s.mem a).mp ha, hlt⟩

end MapFolding.RayDiagram.Sweep
