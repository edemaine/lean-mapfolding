import MapFolding.FastSearch

/-! Specification of the suffix summary `Preprocess.scan`: its `adjacent` bit
detects a consecutive `EW` infix and its `valley` bit detects an `EW`
subsequence. -/

namespace MapFolding.GluingCandidate.Preprocess

open List

private theorem scan_startsWest (w : List Junction) :
    (scan w).startsWest = true ↔ w.head? = some .west := by
  cases w with
  | nil => simp [scan]
  | cons a t => cases a <;> simp [scan, note]

private theorem scan_hasWest (w : List Junction) :
    (scan w).hasWest = true ↔ .west ∈ w := by
  induction w with
  | nil => simp [scan]
  | cons a t ih =>
    simp only [scan, List.foldr_cons, note, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    change a = .west ∨ (scan t).hasWest = true ↔ .west = a ∨ .west ∈ t
    rw [ih, eq_comm]

theorem scan_adjacent (w : List Junction) :
    (scan w).adjacent = true ↔ [.east, .west] <:+: w := by
  induction w with
  | nil =>
    simp [scan]
  | cons a t ih =>
    simp only [scan, List.foldr_cons, note, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    change (a = .east ∧ (scan t).startsWest = true) ∨ (scan t).adjacent = true ↔ _
    rw [scan_startsWest, ih]
    constructor
    · rintro (⟨rfl, ht⟩ | ⟨p, s, h⟩)
      · cases t with
        | nil => simp at ht
        | cons b t' =>
          simp only [List.head?_cons, Option.some.injEq] at ht
          subst ht
          exact ⟨[], t', rfl⟩
      · exact ⟨a :: p, s, by simpa using congrArg (a :: ·) h⟩
    · rintro ⟨p, s, h⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨rfl, rfl⟩
      | cons x p' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact .inr ⟨p', s, h.2⟩

theorem scan_valley (w : List Junction) :
    (scan w).valley = true ↔ [.east, .west] <+ w := by
  induction w with
  | nil =>
    simp [scan]
  | cons a t ih =>
    simp only [scan, List.foldr_cons, note, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    change (a = .east ∧ (scan t).hasWest = true) ∨ (scan t).valley = true ↔ _
    rw [scan_hasWest, ih]
    constructor
    · rintro (⟨rfl, hmem⟩ | hsub)
      · exact List.Sublist.cons_cons .east (List.singleton_sublist.mpr hmem)
      · exact List.Sublist.cons a hsub
    · intro hsub
      cases hsub with
      | cons _ h => exact .inr h
      | cons_cons _ h => exact .inl ⟨rfl, List.singleton_sublist.mp h⟩

theorem scan_short (u : List Junction)
    (rays : u = [] ∨
      (u.head?.any Junction.switchWalls = true ∧ u.getLast?.any Junction.switchWalls = true))
    (h : u.length ≤ 4) :
    (scan u).adjacent = true ∨ (scan u).valley = false := by
  cases hv : (scan u).valley
  · exact .inr rfl
  · left
    rw [scan_adjacent]
    have hsub : [.east, .west] <+ u := (scan_valley u).mp hv
    cases u with
    | nil => exact (by simpa using hsub.length_le : False).elim
    | cons a t =>
      obtain ⟨hhead, hlast⟩ := rays.resolve_left (List.cons_ne_nil a t)
      have ha_ne : a ≠ .east := by
        rintro rfl
        simp [Junction.switchWalls] at hhead
      have hsub_t : [.east, .west] <+ t := by
        cases hsub with
        | cons _ ht => exact ht
        | cons_cons _ _ => exact (ha_ne rfl).elim
      have ht_ne : t ≠ [] := by
        rintro rfl
        exact (by simpa using hsub_t.length_le : False)
      obtain ⟨m, b, ht_eq⟩ : ∃ m b, t = m ++ [b] :=
        ⟨t.dropLast, t.getLast ht_ne, (List.dropLast_append_getLast ht_ne).symm⟩
      have hlast_b : (a :: t).getLast? = some b := by
        rw [ht_eq, ← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hb_ne : b ≠ .west := by
        rintro rfl
        simp [hlast_b, Junction.switchWalls] at hlast
      have hsub_rev : [.west, .east] <+ b :: m.reverse := by
        have hr := hsub_t.reverse
        rw [ht_eq] at hr
        simpa using hr
      have hsub_m : [.east, .west] <+ m := by
        cases hsub_rev with
        | cons _ hm => simpa using hm.reverse
        | cons_cons _ _ => exact (hb_ne rfl).elim
      have hlen_m : ([Junction.east, Junction.west] : List Junction).length = m.length := by
        have hle := hsub_m.length_le
        rw [List.length_cons, ht_eq, List.length_append, List.length_singleton] at h
        simp only [List.length_cons, List.length_nil] at hle ⊢
        omega
      have hm_eq : m = [.east, .west] := (hsub_m.eq_of_length hlen_m).symm
      refine ⟨[a], [b], ?_⟩
      rw [ht_eq, hm_eq]
      rfl

end MapFolding.GluingCandidate.Preprocess
