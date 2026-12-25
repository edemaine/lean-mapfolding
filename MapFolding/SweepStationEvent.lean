import MapFolding.SweepEvents
import MapFolding.StackRayCoordinates

/-! Non-ray sweep transitions (`station_event`): when no ray marker lies at
abscissa `t`, at most one station point lies at `t`, and the slab transition
from `t` to `t + 1` is `idle` (no point at `t`), `start`/`stop` (a word
endpoint), or `birth`/`death` of a consecutive turn pair (a turn station,
whose consecutiveness follows from `height_outside_turn_of_through`). -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R : List (Column w)}

private theorem pairwise_nodup {L : List (Column w)}
    (hs : L.Pairwise (fun a b => altitude h b < altitude h a)) : L.Nodup :=
  hs.imp (by rintro a b lt rfl; exact lt_irrefl _ lt)

/-- Two lists strictly sorted by descending `altitude h` with identical
membership are equal. -/
private theorem sorted_eq_of_mem_iff {L₁ L₂ : List (Column w)}
    (h1 : L₁.Pairwise (fun a b => altitude h b < altitude h a))
    (h2 : L₂.Pairwise (fun a b => altitude h b < altitude h a))
    (hmem : ∀ g, g ∈ L₁ ↔ g ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs => exact (List.not_mem_nil ((hmem b).mpr List.mem_cons_self)).elim
  | cons a as ih =>
    cases L₂ with
    | nil => exact (List.not_mem_nil ((hmem a).mp List.mem_cons_self)).elim
    | cons b bs =>
      have ha_all := (List.pairwise_cons.mp h1).1
      have h1' := (List.pairwise_cons.mp h1).2
      have hb_all := (List.pairwise_cons.mp h2).1
      have h2' := (List.pairwise_cons.mp h2).2
      have hab : a = b := by
        by_contra hne
        have haR : a ∈ bs :=
          (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hbL : b ∈ as :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        exact Nat.lt_asymm (hb_all a haR) (ha_all b hbL)
      subst hab
      congr 1
      apply ih h1' h2'
      intro g
      have hna : a ∉ as := (List.nodup_cons.mp (pairwise_nodup h1)).1
      have hnb : a ∉ bs := (List.nodup_cons.mp (pairwise_nodup h2)).1
      by_cases hga : g = a
      · subst hga; exact iff_of_false hna hnb
      · have hg := hmem g
        simp only [List.mem_cons, hga, false_or] at hg
        exact hg

/-- Inserting a single new column into a strictly descending list produces
`P ++ S` and `P ++ (a :: S)`. -/
private theorem sorted_insert_one {L₁ L₂ : List (Column w)} {a : Column w}
    (h1 : L₁.Pairwise (fun u v => altitude h v < altitude h u))
    (h2 : L₂.Pairwise (fun u v => altitude h v < altitude h u))
    (hna : a ∉ L₁) (ha : a ∈ L₂)
    (hmem : ∀ g, g ∈ L₂ ↔ g = a ∨ g ∈ L₁) :
    ∃ P S : List (Column w), L₁ = P ++ S ∧ L₂ = P ++ (a :: S) := by
  obtain ⟨P, S, rfl⟩ := List.mem_iff_append.mp ha
  have hsub : (P ++ S).Pairwise (fun u v => altitude h v < altitude h u) :=
    h2.sublist (by simp)
  have hnd : (P ++ a :: S).Nodup := pairwise_nodup h2
  have hnaPS : a ∉ P ++ S := by
    rw [List.nodup_append] at hnd
    intro hmemA
    rcases List.mem_append.mp hmemA with hp | hs
    · exact hnd.2.2 a hp a List.mem_cons_self rfl
    · exact (List.nodup_cons.mp hnd.2.1).1 hs
  have heq : L₁ = P ++ S := by
    apply sorted_eq_of_mem_iff h1 hsub
    intro g
    by_cases hga : g = a
    · subst hga; exact iff_of_false hna hnaPS
    · have hg := hmem g
      simp only [List.mem_append, List.mem_cons, hga, false_or] at hg ⊢
      exact hg.symm
  exact ⟨P, S, heq, rfl⟩

/-- Inserting two new columns `a, b` (`altitude h b < altitude h a`) with no
existing element strictly between them produces `P ++ S` and
`P ++ (a :: b :: S)`. -/
private theorem sorted_insert_pair {L₁ L₂ : List (Column w)} {a b : Column w}
    (h1 : L₁.Pairwise (fun u v => altitude h v < altitude h u))
    (h2 : L₂.Pairwise (fun u v => altitude h v < altitude h u))
    (hlt : altitude h b < altitude h a)
    (hna : a ∉ L₁) (hnb : b ∉ L₁) (ha : a ∈ L₂) (hb : b ∈ L₂)
    (hmem : ∀ g, g ∈ L₂ ↔ g = a ∨ g = b ∨ g ∈ L₁)
    (hclear : ∀ c ∈ L₁, altitude h a < altitude h c ∨ altitude h c < altitude h b) :
    ∃ P S : List (Column w), L₁ = P ++ S ∧ L₂ = P ++ (a :: b :: S) := by
  obtain ⟨P, R', rfl⟩ := List.mem_iff_append.mp ha
  have hpw := List.pairwise_append.mp h2
  have hba : b ≠ a := fun eq => Nat.lt_irrefl _ (eq ▸ hlt)
  have hnbP : b ∉ P := fun hbP =>
    Nat.lt_asymm hlt (hpw.2.2 b hbP a List.mem_cons_self)
  have hbR' : b ∈ R' := by
    have hmemB := hb
    simp only [List.mem_append, List.mem_cons, hnbP, hba, false_or] at hmemB
    exact hmemB
  cases R' with
  | nil => exact (List.not_mem_nil hbR').elim
  | cons c S =>
    have hc_eq : c = b := by
      by_contra hcb
      have ha_pw := List.pairwise_cons.mp hpw.2.1
      have hc_pw := List.pairwise_cons.mp ha_pw.2
      have hca : c ≠ a := fun eq =>
        Nat.lt_irrefl _ (eq ▸ ha_pw.1 c List.mem_cons_self)
      have hbS : b ∈ S := (List.mem_cons.mp hbR').resolve_left (Ne.symm hcb)
      have hcL : c ∈ L₁ := by
        have hcIn : c ∈ P ++ a :: c :: S := by simp
        have hcM := (hmem c).mp hcIn
        exact (hcM.resolve_left hca).resolve_left hcb
      have hca_lt : altitude h c < altitude h a := ha_pw.1 c List.mem_cons_self
      have hbc_lt : altitude h b < altitude h c := hc_pw.1 b hbS
      rcases hclear c hcL with hi | lo
      · exact Nat.lt_asymm hca_lt hi
      · exact Nat.lt_asymm hbc_lt lo
    subst c
    have hsub : (P ++ S).Pairwise (fun u v => altitude h v < altitude h u) :=
      h2.sublist (by simp)
    have hnd : (P ++ a :: b :: S).Nodup := pairwise_nodup h2
    have hnaPS : a ∉ P ++ S := by
      rw [List.nodup_append] at hnd
      intro hmemA
      rcases List.mem_append.mp hmemA with hp | hs
      · exact hnd.2.2 a hp a List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_cons_of_mem _ hs)
    have hnbPS : b ∉ P ++ S := by
      rw [List.nodup_append] at hnd
      intro hmemB
      rcases List.mem_append.mp hmemB with hp | hs
      · exact hnd.2.2 b hp b (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd.2.1).2).1 hs
    have heq : L₁ = P ++ S := by
      apply sorted_eq_of_mem_iff h1 hsub
      intro g
      by_cases hga : g = a
      · subst hga; exact iff_of_false hna hnaPS
      by_cases hgb : g = b
      · subst hgb; exact iff_of_false hnb hnbPS
      have hg := hmem g
      simp only [List.mem_append, List.mem_cons, hga, hgb, false_or] at hg ⊢
      exact hg.symm
    exact ⟨P, S, heq, rfl⟩

private theorem active_step_iff (t : Nat) (gaps : ∀ g, x (gapLeft w g) < x (gapRight w g))
    (g : Column w) :
    (Active x t g ∧ ¬ Active x (t + 1) g ↔ x (gapRight w g) = t) ∧
    (¬ Active x t g ∧ Active x (t + 1) g ↔ x (gapLeft w g) = t) ∧
    (Active x t g ∧ Active x (t + 1) g ↔ x (gapLeft w g) < t ∧ t < x (gapRight w g)) := by
  have hgap := gaps g
  unfold Active
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

private theorem turn_station_of_not_ray {i : Fin w.length}
    (hturn : (w.get i).switchWalls = false) :
    (w.get i = .east ∨ w.get i = .west) ∧ IsStation w (markerPoint i) := by
  have hget : w[i.val]? = some (w.get i) := by
    rw [List.getElem?_eq_getElem i.isLt, List.get_eq_getElem]
  have hm : (markerPoint i).val - 1 = i.val := by simp [markerPoint]
  cases hk : w.get i with
  | north => rw [hk] at hturn; cases hturn
  | south => rw [hk] at hturn; cases hturn
  | east =>
    refine ⟨.inl rfl, .inr (.inr (.inl ?_))⟩
    rw [hm, hget, hk]
  | west =>
    refine ⟨.inr rfl, .inr (.inr (.inr ?_))⟩
    rw [hm, hget, hk]

private theorem isStation_of_no_ray
    (miss : ¬ ∃ i, AtColumn x t i ∧ (w.get i).switchWalls = true)
    {p : WordPoint w} (hp : x p = t) : IsStation w p := by
  by_cases h0 : p = 0
  · exact .inl h0
  by_cases hL : p.val = w.length + 1
  · exact .inr (.inl hL)
  have hpPos : 0 < p.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
  have hpLt : p.val - 1 < w.length := by have := p.isLt; omega
  let i : Fin w.length := ⟨p.val - 1, hpLt⟩
  have hmi : markerPoint i = p := Fin.ext (by simp [markerPoint, i]; omega)
  have hti : AtColumn x t i := by unfold AtColumn; rwa [hmi]
  have hturn : (w.get i).switchWalls = false := by
    cases hsw : (w.get i).switchWalls with
    | false => rfl
    | true => exact (miss ⟨i, hti, hsw⟩).elim
  exact hmi ▸ (turn_station_of_not_ray hturn).2

private theorem goingRight_zero (w : List Junction) : goingRight w 0 = true := by
  simp [goingRight]

/-- At any abscissa `t` with no ray marker, the transition from slab `t` to
slab `t + 1` is an `Event` (`idle`, `start`, `stop`, `birth`, or `death`). -/
theorem station_event (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t + 1) R)
    (miss : ¬ ∃ i, AtColumn x t i ∧ (w.get i).switchWalls = true) :
    Event x t L R := by
  by_cases hex : ∃ p : WordPoint w, x p = t
  · obtain ⟨p, hp⟩ := hex
    have hst : IsStation w p := isStation_of_no_ray miss hp
    have huniq : ∀ q : WordPoint w, x q = t ↔ q = p :=
      fun q => ⟨fun hq => (D.stations hst (hp.trans hq.symm)).symm, fun eq => eq ▸ hp⟩
    by_cases h0 : p = 0
    · subst h0
      have hnone : ∀ i : Fin w.length, ¬ AtColumn x t i := by
        intro i hi
        have heq := (huniq (markerPoint i)).mp hi
        have hval := congrArg Fin.val heq
        simp [markerPoint] at hval
      have hL0 : gapLeft w (0 : Column w) = 0 := by simp [gapLeft, goingRight_zero]
      have hnotR : ∀ g : Column w, gapRight w g ≠ 0 := by
        intro g heq
        by_cases hg0 : g = 0
        · subst hg0
          simp only [gapRight, Fin.val_zero, goingRight_zero, ↓reduceIte] at heq
          have := congrArg Fin.val heq; simp at this
        · have hgPos : 0 < g.val := Nat.pos_of_ne_zero fun h => hg0 (Fin.ext h)
          cases hd : goingRight w g.val <;>
            simp only [gapRight, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · have := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_zero] at this; omega
          · have := congrArg Fin.val heq; simp at this
      have hL_iff : ∀ g : Column w, gapLeft w g = 0 ↔ g = 0 := by
        intro g
        constructor
        · intro heq
          cases hd : goingRight w g.val <;>
            simp only [gapLeft, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · have := congrArg Fin.val heq; simp at this
          · exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
        · rintro rfl; exact hL0
      have h0nL : (0 : Column w) ∉ L := by
        rw [l.mem]
        have h1 := ((active_step_iff t D.order.gaps 0).2.1).mpr ((huniq _).mpr hL0)
        exact h1.1
      have h0R : (0 : Column w) ∈ R := by
        rw [m.mem]
        have h1 := ((active_step_iff t D.order.gaps 0).2.1).mpr ((huniq _).mpr hL0)
        exact h1.2
      have hmem : ∀ g, g ∈ R ↔ g = 0 ∨ g ∈ L := by
        intro g
        rw [l.mem, m.mem]
        have hstG := active_step_iff t D.order.gaps g
        have hnr : x (gapRight w g) ≠ t := fun h' => hnotR g ((huniq _).mp h')
        by_cases hg0 : g = 0
        · subst hg0; exact iff_of_true ((m.mem 0).mp h0R) (.inl rfl)
        · have hnl : x (gapLeft w g) ≠ t := fun h' => hg0 ((hL_iff g).mp ((huniq _).mp h'))
          constructor
          · intro hR
            right
            by_contra hL
            exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
          · rintro (rfl | hL)
            · exact (hg0 rfl).elim
            · by_contra hR
              exact hnr (hstG.1.mp ⟨hL, hR⟩)
      obtain ⟨P, S, rfl, rfl⟩ := sorted_insert_one l.sorted m.sorted h0nL h0R hmem
      exact Event.start hnone
    by_cases hlast : p.val = w.length + 1
    · have hpLast : p = Fin.last (w.length + 1) := Fin.ext (by simp [hlast])
      subst hpLast
      have hnone : ∀ i : Fin w.length, ¬ AtColumn x t i := by
        intro i hi
        have heq := (huniq (markerPoint i)).mp hi
        have hval := congrArg Fin.val heq
        have := i.isLt
        simp [markerPoint] at hval
        omega
      let a : Column w := Fin.last w.length
      have hcast_ne : ∀ g : Column w, g.castSucc ≠ Fin.last (w.length + 1) := by
        intro g heq
        have hval := congrArg Fin.val heq
        have := g.isLt
        simp at hval
        omega
      have hsucc_iff : ∀ g : Column w, g.succ = Fin.last (w.length + 1) ↔ g = a := by
        intro g
        constructor
        · intro heq
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simp [a] at hval ⊢
          omega
        · rintro rfl; exact Fin.ext (by simp [a])
      cases hdir : goingRight w a.val with
      | true =>
        have haR : gapRight w a = Fin.last (w.length + 1) := by
          simp [gapRight, hdir, (hsucc_iff a).mpr rfl]
        have hnotL : ∀ g : Column w, gapLeft w g ≠ Fin.last (w.length + 1) := by
          intro g heq
          cases hd : goingRight w g.val <;>
            simp only [gapLeft, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · have hga : g = a := (hsucc_iff g).mp heq
            subst hga; rw [hdir] at hd; cases hd
          · exact hcast_ne g heq
        have hR_iff : ∀ g : Column w, gapRight w g = Fin.last (w.length + 1) ↔ g = a := by
          intro g
          constructor
          · intro heq
            cases hd : goingRight w g.val <;>
              simp only [gapRight, hd, Bool.false_eq_true, ↓reduceIte] at heq
            · exact (hcast_ne g heq).elim
            · exact (hsucc_iff g).mp heq
          · rintro rfl; exact haR
        have haL_mem : a ∈ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps a).1).mpr ((huniq _).mpr haR)).1
        have haR_nmem : a ∉ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps a).1).mpr ((huniq _).mpr haR)).2
        have hmem : ∀ g, g ∈ L ↔ g = a ∨ g ∈ R := by
          intro g
          rw [l.mem, m.mem]
          have hstG := active_step_iff t D.order.gaps g
          have hnl : x (gapLeft w g) ≠ t := fun h' => hnotL g ((huniq _).mp h')
          by_cases hga : g = a
          · subst hga; simp [(((active_step_iff t D.order.gaps a).1).mpr ((huniq _).mpr haR)).1]
          · have hnr : x (gapRight w g) ≠ t := fun h' => hga ((hR_iff g).mp ((huniq _).mp h'))
            constructor
            · intro hL
              right
              by_contra hR
              exact hnr (hstG.1.mp ⟨hL, hR⟩)
            · rintro (rfl | hR)
              · exact (hga rfl).elim
              · by_contra hL
                exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
        obtain ⟨P, S, rfl, rfl⟩ := sorted_insert_one m.sorted l.sorted haR_nmem haL_mem hmem
        exact Event.stop hnone
      | false =>
        have haL : gapLeft w a = Fin.last (w.length + 1) := by
          simp [gapLeft, hdir, (hsucc_iff a).mpr rfl]
        have hnotR : ∀ g : Column w, gapRight w g ≠ Fin.last (w.length + 1) := by
          intro g heq
          cases hd : goingRight w g.val <;>
            simp only [gapRight, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hcast_ne g heq
          · have hga : g = a := (hsucc_iff g).mp heq
            subst hga; rw [hdir] at hd; cases hd
        have hL_iff : ∀ g : Column w, gapLeft w g = Fin.last (w.length + 1) ↔ g = a := by
          intro g
          constructor
          · intro heq
            cases hd : goingRight w g.val <;>
              simp only [gapLeft, hd, Bool.false_eq_true, ↓reduceIte] at heq
            · exact (hsucc_iff g).mp heq
            · exact (hcast_ne g heq).elim
          · rintro rfl; exact haL
        have haL_nmem : a ∉ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps a).2.1).mpr ((huniq _).mpr haL)).1
        have haR_mem : a ∈ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps a).2.1).mpr ((huniq _).mpr haL)).2
        have hmem : ∀ g, g ∈ R ↔ g = a ∨ g ∈ L := by
          intro g
          rw [l.mem, m.mem]
          have hstG := active_step_iff t D.order.gaps g
          have hnr : x (gapRight w g) ≠ t := fun h' => hnotR g ((huniq _).mp h')
          by_cases hga : g = a
          · subst hga; simp [(((active_step_iff t D.order.gaps a).2.1).mpr ((huniq _).mpr haL)).2]
          · have hnl : x (gapLeft w g) ≠ t := fun h' => hga ((hL_iff g).mp ((huniq _).mp h'))
            constructor
            · intro hR
              right
              by_contra hL
              exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
            · rintro (rfl | hL)
              · exact (hga rfl).elim
              · by_contra hR
                exact hnr (hstG.1.mp ⟨hL, hR⟩)
        obtain ⟨P, S, rfl, rfl⟩ := sorted_insert_one l.sorted m.sorted haL_nmem haR_mem hmem
        exact Event.start hnone
    · -- Turn station: `p = markerPoint i` for a unique turn `i : Fin w.length`.
      have hpPos : 0 < p.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
      have hpLt : p.val - 1 < w.length := by have := p.isLt; omega
      let i : Fin w.length := ⟨p.val - 1, hpLt⟩
      have hmi : markerPoint i = p := Fin.ext (by simp [markerPoint, i]; omega)
      have hpI : x (markerPoint i) = t := hmi.symm ▸ hp
      have huniqI : ∀ q : WordPoint w, x q = t ↔ q = markerPoint i :=
        fun q => (huniq q).trans (by rw [hmi])
      have hone : ∀ j : Fin w.length, AtColumn x t j ↔ j = i := by
        intro j
        constructor
        · intro hj
          have heq := (huniqI (markerPoint j)).mp hj
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
        · rintro rfl; exact hpI
      have hturn : (w.get i).switchWalls = false := by
        cases hsw : (w.get i).switchWalls with
        | false => rfl
        | true => exact (miss ⟨i, hpI, hsw⟩).elim
      have hkind := (turn_station_of_not_ray hturn).1
      have hnotRay : (toRay w[i.val]).isSome = false :=
        (switchWalls_eq_isRay i).symm.trans hturn
      have hdir_succ : goingRight w i.succ.val = !goingRight w i.val := by
        have hs := RayDiagram.directions_step (w := w) i
        rw [hnotRay] at hs
        simpa using hs
      have hsucc_eq : ∀ g : Column w, g.succ = markerPoint i ↔ g = i.castSucc := by
        intro g
        constructor
        · intro heq
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simp [markerPoint] at hval ⊢
          omega
        · rintro rfl; exact Fin.ext (by simp [markerPoint])
      have hcast_eq : ∀ g : Column w, g.castSucc = markerPoint i ↔ g = i.succ := by
        intro g
        constructor
        · intro heq
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simp [markerPoint] at hval ⊢
          exact hval
        · rintro rfl; exact Fin.ext (by simp [markerPoint])
      -- Pick `(a, b)` with `TurnPair i a b` and `altitude h b < altitude h a`.
      have hpair_ex : ∃ a b : Column w, TurnPair i a b ∧ altitude h b < altitude h a ∧
          ((a = i.castSucc ∧ b = i.succ) ∨ (a = i.succ ∧ b = i.castSucc)) := by
        rcases hkind with he | hw
        · refine ⟨i.castSucc, i.succ, .inl ⟨he, rfl, rfl⟩,
            D.order.east i (by rwa [← List.get_eq_getElem]), .inl ⟨rfl, rfl⟩⟩
        · refine ⟨i.succ, i.castSucc, .inr ⟨hw, rfl, rfl⟩,
            D.order.west i (by rwa [← List.get_eq_getElem]), .inr ⟨rfl, rfl⟩⟩
      obtain ⟨a, b, htp, hltAB, hab_cases⟩ := hpair_ex
      have hclear_conn : ConnectorsClear (drawWord x h) :=
        (RayDiagram.simpleCenterline_drawWord_iff_of_order D.order D.inj D.stations).mp D.geo.1
      have hthrough_clear : ∀ c : Column w, Active x t c → Active x (t + 1) c →
          altitude h a < altitude h c ∨ altitude h c < altitude h b := by
        intro c hcL hcR
        have hin : InGap x (markerPoint i) c := by
          unfold InGap
          rw [hpI]
          exact ((active_step_iff t D.order.gaps c).2.2).mp ⟨hcL, hcR⟩
        have hout := RayDiagram.height_outside_turn_of_through
          D.order D.inj D.stations hclear_conn hturn hin
        rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hout with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact .inl h1
          · exact .inr h2
        · rcases hout with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact .inl h2
          · exact .inr h1
      cases hdir : goingRight w i.val with
      | true =>
        -- Both `i.castSucc` and `i.succ` end at `markerPoint i` (death).
        have hR1 : gapRight w i.castSucc = markerPoint i := by
          simp [gapRight, hdir, (hsucc_eq i.castSucc).mpr rfl]
        have hR2 : gapRight w i.succ = markerPoint i := by
          unfold gapRight
          rw [hdir_succ, hdir]
          simp [(hcast_eq i.succ).mpr rfl]
        have hRa : gapRight w a = markerPoint i := by
          rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hRb : gapRight w b = markerPoint i := by
          rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hnotL : ∀ g : Column w, gapLeft w g ≠ markerPoint i := by
          intro g heq
          cases hd : goingRight w g.val <;>
            simp only [gapLeft, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · have hg := (hsucc_eq g).mp heq; subst hg
            simp only [Fin.val_castSucc] at hd; rw [hdir] at hd; cases hd
          · have hg := (hcast_eq g).mp heq; subst hg
            rw [hdir_succ, hdir] at hd; cases hd
        have hR_iff : ∀ g : Column w, gapRight w g = markerPoint i ↔ g = a ∨ g = b := by
          intro g
          constructor
          · intro heq
            have h12 : g = i.castSucc ∨ g = i.succ := by
              cases hd : goingRight w g.val <;>
                simp only [gapRight, hd, Bool.false_eq_true, ↓reduceIte] at heq
              · exact .inr ((hcast_eq g).mp heq)
              · exact .inl ((hsucc_eq g).mp heq)
            rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h12
            · exact h12.symm
          · rintro (rfl | rfl)
            · exact hRa
            · exact hRb
        have haL : a ∈ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps a).1).mpr ((huniqI _).mpr hRa)).1
        have haR : a ∉ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps a).1).mpr ((huniqI _).mpr hRa)).2
        have hbL : b ∈ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps b).1).mpr ((huniqI _).mpr hRb)).1
        have hbR : b ∉ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps b).1).mpr ((huniqI _).mpr hRb)).2
        have hmem : ∀ g, g ∈ L ↔ g = a ∨ g = b ∨ g ∈ R := by
          intro g
          rw [l.mem, m.mem]
          have hstG := active_step_iff t D.order.gaps g
          have hnl : x (gapLeft w g) ≠ t := fun h' => hnotL g ((huniqI _).mp h')
          by_cases hga : g = a
          · subst hga; exact iff_of_true ((l.mem g).mp haL) (.inl rfl)
          by_cases hgb : g = b
          · subst hgb; exact iff_of_true ((l.mem g).mp hbL) (.inr (.inl rfl))
          have hnr : x (gapRight w g) ≠ t := fun h' => by
            rcases (hR_iff g).mp ((huniqI _).mp h') with rfl | rfl
            · exact hga rfl
            · exact hgb rfl
          constructor
          · intro hL
            right; right
            by_contra hR
            exact hnr (hstG.1.mp ⟨hL, hR⟩)
          · rintro (rfl | rfl | hR)
            · exact (hga rfl).elim
            · exact (hgb rfl).elim
            · by_contra hL
              exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
        have hclr : ∀ c ∈ R, altitude h a < altitude h c ∨ altitude h c < altitude h b :=
          fun c hcR => hthrough_clear c ((l.mem c).mp ((hmem c).mpr (.inr (.inr hcR)))) ((m.mem c).mp hcR)
        obtain ⟨P, S, rfl, rfl⟩ :=
          sorted_insert_pair m.sorted l.sorted hltAB haR hbR haL hbL hmem hclr
        exact Event.death hone htp
      | false =>
        -- Both `i.castSucc` and `i.succ` start at `markerPoint i` (birth).
        have hL1 : gapLeft w i.castSucc = markerPoint i := by
          simp [gapLeft, hdir, (hsucc_eq i.castSucc).mpr rfl]
        have hL2 : gapLeft w i.succ = markerPoint i := by
          unfold gapLeft
          rw [hdir_succ, hdir]
          simp [(hcast_eq i.succ).mpr rfl]
        have hLa : gapLeft w a = markerPoint i := by
          rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hLb : gapLeft w b = markerPoint i := by
          rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hnotR : ∀ g : Column w, gapRight w g ≠ markerPoint i := by
          intro g heq
          cases hd : goingRight w g.val <;>
            simp only [gapRight, hd, Bool.false_eq_true, ↓reduceIte] at heq
          · have hg := (hcast_eq g).mp heq; subst hg
            rw [hdir_succ, hdir] at hd; cases hd
          · have hg := (hsucc_eq g).mp heq; subst hg
            simp only [Fin.val_castSucc] at hd; rw [hdir] at hd; cases hd
        have hL_iff : ∀ g : Column w, gapLeft w g = markerPoint i ↔ g = a ∨ g = b := by
          intro g
          constructor
          · intro heq
            have h12 : g = i.castSucc ∨ g = i.succ := by
              cases hd : goingRight w g.val <;>
                simp only [gapLeft, hd, Bool.false_eq_true, ↓reduceIte] at heq
              · exact .inl ((hsucc_eq g).mp heq)
              · exact .inr ((hcast_eq g).mp heq)
            rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h12
            · exact h12.symm
          · rintro (rfl | rfl)
            · exact hLa
            · exact hLb
        have haL : a ∉ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps a).2.1).mpr ((huniqI _).mpr hLa)).1
        have haR : a ∈ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps a).2.1).mpr ((huniqI _).mpr hLa)).2
        have hbL : b ∉ L := by
          rw [l.mem]; exact (((active_step_iff t D.order.gaps b).2.1).mpr ((huniqI _).mpr hLb)).1
        have hbR : b ∈ R := by
          rw [m.mem]; exact (((active_step_iff t D.order.gaps b).2.1).mpr ((huniqI _).mpr hLb)).2
        have hmem : ∀ g, g ∈ R ↔ g = a ∨ g = b ∨ g ∈ L := by
          intro g
          rw [l.mem, m.mem]
          have hstG := active_step_iff t D.order.gaps g
          have hnr : x (gapRight w g) ≠ t := fun h' => hnotR g ((huniqI _).mp h')
          by_cases hga : g = a
          · subst hga; exact iff_of_true ((m.mem g).mp haR) (.inl rfl)
          by_cases hgb : g = b
          · subst hgb; exact iff_of_true ((m.mem g).mp hbR) (.inr (.inl rfl))
          have hnl : x (gapLeft w g) ≠ t := fun h' => by
            rcases (hL_iff g).mp ((huniqI _).mp h') with rfl | rfl
            · exact hga rfl
            · exact hgb rfl
          constructor
          · intro hR
            right; right
            by_contra hL
            exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
          · rintro (rfl | rfl | hL)
            · exact (hga rfl).elim
            · exact (hgb rfl).elim
            · by_contra hR
              exact hnr (hstG.1.mp ⟨hL, hR⟩)
        have hclr : ∀ c ∈ L, altitude h a < altitude h c ∨ altitude h c < altitude h b :=
          fun c hcL => hthrough_clear c ((l.mem c).mp hcL) ((m.mem c).mp ((hmem c).mpr (.inr (.inr hcL))))
        obtain ⟨P, S, rfl, rfl⟩ :=
          sorted_insert_pair l.sorted m.sorted hltAB haL hbL haR hbR hmem hclr
        exact Event.birth hone htp
  · -- No word point at `t`: `L = R` and `Event.idle`.
    have hnone : ∀ i : Fin w.length, ¬ AtColumn x t i :=
      fun i hi => hex ⟨markerPoint i, hi⟩
    have hmem : ∀ g, g ∈ L ↔ g ∈ R := by
      intro g
      rw [l.mem, m.mem]
      have hstG := active_step_iff t D.order.gaps g
      have hnl : x (gapLeft w g) ≠ t := fun h' => hex ⟨gapLeft w g, h'⟩
      have hnr : x (gapRight w g) ≠ t := fun h' => hex ⟨gapRight w g, h'⟩
      constructor
      · intro hL; by_contra hR; exact hnr (hstG.1.mp ⟨hL, hR⟩)
      · intro hR; by_contra hL; exact hnl (hstG.2.1.mp ⟨hL, hR⟩)
    have heq : L = R := sorted_eq_of_mem_iff l.sorted m.sorted hmem
    subst heq
    exact Event.idle hnone

end MapFolding.RayDiagram.Sweep
