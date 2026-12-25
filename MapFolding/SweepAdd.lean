import MapFolding.SweepBirth
import MapFolding.SweepProgress
import MapFolding.SweepUpdate

/-! Station addition steps for the book sweep: inserting a single gap at a word
endpoint (`Built.start`) or a nested turn pair at a birth turn (`Built.birth`). -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {P S : List (Column w)} {a b : Column w} {i : Fin w.length}

private theorem mem_of_gapLeft_eq {R : List (Column w)}
    (D : Scene x h) (m : Slab x h (t + 1) R) {c : Column w} (hc : x (gapLeft w c) = t) :
    c ∈ R :=
  (m.mem c).mpr ⟨by omega, by have := D.order.gaps c; omega⟩

private theorem not_mem_of_gapLeft_eq {L : List (Column w)}
    (l : Slab x h t L) {c : Column w} (hc : x (gapLeft w c) = t) :
    c ∉ L := fun mem => by
  have := ((l.mem c).mp mem).1
  omega

private theorem goingRight_false_of_birth (D : Scene x h)
    (at_i : AtColumn x t i) (pair : TurnPair i a b)
    (ha : x (gapLeft w a) = t) (hb : x (gapLeft w b) = t) :
    goingRight w i.val = false := by
  have hcast : x (gapLeft w i.castSucc) = t := by
    rcases pair with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ha
    · exact hb
  cases dir : goingRight w i.val
  · rfl
  · have hsucc : i.castSucc.succ = markerPoint i := Fin.ext (by simp [markerPoint])
    have hright : gapRight w i.castSucc = markerPoint i := by
      simp [gapRight, dir, hsucc]
    have hlt : x (gapLeft w i.castSucc) < x (gapRight w i.castSucc) := D.order.gaps i.castSucc
    rw [hright, at_i, hcast] at hlt
    exact (Nat.lt_irrefl t hlt).elim

private theorem switchWalls_false_of_turnPair (pair : TurnPair i a b) :
    (w.get i).switchWalls = false := by
  rcases pair with ⟨heq, _, _⟩ | ⟨heq, _, _⟩ <;> rw [heq] <;> rfl

/-- Advance `Built` across a word-endpoint arrival (`Event.start`). -/
theorem Built.start (D : Scene x h)
    (l : Slab x h t (P ++ S)) (m : Slab x h (t + 1) (P ++ (a :: S)))
    (prev : Built x h t (P ++ S)) (none : ∀ i, ¬ AtColumn x t i) :
    Built x h (t + 1) (P ++ (a :: S)) := by
  obtain ⟨B, F, f, n, hist, hrf, ch⟩ := prev
  have hnd := m.nodup
  have ha_not_P : a ∉ P := fun haP =>
    (List.nodup_append.mp hnd).2.2 a haP a List.mem_cons_self rfl
  have ha_not_S : a ∉ S := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have ha_not_PS : a ∉ P ++ S := fun h =>
    (List.mem_append.mp h).elim ha_not_P ha_not_S
  have ha_left : x (gapLeft w a) = t :=
    l.start_eq m ha_not_PS (List.mem_append_right P List.mem_cons_self)
  rw [nodes_append] at ch
  obtain ⟨g₀, k₀, hrg₀, chS, lift⟩ := ch.split hrf
  obtain ⟨C, fa, hW, hfresh, chS'⟩ := chS.start hrg₀
  obtain ⟨hWf, ch'⟩ := lift hW chS'
  let G : Column w → Frame := fun c => if c = a then fa else F c
  have hnodesP : nodes G (nextStation x h t (P ++ S)) P = nodes F (counter x h t) P :=
    nodes_congr
      (fun c hc => by
        have hca : c ≠ a := fun eq => ha_not_P (eq ▸ hc)
        simp [G, hca])
      (fun c hc => by simp [nextStation, List.mem_append_left S hc])
  have hnodesS : nodes G (nextStation x h t (P ++ S)) S = nodes F (counter x h t) S :=
    nodes_congr
      (fun c hc => by
        have hca : c ≠ a := fun eq => ha_not_S (eq ▸ hc)
        simp [G, hca])
      (fun c hc => by simp [nextStation, List.mem_append_right P hc])
  have hGa : G a = fa := by simp [G]
  have hka : nextStation x h t (P ++ S) a = 0 := by simp [nextStation, ha_not_PS]
  have chNext : Chain C f n (nodes G (nextStation x h t (P ++ S)) (P ++ (a :: S))) := by
    rw [nodes_append, nodes_cons, hnodesP, hnodesS, hGa, hka]
    exact ch'
  have hist' : History x h (t + 1) C G :=
    hist.advance D m hWf.toGrows
      (fun c hlt => by
        have hca : c ≠ a := fun eq => by rw [eq] at hlt; omega
        simp [G, hca])
      (fun c heq => by
        have hmem : c ∈ P ++ (a :: S) := mem_of_gapLeft_eq D m heq
        have hnot : c ∉ P ++ S := not_mem_of_gapLeft_eq l heq
        have hca : c = a := by
          rcases List.mem_append.mp hmem with hcP | hcA
          · exact (hnot (List.mem_append_left S hcP)).elim
          · rcases List.mem_cons.mp hcA with rfl | hcS
            · rfl
            · exact (hnot (List.mem_append_right P hcS)).elim
        subst hca
        simpa [hGa] using hfresh)
      (fun j hj => (none j hj).elim)
      chNext
  exact ⟨C, G, f, n, hist', hWf.ready hrf,
    chNext.station_update D l m (fun j hj => (none j hj).elim)⟩

/-- Advance `Built` across a birth-turn arrival (`Event.birth`). -/
theorem Built.birth (D : Scene x h)
    (l : Slab x h t (P ++ S)) (m : Slab x h (t + 1) (P ++ (a :: b :: S)))
    (prev : Built x h t (P ++ S)) (one : ∀ j, AtColumn x t j ↔ j = i)
    (pair : TurnPair i a b) :
    Built x h (t + 1) (P ++ (a :: b :: S)) := by
  obtain ⟨B, F, f, n, hist, hrf, ch⟩ := prev
  have hnd := m.nodup
  have hnd_abS : (a :: b :: S).Nodup := (List.nodup_append.mp hnd).2.1
  have hab : a ≠ b := fun eq =>
    (List.nodup_cons.mp hnd_abS).1 (eq ▸ List.mem_cons_self)
  have ha_not_P : a ∉ P := fun haP =>
    (List.nodup_append.mp hnd).2.2 a haP a List.mem_cons_self rfl
  have hb_not_P : b ∉ P := fun hbP =>
    (List.nodup_append.mp hnd).2.2 b hbP b (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have ha_not_S : a ∉ S := fun haS =>
    (List.nodup_cons.mp hnd_abS).1 (List.mem_cons_of_mem _ haS)
  have hb_not_S : b ∉ S := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abS).2).1
  have ha_not_PS : a ∉ P ++ S := fun h =>
    (List.mem_append.mp h).elim ha_not_P ha_not_S
  have hb_not_PS : b ∉ P ++ S := fun h =>
    (List.mem_append.mp h).elim hb_not_P hb_not_S
  have ha_left : x (gapLeft w a) = t :=
    l.start_eq m ha_not_PS (List.mem_append_right P List.mem_cons_self)
  have hb_left : x (gapLeft w b) = t :=
    l.start_eq m hb_not_PS (List.mem_append_right P (List.mem_cons_of_mem _ List.mem_cons_self))
  have hgr : goingRight w i.val = false :=
    goingRight_false_of_birth D ((one i).mpr rfl) pair ha_left hb_left
  rw [nodes_append] at ch
  obtain ⟨g₀, k₀, hrg₀, chS, lift⟩ := ch.split hrf
  obtain ⟨C, fa, fb, hW, hfreshA, hfreshB, hturn, chS'⟩ := chS.birth hrg₀
  obtain ⟨hWf, ch'⟩ := lift hW chS'
  let G : Column w → Frame := fun c => if c = a then fa else if c = b then fb else F c
  have hGa : G a = fa := by simp [G]
  have hGb : G b = fb := by simp [G, hab.symm]
  have hnodesP : nodes G (nextStation x h t (P ++ S)) P = nodes F (counter x h t) P :=
    nodes_congr
      (fun c hc => by
        have hca : c ≠ a := fun eq => ha_not_P (eq ▸ hc)
        have hcb : c ≠ b := fun eq => hb_not_P (eq ▸ hc)
        simp [G, hca, hcb])
      (fun c hc => by simp [nextStation, List.mem_append_left S hc])
  have hnodesS : nodes G (nextStation x h t (P ++ S)) S = nodes F (counter x h t) S :=
    nodes_congr
      (fun c hc => by
        have hca : c ≠ a := fun eq => ha_not_S (eq ▸ hc)
        have hcb : c ≠ b := fun eq => hb_not_S (eq ▸ hc)
        simp [G, hca, hcb])
      (fun c hc => by simp [nextStation, List.mem_append_right P hc])
  have hka : nextStation x h t (P ++ S) a = 0 := by simp [nextStation, ha_not_PS]
  have hkb : nextStation x h t (P ++ S) b = 0 := by simp [nextStation, hb_not_PS]
  have chNext : Chain C f n (nodes G (nextStation x h t (P ++ S)) (P ++ (a :: b :: S))) := by
    rw [nodes_append, nodes_cons, nodes_cons, hnodesP, hnodesS, hGa, hGb, hka, hkb]
    exact ch'
  have hist' : History x h (t + 1) C G :=
    hist.advance D m hWf.toGrows
      (fun c hlt => by
        have hca : c ≠ a := fun eq => by rw [eq] at hlt; omega
        have hcb : c ≠ b := fun eq => by rw [eq] at hlt; omega
        simp [G, hca, hcb])
      (fun c heq => by
        have hmem : c ∈ P ++ (a :: b :: S) := mem_of_gapLeft_eq D m heq
        have hnot : c ∉ P ++ S := not_mem_of_gapLeft_eq l heq
        rcases List.mem_append.mp hmem with hcP | hcAB
        · exact (hnot (List.mem_append_left S hcP)).elim
        · rcases List.mem_cons.mp hcAB with rfl | hcB
          · simpa [hGa] using hfreshA
          · rcases List.mem_cons.mp hcB with rfl | hcS
            · simpa [hGb] using hfreshB
            · exact (hnot (List.mem_append_right P hcS)).elim)
      (fun j hj => by
        obtain rfl := (one j).mp hj
        right
        refine ⟨a, b, pair, ?_⟩
        rw [hGa, hGb, hgr]
        simpa using hturn)
      chNext
  exact ⟨C, G, f, n, hist', hWf.ready hrf,
    chNext.station_update D l m (fun j hj => by
      obtain rfl := (one j).mp hj
      exact switchWalls_false_of_turnPair pair)⟩

end MapFolding.RayDiagram.Sweep.Book
