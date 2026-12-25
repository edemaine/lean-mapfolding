import MapFolding.SweepProgress
import MapFolding.SweepUpdate
import MapFolding.SweepDeath

/-! Station-removal steps for the book sweep invariant `Built`:
`Built.idle`, `Built.stop`, and `Built.death`. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {L R P S : List (Column w)} {a b : Column w} {i : Fin w.length}

private theorem no_start_of_subset (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t + 1) R)
    (sub : ∀ g, g ∈ R → g ∈ L) {g : Column w} (eq : x (gapLeft w g) = t) : False := by
  have hact : Active x (t + 1) g := ⟨by omega, by have := D.order.gaps g; omega⟩
  have hgL : g ∈ L := sub g ((m.mem g).mpr hact)
  have hlt : x (gapLeft w g) < t := ((l.mem g).mp hgL).1
  omega

private theorem nodes_nextStation_of_subset {F : Column w → Frame}
    (sub : ∀ g, g ∈ R → g ∈ L) :
    nodes F (nextStation x h t L) R = nodes F (counter x h t) R :=
  nodes_congr (fun _ _ => rfl) (fun g hg => by simp [nextStation, sub g hg])

private theorem goingRight_of_death_turn (D : Scene x h)
    (ati : AtColumn x t i) (pair : TurnPair i a b)
    (ha : x (gapRight w a) = t) (hb : x (gapRight w b) = t) :
    goingRight w i.val = true := by
  have hright : x (gapRight w i.castSucc) = t := by
    rcases pair with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ha
    · exact hb
  cases dir : goingRight w i.val
  · have hleft : gapLeft w i.castSucc = markerPoint i := by
      have hs : i.castSucc.succ = markerPoint i := Fin.ext (by simp [markerPoint])
      simp [gapLeft, Fin.val_castSucc, dir, hs]
    have hlt : x (gapLeft w i.castSucc) < x (gapRight w i.castSucc) := D.order.gaps i.castSucc
    rw [hleft, hright, ati] at hlt
    exact (Nat.lt_irrefl t hlt).elim
  · rfl

/-- Advance `Built` across an idle abscissa with no active column changes. -/
theorem Built.idle (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t + 1) L)
    (prev : Built x h t L) (none : ∀ i, ¬ AtColumn x t i) :
    Built x h (t + 1) L := by
  obtain ⟨B, F, f, n, hist, rf, ch⟩ := prev
  have sub : ∀ g, g ∈ L → g ∈ L := fun _ hg => hg
  have hist' : History x h (t + 1) B F :=
    hist.advance D m (Within.refl B f).toGrows
      (fun _ _ => rfl)
      (fun _ eq => (no_start_of_subset D l m sub eq).elim)
      (fun j hj => (none j hj).elim)
      ch
  have ch' : Chain B f n (nodes F (counter x h (t + 1)) L) :=
    (nodes_nextStation_of_subset sub (x := x) (h := h) (t := t) (F := F) ▸ ch).station_update
      D l m (fun j hj => (none j hj).elim)
  exact ⟨B, F, f, n, hist', rf, ch'⟩

/-- Advance `Built` across a station where a single active column stops. -/
theorem Built.stop (D : Scene x h)
    (l : Slab x h t (P ++ (a :: S))) (m : Slab x h (t + 1) (P ++ S))
    (prev : Built x h t (P ++ (a :: S))) (none : ∀ i, ¬ AtColumn x t i) :
    Built x h (t + 1) (P ++ S) := by
  obtain ⟨B, F, f, n, hist, rf, ch⟩ := prev
  have hnd := List.nodup_append.mp l.nodup
  have ha_mem : a ∈ P ++ (a :: S) := List.mem_append_right P List.mem_cons_self
  have ha_not : a ∉ P ++ S := by
    intro hm
    rcases List.mem_append.mp hm with hP | hS
    · exact hnd.2.2 a hP a List.mem_cons_self rfl
    · exact (List.nodup_cons.mp hnd.2.1).1 hS
  have ha0 : counter x h t a = 0 := counter_end D (l.end_eq m ha_mem ha_not)
  rw [nodes_append, nodes_cons, ha0] at ch
  obtain ⟨g, k, _, chS, lift⟩ := ch.split rf
  obtain ⟨_, ch'⟩ := lift (Within.refl B g) chS.stop
  rw [← nodes_append] at ch'
  have sub : ∀ c, c ∈ P ++ S → c ∈ P ++ (a :: S) := fun c hc =>
    (List.mem_append.mp hc).elim (List.mem_append_left _)
      (fun hS => List.mem_append_right _ (List.mem_cons_of_mem _ hS))
  have hist' : History x h (t + 1) B F :=
    hist.advance D m (Within.refl B f).toGrows
      (fun _ _ => rfl)
      (fun _ eq => (no_start_of_subset D l m sub eq).elim)
      (fun j hj => (none j hj).elim)
      ch'
  have ch'' : Chain B f n (nodes F (counter x h (t + 1)) (P ++ S)) :=
    (nodes_nextStation_of_subset sub (x := x) (h := h) (t := t) (F := F) ▸ ch').station_update
      D l m (fun j hj => (none j hj).elim)
  exact ⟨B, F, f, n, hist', rf, ch''⟩

/-- Advance `Built` across a death turn where a paired outer and inner column both end. -/
theorem Built.death (D : Scene x h)
    (l : Slab x h t (P ++ (a :: b :: S))) (m : Slab x h (t + 1) (P ++ S))
    (prev : Built x h t (P ++ (a :: b :: S)))
    (one : ∀ j, AtColumn x t j ↔ j = i) (pair : TurnPair i a b) :
    Built x h (t + 1) (P ++ S) := by
  obtain ⟨B, F, f, n, hist, rf, ch⟩ := prev
  have hnd := List.nodup_append.mp l.nodup
  have hnd_ab := List.nodup_cons.mp hnd.2.1
  have hnd_b := List.nodup_cons.mp hnd_ab.2
  have ha_mem : a ∈ P ++ (a :: b :: S) := List.mem_append_right P List.mem_cons_self
  have hb_mem : b ∈ P ++ (a :: b :: S) :=
    List.mem_append_right P (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha_not : a ∉ P ++ S := by
    intro hm
    rcases List.mem_append.mp hm with hP | hS
    · exact hnd.2.2 a hP a List.mem_cons_self rfl
    · exact hnd_ab.1 (List.mem_cons_of_mem _ hS)
  have hb_not : b ∉ P ++ S := by
    intro hm
    rcases List.mem_append.mp hm with hP | hS
    · exact hnd.2.2 b hP b (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    · exact hnd_b.1 hS
  have ha_end : x (gapRight w a) = t := l.end_eq m ha_mem ha_not
  have hb_end : x (gapRight w b) = t := l.end_eq m hb_mem hb_not
  have ha0 : counter x h t a = 0 := counter_end D ha_end
  have hb0 : counter x h t b = 0 := counter_end D hb_end
  have ha_seam : B.seam (F a).lo (F a).hi := hist.seam ((l.mem a).mp ha_mem).1
  have hb_seam : B.seam (F b).lo (F b).hi := hist.seam ((l.mem b).mp hb_mem).1
  rw [nodes_append, nodes_cons, nodes_cons, ha0, hb0] at ch
  obtain ⟨g, k, rg, chS, lift⟩ := ch.split rf
  obtain ⟨C, wCg, turned, chCS⟩ := chS.death rg ha_seam hb_seam
  obtain ⟨wCf, chC⟩ := lift wCg chCS
  rw [← nodes_append] at chC
  have hright : goingRight w i.val = true :=
    goingRight_of_death_turn D ((one i).mpr rfl) pair ha_end hb_end
  have hrec : Recorded C F i :=
    Or.inr ⟨a, b, pair, by simpa [hright] using turned⟩
  have hturn : (w.get i).switchWalls = false := by
    rcases pair with ⟨he, _, _⟩ | ⟨hw, _, _⟩
    · rw [he]; rfl
    · rw [hw]; rfl
  have sub : ∀ c, c ∈ P ++ S → c ∈ P ++ (a :: b :: S) := fun c hc =>
    (List.mem_append.mp hc).elim (List.mem_append_left _)
      (fun hS => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS)))
  have hist' : History x h (t + 1) C F :=
    hist.advance D m wCf.toGrows
      (fun _ _ => rfl)
      (fun _ eq => (no_start_of_subset D l m sub eq).elim)
      (fun j hj => (one j).mp hj ▸ hrec)
      chC
  have chC' : Chain C f n (nodes F (counter x h (t + 1)) (P ++ S)) :=
    (nodes_nextStation_of_subset sub (x := x) (h := h) (t := t) (F := F) ▸ chC).station_update
      D l m (fun j hj => (one j).mp hj ▸ hturn)
  exact ⟨C, F, f, n, hist', wCf.ready rf, chC'⟩

end MapFolding.RayDiagram.Sweep.Book
