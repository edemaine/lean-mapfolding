import MapFolding.PackedBandTree
import MapFolding.PackedBandRegion
import MapFolding.PackedOuterTurn

/-! Maximal sites in the strict-interior contact tree `wallBand_inner s u`
around a peak column `u` incident to an inward turn.

1. `peak_site_under` / `peak_maximal`: any inward turn `Ends m.step m.col u`
   dominates every site of `wallBand_inner s u` on `m.step`'s page, hence is
   maximal in `(wallBand_inner s u).tree`.
2. `peak_two_roots`: when the first and last steps of `w` are rays (`head`,
   `tail`), `u` is strictly internal (`0 < u.val < w.length`), so each page has
   a step incident to `u`; if any outward step from `u` forces `ChainAt` on its
   page, then `(wallBand_inner s u).tree` has at most one maximal site per page
   and hence at most two maximal sites in total. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {u : Column w} {m : Site (fun c => Inner s c u)}

private theorem site_outlet (t : Site (fun c => Inner s c u)) {p : Nat}
    (hp : t.step.val % 2 = p) : Outlet s u p t.col := by
  obtain ⟨b, et, hnb⟩ := t.gate.exit
  exact ⟨t.gate.mem, t.step, b, hp, et, hnb⟩

/-- Every site of `wallBand_inner s u` on the page of an inward turn
`Ends m.step m.col u` lies weakly under `m`. -/
theorem peak_site_under (em : Ends m.step m.col u) (t : Site (fun c => Inner s c u))
    (hpg : t.step.val % 2 = m.step.val % 2) :
    (wallBand_inner s u).tree.under t m := by
  have ot : Outlet s u (m.step.val % 2) t.col := site_outlet t hpg
  have hcol : Under s t.col m.col := ot.under_turn em.reverse rfl m.gate.mem
  exact ((wallBand_inner s u).tree_under_iff t m).mpr ⟨hpg, hcol⟩

/-- Any inward turn site `m` (`Ends m.step m.col u`) is maximal in
`(wallBand_inner s u).tree`. -/
theorem peak_maximal (em : Ends m.step m.col u) :
    ∀ t, ¬ (wallBand_inner s u).tree.below m t := by
  intro t hmt
  have htm := peak_site_under em t hmt.1.symm
  exact (wallBand_inner s u).tree.irr m ((wallBand_inner s u).tree.below_under_of_below hmt htm)

private theorem head_switchWalls_eq (head : w.head?.any Junction.switchWalls = true)
    (k : Fin w.length) (hk : k.val = 0) : (w.get k).switchWalls = true := by
  cases w with
  | nil => exact Fin.elim0 k
  | cons a tl =>
    have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
    subst hk0
    simpa only [List.head?_cons, Option.any_some, List.get_eq_getElem, List.getElem_cons_zero]
      using head

private theorem tail_switchWalls_eq (tail : w.getLast?.any Junction.switchWalls = true)
    (k : Fin w.length) (hk : k.val + 1 = w.length) : (w.get k).switchWalls = true := by
  have hne : w ≠ [] := by
    rintro rfl
    exact Fin.elim0 k
  have hlast : w.getLast? = some (w.get k) := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1
    simp only [List.get_eq_getElem]
    congr 1
    omega
  rw [hlast] at tail
  simpa only [Option.any_some] using tail

private theorem peak_col_internal (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (em : Ends m.step m.col u) : 0 < u.val ∧ u.val < w.length := by
  have hturn : (w.get m.step).switchWalls = false :=
    outer_turn_switchWalls em m.gate.mem
  constructor
  · by_contra h0
    have hu0 : u.val = 0 := by omega
    have hm0 : m.step.val = 0 := by
      rcases em with ⟨_, hm2⟩ | ⟨_, hm2⟩
      · have hval := congrArg Fin.val hm2; simp only [Fin.val_succ] at hval; omega
      · have hval := congrArg Fin.val hm2; simp only [Fin.val_castSucc] at hval; omega
    exact Bool.false_ne_true (hturn.symm.trans (head_switchWalls_eq head m.step hm0))
  · by_contra hge
    have huL : u.val = w.length := by have := u.isLt; omega
    have hmL : m.step.val + 1 = w.length := by
      rcases em with ⟨_, hm2⟩ | ⟨_, hm2⟩
      · have hval := congrArg Fin.val hm2; simp only [Fin.val_succ] at hval; omega
      · have hval := congrArg Fin.val hm2; simp only [Fin.val_castSucc] at hval
        have := m.step.isLt; omega
    exact Bool.false_ne_true (hturn.symm.trans (tail_switchWalls_eq tail m.step hmL))

private theorem peak_max_eq_of_same_page
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (em : Ends m.step m.col u)
    (ext : ∀ ⦃k : Fin w.length⦄ ⦃b : Column w⦄, Ends k u b → ¬ Under s b u →
      ChainAt s u (k.val % 2))
    {x y : Site (fun c => Inner s c u)}
    (hx : ∀ t, ¬ (wallBand_inner s u).tree.below x t)
    (hy : ∀ t, ¬ (wallBand_inner s u).tree.below y t)
    (hpg : x.step.val % 2 = y.step.val % 2) : x = y := by
  obtain ⟨huPos, huLt⟩ := peak_col_internal head tail em
  let kL : Fin w.length := ⟨u.val - 1, by omega⟩
  let kR : Fin w.length := ⟨u.val, huLt⟩
  have ekL : Ends kL u kL.castSucc :=
    .inr ⟨Fin.ext (by simp only [kL, Fin.val_succ]; omega), rfl⟩
  have ekR : Ends kR u kR.succ :=
    .inl ⟨Fin.ext rfl, rfl⟩
  have hinc : ∃ (k : Fin w.length) (b : Column w), Ends k u b ∧ k.val % 2 = x.step.val % 2 := by
    by_cases hpar : kR.val % 2 = x.step.val % 2
    · exact ⟨kR, kR.succ, ekR, hpar⟩
    · refine ⟨kL, kL.castSucc, ekL, ?_⟩
      simp only [kL, kR] at hpar ⊢
      omega
  obtain ⟨k, b, ek, hk⟩ := hinc
  by_cases hbu : Under s b u
  · have hbi : Inner s b u := hbu.resolve_left ek.different.symm
    let q : Site (fun c => Inner s c u) :=
      ⟨k, b, ⟨hbi, u, ek.reverse, fun h => h.asymm h⟩⟩
    have hxq : (wallBand_inner s u).tree.under x q := peak_site_under ek.reverse x hk.symm
    have hyq : (wallBand_inner s u).tree.under y q :=
      peak_site_under ek.reverse y (hpg.symm.trans hk.symm)
    have exq : x = q := hxq.resolve_right (hx q)
    have eyq : y = q := hyq.resolve_right (hy q)
    exact exq.trans eyq.symm
  · have ch : ChainAt s u (k.val % 2) := ext ek hbu
    have ox : Outlet s u (k.val % 2) x.col := site_outlet x hk.symm
    have oy : Outlet s u (k.val % 2) y.col := site_outlet y (hpg.symm.trans hk.symm)
    rcases ch ox oy with hxy | hyx
    · exact (((wallBand_inner s u).tree_under_iff x y).mpr ⟨hpg, hxy⟩).resolve_right (hx y)
    · exact ((((wallBand_inner s u).tree_under_iff y x).mpr ⟨hpg.symm, hyx⟩).resolve_right (hy x)).symm

/-- At a peak column `u` incident to an inward turn `m`, assuming the first and
last steps of `w` are rays and any outward step from `u` forces `ChainAt` on its
page, `(wallBand_inner s u).tree` has at most two maximal sites (at most one per
page). -/
theorem peak_two_roots
    (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true)
    (em : Ends m.step m.col u)
    (ext : ∀ ⦃k : Fin w.length⦄ ⦃b : Column w⦄, Ends k u b → ¬ Under s b u →
      ChainAt s u (k.val % 2)) :
    ∀ x y z : Site (fun c => Inner s c u),
      (∀ t, ¬ (wallBand_inner s u).tree.below x t) →
      (∀ t, ¬ (wallBand_inner s u).tree.below y t) →
      (∀ t, ¬ (wallBand_inner s u).tree.below z t) →
      x = y ∨ x = z ∨ y = z := by
  intro x y z hx hy hz
  by_cases hxy : x.step.val % 2 = y.step.val % 2
  · exact .inl (peak_max_eq_of_same_page head tail em ext hx hy hxy)
  by_cases hxz : x.step.val % 2 = z.step.val % 2
  · exact .inr (.inl (peak_max_eq_of_same_page head tail em ext hx hz hxz))
  · have hyz : y.step.val % 2 = z.step.val % 2 := by omega
    exact .inr (.inr (peak_max_eq_of_same_page head tail em ext hy hz hyz))

end MapFolding.RayDiagram.Sweep.Packed
