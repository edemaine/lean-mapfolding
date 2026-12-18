import MapFolding.TunnelOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod

/-! Stacks built by adding each wall above or below the entire preceding
stack. This realizes the cone construction of Morgan §3.1 on the stack side. -/

namespace MapFolding

/-- Compress coordinates of a finite ordered set to consecutive ranks. -/
theorem exists_rank_of_coordinates {α β : Type*} [Fintype α] [LinearOrder β] {n : Nat}
    (size : Fintype.card α = n) {key : α → β} (injective : Function.Injective key) :
    ∃ rank : α → Fin n, Function.Injective rank ∧
      ∀ a b, rank a < rank b ↔ key a < key b := by
  let values := Finset.univ.image key
  have card : values.card = n := by
    simp [values, Finset.card_image_of_injective _ injective, size]
  let order := (values.orderIsoOfFin card).symm
  let inValues (c : α) : values := ⟨key c, Finset.mem_image.mpr ⟨c, by simp, rfl⟩⟩
  refine ⟨fun c => order (inValues c), ?_, fun a b => order.lt_iff_lt⟩
  intro a b eq
  exact injective (congrArg Subtype.val (order.injective eq))

/-- Compress the integer coordinates of the cells to consecutive layer ranks. -/
theorem exists_ranking_of_coordinates {n : Nat} {key : Cell n → Int}
    (injective : Function.Injective key) :
    ∃ rank : Ranking n, Function.Injective rank ∧
      ∀ a b, rank a < rank b ↔ key a < key b :=
  exists_rank_of_coordinates (by simp [Fintype.card_prod]) injective

private theorem row_cases (row : Fin 2) : row = 0 ∨ row = 1 := by
  have bound := row.isLt
  have : row.val = 0 ∨ row.val = 1 := by omega
  exact this.imp Fin.ext Fin.ext

private def goesAbove {m : Nat} (mv : Assignment (m + 1)) (c : Cell (m + 1)) : Bool :=
  Fin.cases true (fun j =>
    mv.firstBelow (.vertical c.1 (Fin.cast (Nat.add_sub_cancel m 1).symm j))) c.2

private def wallOffset {m : Nat} (mv : Assignment (m + 1)) (c : Cell (m + 1)) : Int :=
  if (c.1 == 0) == mv.firstBelow (.seam c.2) then 0 else 1

private def layerCoordinate {m : Nat} (mv : Assignment (m + 1)) (c : Cell (m + 1)) : Int :=
  let distance := 2 * ((c.2.val : Int) + 1)
  (if goesAbove mv c then distance else -distance) + wallOffset mv c

private theorem offset_bounds {m : Nat} (mv : Assignment (m + 1))
    (c : Cell (m + 1)) : 0 ≤ wallOffset mv c ∧ wallOffset mv c ≤ 1 := by
  unfold wallOffset
  split <;> omega

private theorem coordinates_order {m : Nat} (mv : Assignment (m + 1))
    {a b : Cell (m + 1)} (earlier : a.2 < b.2) :
    if goesAbove mv b then layerCoordinate mv a < layerCoordinate mv b
    else layerCoordinate mv b < layerCoordinate mv a := by
  have col : a.2.val < b.2.val := earlier
  have offsetA := offset_bounds mv a
  have offsetB := offset_bounds mv b
  cases ha : goesAbove mv a <;> cases hb : goesAbove mv b <;>
    simp [layerCoordinate, ha, hb] <;> omega

private theorem coordinates_different_columns {m : Nat} (mv : Assignment (m + 1))
    {a b : Cell (m + 1)} (earlier : a.2 < b.2) :
    layerCoordinate mv a < layerCoordinate mv b ↔ goesAbove mv b = true := by
  have direction := coordinates_order mv earlier
  cases h : goesAbove mv b <;> simp [h] at direction ⊢ <;> omega

private theorem coordinates_distinct_columns {m : Nat} (mv : Assignment (m + 1))
    {a b : Cell (m + 1)} (lt : a.2 < b.2) :
    layerCoordinate mv a ≠ layerCoordinate mv b := by
  have direction := coordinates_order mv lt
  cases h : goesAbove mv b <;> simp [h] at direction <;> omega

private theorem coordinates_distinct_walls {m : Nat} (mv : Assignment (m + 1))
    (i : Fin (m + 1)) : layerCoordinate mv (0, i) ≠ layerCoordinate mv (1, i) := by
  unfold layerCoordinate wallOffset
  cases h₀ : goesAbove mv (0, i) <;> cases h₁ : goesAbove mv (1, i) <;>
    cases h₂ : mv.firstBelow (.seam i) <;> simp_all <;> omega

/-- When two new walls go one on each side of the old stack, their positions
fix their seam order. When they go on the same side, the offset fixes it. -/
private theorem coordinates_seam {m : Nat} (mv : Assignment (m + 1)) (i : Fin (m + 1))
    (fits : goesAbove mv (0, i) = goesAbove mv (1, i) ∨
      goesAbove mv (0, i) = !mv.firstBelow (.seam i)) :
    layerCoordinate mv (0, i) < layerCoordinate mv (1, i) ↔
      mv.firstBelow (.seam i) = true := by
  unfold layerCoordinate wallOffset
  have pos : 0 ≤ (i.val : Int) := by omega
  cases h₀ : goesAbove mv (0, i) <;>
    cases h₁ : goesAbove mv (1, i) <;>
    cases h₂ : mv.firstBelow (.seam i) <;> simp_all <;> omega

private theorem cut_data {m : Nat} (mv : Assignment (m + 1)) (j : Fin m)
    {k : Junction} (label : mv.incident j = k.labels (mv.seam j.castSucc))
    (outward : k ≠ .east) :
    let top := goesAbove mv (0, j.succ)
    let bottom := goesAbove mv (1, j.succ)
    let left := mv.firstBelow (.seam j.castSucc)
    let right := mv.firstBelow (.seam j.succ)
    (top = bottom ∨ top = !right) ∧
      (if top = bottom then right = !left else right = left) := by
  let cut : Fin (m + 1 - 1) := Fin.cast (Nat.add_sub_cancel m 1).symm j
  have north : mv.vertical 0 cut = (k.labels (mv.seam j.castSucc)).north :=
    congrArg IncidentLabels.north label
  have south : mv.vertical 1 cut = (k.labels (mv.seam j.castSucc)).south :=
    congrArg IncidentLabels.south label
  have east : mv.seam j.succ = (k.labels (mv.seam j.castSucc)).east :=
    congrArg IncidentLabels.east label
  have parity₀ : (j.val + 1) % 2 = 0 ↔ ¬ j.val % 2 = 0 := by omega
  have parity₁ : (1 + j.val) % 2 = 0 ↔ ¬ j.val % 2 = 0 := by omega
  change let top := mv.vertical 0 cut == decide ((0 + j.val) % 2 = 0)
         let bottom := mv.vertical 1 cut == decide ((1 + j.val) % 2 = 0)
         let left := mv.seam j.castSucc == decide ((0 + j.val) % 2 = 0)
         let right := mv.seam j.succ == decide ((0 + (j.val + 1)) % 2 = 0)
         (top = bottom ∨ top = !right) ∧
           (if top = bottom then right = !left else right = left)
  rw [north, south, east]
  cases k <;> simp only [ne_eq, not_true_eq_false] at outward
  all_goals
    cases hw : mv.seam j.castSucc <;> by_cases hp : j.val % 2 = 0 <;>
      simp [Junction.labels, parity₀, parity₁, hp]


private theorem nonalternating_separated {a b c d : Nat}
    (hc : a < c ↔ b < c) (hd : a < d ↔ b < d) : ¬ Alternates a b c d := by
  unfold Alternates
  omega

private theorem nonalternating_cut {a b c d : Nat}
    {top bottom left right : Bool}
    (ab : a < b ↔ top = true) (cb : c < b ↔ top = true)
    (ad : a < d ↔ bottom = true) (cd : c < d ↔ bottom = true)
    (ac : a < c ↔ left = true) (bd : b < d ↔ right = true)
    (_acNe : a ≠ c) (_bdNe : b ≠ d)
    (walls : if top = bottom then right = !left else right = left) :
    ¬ Alternates a b c d := by
  cases top <;> cases bottom <;> cases left <;> cases right <;>
    simp_all [Alternates] <;> omega

/-- Each cell is higher than all the cells in earlier columns, or lower
than all of them. The two cells in a column may use different extremes. -/
def ExtremalColumns {n : Nat} (rank : Ranking n) : Prop :=
  ∀ c : Cell n, (∀ a : Cell n, a.2 < c.2 → rank a < rank c) ∨
    (∀ a : Cell n, a.2 < c.2 → rank c < rank a)

/-- A word with no east turns admits a stack obtained by placing each
new cell at an extreme of the stack built from previous columns. -/
theorem exists_extremalStack_of_no_east {m : Nat} (first : Bool) (letters : Fin m → Junction)
    (noEast : ∀ j, letters j ≠ .east) :
    ∃ rank, ValidStack (Assignment.fromJunctions first letters) rank ∧ ExtremalColumns rank := by
  let mv := Assignment.fromJunctions first letters
  have data (j : Fin m) := cut_data mv j (Assignment.fromJunctions_incident first letters j) (noEast j)
  have seamCoordinate (i : Fin (m + 1)) :=
    coordinates_seam mv i (by
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact (data j).1)
  have injective : Function.Injective (layerCoordinate mv) := by
    rintro ⟨u, i⟩ ⟨v, j⟩ eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (coordinates_distinct_columns mv lt eq).elim
    · rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl
      · rfl
      · exact (coordinates_distinct_walls mv i eq).elim
      · exact (coordinates_distinct_walls mv i eq.symm).elim
      · rfl
    · exact (coordinates_distinct_columns mv gt eq.symm).elim
  obtain ⟨rank, rankInjective, comp⟩ := exists_ranking_of_coordinates injective
  have earlier {u v : Fin 2} {i j : Fin (m + 1)} (order : i < j) :
      (rank (u, i)).val < (rank (v, j)).val ↔ goesAbove mv (v, j) = true :=
    (comp _ _).trans (coordinates_different_columns mv order)
  have seam (i : Fin (m + 1)) :
      (rank (0, i)).val < (rank (1, i)).val ↔ mv.firstBelow (.seam i) = true :=
    (comp _ _).trans (seamCoordinate i)
  have separated {a b c d : Cell (m + 1)}
      (ac : a.2 < c.2) (bc : b.2 < c.2) (ad : a.2 < d.2) (bd : b.2 < d.2) :
      ¬ Alternates (rank a).val (rank b).val (rank c).val (rank d).val :=
    nonalternating_separated ((earlier ac).trans (earlier bc).symm)
      ((earlier ad).trans (earlier bd).symm)
  have extremal : ExtremalColumns rank := by
    rintro ⟨row, col⟩
    cases high : goesAbove mv (row, col)
    · right
      rintro ⟨otherRow, otherCol⟩ lt
      have noLt := (earlier (u := otherRow) (v := row) lt).not.mpr (by simp [high])
      have ne : rank (otherRow, otherCol) ≠ rank (row, col) :=
        fun eq => lt.ne (congrArg Prod.snd (rankInjective eq))
      exact lt_of_le_of_ne (le_of_not_gt noLt) ne.symm
    · exact Or.inl (fun a lt => (earlier (u := a.1) lt).mpr high)
  refine ⟨rank, ⟨rankInjective, ?_, ?_⟩, extremal⟩
  · intro e
    cases e with
    | seam i => exact seam i
    | vertical u cut =>
      let j : Fin m := Fin.cast (Nat.add_sub_cancel m 1) cut
      have lt : j.castSucc < j.succ := Nat.lt_succ_self _
      exact earlier (u := u) (v := u) lt
  · intro e f side
    cases e with
    | seam i =>
      cases f with
      | seam j =>
        change ¬ Alternates (rank (0, i)).val (rank (1, i)).val
          (rank (0, j)).val (rank (1, j)).val
        rcases lt_trichotomy i j with lt | rfl | gt
        · exact separated lt lt lt lt
        · unfold Alternates
          omega
        · rw [show ∀ a b c d, Alternates a b c d ↔ Alternates c d a b by
                intro a b c d
                exact or_comm]
          exact separated gt gt gt gt
      | vertical v j => by_cases parity : j.val % 2 = 0 <;> simp [Crease.side, parity] at side
    | vertical u i =>
      cases f with
      | seam j => by_cases parity : i.val % 2 = 0 <;> simp [Crease.side, parity] at side
      | vertical v j =>
        have ordered {a b : Fin (m + 1 - 1)} {r s : Fin 2}
            (sameSide : (Crease.vertical r a).side = (Crease.vertical s b).side) (lt : a < b) :
            ¬ Crosses rank (.vertical r a) (.vertical s b) := by
          have sameParity : a.val % 2 = 0 ↔ b.val % 2 = 0 := by
            by_cases h₁ : a.val % 2 = 0 <;> by_cases h₂ : b.val % 2 = 0 <;>
              simp_all [Crease.side]
          have gap : a.val + 1 < b.val := by
            have less : a.val < b.val := lt
            by_cases h : a.val % 2 = 0
            · have := sameParity.mp h
              omega
            · have := sameParity.not.mp h
              omega
          exact separated (by exact lt) (by exact gap)
            (by change a.val < b.val + 1; omega) (by change a.val + 1 < b.val + 1; omega)
        rcases lt_trichotomy i j with lt | rfl | gt
        · exact ordered side lt
        · let k : Fin m := Fin.cast (Nat.add_sub_cancel m 1) i
          have lt : k.castSucc < k.succ := Nat.lt_succ_self _
          have noCross : ¬ Crosses rank (.vertical 0 i) (.vertical 1 i) := by
            have ne (col : Fin (m + 1)) : (rank (0, col)).val ≠ (rank (1, col)).val :=
              fun eq => (show (0 : Fin 2) ≠ 1 by decide)
                (congrArg Prod.fst (rankInjective (Fin.ext eq)))
            exact nonalternating_cut (earlier lt) (earlier lt) (earlier lt) (earlier lt)
              (seam k.castSucc) (seam k.succ) (ne _) (ne _) (data k).2
          rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl
          · unfold Crosses Alternates
            omega
          · exact noCross
          · rwa [show Crosses rank (.vertical 1 i) (.vertical 0 i) ↔
                  Crosses rank (.vertical 0 i) (.vertical 1 i) from or_comm]
          · unfold Crosses Alternates
            omega
        · rw [show Crosses rank (.vertical u i) (.vertical v j) ↔
                Crosses rank (.vertical v j) (.vertical u i) from or_comm]
          exact ordered side.symm gt

/-- An east junction places the next column strictly inside the current
tunnel, so an extremal construction exists exactly when east is absent. -/
theorem exists_extremalStack_iff_no_east {m : Nat} (first : Bool) (letters : Fin m → Junction) :
    (∃ rank, ValidStack (Assignment.fromJunctions first letters) rank ∧ ExtremalColumns rank) ↔
      ∀ j, letters j ≠ .east := by
  constructor
  · rintro ⟨rank, valid, extremal⟩ j east
    have label := Assignment.fromJunctions_decode first letters j
    rw [east] at label
    have inside : InsideTunnel (tunnel rank j.succ) (tunnel rank j.castSucc) :=
      valid.consecutive_tunnels j label
    simp only [InsideTunnel, tunnel] at inside
    have lt : j.castSucc < j.succ := Nat.lt_succ_self _
    rcases extremal (0, j.succ) with above | below
    · have top : (rank (0, j.castSucc)).val < (rank (0, j.succ)).val := above _ lt
      have bottom : (rank (1, j.castSucc)).val < (rank (0, j.succ)).val := above _ lt
      omega
    · have top : (rank (0, j.succ)).val < (rank (0, j.castSucc)).val := below _ lt
      have bottom : (rank (0, j.succ)).val < (rank (1, j.castSucc)).val := below _ lt
      omega
  · exact exists_extremalStack_of_no_east first letters

/-- Every no-east word is statically flat foldable. -/
theorem flatFoldable_of_no_east {m : Nat} (first : Bool) (letters : Fin m → Junction)
    (noEast : ∀ j, letters j ≠ .east) :
    FlatFoldable (Assignment.fromJunctions first letters) := by
  obtain ⟨rank, valid, _⟩ := exists_extremalStack_of_no_east first letters noEast
  exact ⟨rank, valid⟩

end MapFolding
