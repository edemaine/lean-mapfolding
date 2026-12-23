import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.SplitIfs

/-! Order the intervals of a horizontal sweep. Insert an entire batch of
starting intervals into one slot of the order. An already closed pair
keeps every later live interval outside its two ranks. -/

namespace MapFolding.TurnSweep

variable {α : Type*} [DecidableEq α]

/-- The intervals meet in their interiors. -/
def Overlap (left right : α → Nat) (a b : α) : Prop :=
  left a < right b ∧ left b < right a

/-- The third interval is on one side of both endpoints of a pair. -/
def Outside (rank : α → Nat) (p q a : α) : Prop :=
  (rank a < rank p ∧ rank a < rank q) ∨ (rank p < rank a ∧ rank q < rank a)

private def Born (s : Finset α) (left : α → Nat) (cut : Nat) (a : α) : Prop :=
  a ∈ s ∧ left a < cut

private structure Order (s : Finset α) (left right height : α → Nat) (closing : α → α → Prop)
    (ceilings : Finset α) (cut : Nat) where
  rank : α → Nat
  distinct : ∀ a b, Born s left cut a → Born s left cut b → rank a = rank b → a = b
  overlap : ∀ a b, Born s left cut a → Born s left cut b → Overlap left right a b →
    height a < height b → rank a < rank b
  starts : ∀ p q a, Born s left cut p → Born s left cut q → Born s left cut a →
    left p = left q → left a < left p → Outside rank p q a
  ends : ∀ p q a, Born s left cut p → Born s left cut q → Born s left cut a →
    closing p q → right p < right a → Outside rank p q a
  maximal : ∀ {g}, g ∈ ceilings → Born s left cut g →
    ∀ {a}, Born s left cut a → a ∉ ceilings → rank a < rank g

private theorem shift_lt (border width u v : Nat) :
    (if u < border then u else u + width) < (if v < border then v else v + width) ↔ u < v := by
  by_cases belowU : u < border <;> by_cases belowV : v < border <;> simp [belowU, belowV] <;> omega

variable (s : Finset α) (left right height : α → Nat) (closing : α → α → Prop)

private theorem Order.insert_batch {ceilings : Finset α} (cut : Nat)
    (old : Order s left right height closing ceilings cut)
    (maxHeight : ∀ g ∈ ceilings, ∀ a ∈ s, a ∉ ceilings → height a < height g)
    (ceilingsOverlap : ∀ a ∈ ceilings, ∀ b ∈ ceilings, a ≠ b → Overlap left right a b)
    (positive : ∀ a ∈ s, left a < right a)
    (distinctHeight : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Overlap left right a b → height a ≠ height b)
    (batchOrder : ∀ a ∈ s, ∀ b ∈ s, left a = left b →
      ∀ g ∈ s, left g < left a → left a < right g → (height g < height a ↔ height g < height b))
    (endsTogether : ∀ p q, closing p q → right p = right q)
    (closingClear : ∀ p q, closing p q → ∀ a ∈ s, left a < right p → right p < right a → Outside height p q a) :
    Nonempty (Order s left right height closing ceilings (cut + 1)) := by
  classical
  let fresh := s.filter (fun a => left a = cut)
  have classify {a} (mem : Born s left (cut + 1) a) : Born s left cut a ∨ a ∈ fresh := by
    by_cases earlier : left a < cut
    · exact Or.inl ⟨mem.1, earlier⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨mem.1, by have lt := mem.2; omega⟩)
  by_cases empty : fresh.Nonempty
  swap
  · have earlier {a} (mem : Born s left (cut + 1) a) : Born s left cut a :=
      (classify mem).resolve_right (fun h => empty ⟨a, h⟩)
    exact ⟨⟨old.rank,
      fun a b ha hb => old.distinct a b (earlier ha) (earlier hb),
      fun a b ha hb => old.overlap a b (earlier ha) (earlier hb),
      fun p q a hp hq ha => old.starts p q a (earlier hp) (earlier hq) (earlier ha),
      fun p q a hp hq ha => old.ends p q a (earlier hp) (earlier hq) (earlier ha),
      fun {_} selected born {_} earlierA ne => old.maximal selected (earlier born) (earlier earlierA) ne⟩⟩
  obtain ⟨sample, sMem⟩ := empty
  have fresh_iff {a} : a ∈ fresh ↔ a ∈ s ∧ left a = cut := Finset.mem_filter
  have sampleInfo := fresh_iff.mp sMem
  let ceilingFresh := ∃ g ∈ fresh, g ∈ ceilings
  let lower := s.filter (fun a => left a < cut ∧
    ((cut < right a ∧ height a < height sample) ∨ (ceilingFresh ∧ a ∉ ceilings)))
  let border := if lower.Nonempty then lower.sup old.rank + 1 else 0
  let width := s.sup height + 1
  let shift (u : Nat) := if u < border then u else u + width
  let rank (a : α) := if a ∈ fresh then border + height a else shift (old.rank a)
  have widthAbove {a} (mem : a ∈ fresh) : height a < width :=
    Nat.lt_succ_of_le (Finset.le_sup (fresh_iff.mp mem).1)
  have rankOld {a} (mem : Born s left cut a) : rank a = shift (old.rank a) := by
    have notFresh : a ∉ fresh := fun h => mem.2.ne (fresh_iff.mp h).2
    simp [rank, notFresh]
  have rankFresh {a} (mem : a ∈ fresh) : rank a = border + height a := by simp [rank, mem]
  have old_lt {a b} (ha : Born s left cut a) (hb : Born s left cut b) :
      rank a < rank b ↔ old.rank a < old.rank b := by
    rw [rankOld ha, rankOld hb]
    exact shift_lt _ _ _ _
  have old_fresh_order {a b} (ha : Born s left cut a) (hb : b ∈ fresh) :
      rank a < rank b ↔ old.rank a < border := by
    have higher := widthAbove hb
    rw [rankOld ha, rankFresh hb]
    by_cases below : old.rank a < border <;> simp [shift, below] <;> omega
  have fresh_old_order {a b} (ha : a ∈ fresh) (hb : Born s left cut b) :
      rank a < rank b ↔ border ≤ old.rank b := by
    have higher := widthAbove ha
    rw [rankFresh ha, rankOld hb]
    by_cases below : old.rank b < border <;> simp [shift, below] <;> omega
  have old_fresh_ne {a b} (ha : Born s left cut a) (hb : b ∈ fresh) : rank a ≠ rank b := by
    rcases lt_or_ge (old.rank a) border with lt | ge
    · exact ((old_fresh_order ha hb).mpr lt).ne
    · exact ((fresh_old_order hb ha).mpr ge).ne'
  have lower_mem {a} : a ∈ lower ↔ Born s left cut a ∧
      ((cut < right a ∧ height a < height sample) ∨ (ceilingFresh ∧ a ∉ ceilings)) := by
    simp [lower, Born, and_assoc]
  have border_of_lower {a} (atA : a ∈ lower) : old.rank a < border := by
    have nonempty : lower.Nonempty := ⟨a, atA⟩
    simpa [border, nonempty] using Nat.lt_succ_of_le (Finset.le_sup (f := old.rank) atA)
  have border_cases : border = 0 ∨ ∃ g ∈ lower, border = old.rank g + 1 := by
    by_cases nonempty : lower.Nonempty
    · obtain ⟨g, hg, maximum⟩ := Finset.exists_mem_eq_sup lower nonempty old.rank
      exact Or.inr ⟨g, hg, by simp [border, nonempty, maximum]⟩
    · exact Or.inl (by simp [border, nonempty])
  have below_ceiling_batch {a} (ha : Born s left cut a) (live : cut < right a)
      (selected : ceilingFresh) (privateGap : a ∉ ceilings) : height a < height sample := by
    obtain ⟨g, gFresh, hg⟩ := selected
    have gInfo := fresh_iff.mp gFresh
    exact (batchOrder sample sampleInfo.1 g gInfo.1 (sampleInfo.2.trans gInfo.2.symm) a ha.1
      (sampleInfo.2 ▸ ha.2) (sampleInfo.2 ▸ live)).mpr (maxHeight g hg a ha.1 privateGap)
  have border_at_active {a} (ha : Born s left cut a) (live : cut < right a) :
      old.rank a < border ↔ height a < height sample := by
    refine ⟨?_, fun lt => border_of_lower (lower_mem.mpr ⟨ha, Or.inl ⟨live, lt⟩⟩)⟩
    intro before
    by_contra! after
    rcases border_cases with zero | ⟨p, hp, atP⟩
    · omega
    · obtain ⟨pOld, pReason⟩ := lower_mem.mp hp
      rcases pReason with ⟨pLive, hlt⟩ | ⟨selected, pPrivate⟩
      · have overlap : Overlap left right p a := ⟨pOld.2.trans live, ha.2.trans pLive⟩
        have ab := old.overlap _ _ pOld ha overlap (hlt.trans_le after)
        omega
      · have roof : a ∈ ceilings := by
          by_contra privateGap
          exact after.not_gt (below_ceiling_batch ha live selected privateGap)
        have ab := old.maximal roof ha pOld pPrivate
        omega
  have advances {a b} (ha : Born s left (cut + 1) a) (hb : Born s left (cut + 1) b)
      (over : Overlap left right a b) (lt : height a < height b) : rank a < rank b := by
    rcases classify ha with aOld | aNew
    · rcases classify hb with bOld | bNew
      · exact (old_lt aOld bOld).mpr (old.overlap a b aOld bOld over lt)
      · have bInfo := fresh_iff.mp bNew
        have atA : cut < right a := bInfo.2 ▸ over.2
        have cmp := batchOrder sample sampleInfo.1 b bInfo.1 (sampleInfo.2.trans bInfo.2.symm) a ha.1
          (sampleInfo.2 ▸ aOld.2) (sampleInfo.2 ▸ atA)
        exact (old_fresh_order aOld bNew).mpr ((border_at_active aOld atA).mpr (cmp.mpr lt))
    · rcases classify hb with bOld | bNew
      · have aInfo := fresh_iff.mp aNew
        have atB : cut < right b := aInfo.2 ▸ over.1
        have cmp := batchOrder sample sampleInfo.1 a aInfo.1 (sampleInfo.2.trans aInfo.2.symm) b hb.1
          (sampleInfo.2 ▸ bOld.2) (sampleInfo.2 ▸ atB)
        exact (fresh_old_order aNew bOld).mpr (Nat.le_of_not_gt
          (fun h => lt.not_gt (cmp.mp ((border_at_active bOld atB).mp h))))
      · rw [rankFresh aNew, rankFresh bNew]
        omega
  refine ⟨⟨rank, ?_, fun _ _ => advances, ?_, ?_, ?_⟩⟩
  · intro a b ha hb eq
    rcases classify ha with aOld | aNew
    · rcases classify hb with bOld | bNew
      · apply old.distinct a b aOld bOld
        rcases lt_trichotomy (old.rank a) (old.rank b) with lt | same | gt
        · exact ((old_lt aOld bOld).mpr lt).ne.elim eq
        · exact same
        · exact ((old_lt bOld aOld).mpr gt).ne'.elim eq
      · exact (old_fresh_ne aOld bNew eq).elim
    · rcases classify hb with bOld | bNew
      · exact (old_fresh_ne bOld aNew eq.symm).elim
      · by_contra different
        have atA := (fresh_iff.mp aNew).2
        have atB := (fresh_iff.mp bNew).2
        have over : Overlap left right a b :=
          ⟨atA.trans_lt (atB ▸ positive b hb.1), atB.trans_lt (atA ▸ positive a ha.1)⟩
        rw [rankFresh aNew, rankFresh bNew] at eq
        exact distinctHeight a ha.1 b hb.1 different over (Nat.add_left_cancel eq)
  · intro p q a hp hq ha same earlier
    have aOld : Born s left cut a :=
      ⟨ha.1, earlier.trans_le (Nat.le_of_lt_succ hp.2)⟩
    rcases classify hp with pOld | pNew
    · have qOld : Born s left cut q := ⟨hq.1, same ▸ pOld.2⟩
      simpa only [Outside, old_lt aOld pOld, old_lt aOld qOld, old_lt pOld aOld, old_lt qOld aOld]
        using old.starts p q a pOld qOld aOld same earlier
    · have qNew : q ∈ fresh := fresh_iff.mpr ⟨hq.1, same.symm.trans (fresh_iff.mp pNew).2⟩
      rcases lt_or_ge (old.rank a) border with before | after
      · exact Or.inl ⟨(old_fresh_order aOld pNew).mpr before, (old_fresh_order aOld qNew).mpr before⟩
      · exact Or.inr ⟨(fresh_old_order pNew aOld).mpr after, (fresh_old_order qNew aOld).mpr after⟩
  · intro p q a hp hq ha pair later
    have death := endsTogether p q pair
    by_cases finished : right p ≤ cut
    · have pOld : Born s left cut p := ⟨hp.1, (positive p hp.1).trans_le finished⟩
      have qOld : Born s left cut q := ⟨hq.1, (positive q hq.1).trans_le (death ▸ finished)⟩
      rcases classify ha with aOld | aNew
      · simpa only [Outside, old_lt aOld pOld, old_lt aOld qOld, old_lt pOld aOld, old_lt qOld aOld]
          using old.ends p q a pOld qOld aOld pair later
      · by_cases selected : ceilingFresh
        · have private_if_finished {b : α} (hb : Born s left cut b) (ends : right b ≤ cut) :
              b ∉ ceilings := by
            intro bRoof
            obtain ⟨g, gFresh, gRoof⟩ := selected
            have birth := (fresh_iff.mp gFresh).2
            have ne : b ≠ g := fun eq => hb.2.ne (eq.symm ▸ birth)
            exact (ceilingsOverlap b bRoof g gRoof ne).2.not_ge (birth.symm ▸ ends)
          exact Or.inr ⟨
            (old_fresh_order pOld aNew).mpr (border_of_lower
              (lower_mem.mpr ⟨pOld, Or.inr ⟨selected, private_if_finished pOld finished⟩⟩)),
            (old_fresh_order qOld aNew).mpr (border_of_lower
              (lower_mem.mpr ⟨qOld, Or.inr ⟨selected, private_if_finished qOld (death ▸ finished)⟩⟩))⟩
        · rcases border_cases with zero | ⟨g, gMem, atG⟩
          · exact Or.inl ⟨(fresh_old_order aNew pOld).mpr (zero.symm ▸ Nat.zero_le _),
              (fresh_old_order aNew qOld).mpr (zero.symm ▸ Nat.zero_le _)⟩
          · obtain ⟨gOld, reason⟩ := lower_mem.mp gMem
            have gActive := (reason.resolve_right (fun h => selected h.1)).1
            rcases old.ends p q g pOld qOld gOld pair (finished.trans_lt gActive) with
                ⟨beforeP, beforeQ⟩ | ⟨afterP, afterQ⟩
            · exact Or.inl ⟨(fresh_old_order aNew pOld).mpr (by omega), (fresh_old_order aNew qOld).mpr (by omega)⟩
            · exact Or.inr ⟨(old_fresh_order pOld aNew).mpr (by omega), (old_fresh_order qOld aNew).mpr (by omega)⟩
    · have aLeft : left a < right p := (Nat.le_of_lt_succ ha.2).trans_lt (Nat.lt_of_not_ge finished)
      have ap : Overlap left right a p := ⟨aLeft, (positive p hp.1).trans later⟩
      have aq : Overlap left right a q := ⟨death ▸ aLeft, (positive q hq.1).trans (death ▸ later)⟩
      rcases closingClear p q pair a ha.1 aLeft later with ⟨first, second⟩ | ⟨first, second⟩
      · exact Or.inl ⟨advances ha hp ap first, advances ha hq aq second⟩
      · exact Or.inr ⟨advances hp ha ⟨ap.2, ap.1⟩ first, advances hq ha ⟨aq.2, aq.1⟩ second⟩

  · intro g marked hg a ha aPrivate
    rcases classify hg with gOld | gNew
    · rcases classify ha with aOld | aNew
      · exact (old_lt aOld gOld).mpr (old.maximal marked gOld aOld aPrivate)
      · have sampleLow : height sample < height g := by
          by_cases sampleCeiling : sample ∈ ceilings
          · have ne : g ≠ sample := fun eq => gOld.2.ne (eq.symm ▸ sampleInfo.2)
            have live := (ceilingsOverlap g marked sample sampleCeiling ne).2
            have aBirth := (fresh_iff.mp aNew).2
            have comparison := batchOrder sample sampleInfo.1 a ha.1 (sampleInfo.2.trans aBirth.symm)
              g hg.1 (sampleInfo.2 ▸ gOld.2) live
            have outside : ¬ height g < height sample :=
              fun lt => (maxHeight g marked a ha.1 aPrivate).not_gt (comparison.mp lt)
            exact lt_of_le_of_ne (Nat.le_of_not_gt outside)
              (distinctHeight sample sampleInfo.1 g hg.1 ne.symm
                (ceilingsOverlap sample sampleCeiling g marked ne.symm))
          · exact maxHeight g marked sample sampleInfo.1 sampleCeiling
        apply (fresh_old_order aNew gOld).mpr
        rcases border_cases with zero | ⟨p, pm, position⟩
        · omega
        · obtain ⟨pOld, reason⟩ := lower_mem.mp pm
          have lt : old.rank p < old.rank g := by
            by_cases pCeiling : p ∈ ceilings
            · have pLow := (reason.resolve_right (fun h => h.2 pCeiling)).2.trans sampleLow
              exact old.overlap p g pOld gOld (ceilingsOverlap p pCeiling g marked
                (fun eq => pLow.ne (congrArg height eq))) pLow
            · exact old.maximal marked gOld pOld pCeiling
          omega
    · rcases classify ha with aOld | aNew
      · exact (old_fresh_order aOld gNew).mpr (border_of_lower
          (lower_mem.mpr ⟨aOld, Or.inr ⟨⟨g, gNew, marked⟩, aPrivate⟩⟩))
      · rw [rankFresh aNew, rankFresh gNew]
        exact Nat.add_lt_add_left (maxHeight g marked a ha.1 aPrivate) border

/-- A horizontal sweep preserves height order on overlaps and places
pairwise overlapping ceilings above every ordinary interval. Starting batches
do not enclose earlier intervals. Closing pairs do not enclose later endings. -/
theorem exists_rank_with_ceilings
    (ceilings : Finset α)
    (maxHeight : ∀ g ∈ ceilings, ∀ a ∈ s, a ∉ ceilings → height a < height g)
    (ceilingsOverlap : ∀ a ∈ ceilings, ∀ b ∈ ceilings, a ≠ b → Overlap left right a b)
    (positive : ∀ a ∈ s, left a < right a)
    (distinctHeight : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Overlap left right a b → height a ≠ height b)
    (batchOrder : ∀ a ∈ s, ∀ b ∈ s, left a = left b →
      ∀ g ∈ s, left g < left a → left a < right g → (height g < height a ↔ height g < height b))
    (endsTogether : ∀ p q, closing p q → right p = right q)
    (closingClear : ∀ p q, closing p q → ∀ a ∈ s, left a < right p → right p < right a → Outside height p q a) :
    ∃ rank : α → Nat,
      (∀ a b, a ∈ s → b ∈ s → rank a = rank b → a = b) ∧
      (∀ a b, a ∈ s → b ∈ s → Overlap left right a b → height a < height b → rank a < rank b) ∧
      (∀ p q a, p ∈ s → q ∈ s → a ∈ s → left p = left q → left a < left p → Outside rank p q a) ∧
      (∀ p q a, p ∈ s → q ∈ s → a ∈ s → closing p q → right p < right a → Outside rank p q a) ∧
      ∀ {g}, g ∈ ceilings → g ∈ s → ∀ {a}, a ∈ s → a ∉ ceilings → rank a < rank g := by
  have sweep (cut : Nat) : Nonempty (Order s left right height closing ceilings cut) := by
    induction cut with
    | zero =>
      exact ⟨⟨fun _ => 0, fun _ _ ha => (Nat.not_lt_zero _ ha.2).elim,
        fun _ _ ha => (Nat.not_lt_zero _ ha.2).elim, fun _ _ _ hp => (Nat.not_lt_zero _ hp.2).elim,
        fun _ _ _ hp => (Nat.not_lt_zero _ hp.2).elim,
        fun _ hg => (Nat.not_lt_zero _ hg.2).elim⟩⟩
    | succ cut ih =>
      obtain ⟨old⟩ := ih
      exact Order.insert_batch s left right height closing cut old maxHeight ceilingsOverlap positive distinctHeight
        batchOrder endsTogether closingClear
  obtain ⟨done⟩ := sweep (s.sup left + 1)
  have born {a} (ha : a ∈ s) : Born s left (s.sup left + 1) a :=
    ⟨ha, Nat.lt_succ_of_le (Finset.le_sup ha)⟩
  exact ⟨done.rank, fun a b ha hb => done.distinct a b (born ha) (born hb),
    fun a b ha hb => done.overlap a b (born ha) (born hb),
    fun p q a hp hq ha => done.starts p q a (born hp) (born hq) (born ha),
    fun p q a hp hq ha => done.ends p q a (born hp) (born hq) (born ha),
    fun {_} selected hg {_} ha ne => done.maximal selected (born hg) (born ha) ne⟩

/-- A single designated maximum requires no overlap condition. -/
theorem exists_rank_with_maximum
    (maximum : Option α)
    (maxHeight : ∀ {g}, maximum = some g → ∀ a ∈ s, a ≠ g → height a < height g)
    (positive : ∀ a ∈ s, left a < right a)
    (distinctHeight : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Overlap left right a b → height a ≠ height b)
    (batchOrder : ∀ a ∈ s, ∀ b ∈ s, left a = left b →
      ∀ g ∈ s, left g < left a → left a < right g → (height g < height a ↔ height g < height b))
    (endsTogether : ∀ p q, closing p q → right p = right q)
    (closingClear : ∀ p q, closing p q → ∀ a ∈ s, left a < right p → right p < right a → Outside height p q a) :
    ∃ rank : α → Nat,
      (∀ a b, a ∈ s → b ∈ s → rank a = rank b → a = b) ∧
      (∀ a b, a ∈ s → b ∈ s → Overlap left right a b → height a < height b → rank a < rank b) ∧
      (∀ p q a, p ∈ s → q ∈ s → a ∈ s → left p = left q → left a < left p → Outside rank p q a) ∧
      (∀ p q a, p ∈ s → q ∈ s → a ∈ s → closing p q → right p < right a → Outside rank p q a) ∧
      ∀ {g}, maximum = some g → g ∈ s → ∀ {a}, a ∈ s → a ≠ g → rank a < rank g := by
  let ceilings : Finset α := maximum.elim ∅ fun g => {g}
  have mem {g : α} : g ∈ ceilings ↔ maximum = some g := by
    cases maximum <;> simp [ceilings, eq_comm]
  have private_iff {a g : α} (hg : maximum = some g) : a ∉ ceilings ↔ a ≠ g := by
    rw [mem, hg, Option.some_inj, eq_comm]
  obtain ⟨rank, distinct, overlap, starts, ends, above⟩ :=
    exists_rank_with_ceilings s left right height closing ceilings
      (fun _ hg a ha apart => maxHeight (mem.mp hg) a ha ((private_iff (mem.mp hg)).mp apart))
      (fun _ ha _ hb ne => (ne (Option.some.inj ((mem.mp ha).symm.trans (mem.mp hb)))).elim)
      positive distinctHeight batchOrder endsTogether closingClear
  exact ⟨rank, distinct, overlap, starts, ends,
    fun {_} hg gm {_} am ne => above (mem.mpr hg) gm am ((private_iff hg).mpr ne)⟩

/-- Use the sweep when no maximum rank is prescribed. -/
theorem exists_rank
    (positive : ∀ a ∈ s, left a < right a)
    (distinctHeight : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Overlap left right a b → height a ≠ height b)
    (batchOrder : ∀ a ∈ s, ∀ b ∈ s, left a = left b →
      ∀ g ∈ s, left g < left a → left a < right g → (height g < height a ↔ height g < height b))
    (endsTogether : ∀ p q, closing p q → right p = right q)
    (closingClear : ∀ p q, closing p q → ∀ a ∈ s, left a < right p → right p < right a → Outside height p q a) :
    ∃ rank : α → Nat,
      (∀ a b, a ∈ s → b ∈ s → rank a = rank b → a = b) ∧
      (∀ a b, a ∈ s → b ∈ s → Overlap left right a b → height a < height b → rank a < rank b) ∧
      (∀ p q a, p ∈ s → q ∈ s → a ∈ s → left p = left q → left a < left p → Outside rank p q a) ∧
      ∀ p q a, p ∈ s → q ∈ s → a ∈ s → closing p q → right p < right a → Outside rank p q a := by
  obtain ⟨rank, distinct, overlap, starts, ends, _⟩ := exists_rank_with_maximum
    s left right height closing none (by intro g h; contradiction)
    positive distinctHeight batchOrder endsTogether closingClear
  exact ⟨rank, distinct, overlap, starts, ends⟩

end MapFolding.TurnSweep
