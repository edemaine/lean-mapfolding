import MapFolding.SeparatorWallOrders

/-! Transport the wall order of a ray shortcut to the retained exterior columns. -/

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

/-- Restricting a separated compatible order gives a local order on
either side with all the joining ports exposed. -/
def sideWallOrderOfSeparatedLayout
    {w : List Junction} {x : WordPoint w → Nat} {atX : Nat} {height : RunIndex w → Nat} {first : Bool}
    (layout : TunnelWallOrder first w.get) (compatible : RespectsTunnelNesting layout x height)
    (separated : ∀ g k, rightBlock x atX g = false → rightBlock x atX k = true →
      BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k))
    (side : Bool) : SideWallOrder x atX height first side where
  order := PartialWallOrder.restrict layout (sideColumns x atX side)
  contains := by
    intro g k _ _ overlaps lower
    exact compatible g k lower overlaps
  exposed := by
    intro j crosses p incident member a k kept parity b
    let upper := rightBlock x atX
    have k1 : upper k.castSucc = side := mem_sideColumns.mp kept.1
    have k2 : upper k.succ = side := mem_sideColumns.mp kept.2
    have internal : ¬ joinsBlocks upper k := not_not.mpr (k1.trans k2.symm)
    have onSide : upper p = side := mem_sideColumns.mp member
    have exposed (tag : Bool) := portExposed_of_separated_layout layout separated parity.symm crosses internal tag b
    have endpointChoice :
        ∀ tag : Bool, (if side then (joiningEnds upper (link w.get j tag)).2
          else (joiningEnds upper (link w.get j tag)).1) =
          if upper j.castSucc = side then (link w.get j tag).1 else (link w.get j tag).2 := by
      intro tag
      change upper j.castSucc ≠ upper j.succ at crosses
      cases h : upper j.castSucc <;> cases hs : side <;> cases h' : upper j.succ <;>
        simp_all [joiningEnds, link]
    have free (tag : Bool) :
        let port := if upper j.castSucc = side then (link w.get j tag).1 else (link w.get j tag).2
        ¬ TunnelWallOrder.BetweenWalls (layout.wallRank (link w.get k b).1).val
          (layout.wallRank (link w.get k b).2).val (layout.wallRank port).val := by
      have h := exposed tag
      change ¬ TunnelWallOrder.BetweenWalls (layout.wallRank (link w.get k b).1).val
        (layout.wallRank (link w.get k b).2).val
        (layout.wallRank (if upper k.castSucc then (joiningEnds upper (link w.get j tag)).2
          else (joiningEnds upper (link w.get j tag)).1)).val at h
      rwa [k1, endpointChoice] at h
    rcases incident with rfl | rfl
    · simpa only [onSide, ↓reduceIte, link, PartialWallOrder.restrict] using free a
    · have other : upper j.castSucc ≠ side := fun eq => crosses (eq.trans onSide.symm)
      simpa only [ite_eq_right other, link, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
        PartialWallOrder.restrict] using free (a ^^ (w.get j).switchWalls)

/-- Copy a side order along an injective correspondence of its
columns and cuts, preserving the crease phase and folded side. -/
def SideWallOrder.transfer
    {w short : List Junction} {x : WordPoint w → Nat} {xs : WordPoint short → Nat}
    {atX atShort : Nat} {height : RunIndex w → Nat} {hs : RunIndex short → Nat}
    {first side : Bool}
    (old : SideWallOrder xs atShort hs first side)
    (image : Gap w → Gap short)
    (inSide : ∀ g ∈ sideColumns x atX side, image g ∈ sideColumns xs atShort side)
    (injective : Set.InjOn image (sideColumns x atX side : Set (Gap w)))
    (nesting : ∀ g k, g ∈ sideColumns x atX side → k ∈ sideColumns x atX side →
      GapOverlap x g k → height (gapRun w g) < height (gapRun w k) →
      GapOverlap xs (image g) (image k) ∧ hs (gapRun short (image g)) < hs (gapRun short (image k)))
    (retained : ∀ j, RetainedCut (sideColumns x atX side) j →
      ∃ k : Fin short.length,
        image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = short.get k ∧
        j.val % 2 = k.val % 2 ∧ tunnelPhase first w.get j.castSucc = tunnelPhase first short.get k.castSucc)
    (port : ∀ j, joinsBlocks (rightBlock x atX) j →
      ∀ p ∈ sideColumns x atX side, (p = j.castSucc ∨ p = j.succ) →
        ∃ k : Fin short.length, joinsBlocks (rightBlock xs atShort) k ∧
          (image p = k.castSucc ∨ image p = k.succ) ∧ j.val % 2 = k.val % 2) :
    SideWallOrder x atX height first side := by
  let coord (p : Wall w.length) := old.order.coord (p.1, image p.2)
  have interval (g : Gap w) : coordinateInterval coord g = coordinateInterval old.order.coord (image g) := rfl
  have imageCut {j : Fin w.length} {k : Fin short.length}
      (kept : RetainedCut (sideColumns x atX side) j)
      (left : image j.castSucc = k.castSucc) (right : image j.succ = k.succ) :
      RetainedCut (sideColumns xs atShort side) k :=
    ⟨left ▸ inSide _ kept.1, right ▸ inSide _ kept.2⟩
  let copied : PartialWallOrder first w.get (sideColumns x atX side) := ⟨coord, by
    intro p hp q hq eq
    have eq' := old.order.distinct (inSide _ hp) (inSide _ hq) eq
    have both := Prod.mk.inj eq'
    exact Prod.ext both.1 (injective hp hq both.2),
    fun p mem => old.order.ordered (image p) (inSide _ mem), by
    intro g k gMem kMem different
    rw [interval, interval]
    exact old.order.laminar (inSide _ gMem) (inSide _ kMem)
      (fun eq => different (injective gMem kMem eq)), by
    intro j kept
    obtain ⟨k, left, right, read, _, phase⟩ := retained j kept
    rw [interval, interval, left, right, read, phase]
    exact old.order.step k (imageCut kept left right), by
    intro j l jKept lKept different parity a b
    obtain ⟨k, kl, kr, readK, sameK, _⟩ := retained j jKept
    obtain ⟨m, ml, mr, readM, sameM, _⟩ := retained l lKept
    have ne : k ≠ m := by
      intro eq
      apply different
      exact Fin.castSucc_injective _ (injective jKept.1 lKept.1 (kl.trans (eq ▸ ml).symm))
    have same : k.val % 2 = m.val % 2 := sameK.symm.trans (parity.trans sameM)
    simpa only [linkCrosses, link, coord, kl, kr, ml, mr, readK, readM] using
      old.order.links k m (imageCut jKept kl kr) (imageCut lKept ml mr) ne same a b⟩
  refine ⟨copied, ?_, ?_⟩
  · intro g k gMem kMem overlap below
    have ⟨overlap', below'⟩ := nesting g k gMem kMem overlap below
    exact old.contains (inSide _ gMem) (inSide _ kMem) overlap' below'
  · intro j crosses p incident pMem a l lKept parity b
    obtain ⟨k, kCross, kIncident, sameK⟩ := port j crosses p pMem incident
    obtain ⟨m, left, right, read, sameM, _⟩ := retained l lKept
    have same : m.val % 2 = k.val % 2 := sameM.symm.trans (parity.trans sameK)
    have free := old.exposed kCross kIncident (inSide _ pMem) a m (imageCut lKept left right) same b
    simpa only [copied, coord, link, left, right, read] using free

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

section Shortcut

variable {before inside after : List Junction} {enter turn leave : Junction}

local notation "wholeWord" => before ++ enter :: (inside ++ leave :: after)
local notation "shortWord" => before ++ enter :: turn :: leave :: after

/-- Exterior columns keep their indices before the excursion and
shift by the number of removed columns after it. -/
def shortcutExteriorColumn (before inside after : List Junction) (enter turn leave : Junction)
    (g : Gap (before ++ enter :: (inside ++ leave :: after))) :
    Gap (before ++ enter :: turn :: leave :: after) :=
  ⟨if g.val ≤ before.length then g.val else g.val - (inside.length - 1), by
    have gp := g.isLt
    simp only [List.length_append, List.length_cons] at gp ⊢
    split <;> omega⟩

set_option maxHeartbeats 850000 in
/-- Transport an order of the shortened exterior across a ray
shortcut whose exterior columns have the same heights and endpoints. -/
def exteriorWallOrderOfShortcut
    {x : WordPoint wholeWord → Nat} {xs : WordPoint shortWord → Nat}
    {height : RunIndex wholeWord → Nat} {hs : RunIndex shortWord → Nat} {line : Nat} {first : Bool}
    (wide : ∀ g, x (gapLeft wholeWord g) < x (gapRight wholeWord g))
    (wideShort : ∀ g, xs (gapLeft shortWord g) < xs (gapRight shortWord g))
    (odd : inside.length % 2 = 1)
    (outer : ∀ g : Gap wholeWord, rightBlock x line g = false ↔
      g.val ≤ before.length ∨ before.length + inside.length + 2 ≤ g.val)
    (shortOuter : ∀ g : Gap shortWord, rightBlock xs line g = false ↔
      g.val ≤ before.length ∨ before.length + 3 ≤ g.val)
    (geometry : ∀ g : Gap wholeWord, rightBlock x line g = false →
      let q := shortcutExteriorColumn before inside after enter turn leave g
      x g.castSucc = xs q.castSucc ∧ x g.succ = xs q.succ ∧
        height (gapRun wholeWord g) = hs (gapRun shortWord q))
    (outside : SideWallOrder xs line hs first false) :
    SideWallOrder x line height first false := by
  let image := shortcutExteriorColumn before inside after enter turn leave
  let n := before.length
  let d := inside.length - 1
  have subtractEven : d % 2 = 0 := by omega
  have qLeft {g : Gap wholeWord} (h : g.val ≤ n) : (image g).val = g.val := ite_eq_left h
  have qRight {g : Gap wholeWord} (h : n < g.val) : (image g).val = g.val - d := ite_eq_right h.not_ge
  have pos : 0 < inside.length := by omega
  have inSide (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      image g ∈ sideColumns xs line false := by
    rw [mem_sideColumns, outer] at mem
    rw [mem_sideColumns, shortOuter]
    rcases mem with l | r
    · exact Or.inl ((qLeft l).trans_le l)
    · have gt : n < g.val := by dsimp [n]; omega
      rw [qRight gt]
      dsimp [d]
      omega
  have imageInjective : Set.InjOn image (sideColumns x line false : Set (Gap wholeWord)) := by
    intro g gm k km same
    have both := congrArg Fin.val same
    apply Fin.ext
    rcases (outer g).mp (mem_sideColumns.mp gm) with gLeft | gRight <;>
      rcases (outer k).mp (mem_sideColumns.mp km) with kLeft | kRight
    · rwa [qLeft gLeft, qLeft kLeft] at both
    · rw [qLeft gLeft, qRight (g := k) (by dsimp [n]; omega)] at both
      dsimp [d] at both
      omega
    · rw [qRight (g := g) (by dsimp [n]; omega), qLeft kLeft] at both
      dsimp [d] at both
      omega
    · rw [qRight (g := g) (by dsimp [n]; omega), qRight (g := k) (by dsimp [n]; omega)] at both
      dsimp [d] at both
      omega
  have parity (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      g.val % 2 = (image g).val % 2 := by
    by_cases h : g.val ≤ n
    · rw [qLeft h]
    · rw [qRight (Nat.lt_of_not_ge h)]
      have outerSide := (outer g).mp (mem_sideColumns.mp mem)
      dsimp only [n,d] at h outerSide ⊢
      omega
  have agrees (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      goingRight wholeWord g.val = goingRight shortWord (image g).val ∧
      height (gapRun wholeWord g) = hs (gapRun shortWord (image g)) ∧
      x (gapLeft wholeWord g) = xs (gapLeft shortWord (image g)) ∧
      x (gapRight wholeWord g) = xs (gapRight shortWord (image g)) := by
    obtain ⟨start, finish, sameHeight⟩ := geometry g (mem_sideColumns.mp mem)
    change x g.castSucc = xs (image g).castSucc at start
    change x g.succ = xs (image g).succ at finish
    have go : goingRight wholeWord g.val = goingRight shortWord (image g).val := by
      have left := wide g
      have right := wideShort (image g)
      cases long : goingRight wholeWord g.val <;> cases short : goingRight shortWord (image g).val <;>
        simp only [gapLeft, gapRight, long, short, Bool.false_eq_true, ↓reduceIte] at left right ⊢ <;> omega
    have endsL : x (gapLeft wholeWord g) = xs (gapLeft shortWord (image g)) := by
      cases h : goingRight wholeWord g.val <;> simp [gapLeft, h, ← go, start, finish]
    have endsR : x (gapRight wholeWord g) = xs (gapRight shortWord (image g)) := by
      cases h : goingRight wholeWord g.val <;> simp [gapRight, h, ← go, start, finish]
    exact ⟨go, sameHeight, endsL, endsR⟩
  have samePhase (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      tunnelPhase first (wholeWord).get g = tunnelPhase first (shortWord).get (image g) := by
    rw [tunnelPhase_eq_ray_direction, tunnelPhase_eq_ray_direction, (agrees g mem).1, parity g mem]
  have qBounds (j : Fin (wholeWord).length) (kept : RetainedCut (sideColumns x line false) j) :
      j.val + 1 ≤ n ∨ n + inside.length + 2 ≤ j.val := by
    have f := (outer j.castSucc).mp (mem_sideColumns.mp kept.1)
    have s := (outer j.succ).mp (mem_sideColumns.mp kept.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at f s
    dsimp only [n]
    omega
  refine outside.transfer image inSide imageInjective ?_ ?_ ?_
  · intro g k gm km overlap lower
    obtain ⟨_, hg, lg, rg⟩ := agrees g gm
    obtain ⟨_, hk, lk, rk⟩ := agrees k km
    exact ⟨⟨by rw [← lg, ← rk]; exact overlap.1, by rw [← lk, ← rg]; exact overlap.2⟩, by rwa [← hg, ← hk]⟩
  · intro j kept
    have lifted (k : Fin (shortWord).length) (left : image j.castSucc = k.castSucc)
        (right : image j.succ = k.succ) (read : (wholeWord).get j = (shortWord).get k) :
        ∃ k : Fin (shortWord).length,
          image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ (wholeWord).get j = (shortWord).get k ∧
          j.val % 2 = k.val % 2 ∧ tunnelPhase first (wholeWord).get j.castSucc =
            tunnelPhase first (shortWord).get k.castSucc := by
      have index := parity j.castSucc kept.1
      rw [left] at index
      exact ⟨k, left, right, read, index, left ▸ samePhase j.castSucc kept.1⟩
    rcases qBounds j kept with early | late
    · let k : Fin (shortWord).length := ⟨j.val, by
        simp only [List.length_append, List.length_cons]; dsimp [n] at early; omega⟩
      apply lifted k (Fin.ext (qLeft (show j.val ≤ n by omega))) (Fin.ext (qLeft early))
      change (wholeWord)[j.val] = (shortWord)[k.val]
      rw [List.getElem_append_left (show j.val < before.length from early),
        List.getElem_append_left (show k.val < before.length from early)]
    · let k : Fin (shortWord).length := ⟨j.val - d, by
        have h := j.isLt
        simp only [List.length_append, List.length_cons] at h ⊢
        dsimp [d]; omega⟩
      have left : image j.castSucc = k.castSucc := Fin.ext (qRight (by change n < j.val; omega))
      have right : image j.succ = k.succ := by
        apply Fin.ext
        rw [qRight (by change n < j.val + 1; omega)]
        change j.val + 1 - d = j.val - d + 1
        dsimp [d, n] at late ⊢
        omega
      apply lifted k left right
      let longHead := before ++ enter :: (inside ++ [leave])
      let shortHead := before ++ [enter, turn, leave]
      have lsize : longHead.length = n + inside.length + 2 := by
        simp [longHead, n]; omega
      have rsize : shortHead.length = n + 3 := by simp [shortHead,n]
      have lform : wholeWord = longHead ++ after := by simp [longHead,List.append_assoc]
      have rform : shortWord = shortHead ++ after := by simp [shortHead,List.append_assoc]
      have lread := congrArg (fun w : List Junction => w[j.val]?) lform
      have rread := congrArg (fun w : List Junction => w[k.val]?) rform
      rw [List.getElem?_eq_getElem j.isLt, List.getElem?_append_right (lsize.symm ▸ late)] at lread
      have kLate : shortHead.length ≤ k.val := by
        rw [rsize]
        change n + 3 ≤ j.val - d
        dsimp only [d]
        omega
      rw [List.getElem?_eq_getElem k.isLt, List.getElem?_append_right kLate] at rread
      have shift : j.val - longHead.length = k.val - shortHead.length := by
        rw [lsize, rsize]
        change j.val - (n + inside.length + 2) = j.val - d - (n + 3)
        dsimp [d]
        omega
      exact Option.some.inj (lread.trans ((congrArg (fun i => after[i]?) shift).trans rread.symm))
  · intro j crosses g gMem incident
    have here := mem_sideColumns.mp gMem
    change rightBlock x line j.castSucc ≠ rightBlock x line j.succ at crosses
    cases left : rightBlock x line j.castSucc <;> cases right : rightBlock x line j.succ
    · exact (crosses (left.trans right.symm)).elim
    · have leftOf := (outer j.castSucc).mp left
      have rightOf := mt (outer j.succ).mpr (by simp [right])
      simp only [Fin.val_castSucc, Fin.val_succ] at leftOf rightOf
      have jAt : j.val = n := by dsimp [n]; omega
      have gAt : g = j.castSucc := incident.resolve_right (fun eq => by rw [eq, right] at here; cases here)
      let k : Fin (shortWord).length := ⟨n, by simp [n]⟩
      have beforeShort : rightBlock xs line k.castSucc = false := (shortOuter _).mpr (Or.inl le_rfl)
      have jCross : joinsBlocks (rightBlock xs line) k := by
        intro eq
        have rhs := (shortOuter k.succ).mp (eq ▸ beforeShort)
        simp only [Fin.val_succ, k, n] at rhs
        omega
      have imageAt : image g = k.castSucc := by
        subst g
        exact Fin.ext ((qLeft jAt.le).trans jAt)
      exact ⟨k, jCross, Or.inl imageAt, congrArg (· % 2) jAt⟩
    · have leftOf := mt (outer j.castSucc).mpr (by simp [left])
      have rightOf := (outer j.succ).mp right
      simp only [Fin.val_castSucc, Fin.val_succ] at leftOf rightOf
      have jAt : j.val + 1 = n + inside.length + 2 := by dsimp [n]; omega
      have gAt : g = j.succ := incident.resolve_left (fun eq => by rw [eq, left] at here; cases here)
      let k : Fin (shortWord).length := ⟨n + 2, by simp [n]⟩
      have afterShort : rightBlock xs line k.succ = false := (shortOuter _).mpr (Or.inr (by simp [k,n]))
      have jCross : joinsBlocks (rightBlock xs line) k := by
        intro eq
        have lhs := (shortOuter k.castSucc).mp (eq.symm ▸ afterShort)
        simp only [Fin.val_castSucc, k, n] at lhs
        omega
      have imageAt : image g = k.succ := by
        subst g
        apply Fin.ext
        rw [qRight (g := j.succ) (by change n < j.val + 1; omega)]
        change j.val + 1 - d = n + 2 + 1
        dsimp only [d]
        omega
      exact ⟨k, jCross, Or.inr imageAt, by change j.val % 2 = (n + 2) % 2; omega⟩
    · exact (crosses (left.trans right.symm)).elim

end Shortcut

end MapFolding.DiagramSeparator
