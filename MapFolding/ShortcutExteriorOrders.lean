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

/-- Copy a partial wall order along a correspondence preserving
letters, phases and the relative parity of retained junctions. -/
def pullbackPartialWallOrder
    {w short : List Junction} {first capFirst : Bool}
    {columns : Finset (Gap w)} {retainedColumns : Finset (Gap short)}
    (old : PartialWallOrder capFirst short.get retainedColumns)
    (shift : Nat) (image : Gap w → Gap short)
    (kept : ∀ g ∈ columns, image g ∈ retainedColumns)
    (injective : Set.InjOn image (columns : Set (Gap w)))
    (retained : ∀ j, RetainedCut columns j →
      ∃ k : Fin short.length,
        image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = short.get k ∧
        (j.val + shift) % 2 = k.val % 2 ∧
        tunnelPhase first w.get j.castSucc = tunnelPhase capFirst short.get k.castSucc)
    : PartialWallOrder first w.get columns := by
  let coord (p : Wall w.length) := old.coord (p.1, image p.2)
  have interval (g : Gap w) : coordinateInterval coord g = coordinateInterval old.coord (image g) := rfl
  have imageCut {j : Fin w.length} {k : Fin short.length}
      (both : RetainedCut columns j)
      (left : image j.castSucc = k.castSucc) (right : image j.succ = k.succ) :
      RetainedCut (retainedColumns) k :=
    ⟨left ▸ kept _ both.1, right ▸ kept _ both.2⟩
  exact ⟨coord, by
    intro p hp q hq eq
    have eq' := old.distinct (kept _ hp) (kept _ hq) eq
    have both := Prod.mk.inj eq'
    exact Prod.ext both.1 (injective hp hq both.2),
    fun p mem => old.ordered (image p) (kept _ mem), by
    intro g k gMem kMem different
    rw [interval, interval]
    exact old.laminar (kept _ gMem) (kept _ kMem)
      (fun eq => different (injective gMem kMem eq)), by
    intro j kept
    obtain ⟨k, left, right, read, _, phase⟩ := retained j kept
    rw [interval, interval, left, right, read, phase]
    exact old.step k (imageCut kept left right), by
    intro j l jKept lKept different parity a b
    obtain ⟨k, kl, kr, readK, sameK, _⟩ := retained j jKept
    obtain ⟨m, ml, mr, readM, sameM, _⟩ := retained l lKept
    have ne : k ≠ m := by
      intro eq
      apply different
      exact Fin.castSucc_injective _ (injective jKept.1 lKept.1 (kl.trans (eq ▸ ml).symm))
    have same : k.val % 2 = m.val % 2 := by omega
    simpa only [linkCrosses, link, coord, kl, kr, ml, mr, readK, readM] using
      old.links k m (imageCut jKept kl kr) (imageCut lKept ml mr) ne same a b⟩

/-- Exposure of a wall at a page is preserved under the same
correspondence of retained junctions. -/
theorem pullbackPartialWallOrder_exposed
    {w short : List Junction} {first capFirst : Bool}
    {columns : Finset (Gap w)} {retainedColumns : Finset (Gap short)}
    (old : PartialWallOrder capFirst short.get retainedColumns)
    (shift : Nat) (image : Gap w → Gap short)
    (kept : ∀ g ∈ columns, image g ∈ retainedColumns)
    (injective : Set.InjOn image (columns : Set (Gap w)))
    (retained : ∀ j, RetainedCut columns j →
      ∃ k : Fin short.length,
        image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = short.get k ∧
        (j.val + shift) % 2 = k.val % 2 ∧
        tunnelPhase first w.get j.castSucc = tunnelPhase capFirst short.get k.castSucc)
    {p : Gap w} {a : Bool} {page : Nat}
    (exposed : old.Exposed ((page + shift) % 2) (a, image p)) :
    (pullbackPartialWallOrder old shift image kept injective retained).Exposed (page % 2) (a, p) := by
  intro l lKept parity b
  obtain ⟨m, left, right, read, sameM, _⟩ := retained l lKept
  have same : m.val % 2 = (page + shift) % 2 := by omega
  have both : RetainedCut retainedColumns m := ⟨left ▸ kept _ lKept.1, right ▸ kept _ lKept.2⟩
  simpa only [pullbackPartialWallOrder, link, left, right, read] using exposed m both same b

/-- Copy a side order along an injective correspondence of its
columns and cuts, preserving the crease phase and allowing a uniform shift of cut parity. -/
def transferSideWallOrderWithParity
    {w short : List Junction} {x : WordPoint w → Nat}
    {atX : Nat} {height : RunIndex w → Nat}
    {first capFirst side : Bool}
    {retainedColumns : Finset (Gap short)}
    (old : PartialWallOrder capFirst short.get retainedColumns)
    (shift : Nat)
    (image : Gap w → Gap short)
    (inSide : ∀ g ∈ sideColumns x atX side, image g ∈ retainedColumns)
    (injective : Set.InjOn image (sideColumns x atX side : Set (Gap w)))
    (nesting : ∀ g k, g ∈ sideColumns x atX side → k ∈ sideColumns x atX side →
      GapOverlap x g k → height (gapRun w g) < height (gapRun w k) →
      InsideTunnel (coordinateInterval old.coord (image g)) (coordinateInterval old.coord (image k)))
    (retained : ∀ j, RetainedCut (sideColumns x atX side) j →
      ∃ k : Fin short.length,
        image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = short.get k ∧
        (j.val + shift) % 2 = k.val % 2 ∧ tunnelPhase first w.get j.castSucc = tunnelPhase capFirst short.get k.castSucc)
    (exposed : ∀ j, joinsBlocks (rightBlock x atX) j →
      ∀ p ∈ sideColumns x atX side, (p = j.castSucc ∨ p = j.succ) →
        ∀ a, old.Exposed ((j.val + shift) % 2) (a, image p)) :
    SideWallOrder x atX height first side := by
  refine ⟨pullbackPartialWallOrder old shift image inSide injective retained, fun {g k} => nesting g k, ?_⟩
  intro j crosses p incident pMem a
  exact pullbackPartialWallOrder_exposed old shift image inSide injective retained
    (exposed j crosses p pMem incident a)

/-- Copy a side order along an injective correspondence of its
columns and cuts, preserving the crease phase and folded side. -/
def transferSideWallOrder
    {w short : List Junction} {x : WordPoint w → Nat}
    {atX : Nat} {height : RunIndex w → Nat}
    {first side : Bool}
    {retainedColumns : Finset (Gap short)}
    (old : PartialWallOrder first short.get retainedColumns)
    (image : Gap w → Gap short)
    (inSide : ∀ g ∈ sideColumns x atX side, image g ∈ retainedColumns)
    (injective : Set.InjOn image (sideColumns x atX side : Set (Gap w)))
    (nesting : ∀ g k, g ∈ sideColumns x atX side → k ∈ sideColumns x atX side →
      GapOverlap x g k → height (gapRun w g) < height (gapRun w k) →
      InsideTunnel (coordinateInterval old.coord (image g)) (coordinateInterval old.coord (image k)))
    (retained : ∀ j, RetainedCut (sideColumns x atX side) j →
      ∃ k : Fin short.length,
        image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = short.get k ∧
        j.val % 2 = k.val % 2 ∧ tunnelPhase first w.get j.castSucc = tunnelPhase first short.get k.castSucc)
    (exposed : ∀ j, joinsBlocks (rightBlock x atX) j →
      ∀ p ∈ sideColumns x atX side, (p = j.castSucc ∨ p = j.succ) →
        ∀ a, old.Exposed (j.val % 2) (a, image p)) :
    SideWallOrder x atX height first side := by
  exact transferSideWallOrderWithParity old 0 image inSide injective nesting
    (by simpa only [Nat.add_zero] using retained) (by simpa only [Nat.add_zero] using exposed)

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
  refine transferSideWallOrder old.order image inSide injective ?_ retained ?_
  · intro g k gMem kMem overlap below
    have ⟨overlap', below'⟩ := nesting g k gMem kMem overlap below
    exact old.contains (inSide _ gMem) (inSide _ kMem) overlap' below'
  · intro j crosses p pMem incident a
    obtain ⟨k, kCross, kIncident, sameK⟩ := port j crosses p pMem incident
    rw [sameK]
    exact old.exposed kCross kIncident (inSide _ pMem) a

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

section Shortcut

variable {before inside after : List Junction} {enter turn leave replacementFirst replacementLast : Junction}

local notation "wholeWord" => before ++ enter :: (inside ++ leave :: after)
local notation "shortWord" => before ++ enter :: turn :: leave :: after
local notation "replacementWord" => before ++ replacementFirst :: turn :: replacementLast :: after

/-- Exterior columns keep their indices before the excursion and
shift by the number of removed columns after it. -/
def replacementExteriorColumn (before inside after : List Junction) (enter turn leave replacementFirst replacementLast : Junction)
    (g : Gap (before ++ enter :: (inside ++ leave :: after))) :
    Gap (before ++ replacementFirst :: turn :: replacementLast :: after) :=
  ⟨if g.val ≤ before.length then g.val else g.val - (inside.length - 1), by
    have gp := g.isLt
    simp only [List.length_append, List.length_cons] at gp ⊢
    split <;> omega⟩

/-- The exterior column map when a shortcut keeps both boundary rays. -/
def shortcutExteriorColumn (before inside after : List Junction) (enter turn leave : Junction)
    (g : Gap (before ++ enter :: (inside ++ leave :: after))) :
    Gap (before ++ enter :: turn :: leave :: after) :=
  replacementExteriorColumn before inside after enter turn leave enter leave g

set_option maxHeartbeats 850000 in
/-- Transfer the two exterior fragments after replacing the intervening
excursion and its boundary letters by three junctions. -/
def exteriorWallOrderOfReplacement
    {x : WordPoint wholeWord → Nat} {height : RunIndex wholeWord → Nat} {line : Nat} {first : Bool}
    {shortColumns : Finset (Gap replacementWord)}
    (odd : inside.length % 2 = 1)
    (outer : ∀ g : Gap wholeWord, rightBlock x line g = false ↔
      g.val ≤ before.length ∨ before.length + inside.length + 2 ≤ g.val)
    (shortOuter : ∀ g : Gap replacementWord, g ∈ shortColumns ↔
      g.val ≤ before.length ∨ before.length + 3 ≤ g.val)
    (old : PartialWallOrder first (replacementWord).get shortColumns)
    (headings : ∀ g : Gap wholeWord, g ∈ sideColumns x line false →
      goingRight wholeWord g.val = goingRight replacementWord
        (replacementExteriorColumn before inside after enter turn leave replacementFirst replacementLast g).val)
    (nesting : ∀ g k : Gap wholeWord, g ∈ sideColumns x line false → k ∈ sideColumns x line false →
      GapOverlap x g k → height (gapRun wholeWord g) < height (gapRun wholeWord k) →
      InsideTunnel
        (coordinateInterval old.coord (replacementExteriorColumn before inside after enter turn leave replacementFirst replacementLast g))
        (coordinateInterval old.coord (replacementExteriorColumn before inside after enter turn leave replacementFirst replacementLast k)))
    (exposed : ∀ k : Fin (replacementWord).length, k.val = before.length ∨ k.val = before.length + 2 →
      ∀ p, (p = k.castSucc ∨ p = k.succ) → p ∈ shortColumns → ∀ a, old.Exposed (k.val % 2) (a,p)) :
    SideWallOrder x line height first false := by
  let image := replacementExteriorColumn before inside after enter turn leave replacementFirst replacementLast
  let n := before.length
  let d := inside.length - 1
  have subtractEven : d % 2 = 0 := by omega
  have qLeft {g : Gap wholeWord} (h : g.val ≤ n) : (image g).val = g.val := ite_eq_left h
  have qRight {g : Gap wholeWord} (h : n < g.val) : (image g).val = g.val - d := ite_eq_right h.not_ge
  have pos : 0 < inside.length := by omega
  have inSide (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      image g ∈ shortColumns := by
    rw [mem_sideColumns, outer] at mem
    rw [shortOuter]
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
  have samePhase (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
      tunnelPhase first (wholeWord).get g = tunnelPhase first (replacementWord).get (image g) := by
    rw [tunnelPhase_eq_ray_direction, tunnelPhase_eq_ray_direction, headings g mem, parity g mem]
  have qBounds (j : Fin (wholeWord).length) (kept : RetainedCut (sideColumns x line false) j) :
      j.val + 1 ≤ n ∨ n + inside.length + 2 ≤ j.val := by
    have f := (outer j.castSucc).mp (mem_sideColumns.mp kept.1)
    have s := (outer j.succ).mp (mem_sideColumns.mp kept.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at f s
    dsimp only [n]
    omega
  refine transferSideWallOrder old image inSide imageInjective nesting ?_ ?_
  · intro j kept
    have lifted (k : Fin (replacementWord).length) (left : image j.castSucc = k.castSucc)
        (right : image j.succ = k.succ) (read : (wholeWord).get j = (replacementWord).get k) :
        ∃ k : Fin (replacementWord).length,
          image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ (wholeWord).get j = (replacementWord).get k ∧
          j.val % 2 = k.val % 2 ∧ tunnelPhase first (wholeWord).get j.castSucc =
            tunnelPhase first (replacementWord).get k.castSucc := by
      have index := parity j.castSucc kept.1
      rw [left] at index
      exact ⟨k, left, right, read, index, left ▸ samePhase j.castSucc kept.1⟩
    rcases qBounds j kept with early | late
    · let k : Fin (replacementWord).length := ⟨j.val, by
        simp only [List.length_append, List.length_cons]; dsimp [n] at early; omega⟩
      apply lifted k (Fin.ext (qLeft (show j.val ≤ n by omega))) (Fin.ext (qLeft early))
      change (wholeWord)[j.val] = (replacementWord)[k.val]
      rw [List.getElem_append_left (show j.val < before.length from early),
        List.getElem_append_left (show k.val < before.length from early)]
    · let k : Fin (replacementWord).length := ⟨j.val - d, by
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
      let shortHead := before ++ [replacementFirst, turn, replacementLast]
      have lsize : longHead.length = n + inside.length + 2 := by
        simp [longHead, n]; omega
      have rsize : shortHead.length = n + 3 := by simp [shortHead,n]
      have lform : wholeWord = longHead ++ after := by simp [longHead,List.append_assoc]
      have rform : replacementWord = shortHead ++ after := by simp [shortHead,List.append_assoc]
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
  · intro j crosses g gMem incident a
    have here := mem_sideColumns.mp gMem
    change rightBlock x line j.castSucc ≠ rightBlock x line j.succ at crosses
    cases left : rightBlock x line j.castSucc <;> cases right : rightBlock x line j.succ
    · exact (crosses (left.trans right.symm)).elim
    · have leftOf := (outer j.castSucc).mp left
      have rightOf := mt (outer j.succ).mpr (by simp [right])
      simp only [Fin.val_castSucc, Fin.val_succ] at leftOf rightOf
      have jAt : j.val = n := by dsimp [n]; omega
      have gAt : g = j.castSucc := incident.resolve_right (fun eq => by rw [eq, right] at here; cases here)
      let k : Fin (replacementWord).length := ⟨n, by simp [n]⟩
      have imageAt : image g = k.castSucc := by
        subst g
        exact Fin.ext ((qLeft jAt.le).trans jAt)
      have free := exposed k (Or.inl rfl) (image g) (Or.inl imageAt) (inSide g gMem) a
      simpa only [k, jAt] using free
    · have leftOf := mt (outer j.castSucc).mpr (by simp [left])
      have rightOf := (outer j.succ).mp right
      simp only [Fin.val_castSucc, Fin.val_succ] at leftOf rightOf
      have jAt : j.val + 1 = n + inside.length + 2 := by dsimp [n]; omega
      have gAt : g = j.succ := incident.resolve_left (fun eq => by rw [eq, left] at here; cases here)
      let k : Fin (replacementWord).length := ⟨n + 2, by simp [n]⟩
      have imageAt : image g = k.succ := by
        subst g
        apply Fin.ext
        rw [qRight (g := j.succ) (by change n < j.val + 1; omega)]
        change j.val + 1 - d = n + 2 + 1
        dsimp only [d]
        omega
      have parity : j.val % 2 = k.val % 2 := by change j.val % 2 = (n + 2) % 2; omega
      exact parity.symm ▸ exposed k (Or.inr rfl) (image g) (Or.inr imageAt) (inSide g gMem) a
    · exact (crosses (left.trans right.symm)).elim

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
  refine exteriorWallOrderOfReplacement (replacementFirst := enter) (replacementLast := leave)
    odd outer (fun g => mem_sideColumns.trans (shortOuter g)) outside.order (fun g gm => (agrees g gm).1) ?_ ?_
  · intro g k gm km overlap lower
    obtain ⟨_, hg, lg, rg⟩ := agrees g gm
    obtain ⟨_, hk, lk, rk⟩ := agrees k km
    have inSide (g : Gap wholeWord) (mem : g ∈ sideColumns x line false) :
        image g ∈ sideColumns xs line false := by
      rw [mem_sideColumns, shortOuter]
      rcases (outer g).mp (mem_sideColumns.mp mem) with leading | trailing
      · exact Or.inl ((ite_eq_left leading).trans_le leading)
      · have index : (image g).val = g.val - (inside.length - 1) := ite_eq_right (by omega)
        rw [index]
        omega
    have ov : GapOverlap xs (image g) (image k) :=
      ⟨by rw [← lg, ← rk]; exact overlap.1, by rw [← lk, ← rg]; exact overlap.2⟩
    exact outside.contains (g := image g) (k := image k) (inSide g gm) (inSide k km) ov (by rw [← hg, ← hk]; exact lower)
  · intro j boundary p incident mem a
    have cross : joinsBlocks (rightBlock xs line) j := by
      intro eq
      rcases boundary with first | last
      · have before := (shortOuter j.castSucc).mpr (Or.inl (by simp [first]))
        have bad := (shortOuter j.succ).mp (eq ▸ before)
        simp only [Fin.val_succ, first] at bad
        omega
      · have after := (shortOuter j.succ).mpr (Or.inr (by simp [last]))
        have bad := (shortOuter j.castSucc).mp (eq.symm ▸ after)
        simp only [Fin.val_castSucc, last] at bad
        omega
    exact outside.exposed cross incident mem a

end Shortcut

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram StackAssembly

private abbrev ColumnDatum := Nat × Nat × Nat

/-- The heights and oriented endpoints in traversal order. -/
def columnData (rs : List Run) : List ColumnDatum :=
  (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))

/-- Read the indexed datum for a drawn gap. -/
theorem columnDataAtGap {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (g : Gap w) :
    (columnData (drawWord x h))[g.val]? = some (h (gapRun w g), x g.castSucc, x g.succ) := by
  have data := (Segment.all_traversalData (drawWord x h)).trans (drawWord_traversalData order)
  change columnData (drawWord x h) = _ at data
  rw [data, List.getElem?_map, List.getElem?_eq_getElem (by simpa using g.isLt)]
  have atG : (List.finRange (w.length + 1))[g.val] = g := Fin.ext (by simp)
  rw [atG]
  rfl

/-- A split of the traversal data into intervals on opposite sides gives a separator. -/
theorem of_split_column_data
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    {front middle back : List ColumnDatum} (order : WordDrawingOrder x h)
    (split : columnData (drawWord x h) = front ++ middle ++ back)
    (outside : ∀ c ∈ front ++ back, c.2.1 ≤ line ∧ c.2.2 ≤ line)
    (inside : ∀ c ∈ middle, line ≤ c.2.1 ∧ line ≤ c.2.2) :
    DiagramSeparator x line ∧ ∀ g : Gap w, rightBlock x line g = false ↔
      g.val < front.length ∨ front.length + middle.length ≤ g.val := by
  have membership (g : Gap w) :
      let c : ColumnDatum := (h (gapRun w g), x g.castSucc, x g.succ)
      if g.val < front.length ∨ front.length + middle.length ≤ g.val then c ∈ front ++ back else c ∈ middle := by
    have atG := columnDataAtGap order g
    rw [split, List.append_assoc] at atG
    by_cases first : g.val < front.length
    · rw [List.getElem?_append_left first] at atG
      have included := List.getElem?_eq_some_iff.mp atG
      simpa only [first, true_or, ↓reduceIte] using
        List.mem_append_left back (included.2 ▸ List.getElem_mem included.1)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt first)] at atG
      by_cases last : front.length + middle.length ≤ g.val
      · rw [List.getElem?_append_right (by omega : middle.length ≤ g.val - front.length)] at atG
        have included := List.getElem?_eq_some_iff.mp atG
        simpa only [last, or_true, ↓reduceIte] using
          List.mem_append_right front (included.2 ▸ List.getElem_mem included.1)
      · rw [List.getElem?_append_left (by omega : g.val - front.length < middle.length)] at atG
        have included := List.getElem?_eq_some_iff.mp atG
        simpa only [first, last, or_self, ↓reduceIte] using
          (included.2 ▸ List.getElem_mem included.1)
  have leftBound (g : Gap w) (outer : g.val < front.length ∨ front.length + middle.length ≤ g.val) :
      x (gapRight w g) ≤ line := by
    have mem := membership g
    simp only [outer, ↓reduceIte] at mem
    have bounds := outside _ mem
    cases dir : goingRight w g.val <;> simp [gapRight, dir, bounds.1, bounds.2]
  have rightBound (g : Gap w) (inner : ¬ (g.val < front.length ∨ front.length + middle.length ≤ g.val)) :
      line ≤ x (gapLeft w g) := by
    have mem := membership g
    simp only [inner, ↓reduceIte] at mem
    have bounds := inside _ mem
    cases dir : goingRight w g.val <;> simp [gapLeft, dir, bounds.1, bounds.2]
  refine ⟨⟨order.gaps, fun g => ?_⟩, fun g => ?_⟩
  · by_cases outer : g.val < front.length ∨ front.length + middle.length ≤ g.val
    · exact Or.inl (leftBound g outer)
    · exact Or.inr (rightBound g outer)
  · by_cases outer : g.val < front.length ∨ front.length + middle.length ≤ g.val
    · have less := (order.gaps g).trans_le (leftBound g outer)
      simp [rightBlock, less.not_ge, outer]
    · simp [rightBlock, rightBound g outer, outer]

section ShortcutData

variable {before inside after : List Junction} {enter turn leave replacementFirst replacementLast : Junction}

local notation "wholeWord" => before ++ enter :: (inside ++ leave :: after)
local notation "shortWord" => before ++ enter :: turn :: leave :: after

/-- When the checked shortcut has a compatible order separated at the
same line, its exterior order transfers to the full drawing. -/
theorem exists_exterior_order_of_shortcut_columns
    {x : WordPoint wholeWord → Nat} {xs : WordPoint shortWord → Nat}
    {h : RunIndex wholeWord → Nat} {hs : RunIndex shortWord → Nat} {line aHeight bHeight : Nat}
    {front middle back : List ColumnDatum}
    (order : WordDrawingOrder x h) (shortOrder : WordDrawingOrder xs hs)
    (checked : check (drawWord x h) = true)
    (fullData : columnData (drawWord x h) = front ++ middle ++ back)
    (shortData : columnData (drawWord xs hs) =
      front ++ [(aHeight, line, line + 1), (bHeight, line + 1, line)] ++ back)
    (frontLength : front.length = before.length + 1)
    (middleLength : middle.length = inside.length + 1)
    (outside : ∀ c ∈ front ++ back, c.2.1 ≤ line ∧ c.2.2 ≤ line)
    (rightSide : ∀ c ∈ middle, line ≤ c.2.1 ∧ line ≤ c.2.2)
    (first : Bool)
    (shortLayout : DiagramSeparator xs line →
      ∃ layout : TunnelWallOrder first (shortWord).get, RespectsTunnelNesting layout xs hs ∧
        ∀ g k, rightBlock xs line g = false → rightBlock xs line k = true →
          BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k)) :
    Nonempty (SideWallOrder x line h first false) := by
  obtain ⟨separator, originalOuter⟩ := of_split_column_data order fullData outside rightSide
  obtain ⟨shortSeparator, shortOuter⟩ :=
    of_split_column_data shortOrder shortData outside (by
      intro p mem
      rcases List.mem_cons.mp mem with rfl | last
      · exact ⟨le_rfl, Nat.le_succ _⟩
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨Nat.le_succ _, le_rfl⟩)
  have originalSides (g : Gap wholeWord) : rightBlock x line g = false ↔
      g.val ≤ before.length ∨ before.length + inside.length + 2 ≤ g.val := by
    rw [originalOuter, frontLength, middleLength]
    omega
  have shortSides (g : Gap shortWord) : rightBlock xs line g = false ↔
      g.val ≤ before.length ∨ before.length + 3 ≤ g.val := by
    rw [shortOuter, frontLength]
    simp only [List.length_cons, List.length_nil]
    omega
  let j : Fin (wholeWord).length := ⟨before.length, by simp⟩
  let k : Fin (wholeWord).length := ⟨before.length + inside.length + 1, by simp; omega⟩
  have joinJ : joinsBlocks (rightBlock x line) j := by
    intro eq
    have once : rightBlock x line j.castSucc = false := (originalSides _).mpr (Or.inl le_rfl)
    have bad := (originalSides j.succ).mp (eq ▸ once)
    simp only [Fin.val_succ, j] at bad
    omega
  have joinK : joinsBlocks (rightBlock x line) k := by
    intro eq
    have once : rightBlock x line k.succ = false := (originalSides _).mpr (Or.inr (by simp [k]))
    have bad := (originalSides k.castSucc).mp (eq.symm ▸ once)
    simp only [Fin.val_castSucc, k] at bad
    omega
  have aligned := (separator.joinsBlocks_iff.mp joinJ).2.trans (separator.joinsBlocks_iff.mp joinK).2.symm
  have parity := RayStationStack.coincident_point_parity order (drawWord_height_injective_of_check checked)
    (drawWord_stations_separate_of_check order checked) checked aligned
  have odd : inside.length % 2 = 1 := by
    change (before.length + 1) % 2 = (before.length + inside.length + 1 + 1) % 2 at parity
    omega
  obtain ⟨layout, nesting, separated⟩ := shortLayout shortSeparator
  refine ⟨exteriorWallOrderOfShortcut order.gaps shortOrder.gaps odd originalSides shortSides ?_
    (sideWallOrderOfSeparatedLayout layout nesting separated false)⟩
  intro g side
  let p := shortcutExteriorColumn before inside after enter turn leave g
  change x g.castSucc = xs p.castSucc ∧ x g.succ = xs p.succ ∧ h (gapRun wholeWord g) = hs (gapRun shortWord p)
  have originalIndex := columnDataAtGap order g
  have shortIndex := columnDataAtGap shortOrder p
  have dataSame : (h (gapRun wholeWord g), x g.castSucc, x g.succ) =
      (hs (gapRun shortWord p), xs p.castSucc, xs p.succ) := by
    rw [fullData, List.append_assoc] at originalIndex
    rw [shortData, List.append_assoc] at shortIndex
    rcases (originalSides g).mp side with lead | tail
    · have index : p.val = g.val := ite_eq_left lead
      rw [List.getElem?_append_left (by omega : g.val < front.length)] at originalIndex
      rw [index, List.getElem?_append_left (by omega : g.val < front.length)] at shortIndex
      exact Option.some.inj (originalIndex.symm.trans shortIndex)
    · have index : p.val = g.val - (inside.length - 1) := ite_eq_right (by omega)
      have atShort : front.length + 2 ≤ p.val := by rw [index]; omega
      rw [List.getElem?_append_right (by omega : front.length ≤ g.val),
        List.getElem?_append_right (by omega : middle.length ≤ g.val - front.length)] at originalIndex
      rw [List.getElem?_append_right (by omega : front.length ≤ p.val),
        List.getElem?_append_right (by simp; omega :
          ([(aHeight, line, line + 1), (bHeight, line + 1, line)] : List ColumnDatum).length ≤ p.val - front.length)] at shortIndex
      have offset : g.val - front.length - middle.length = p.val - front.length - 2 := by rw [index]; omega
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at shortIndex
      rw [offset] at originalIndex
      exact Option.some.inj (originalIndex.symm.trans shortIndex)
  exact ⟨(Prod.mk.inj (Prod.mk.inj dataSame).2).1, (Prod.mk.inj (Prod.mk.inj dataSame).2).2,
    (Prod.mk.inj dataSame).1⟩

end ShortcutData

end MapFolding.DiagramSeparator

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayMatching

set_option maxHeartbeats 700000 in
/-- A compatible order of the checked shortcut, separated at the
aligned boundary rays, supplies the exterior order of the original
excursion. -/
theorem exists_exterior_wall_order_of_right_ray_shortcut
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {h : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x h) (drawn : drawWord x h = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (evenPoints : ∀ r ∈ pre ++ a :: (middle ++ b :: post), ∀ p ∈ r.points, p % 2 = 0)
    (evenLine : line % 2 = 0) (positive : 0 < line)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (goRight : a.forward = true) (nontrivial : middle ≠ []) (first : Bool)
    (shortLayout :
      let short := word (slice (pre ++ a :: (middle ++ b :: post)) 0 (line + 1))
      ∀ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat),
        WordDrawingOrder xs hs → check (drawWord xs hs) = true → DiagramSeparator xs line →
          ∃ layout : TunnelWallOrder first short.get, RespectsTunnelNesting layout xs hs ∧
            ∀ g k, DiagramSeparator.rightBlock xs line g = false → DiagramSeparator.rightBlock xs line k = true →
              BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k)) :
    Nonempty (DiagramSeparator.SideWallOrder x line h first false) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let inside := slice full line bound
  let stub := slice full 0 (line + 1)
  let w := word full
  let v := word inside
  let short := word stub
  obtain ⟨valid, _, before, after, enter, leave, front, back, _, _, read, shortRead, fullData, shortData, offset, low⟩ :=
    checked_right_ray_shortcut checked bounded evenPoints evenLine positive aCross bCross apart separate goRight nontrivial
  obtain ⟨xs, hs, ordShort, drawShort⟩ := exists_drawWord_of_check valid
  have validOriginal : check (drawWord x h) = true := drawn.symm ▸ checked
  have validShort : check (drawWord xs hs) = true := drawShort.symm ▸ valid
  let dataInside := DiagramSeparator.columnData inside
  have shape : inside = a.clipped line bound :: (middle ++ [b.clipped line bound]) :=
    slice_inside_right_excursion checked bounded aCross bCross apart goRight
  have length : dataInside.length = v.length + 1 := by
    have nonempty : inside ≠ [] := by rw [shape]; exact List.cons_ne_nil _ _
    exact (List.length_map _).trans (Segment.all_length nonempty)
  have high : ∀ c ∈ dataInside, line ≤ c.2.1 ∧ line ≤ c.2.2 := by
    intro c mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, rMem, pos, clips⟩ := mem_slice.mp s.runMem
    have ord := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) r rMem) pos
    obtain ⟨l, u⟩ := s.run.segment_endpoints_mem s.segmentMem
    have orderRun : s.run.wellOrdered = true := clips ▸ ord
    have leftBounds := (s.run.point_between_edges orderRun l).1
    have rightBounds := (s.run.point_between_edges orderRun u).1
    have minimum := (Run.clipped_bounds pos).1
    rw [← clips, minimum] at leftBounds rightBounds
    have left := (Nat.le_max_left _ _).trans leftBounds
    have right := (Nat.le_max_left _ _).trans rightBounds
    cases dir : s.run.forward
    · simpa [Segment.traversalEndpoints, dir] using And.intro right left
    · simpa [Segment.traversalEndpoints, dir] using And.intro left right
  have fullColumns : DiagramSeparator.columnData (drawWord x h) = front ++ dataInside ++ back := by
    rw [drawn]
    exact fullData
  have shortColumns : DiagramSeparator.columnData (drawWord xs hs) =
      front ++ [(a.height, line, line + 1), (b.height, line + 1, line)] ++ back := by
    rw [drawShort]
    exact shortData
  have existsShort (sep : DiagramSeparator xs line) :=
    shortLayout xs hs ordShort validShort sep
  change w = before ++ enter :: (v ++ leave :: after) at read
  change short = before ++ enter :: (if a.height > b.height then .east else .west) :: leave :: after at shortRead
  let join := if a.height > b.height then Junction.east else .west
  have transfer {longWord stubWord : List Junction}
      (longRead : longWord = before ++ enter :: (v ++ leave :: after))
      (stubRead : stubWord = before ++ enter :: join :: leave :: after)
      (xl : WordPoint longWord → Nat) (hl : RunIndex longWord → Nat)
      (xt : WordPoint stubWord → Nat) (ht : RunIndex stubWord → Nat)
      (ordL : WordDrawingOrder xl hl) (ordT : WordDrawingOrder xt ht)
      (validL : check (drawWord xl hl) = true)
      (longColumns : DiagramSeparator.columnData (drawWord xl hl) = front ++ dataInside ++ back)
      (stubColumns : DiagramSeparator.columnData (drawWord xt ht) =
        front ++ [(a.height, line, line + 1), (b.height, line + 1, line)] ++ back)
      (separated : DiagramSeparator xt line →
        ∃ layout : TunnelWallOrder first stubWord.get, RespectsTunnelNesting layout xt ht ∧
          ∀ g k, DiagramSeparator.rightBlock xt line g = false → DiagramSeparator.rightBlock xt line k = true →
            BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k)) :
      Nonempty (DiagramSeparator.SideWallOrder xl line hl first false) := by
    subst longWord
    subst stubWord
    exact DiagramSeparator.exists_exterior_order_of_shortcut_columns (before := before) (inside := v) (after := after)
      (enter := enter) (turn := join) (leave := leave) (x := xl) (xs := xt)
      ordL ordT validL longColumns stubColumns offset length low high first separated
  exact transfer read shortRead x h xs hs order ordShort validOriginal fullColumns shortColumns existsShort

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate StackAssembly

/-- A rightward rising excursion can replace the turn of its shorter
ray shortcut. The original order is separated at the same interface. -/
theorem exists_separated_layout_of_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (evenPoints : ∀ r ∈ pre ++ a :: (middle ++ b :: post), ∀ p ∈ r.points, p % 2 = 0)
    (evenLine : line % 2 = 0)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (nontrivial : middle ≠ []) (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short)
    (first : Bool)
    (direction : ∀ j, joinsBlocks (DiagramSeparator.rightBlock x line) j →
      RayStationStack.leftBelow first (word (pre ++ a :: (middle ++ b :: post))) j = true)
    (shortLayout :
      let short := word (slice (pre ++ a :: (middle ++ b :: post)) 0 (line + 1))
      ∀ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat),
        WordDrawingOrder xs hs → check (drawWord xs hs) = true → DiagramSeparator xs line →
          ∃ layout : TunnelWallOrder first short.get, RespectsTunnelNesting layout xs hs ∧
            ∀ g k, DiagramSeparator.rightBlock xs line g = false → DiagramSeparator.rightBlock xs line k = true →
              BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k)) :
    ∃ layout : TunnelWallOrder first (word (pre ++ a :: (middle ++ b :: post))).get,
      RespectsTunnelNesting layout x height ∧
      ∀ g k, DiagramSeparator.rightBlock x line g = false → DiagramSeparator.rightBlock x line k = true →
        BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) := by
  obtain ⟨inside⟩ := exists_right_excursion_side_wall_order order injective drawn checked separator two bounded
    aCross bCross apart separate fresh goRight rise exterior smaller first
  obtain ⟨outside⟩ := exists_exterior_wall_order_of_right_ray_shortcut order drawn checked bounded evenPoints
    evenLine aCross.1.pos aCross bCross apart separate goRight nontrivial first shortLayout
  exact separator.exists_joined_layout_of_side_wall_orders injective (fun side => by
    cases side
    · exact outside
    · exact inside) direction

end MapFolding.RayDiagram
