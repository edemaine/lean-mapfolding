import MapFolding.ValleyThirdTurnStatic

/-! Track the last descent and the floor block that reaches its turn. -/

namespace MapFolding.JunctionInterval

open RayMatching StackAssembly

/-- Restrict the hosts of a ray projection to a suffix that contains
every visited host. -/
def RayProjection.restrictHostSuffix
    {n length size : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n length} {inner : JunctionInterval n size}
    {layout : TunnelWallOrder first word} (projection : outer.RayProjection inner layout)
    (k : Nat) (within : k ≤ length) (stays : ∀ p, length-k ≤ (projection.host p).val) :
    (outer.takeSuffix k within).RayProjection inner layout where
  host p := ⟨(projection.host p).val - (length-k), by
    have := (projection.host p).isLt
    omega⟩
  contains p := by
    have point : (outer.takeSuffix k within).gap
        ⟨(projection.host p).val - (length-k), by have := (projection.host p).isLt; omega⟩ =
        outer.gap (projection.host p) := Fin.ext (by
      have := stays p
      change outer.start + (length-k) + ((projection.host p).val - (length-k)) =
        outer.start + (projection.host p).val
      omega)
    simpa only [ContainsGap, point] using projection.contains p
  follows j := by
    rcases projection.follows j with same | ⟨i, side, slots⟩
    · exact Or.inl (Fin.ext (congrArg (fun z : Fin (length + 1) => z.val - (length-k)) same))
    · have inCut : length-k ≤ i.val := by
        rcases slots with ⟨before, _⟩ | ⟨_, after⟩
        · simpa only [before, Fin.val_castSucc] using stays j.castSucc
        · simpa only [after, Fin.val_castSucc] using stays j.succ
      let cut : Fin k := ⟨i.val - (length-k), by have := i.isLt; omega⟩
      have sameCut : (outer.takeSuffix k within).junction cut = outer.junction i := Fin.ext (by
        change outer.start + (length-k) + (i.val - (length-k)) = outer.start + i.val
        omega)
      refine Or.inr ⟨cut, by rwa [sameCut], ?_⟩
      rcases slots with ⟨before, after⟩ | ⟨before, after⟩
      · exact Or.inl ⟨Fin.ext (by simp [before, cut]), Fin.ext (by simp [after, cut]; omega)⟩
      · exact Or.inr ⟨Fin.ext (by simp [before, cut]; omega), Fin.ext (by simp [after, cut])⟩

/-- An anchored projection matches the suffix of the outer ray run
that it visits, even when it finishes before reaching the far end. -/
theorem RayProjection.arrangable_of_visited_suffix
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {outerLetters innerLetters : List Ray}
    {outer : JunctionInterval n outerLetters.length} {inner : JunctionInterval n innerLetters.length}
    {layout : TunnelWallOrder first word} {count : Nat} {within : count ≤ innerLetters.length}
    (projection : outer.RayProjection (inner.takePrefix count within) layout)
    (starts : projection.host 0 = Fin.last outerLetters.length)
    (outerReads : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (innerLetters.get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + outerLetters.length = east.val)
    (innerStart : inner.start = east.val + 1) :
    ∃ (k : Nat) (finish : Fin (count + 1)), k = (projection.host finish).val ∧
      (∀ p, k ≤ (projection.host p).val) ∧
      ∃ net, Arrangable 0 net (outerLetters.drop k).reverse innerLetters := by
  classical
  let hosts := (Finset.univ : Finset (Fin (count + 1))).image projection.host
  have someHost : hosts.Nonempty := ⟨projection.host 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let firstHost := hosts.min' someHost
  obtain ⟨finish, _, extreme⟩ := Finset.mem_image.mp (show firstHost ∈ hosts from Finset.min'_mem _ _)
  have stays (p : Fin (count+1)) : firstHost ≤ projection.host p :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  refine ⟨firstHost.val, finish, (congrArg Fin.val extreme).symm, fun p => stays p, ?_⟩
  let suffix := outerLetters.drop firstHost.val
  have suffixLength : suffix.length = outerLetters.length - firstHost.val := List.length_drop
  have room : suffix.length ≤ outerLetters.length := by omega
  have cut : outerLetters.length - suffix.length = firstHost.val := by
    have := firstHost.isLt
    omega
  let endRun := outer.takeSuffix suffix.length room
  let projected := projection.restrictHostSuffix suffix.length room (by
    intro p
    rw [cut]
    exact stays p)
  have started : projected.host 0 = Fin.last suffix.length := Fin.ext (by
    change (projection.host 0).val - (outerLetters.length - suffix.length) = suffix.length
    rw [starts, Fin.val_last]
    omega)
  have finished : projected.host finish = 0 := Fin.ext (by
    change (projection.host finish).val - (outerLetters.length - suffix.length) = 0
    rw [extreme, cut, Nat.sub_self])
  have readEnd (i : Fin suffix.length) : word (endRun.junction i) = (suffix.get i).junction := by
    let j : Fin outerLetters.length := ⟨firstHost.val + i.val, by have := i.isLt; omega⟩
    have pos : endRun.junction i = outer.junction j := Fin.ext (by
      change outer.start + (outerLetters.length - suffix.length) + i.val =
        outer.start + (firstHost.val + i.val)
      rw [cut, Nat.add_assoc])
    rw [pos, outerReads]
    simp only [suffix, j, List.get_eq_getElem, List.getElem_drop]
  have endAt : endRun.start + suffix.length = east.val := by
    change outer.start + (outerLetters.length - suffix.length) + suffix.length = east.val
    omega
  have reached : endRun.ReachesFarEnd inner layout := by
    let atFinish := projected.takePrefix finish.val (Nat.le_of_lt_succ finish.isLt)
    have same : (inner.takePrefix count within).takePrefix finish.val (Nat.le_of_lt_succ finish.isLt) =
        inner.takePrefix finish.val ((Nat.le_of_lt_succ finish.isLt).trans within) := rfl
    refine ⟨finish.val, (Nat.le_of_lt_succ finish.isLt).trans within, same ▸ atFinish, ?_, ?_⟩
    · exact started
    · exact finished
  exact ⟨_, arrangable_of_reaches_far_end endRun inner layout readEnd innerReads endAt innerStart eastKind reached⟩

/-- The projection after an east turn either matches every preceding ray,
or stays above a proper suffix and matches the rays it visits. -/
theorem terminal_descent_projection_cases
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {preceding ending : List Ray}
    (outer : JunctionInterval n preceding.length) (inner : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (marked : 0 < preceding.length)
    (outerReads : ∀ j, word (outer.junction j) = (preceding.get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (ending.get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + preceding.length = east.val) (innerStart : inner.start = east.val + 1) :
    (∃ net, Arrangable 0 net preceding.reverse ending) ∨
      ∃ route : outer.RayProjection inner layout, route.host 0 = Fin.last preceding.length ∧
        ∃ (k : Nat) (finish : Fin (ending.length + 1)), 0 < k ∧ k = (route.host finish).val ∧
          (∀ p, k ≤ (route.host p).val) ∧ ∃ net, Arrangable 0 net (preceding.drop k).reverse ending := by
  have ray {rays : List Ray} {interval : JunctionInterval n rays.length}
      (read : ∀ j, word (interval.junction j) = (rays.get j).junction) (j : Fin rays.length) :
      (word (interval.junction j)).switchWalls = true := by
    rw [read]
    cases rays.get j <;> rfl
  obtain ⟨count, within, proj, starts, stops⟩ :=
    exists_maximal_projection_from_east outer inner layout marked (ray outerReads) (ray innerReads)
      eastKind outerEnd innerStart
  rcases stops with full | ⟨_, _, endAt, _, _⟩
  · subst count
    obtain ⟨k, finish, depth, stays, net, fit⟩ := proj.arrangable_of_visited_suffix
      starts outerReads innerReads eastKind outerEnd innerStart
    by_cases all : k = 0
    · exact Or.inl ⟨net, by simpa only [all, List.drop_zero] using fit⟩
    · exact Or.inr ⟨proj, starts, k, finish, Nat.pos_of_ne_zero all, depth, stays, net, fit⟩
  · exact Or.inl ⟨_, RayProjection.arrangable_of_reaches_far_end outer inner layout outerReads innerReads
      outerEnd innerStart eastKind ⟨count, within, proj, starts, endAt⟩⟩

private theorem first_ray_mem_of_match {a : Ray} {tail bottom : List Ray} {left right : Int}
    (fit : Arrangable left right (a :: tail) bottom) : a ∈ bottom := by
  cases fit
  exact List.mem_append_right _ List.mem_cons_self

/-- A one-ray descent with the opposite label from the preceding ray
stays inside the last tunnel of the preceding run. -/
theorem opposite_terminal_ray_stays_in_last_host
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (before : List Ray) {last final : Ray} (opposite : last ≠ final)
    (outer : JunctionInterval n (before ++ [last]).length) (inner : JunctionInterval n ([final] : List Ray).length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = ((before ++ [last]).get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (([final] : List Ray).get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val) (innerStart : inner.start = east.val + 1) :
    ∀ p, outer.ContainsGap layout (Fin.last (before ++ [last]).length) (inner.gap p) := by
  have noMatch (k : Nat) (short : k < (before ++ [last]).length) {net : Int}
      (fit : Arrangable 0 net ((before ++ [last]).drop k).reverse [final]) : False := by
    have bound : k ≤ before.length := by simp at short; omega
    rw [List.drop_append, Nat.sub_eq_zero_of_le bound, List.drop_zero, List.reverse_append] at fit
    exact opposite (List.mem_singleton.mp (first_ray_mem_of_match fit))
  rcases terminal_descent_projection_cases outer inner layout (by simp) outerReads innerReads
    eastKind outerEnd innerStart with ⟨net, full⟩ | ⟨route, _, k, finish, _, depth, stays, net, fit⟩
  · exact (noMatch 0 (by simp) (by simpa only [List.drop_zero] using full)).elim
  · have bound : (before ++ [last]).length ≤ k := by
      by_contra! short
      exact noMatch k short fit
    intro p
    have host : route.host p = Fin.last (before ++ [last]).length :=
      (Fin.le_last (route.host p)).antisymm (bound.trans (stays p))
    simpa only [host] using route.contains p

open TunnelWallOrder in
/-- With an unmarked ascent and an odd first descent, the floor's
last projected gap enters the inner tunnel of a second east turn. -/
theorem terminal_descent_contains_floor_exit
    {n aLength bLength : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    (layout : TunnelWallOrder first word)
    (odd : aLength % 2 = 1)
    (aRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j, (word (middle.junction j)).switchWalls = true)
    {west east finalEast : Fin n}
    (westKind : word west = .west) (eastKind : word east = .east) (finalKind : word finalEast = .east)
    (adjacent : west.val + 1 = east.val) (aStart : outer.start = east.val + 1)
    (aEnd : outer.start + aLength = finalEast.val) (bEnd : middle.start + bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ route.host (Fin.last k) = Fin.last aLength ∧
      ∃ exit : Fin bLength, exit.val = k ∧ (middle.junction exit).val % 2 = finalEast.val % 2 ∧
        ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ ∧
        InsideTunnel (wallInterval layout.wallRank (middle.junction exit).castSucc)
          (wallInterval layout.wallRank finalEast.succ) := by
  obtain ⟨k, within, route, start, atFar, exit, atExit, page, outside⟩ :=
    exists_forward_projection_with_far_exit_under_adjacent_turns outer middle layout odd aRays bRays
      westKind eastKind adjacent aStart bEnd inside begins
  let cut := middle.junction exit
  let t := wallInterval layout.wallRank
  have entryPage : cut.val % 2 = finalEast.val % 2 := by
    change cut.val % 2 = east.val % 2 at page
    omega
  have ne : finalEast ≠ cut := by
    intro same
    have value := congrArg Fin.val same
    change finalEast.val = middle.start + exit.val at value
    have := exit.isLt
    omega
  have finalTurn : (word finalEast).switchWalls = false := by rw [finalKind]; rfl
  have ray : (word cut).switchWalls = true := bRays exit
  have lastGap : (middle.takePrefix k within).gap (Fin.last k) = cut.castSucc := Fin.ext (by
    change middle.start + k = middle.start + exit.val
    rw [atExit])
  have hostGap : outer.gap (Fin.last aLength) = finalEast.castSucc := Fin.ext aEnd
  have incoming := route.contains (Fin.last k)
  rw [ContainsGap, lastGap, atFar, hostGap] at incoming
  rw [ContainsGap, hostGap] at outside
  have bands := TunnelForest.turn_ray_regions layout ne entryPage.symm finalTurn ray
  simp only [turnInner, turnOuter, finalKind, ite_true] at bands
  have nested : InsideTunnel (t cut.castSucc) (t finalEast.succ) := by
    rcases bands with direct | both
    · exact direct.1.resolve_left (fun missing => missing incoming)
    · exact (outside both.2.1).elim
  exact ⟨k, within, route, start, atFar, exit, atExit, entryPage,
    by rwa [ContainsGap, hostGap], nested⟩

open ComponentAssembly TunnelInsertion TunnelWallOrder in
/-- The floor rays between the last entrance to the far host and its
exit on the other page have zero signed balance. -/
theorem RayProjection.balanced_block_before_far_exit
    {w : List Junction} {first : Bool} {aLength bLength k : Nat}
    {outer : JunctionInterval w.length aLength} {middle : JunctionInterval w.length bLength}
    {layout : TunnelWallOrder first w.get} {within : k ≤ bLength}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    (marked : 0 < aLength)
    (aRays : ∀ j, (w.get (outer.junction j)).switchWalls = true)
    (bRays : ∀ j, (w.get (middle.junction j)).switchWalls = true)
    (beforeOuter : middle.start + bLength ≤ outer.start)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last aLength)
    (exit : Fin bLength) (exitAt : exit.val = k)
    (offSide : (middle.junction exit).val % 2 ≠ (outer.junction ⟨aLength - 1, by omega⟩).val % 2)
    (leaves : ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ) :
    ∃ enter : Fin bLength, enter.val < k ∧
      (middle.junction enter).val % 2 = (outer.junction ⟨aLength - 1, by omega⟩).val % 2 ∧
      ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction enter).castSucc ∧
      ∃ block : RayRun w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
        balance (List.ofFn block.rayAt) = 0 ∧
        ∀ p ∈ rayRunColumns w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
          outer.ContainsGap layout (Fin.last aLength) p := by
  classical
  let t := wallInterval layout.wallRank
  let far := Fin.last aLength
  let before := (Finset.univ : Finset (Fin (k+1))).filter (fun p => route.host p ≠ far)
  have firstBefore : (0 : Fin (k+1)) ∈ before := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [starts]
    exact fun same => (Nat.ne_of_gt marked) (congrArg Fin.val same).symm
  let p := before.max' ⟨0, firstBefore⟩
  have pBefore : route.host p ≠ far :=
    (Finset.mem_filter.mp (Finset.max'_mem before ⟨0, firstBefore⟩)).2
  have pLt : p.val < k := by
    have bound := Fin.le_last p
    by_contra! late
    have eq : p = Fin.last k := Fin.ext (by have : p.val ≤ k := bound; omega)
    exact pBefore (eq ▸ ends)
  have later (q : Fin (k+1)) (h : p.val < q.val) : route.host q = far := by
    by_contra notFar
    have bound : q ≤ p := Finset.le_max' before q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, notFar⟩)
    exact (Nat.not_le_of_gt h) bound
  let hit : Fin k := ⟨p.val, pLt⟩
  let enter := hit.castLE within
  have castHit : hit.castSucc = p := rfl
  have afterHit : route.host hit.succ = far := later hit.succ (by simp [hit])
  have step := (route.follows hit).resolve_left (fun same => pBefore (castHit ▸ same.symm.trans afterHit))
  have enterSide : (middle.junction enter).val % 2 = (outer.junction ⟨aLength-1, by omega⟩).val % 2 := by
    obtain ⟨i, side, ⟨_, next⟩ | ⟨_, next⟩⟩ := step
    · have value := congrArg Fin.val (next.symm.trans afterHit)
      have iLast : i = ⟨aLength-1, by omega⟩ := Fin.ext (by
        change i.val + 1 = aLength at value
        change i.val = aLength - 1
        omega)
      exact (iLast ▸ side).symm
    · have value := congrArg Fin.val (next.symm.trans afterHit)
      have := i.isLt
      simp only [far, Fin.val_last, Fin.val_castSucc] at value
      omega
  let count := k - (enter.val+1)
  let start := (middle.junction enter).val + 1
  have enterLt : enter.val < k := pLt
  have lastAt : start + count = (middle.junction exit).val := by
    simp only [start, count, junction]
    omega
  have even : count % 2 = 0 := by
    have diff : (middle.junction exit).val % 2 ≠ (middle.junction enter).val % 2 := enterSide.symm ▸ offSide
    change (middle.start + exit.val) % 2 ≠ (middle.start + enter.val) % 2 at diff
    dsimp only [count]
    omega
  let block : RayRun w start count :=
    ⟨lastAt ▸ (middle.junction exit).isLt.le, fun j lo hi => by
      rw [lastAt] at hi
      let i : Fin bLength := ⟨j.val-middle.start, by
        change j.val < middle.start + exit.val at hi
        have := exit.isLt
        omega⟩
      have same : middle.junction i = j := Fin.ext (by
        change middle.start+(j.val-middle.start) = j.val
        change middle.start + enter.val + 1 ≤ j.val at lo
        omega)
      exact same ▸ bRays i⟩
  have inside (q : Gap w) (mem : q ∈ rayRunColumns w start count) : outer.ContainsGap layout far q := by
    obtain ⟨lo, hi⟩ := mem_rayRunColumns.mp mem
    rw [lastAt] at hi
    change middle.start + enter.val + 1 ≤ q.val at lo
    change q.val ≤ middle.start + exit.val at hi
    let index : Fin (k+1) := ⟨q.val - middle.start, by omega⟩
    have after : p.val < index.val := by
      change enter.val < q.val - middle.start
      omega
    have same : (middle.takePrefix k within).gap index = q := Fin.ext (by
      change middle.start+(q.val-middle.start) = q.val
      omega)
    have held := route.contains index
    rwa [later index after, same] at held
  let firstOutside := (middle.junction enter).castSucc
  let lastOutside := (middle.junction exit).succ
  have beforeDisjoint : BelowTunnel (t firstOutside) (t (outer.gap far)) ∨
      BelowTunnel (t (outer.gap far)) (t firstOutside) := by
    have adjacent : outer.AdjacentOnSide ((middle.junction enter).val%2) (route.host p) far := by
      rw [← castHit, ← afterHit]
      exact step
    have outerApart := AdjacentOnSide.disjoint outer layout aRays adjacent
    have held : InsideTunnel (t firstOutside) (t (outer.gap (route.host p))) := by
      have same : (middle.takePrefix k within).gap hit.castSucc = firstOutside := Fin.ext rfl
      rw [castHit] at same
      exact same ▸ route.contains p
    simp only [InsideTunnel, BelowTunnel] at outerApart held ⊢
    rcases outerApart with left | right
    · exact Or.inl (held.2.trans left)
    · exact Or.inr (right.trans held.1)
  have afterDisjoint : BelowTunnel (t lastOutside) (t (outer.gap far)) ∨
      BelowTunnel (t (outer.gap far)) (t lastOutside) := by
    have distinct : lastOutside ≠ outer.gap far := by
      intro eq
      have value := congrArg Fin.val eq
      change middle.start + exit.val + 1 = outer.start + aLength at value
      have := exit.isLt
      omega
    rcases layout.laminar distinct with left | right | held | contains
    · exact Or.inl left
    · exact Or.inr right
    · exact (leaves held).elim
    have endGap : (middle.takePrefix k within).gap (Fin.last k) = (middle.junction exit).castSucc :=
      Fin.ext (by change middle.start + k = middle.start + exit.val; rw [exitAt])
    have held := route.contains (Fin.last k)
    rw [ContainsGap, endGap, ends] at held
    have ray := bRays exit
    have step := layout.step (middle.junction exit)
    have apart : BelowTunnel (t (middle.junction exit).castSucc) (t lastOutside) ∨
        BelowTunnel (t lastOutside) (t (middle.junction exit).castSucc) := by
      change TunnelStep _ _ (t (middle.junction exit).castSucc) (t lastOutside) at step
      generalize w.get (middle.junction exit) = kind at ray step
      generalize tunnelPhase first w.get (middle.junction exit).castSucc = phase at step
      cases kind <;> cases phase <;> simp_all [Junction.switchWalls, TunnelStep, BelowTunnel]
    change InsideTunnel (t (middle.junction exit).castSucc) (t (outer.gap far)) at held
    change InsideTunnel (t (outer.gap far)) (t lastOutside) at contains
    have ordered : (t (middle.junction exit).castSucc).1 < (t (middle.junction exit).castSucc).2 :=
      layout.ordered _
    simp only [InsideTunnel, BelowTunnel] at held contains apart
    rcases apart with left | right <;> omega
  have startOutside : ¬ outer.ContainsGap layout far firstOutside := by
    intro held
    change InsideTunnel (t firstOutside) (t (outer.gap far)) at held
    have ordered : (t firstOutside).1 < (t firstOutside).2 := layout.ordered _
    simp only [InsideTunnel, BelowTunnel] at held beforeDisjoint
    rcases beforeDisjoint with left | right <;> omega
  have startPos : 0 < start := by dsimp [start]; omega
  have finishes : start + count < w.length := lastAt ▸ (middle.junction exit).isLt
  have exposed (q : Gap w)
      (apart : BelowTunnel (t q) (t (outer.gap far)) ∨ BelowTunnel (t (outer.gap far)) (t q))
      (side : Nat) (a : Bool) :
      (PartialWallOrder.restrict layout (rayRunColumns w start count)).Exposed side (a,q) := by
    intro j mem _ b
    have lo := inside j.castSucc mem.1
    have hi := inside j.succ mem.2
    have ordered (g : Gap w) : (t g).1 < (t g).2 := layout.ordered g
    have wl := ordered j.castSucc
    have wr := ordered j.succ
    have wq := ordered q
    change ¬ BetweenWalls (layout.wallRank (b,j.castSucc)).val
      (layout.wallRank (b ^^ (w.get j).switchWalls,j.succ)).val (layout.wallRank (a,q)).val
    simp only [ContainsGap, InsideTunnel, t, wallInterval, BelowTunnel] at lo hi wl wr wq apart
    cases a <;> cases b <;> cases (w.get j).switchWalls <;> simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, BetweenWalls] <;> rcases apart with low | high <;> omega
  have atStart : (⟨start-1, by omega⟩ : Gap w) = firstOutside :=
    Fin.ext (by change (middle.junction enter).val + 1 - 1 = (middle.junction enter).val; omega)
  have atFinish : (⟨start+count+1, by omega⟩ : Gap w) = lastOutside :=
    Fin.ext (by change start+count+1 = (middle.junction exit).val+1; rw [lastAt])
  refine ⟨enter, enterLt, enterSide, startOutside, block, block.balance_of_exposed_neighbors layout even startPos finishes ?_ ?_, inside⟩
  · intro a
    rw [atStart]
    exact exposed firstOutside beforeDisjoint _ a
  · intro a
    rw [atFinish]
    exact exposed lastOutside afterDisjoint _ a

/-- If the ascent is unmarked and the first descent has odd length,
a balanced block under its last host reaches the terminal descent. -/
theorem terminal_descent_has_balanced_floor_block
    {w : List Junction} {aLength bLength : Nat} {first : Bool}
    (outer : JunctionInterval w.length aLength) (middle : JunctionInterval w.length bLength)
    (layout : TunnelWallOrder first w.get)
    (odd : aLength % 2 = 1)
    (aRays : ∀ j, (w.get (outer.junction j)).switchWalls = true)
    (bRays : ∀ j, (w.get (middle.junction j)).switchWalls = true)
    {west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (adjacent : west.val + 1 = east.val) (aStart : outer.start = east.val + 1)
    (aEnd : outer.start + aLength = finalEast.val) (bEnd : middle.start + bLength = west.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ (enter exit : Fin bLength), enter.val < exit.val ∧
      (middle.junction enter).val % 2 ≠ (middle.junction exit).val % 2 ∧
      ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction enter).castSucc ∧
      ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ ∧
      ∃ block : ComponentAssembly.RayRun w ((middle.junction enter).val + 1) (exit.val - (enter.val + 1)),
        balance (List.ofFn block.rayAt) = 0 ∧
        (∀ p ∈ ComponentAssembly.rayRunColumns w ((middle.junction enter).val + 1) (exit.val - (enter.val + 1)),
          outer.ContainsGap layout (Fin.last aLength) p) ∧
        InsideTunnel (wallInterval layout.wallRank (middle.junction exit).castSucc)
          (wallInterval layout.wallRank finalEast.succ) := by
  obtain ⟨k, within, route, anchor, atFar, exit, atExit, page, outside, nested⟩ :=
    terminal_descent_contains_floor_exit outer middle layout odd aRays bRays
      westKind eastKind finalKind adjacent aStart aEnd bEnd inside begins
  have offSide : (middle.junction exit).val % 2 ≠ (outer.junction ⟨aLength - 1, by omega⟩).val % 2 := by
    rw [page]
    change finalEast.val % 2 ≠ (outer.start+(aLength-1)) % 2
    omega
  have before : middle.start + bLength ≤ outer.start := by omega
  obtain ⟨enter, earlier, enterSide, startOutside, block, balanced, covered⟩ := route.balanced_block_before_far_exit
    (by omega) aRays bRays before anchor atFar exit atExit offSide outside
  subst k
  exact ⟨enter, exit, earlier, enterSide.symm ▸ Ne.symm offSide, startOutside, outside, block, balanced, covered, nested⟩

open ComponentAssembly TunnelWallOrder in
/-- If a terminal ray is nested in the last host of the floor block,
a backward traversal of that block must cross the ray. -/
theorem terminal_single_ray_has_floor_crossing
    {w : List Junction} {first : Bool} {start count : Nat}
    (block : RayRun w start count) (layout : TunnelWallOrder first w.get)
    {east final : Fin w.length} (eastKind : w.get east = .east) (finalRay : (w.get final).switchWalls = true)
    (next : east.val + 1 = final.val) (startPos : 0 < start) (blockBefore : start + count ≤ east.val)
    (enterSide : (start - 1) % 2 = final.val % 2)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (block.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank ⟨start-1, by have := east.isLt; omega⟩)
      (wallInterval layout.wallRank east.castSucc))
    (endsInside : InsideTunnel (wallInterval layout.wallRank (block.gap (Fin.last count)))
      (wallInterval layout.wallRank east.succ))
    (finalInside : InsideTunnel (wallInterval layout.wallRank final.succ)
      (wallInterval layout.wallRank east.castSucc))
    (directionFinal : GluingCandidate.goingRight w final.val = true)
    (directionFloor : ∀ j : Fin count, GluingCandidate.goingRight w (block.cut j).val = false) :
    ∃ j : Fin count, w.get (block.cut j) = w.get final ∧ (block.cut j).val % 2 = final.val % 2 ∧
      InsideTunnel (wallInterval layout.wallRank (block.cut j).castSucc) (wallInterval layout.wallRank final.succ) ∧
      ∀ p, j.val < p.val → InsideTunnel (wallInterval layout.wallRank (block.gap p))
        (wallInterval layout.wallRank east.succ) := by
  classical
  let t := wallInterval layout.wallRank
  let enter : Fin w.length := ⟨start-1, by have := east.isLt; omega⟩
  have firstGap : enter.succ = block.gap 0 := Fin.ext (by change start-1+1 = start+0; omega)
  have nextGap : final.castSucc = east.succ := Fin.ext next.symm
  have eastTurn : (w.get east).switchWalls = false := by rw [eastKind]; rfl
  have innerInside : InsideTunnel (t east.succ) (t east.castSucc) := by
    simpa only [turnInner, turnOuter, eastKind, ite_true] using layout.turn_inner_inside east eastTurn
  have enterApart : final ≠ enter := by
    intro same
    have v := congrArg Fin.val same
    change final.val = start-1 at v
    omega
  have startOutside : ¬ InsideTunnel (t (block.gap 0)) (t east.succ) := by
    intro held
    have follows := ray_interiors_iff_of_noncrossing enterApart enterSide.symm finalRay
      layout.ordered layout.laminar (layout.step final) (layout.links final enter enterApart enterSide.symm)
    rw [nextGap, firstGap] at follows
    rcases follows.mpr (Or.inl held) with underFirst | underLast
    · exact outside ⟨innerInside.1.trans underFirst.1, underFirst.2.trans innerInside.2⟩
    · exact outside ⟨finalInside.1.trans underLast.1, underLast.2.trans finalInside.2⟩
  let outsideGaps := (Finset.univ : Finset (Fin (count + 1))).filter
    (fun p => ¬ InsideTunnel (t (block.gap p)) (t east.succ))
  have someOutside : outsideGaps.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, startOutside⟩⟩
  let p := outsideGaps.max' someOutside
  have pOutside : ¬ InsideTunnel (t (block.gap p)) (t east.succ) :=
    (Finset.mem_filter.mp (Finset.max'_mem outsideGaps someOutside)).2
  have pBefore : p.val < count := by
    by_contra! late
    have eq : p = Fin.last count := Fin.ext (by have := p.isLt; simp; omega)
    exact pOutside (eq ▸ endsInside)
  let i : Fin count := ⟨p.val, pBefore⟩
  let j := block.cut i
  have leftGap : j.castSucc = block.gap p := rfl
  have rightGap : j.succ = block.gap i.succ := Fin.ext (Nat.add_assoc _ _ _)
  have beforeInner : ¬ InsideTunnel (t j.castSucc) (t east.succ) := leftGap.symm ▸ pOutside
  have afterInner : InsideTunnel (t j.succ) (t east.succ) := by
    rw [rightGap]
    by_contra missing
    have le := Finset.le_max' outsideGaps i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, missing⟩)
    exact (Nat.not_succ_le_self p.val) le
  have beforeEast : j.val < east.val := by
    change start + p.val < east.val
    omega
  have jRay : (w.get j).switchWalls = true := block.rays j (by change start ≤ start+i.val; omega)
    (by change start+i.val < start+count; have := i.isLt; omega)
  have offEast : j.val % 2 ≠ east.val % 2 := by
    intro sameSide
    have distinct : east ≠ j := fun eq => (Nat.ne_of_lt beforeEast) (congrArg Fin.val eq).symm
    have bands := TunnelForest.turn_ray_regions layout distinct sameSide.symm eastTurn jRay
    simp only [turnInner, turnOuter, eastKind, ite_true] at bands
    rcases bands with direct | outsideBand
    · exact beforeInner (direct.1.resolve_left (fun no => no (leftGap.symm ▸ inside p)))
    · have wide : (t j.succ).1 < (t j.succ).2 := layout.ordered _
      have nested : InsideTunnel (t j.succ) (t east.succ) := afterInner
      simp only [InsideTunnel] at nested
      rcases outsideBand.2.2 with ⟨_, left⟩ | ⟨_, right⟩
      · change BelowTunnel (t j.succ) (t east.succ) at left
        simp only [BelowTunnel] at left
        omega
      · change BelowTunnel (t east.succ) (t j.succ) at right
        simp only [BelowTunnel] at right
        omega
  have sameSide : final.val % 2 = j.val % 2 := by omega
  have finalApart : final ≠ j := by
    intro eq
    have values := congrArg Fin.val eq
    omega
  have follows := ray_interiors_iff_of_noncrossing finalApart sameSide finalRay layout.ordered
    layout.laminar (layout.step final) (layout.links final j finalApart sameSide)
  rw [nextGap] at follows
  have beforeOther := (follows.mpr (Or.inl afterInner)).resolve_left beforeInner
  have jDirection : GluingCandidate.goingRight w j.val = false := directionFloor i
  have label := layout.aligned_nested_rays (j := final) (k := j) sameSide finalRay
  simp only [leftTunnelColumn, rightTunnelColumn, jDirection, directionFinal, Bool.false_eq_true,
    ite_false, ite_true, nextGap] at label
  refine ⟨i, (label afterInner beforeOther).symm, sameSide.symm, beforeOther, ?_⟩
  intro q later
  by_contra missing
  have le := Finset.le_max' outsideGaps q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, missing⟩)
  exact (Nat.not_le_of_gt later) le

end MapFolding.JunctionInterval
