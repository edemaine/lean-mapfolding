import MapFolding.TerminalRayRunProjection
import MapFolding.ValleyThirdTurnStatic

/-! Track the last descent and the floor block that reaches its turn. -/

namespace MapFolding.JunctionInterval

open RayMatching StackAssembly

private theorem ray_tunnels_disjoint {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {j : Fin n} (ray : (word j).switchWalls = true) :
    let t := wallInterval layout.wallRank
    BelowTunnel (t j.castSucc) (t j.succ) ∨ BelowTunnel (t j.succ) (t j.castSucc) := by
  have step := layout.step j
  generalize word j = kind at ray step
  generalize tunnelPhase first word j.castSucc = phase at step
  cases kind <;> cases phase <;> simp_all [Junction.switchWalls, TunnelStep]

private theorem disjoint_of_leaving_host {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {p q host : Fin (n+1)}
    (inside : InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank host))
    (apart : BelowTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) ∨
      BelowTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank p)) :
    BelowTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank host) ∨
      BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank q) := by
  have ordered : (wallInterval layout.wallRank p).1 < (wallInterval layout.wallRank p).2 :=
    layout.ordered p
  have distinct : q ≠ host := by
    rintro rfl
    simp only [InsideTunnel, BelowTunnel] at inside apart
    rcases apart with low | high <;> omega
  rcases layout.laminar distinct with low | high | held | contains
  · exact Or.inl low
  · exact Or.inr high
  · exact (outside held).elim
  · simp only [InsideTunnel, BelowTunnel] at inside contains apart
    rcases apart with low | high <;> omega

open ComponentAssembly TunnelInsertion TunnelWallOrder in
/-- An even ray interval is balanced if its columns lie inside one tunnel
and the walls immediately before and after it lie outside that tunnel. -/
private theorem balance_of_exterior_neighbors {w : List Junction} {first : Bool} {start count : Nat}
    (block : RayRun w start count) (layout : TunnelWallOrder first w.get) (host : Gap w)
    (even : count % 2 = 0) (starts : 0 < start) (finishes : start + count < w.length)
    (inside : ∀ p ∈ rayRunColumns w start count,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host))
    (before : ∀ a, let p : Gap w := ⟨start-1, by omega⟩
      (layout.wallRank (a,p)).val < (layout.wallRank (false,host)).val ∨
        (layout.wallRank (true,host)).val < (layout.wallRank (a,p)).val)
    (after : ∀ a, let p : Gap w := ⟨start+count+1, by omega⟩
      (layout.wallRank (a,p)).val < (layout.wallRank (false,host)).val ∨
        (layout.wallRank (true,host)).val < (layout.wallRank (a,p)).val) :
    balance (List.ofFn block.rayAt) = 0 := by
  have exposed (q : Gap w) (side : Nat) (a : Bool)
      (exterior : (layout.wallRank (a,q)).val < (layout.wallRank (false,host)).val ∨
        (layout.wallRank (true,host)).val < (layout.wallRank (a,q)).val) :
      (PartialWallOrder.restrict layout (rayRunColumns w start count)).Exposed side (a,q) := by
    intro j mem _ b
    have lo := inside j.castSucc mem.1
    have hi := inside j.succ mem.2
    have wl := layout.ordered j.castSucc
    have wr := layout.ordered j.succ
    change ¬ BetweenWalls (layout.wallRank (b,j.castSucc)).val
      (layout.wallRank (b ^^ (w.get j).switchWalls,j.succ)).val (layout.wallRank (a,q)).val
    simp only [InsideTunnel,wallInterval] at lo hi
    cases b <;> cases (w.get j).switchWalls <;> simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, BetweenWalls] <;> rcases exterior with low | high <;> omega
  exact block.balance_of_exposed_neighbors layout even starts finishes
    (fun a => exposed _ _ a (before a)) (fun a => exposed _ _ a (after a))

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

/-- When a terminal descent leaves its last host, some terminal ray is the
first to cross into the previous host. Its label and the balance of the
preceding terminal prefix give the initial ray match. -/
theorem terminal_first_crossing_of_not_confined
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {before ending : List Ray} {last : Ray}
    (outer : JunctionInterval n (before ++ [last]).length) (inner : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = ((before ++ [last]).get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (ending.get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val) (innerStart : inner.start = east.val+1)
    (leaves : ¬ ∀ p, outer.ContainsGap layout (Fin.last (before ++ [last]).length) (inner.gap p)) :
    ∃ k, ∃ within : k ≤ ending.length,
      ∃ route : outer.RayProjection (inner.takePrefix k within) layout,
        route.host 0 = Fin.last (before ++ [last]).length ∧
        ∃ hit : route.FirstCrossing (⟨before.length,by simp⟩ : Fin (before ++ [last]).length),
          ending.get (hit.cut.castLE within) = last ∧ balance (ending.take hit.cut.val) = 0 := by
  classical
  let lastCut : Fin (before ++ [last]).length := ⟨before.length,by simp⟩
  have aRays (j : Fin (before ++ [last]).length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases (before ++ [last]).get j <;> rfl
  have bRays (j : Fin ending.length) : (word (inner.junction j)).switchWalls = true := by
    rw [innerReads]
    cases ending.get j <;> rfl
  obtain ⟨k,within,route,start,stops⟩ :=
    exists_maximal_projection_from_east outer inner layout (by simp) aRays bRays
      eastKind outerEnd innerStart
  have reached : ∃ p, (route.host p).val ≤ lastCut.val := by
    rcases stops with full | ⟨edge,atEdge,endHost,offPage,outside⟩
    · subst k
      obtain ⟨p,notHeld⟩ := not_forall.mp leaves
      refine ⟨p,?_⟩
      by_contra! high
      have host : route.host p = Fin.last (before ++ [last]).length := by
        apply Fin.ext
        have bound := (route.host p).isLt
        simp only [lastCut,Fin.val_last,List.length_append,List.length_singleton] at high bound ⊢
        omega
      exact notHeld (host ▸ route.contains p)
    · exact ⟨Fin.last k, by simp [endHost]⟩
  let hit := route.firstCrossingOfReaching start lastCut reached
  have read := hit.read_ray_prefix layout route outerReads innerReads outerEnd innerStart eastKind start
  have label : (before ++ [last]).get lastCut = last := by simp [lastCut,List.getElem_append_right]
  have endAt : lastCut.succ.val = (before ++ [last]).length := by simp [lastCut]
  refine ⟨k,within,route,start,hit,?_⟩
  simpa only [label,endAt,List.drop_length,balance] using read

/-- If the terminal run cannot match the preceding ray after a balanced
prefix, all its tunnels stay in the final host of the first descent. -/
theorem terminal_descent_stays_in_last_host_of_no_initial_match
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (before : List Ray) {last : Ray} (ending : List Ray)
    (unmatched : ¬ ∃ v, Arrangable 0 v [last] ending)
    (outer : JunctionInterval n (before ++ [last]).length) (inner : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = ((before ++ [last]).get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (ending.get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val) (innerStart : inner.start = east.val + 1) :
    ∀ p, outer.ContainsGap layout (Fin.last (before ++ [last]).length) (inner.gap p) := by
  by_contra leaves
  obtain ⟨k,within,route,_,hit,label,neutral⟩ :=
    terminal_first_crossing_of_not_confined outer inner layout outerReads innerReads eastKind outerEnd innerStart leaves
  have bound : hit.cut.val < ending.length := hit.cut.isLt.trans_le within
  have read : ending[hit.cut.val] = last := label
  have rest : ending.drop hit.cut.val = last :: ending.drop (hit.cut.val+1) :=
    (List.drop_eq_getElem_cons bound).trans (congrArg (· :: _) read)
  have split : ending = ending.take hit.cut.val ++ last :: ending.drop (hit.cut.val+1) := by
    rw [← rest,List.take_append_drop]
  let tail := ending.drop (hit.cut.val+1)
  have fit : Arrangable 0 (balance tail) [last] (ending.take hit.cut.val ++ last :: tail) :=
    .matchRay neutral (.done (by simp))
  exact unmatched ⟨balance tail,(congrArg (Arrangable 0 (balance tail) [last]) split).mpr fit⟩

/-- An initial terminal match must use a ray that occurs in the terminal run. -/
theorem no_initial_ray_match_of_absent {last : Ray} {ending : List Ray} (absent : last ∉ ending) :
    ¬ ∃ v, Arrangable 0 v [last] ending := by
  rintro ⟨v,fit⟩
  cases fit
  exact absent (List.mem_append_right _ List.mem_cons_self)

/-- If the terminal descent never uses the final ray label of the first
descent, all its gaps stay in the last tunnel of the first descent. -/
theorem terminal_descent_stays_in_last_host_of_label_absent
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (before : List Ray) {last : Ray} (ending : List Ray) (absent : last ∉ ending)
    (outer : JunctionInterval n (before ++ [last]).length) (inner : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = ((before ++ [last]).get j).junction)
    (innerReads : ∀ j, word (inner.junction j) = (ending.get j).junction)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val) (innerStart : inner.start = east.val + 1) :
    ∀ p, outer.ContainsGap layout (Fin.last (before ++ [last]).length) (inner.gap p) :=
  terminal_descent_stays_in_last_host_of_no_initial_match before ending
    (no_initial_ray_match_of_absent absent) outer inner layout outerReads innerReads eastKind outerEnd innerStart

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
    ∀ p, outer.ContainsGap layout (Fin.last (before ++ [last]).length) (inner.gap p) :=
  terminal_descent_stays_in_last_host_of_label_absent before [final]
    (fun mem => opposite (List.mem_singleton.mp mem)) outer inner layout outerReads innerReads
    eastKind outerEnd innerStart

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

open ComponentAssembly TunnelWallOrder in
/-- The floor rays between the last entrance to the far host and its
exit on the other page have zero signed balance. The entry cut records
where the final visit to the far host begins. -/
theorem RayProjection.balanced_block_before_far_end_with_entry
    {w : List Junction} {first : Bool} {aLength bLength k : Nat}
    {outer : JunctionInterval w.length aLength} {middle : JunctionInterval w.length bLength}
    {layout : TunnelWallOrder first w.get} {within : k ≤ bLength}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    (marked : 0 < aLength)
    (aRays : ∀ j, (w.get (outer.junction j)).switchWalls = true)
    (bRays : ∀ j, (w.get (middle.junction j)).switchWalls = true)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last aLength)
    {exit : Fin w.length} (exitAt : exit.val = middle.start+k)
    (offSide : exit.val % 2 ≠ (outer.junction ⟨aLength - 1, by omega⟩).val % 2)
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last aLength))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last aLength))).val < (layout.wallRank (a,exit.succ)).val) :
    ∃ (enter : Fin bLength) (earlier : enter.val < k),
      route.host (Fin.castSucc ⟨enter.val, earlier⟩) ≠ Fin.last aLength ∧
      (∀ p, enter.val < p.val → route.host p = Fin.last aLength) ∧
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
  have lastAt : start + count = exit.val := by
    simp only [start, count, junction]
    omega
  have even : count % 2 = 0 := by
    have diff : exit.val % 2 ≠ (middle.junction enter).val % 2 := enterSide.symm ▸ offSide
    change exit.val % 2 ≠ (middle.start + enter.val) % 2 at diff
    dsimp only [count]
    omega
  let block : RayRun w start count :=
    ⟨lastAt ▸ exit.isLt.le, fun j lo hi => by
      rw [lastAt] at hi
      let i : Fin bLength := ⟨j.val-middle.start, by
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
  have startOutside : ¬ outer.ContainsGap layout far firstOutside := by
    intro held
    change InsideTunnel (t firstOutside) (t (outer.gap far)) at held
    have ordered : (t firstOutside).1 < (t firstOutside).2 := layout.ordered _
    simp only [InsideTunnel, BelowTunnel] at held beforeDisjoint
    rcases beforeDisjoint with left | right <;> omega
  have startPos : 0 < start := by dsimp [start]; omega
  have finishes : start + count < w.length := lastAt ▸ exit.isLt
  have atStart : (⟨start-1, by omega⟩ : Gap w) = firstOutside :=
    Fin.ext (by change (middle.junction enter).val + 1 - 1 = (middle.junction enter).val; omega)
  have atFinish : (⟨start+count+1, by omega⟩ : Gap w) = exit.succ :=
    Fin.ext (by change start+count+1 = exit.val+1; rw [lastAt])
  exact ⟨enter, enterLt, pBefore, later, enterSide, startOutside, block,
    balance_of_exterior_neighbors block layout (outer.gap far) even startPos finishes inside
      (fun a => atStart ▸ layout.wall_outside_of_disjoint_or_enclosing (beforeDisjoint.imp id Or.inl) a)
      (fun a => atFinish ▸ exitWalls a), inside⟩

open ComponentAssembly in
/-- A ray exit bounds a balanced floor block after the final entrance
to the far host. -/
theorem RayProjection.balanced_block_before_far_exit_with_entry
    {w : List Junction} {first : Bool} {aLength bLength k : Nat}
    {outer : JunctionInterval w.length aLength} {middle : JunctionInterval w.length bLength}
    {layout : TunnelWallOrder first w.get} {within : k ≤ bLength}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    (marked : 0 < aLength)
    (aRays : ∀ j, (w.get (outer.junction j)).switchWalls = true)
    (bRays : ∀ j, (w.get (middle.junction j)).switchWalls = true)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last aLength)
    (exit : Fin bLength) (exitAt : exit.val = k)
    (offSide : (middle.junction exit).val % 2 ≠ (outer.junction ⟨aLength - 1, by omega⟩).val % 2)
    (leaves : ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ) :
    ∃ (enter : Fin bLength) (earlier : enter.val < k),
      route.host (Fin.castSucc ⟨enter.val, earlier⟩) ≠ Fin.last aLength ∧
      (∀ p, enter.val < p.val → route.host p = Fin.last aLength) ∧
      (middle.junction enter).val % 2 = (outer.junction ⟨aLength - 1, by omega⟩).val % 2 ∧
      ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction enter).castSucc ∧
      ∃ block : RayRun w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
        balance (List.ofFn block.rayAt) = 0 ∧
        ∀ p ∈ rayRunColumns w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
          outer.ContainsGap layout (Fin.last aLength) p := by
  have position : (middle.junction exit).val = middle.start+k := by simp [junction,exitAt]
  have endGap : (middle.takePrefix k within).gap (Fin.last k) = (middle.junction exit).castSucc :=
    Fin.ext position.symm
  have held := route.contains (Fin.last k)
  rw [ContainsGap,endGap,ends] at held
  have apart := disjoint_of_leaving_host layout held leaves (ray_tunnels_disjoint layout (bRays exit))
  exact route.balanced_block_before_far_end_with_entry marked aRays bRays starts ends position offSide
    (layout.wall_outside_of_disjoint_or_enclosing (apart.imp id Or.inl))

open ComponentAssembly in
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
    (_beforeOuter : middle.start + bLength ≤ outer.start)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last aLength)
    (exit : Fin bLength) (exitAt : exit.val = k)
    (offSide : (middle.junction exit).val % 2 ≠ (outer.junction ⟨aLength - 1, by omega⟩).val % 2)
    (leaves : ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction exit).succ) :
    ∃ enter : Fin bLength, enter.val < k ∧
      (middle.junction enter).val % 2 = (outer.junction ⟨aLength-1, by omega⟩).val % 2 ∧
      ¬ outer.ContainsGap layout (Fin.last aLength) (middle.junction enter).castSucc ∧
      ∃ block : RayRun w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
        balance (List.ofFn block.rayAt) = 0 ∧
        ∀ p ∈ rayRunColumns w ((middle.junction enter).val + 1) (k - (enter.val + 1)),
          outer.ContainsGap layout (Fin.last aLength) p := by
  obtain ⟨enter,early,_,_,page,outside,block,balanced,inside⟩ :=
    route.balanced_block_before_far_exit_with_entry marked aRays bRays starts ends exit exitAt offSide leaves
  exact ⟨enter,early,page,outside,block,balanced,inside⟩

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

open ComponentAssembly TunnelWallOrder in
/-- A terminal ray matches the reversed floor block. The floor rays strictly
between its crossing and the exit have zero signed balance. -/
theorem terminal_single_ray_matches_floor_block_at_exterior_end
    {w : List Junction} {first : Bool} {start count : Nat} {label : Ray}
    (block : RayRun w start count) (layout : TunnelWallOrder first w.get)
    {east final exit : Fin w.length}
    (eastKind : w.get east = .east) (finalRead : w.get final = label.junction)
    (next : east.val + 1 = final.val) (startPos : 0 < start) (blockBefore : start + count ≤ east.val)
    (enterSide : (start - 1) % 2 = final.val % 2)
    (exitAt : exit.val = start + count)
    (exitSide : exit.val % 2 = east.val % 2)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (block.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank ⟨start-1, by have := east.isLt; omega⟩)
      (wallInterval layout.wallRank east.castSucc))
    (endsInside : InsideTunnel (wallInterval layout.wallRank (block.gap (Fin.last count)))
      (wallInterval layout.wallRank east.succ))
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val < (layout.wallRank (false,east.castSucc)).val ∨
      (layout.wallRank (true,east.castSucc)).val < (layout.wallRank (a,exit.succ)).val)
    (finalInside : InsideTunnel (wallInterval layout.wallRank final.succ)
      (wallInterval layout.wallRank east.castSucc))
    (directionFinal : GluingCandidate.goingRight w final.val = true)
    (directionFloor : ∀ j : Fin count, GluingCandidate.goingRight w (block.cut j).val = false) :
    Arrangable 0 (balance (List.ofFn block.rayAt) - label.turn) [label]
      (List.ofFn block.rayAt).reverse := by
  have finalRay : (w.get final).switchWalls = true := by rw [finalRead]; cases label <;> rfl
  obtain ⟨j,read,page,approach,covered⟩ := terminal_single_ray_has_floor_crossing block layout
    eastKind finalRay next startPos blockBefore enterSide inside outside endsInside finalInside
    directionFinal directionFloor
  let t := wallInterval layout.wallRank
  let tailStart := start + j.val + 1
  let tailLength := count - (j.val+1)
  have exitTail : tailStart + tailLength = exit.val := by
    have := j.isLt
    dsimp [tailStart,tailLength]
    omega
  let tail : RayRun w tailStart tailLength := ⟨exitTail.symm ▸ exit.isLt.le, fun cut low high =>
    block.rays cut (by dsimp [tailStart] at low; omega) (by omega)⟩
  have even : tailLength % 2 = 0 := by
    change (start+j.val) % 2 = final.val % 2 at page
    have := j.isLt
    dsimp [tailLength]
    omega
  have tailInside (p : Gap w) (mem : p ∈ rayRunColumns w tailStart tailLength) :
      InsideTunnel (t p) (t east.succ) := by
    obtain ⟨low,high⟩ := mem_rayRunColumns.mp mem
    let i : Fin (count+1) := ⟨p.val-start, by omega⟩
    have atGap : block.gap i = p := Fin.ext (by dsimp [RayRun.gap,i,tailStart] at low ⊢; omega)
    rw [← atGap]
    exact covered i (by dsimp [i,tailStart] at low ⊢; omega)
  have nextGap : final.castSucc = east.succ := Fin.ext next.symm
  have finalApart := ray_tunnels_disjoint layout finalRay
  rw [nextGap] at finalApart
  have beforeApart : BelowTunnel (t (block.cut j).castSucc) (t east.succ) ∨
      BelowTunnel (t east.succ) (t (block.cut j).castSucc) := by
    simp only [BelowTunnel,InsideTunnel] at finalApart approach ⊢
    rcases finalApart with low | high
    · exact Or.inr (low.trans approach.1)
    · exact Or.inl (approach.2.trans high)
  have innerInside : InsideTunnel (t east.succ) (t east.castSucc) := by
    have turn : (w.get east).switchWalls = false := by rw [eastKind]; rfl
    simpa only [turnInner, turnOuter, eastKind, ite_true] using layout.turn_inner_inside east turn
  have afterWalls (a : Bool) : (layout.wallRank (a,exit.succ)).val < (layout.wallRank (false,east.succ)).val ∨
      (layout.wallRank (true,east.succ)).val < (layout.wallRank (a,exit.succ)).val := by
    rcases exitWalls a with below | above
    · exact Or.inl (below.trans innerInside.1)
    · exact Or.inr (innerInside.2.trans above)
  have starts : 0 < tailStart := by dsimp [tailStart]; omega
  have finishes : tailStart + tailLength < w.length := exitTail ▸ exit.isLt
  have beforeAt : (⟨tailStart-1, by omega⟩ : Gap w) = (block.cut j).castSucc :=
    Fin.ext (by simp [tailStart, RayRun.cut])
  have afterAt : (⟨tailStart+tailLength+1, by omega⟩ : Gap w) = exit.succ :=
    Fin.ext (by simp [exitTail])
  have balanceTail := balance_of_exterior_neighbors tail layout east.succ even starts finishes tailInside
    (fun a => beforeAt ▸ layout.wall_outside_of_disjoint_or_enclosing (beforeApart.imp id Or.inl) a)
    (fun a => afterAt ▸ afterWalls a)
  let rays := List.ofFn block.rayAt
  have tailRead : List.ofFn tail.rayAt = rays.drop (j.val+1) := by
    apply List.ext_getElem
    · simp [rays,tailLength]
    · intro i left right
      simp only [rays,List.getElem_drop,List.getElem_ofFn,RayRun.rayAt]
      have cutEq : tail.cut ⟨i,by simpa using left⟩ = block.cut ⟨j.val+1+i,by
          have := j.isLt
          simp only [rays,List.length_drop,List.length_ofFn] at right
          omega⟩ := Fin.ext (by simp [RayRun.cut,tailStart,Nat.add_assoc])
      rw [cutEq]
  have rayAt : block.rayAt j = label := by
    rw [RayRun.rayAt,read,finalRead]
    cases label <;> rfl
  have bound : j.val < rays.length := by simp [rays]
  have atIndex : rays[j.val] = label := by simpa [rays] using rayAt
  have split : rays = rays.take j.val ++ label :: List.ofFn tail.rayAt := by
    rw [tailRead, ← atIndex, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have net : balance rays - label.turn = balance (rays.take j.val).reverse := by
    conv_lhs => rw [split,balance_append,balance,balanceTail]
    rw [balance_reverse]
    omega
  have reversed : rays.reverse = (List.ofFn tail.rayAt).reverse ++ label :: (rays.take j.val).reverse := by
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse split
  change Arrangable 0 (balance rays-label.turn) [label] rays.reverse
  rw [net,reversed]
  exact .matchRay (by simpa [balance_reverse] using balanceTail) (.done (by simp))

open ComponentAssembly TunnelWallOrder in
/-- A single terminal ray matches the floor block ending at an exterior ray. -/
theorem terminal_single_ray_matches_floor_block
    {w : List Junction} {first : Bool} {start count : Nat} {label : Ray}
    (block : RayRun w start count) (layout : TunnelWallOrder first w.get)
    {east final exit : Fin w.length}
    (eastKind : w.get east = .east) (finalRead : w.get final = label.junction)
    (next : east.val + 1 = final.val) (startPos : 0 < start) (blockBefore : start + count ≤ east.val)
    (enterSide : (start - 1) % 2 = final.val % 2)
    (exitRay : (w.get exit).switchWalls = true) (exitAt : exit.val = start + count)
    (exitSide : exit.val % 2 = east.val % 2)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (block.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank ⟨start-1, by have := east.isLt; omega⟩)
      (wallInterval layout.wallRank east.castSucc))
    (endsInside : InsideTunnel (wallInterval layout.wallRank (block.gap (Fin.last count)))
      (wallInterval layout.wallRank east.succ))
    (exitOutside : ¬ InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank east.castSucc))
    (finalInside : InsideTunnel (wallInterval layout.wallRank final.succ)
      (wallInterval layout.wallRank east.castSucc))
    (directionFinal : GluingCandidate.goingRight w final.val = true)
    (directionFloor : ∀ j : Fin count, GluingCandidate.goingRight w (block.cut j).val = false) :
    Arrangable 0 (balance (List.ofFn block.rayAt) - label.turn) [label]
      (List.ofFn block.rayAt).reverse := by
  have lastGap : block.gap (Fin.last count) = exit.castSucc := Fin.ext exitAt.symm
  have exitInside := lastGap ▸ inside (Fin.last count)
  have apart := disjoint_of_leaving_host layout exitInside exitOutside (ray_tunnels_disjoint layout exitRay)
  exact terminal_single_ray_matches_floor_block_at_exterior_end block layout eastKind finalRead next startPos
    blockBefore enterSide exitAt exitSide inside outside endsInside
    (layout.wall_outside_of_disjoint_or_enclosing (apart.imp id Or.inl)) finalInside directionFinal directionFloor

open ComponentAssembly in
/-- The forward projection matches the floor before the balanced block.
A match confined to that block supplies the terminal descent. -/
private theorem RayProjection.floor_matches_of_exterior_end_with_match
    {w : List Junction} {first : Bool} {before floorRays ending : List Ray} {last : Ray}
    {outer : JunctionInterval w.length (before ++ [last]).length}
    {floor : JunctionInterval w.length floorRays.length}
    {layout : TunnelWallOrder first w.get} {k : Nat} {within : k ≤ floorRays.length}
    (route : outer.RayProjection (floor.takePrefix k within) layout)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (sameStart : outer.start % 2 = floor.start % 2)
    (phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0))
    (exposed : route.StartWallExposedAt 0)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last (before ++ [last]).length)
    (floorBalance : balance floorRays = 0)
    {east : Fin w.length}
    (outerEnd : outer.start + (before ++ [last]).length = east.val)
    {exit : Fin w.length} (exitAt : exit.val = floor.start+k)
    (exitSide : exit.val % 2 = east.val % 2)
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last (before ++ [last]).length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last (before ++ [last]).length))).val <
        (layout.wallRank (a,exit.succ)).val)
    (matchTerminal : ∀ {blockStart blockLength : Nat} (block : RayRun w blockStart blockLength)
      (enterCut : Fin w.length),
      blockStart = enterCut.val+1 → enterCut.val%2 = (east.val+1)%2 →
      exit.val = blockStart+blockLength →
      (∀ p, InsideTunnel (wallInterval layout.wallRank (block.gap p))
        (wallInterval layout.wallRank east.castSucc)) →
      (¬ InsideTunnel (wallInterval layout.wallRank enterCut.castSucc)
        (wallInterval layout.wallRank east.castSucc)) →
      (∀ i, ∃ j, floor.junction j = block.cut i) →
      balance (List.ofFn block.rayAt) = 0 →
      Arrangable 0 (-balance ending) ending (List.ofFn block.rayAt).reverse) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-balance ending) ending block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  let descent := before ++ [last]
  let lastRay : Fin descent.length := ⟨before.length, by simp [descent]⟩
  have marked : 0 < descent.length := by simp [descent]
  have lastRayIndex : (⟨(before ++ [last]).length-1,by simp⟩ : Fin (before ++ [last]).length) = lastRay :=
    Fin.ext (by simp [lastRay])
  have aRays (j : Fin descent.length) : (w.get (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases descent.get j <;> rfl
  have bRays (j : Fin floorRays.length) : (w.get (floor.junction j)).switchWalls = true := by
    rw [floorReads]
    cases floorRays.get j <;> rfl
  have lastTime : (outer.junction lastRay).val + 1 = east.val := by
    change outer.start + before.length + 1 = east.val
    simpa [List.length_append,Nat.add_assoc] using outerEnd
  have offSide : exit.val % 2 ≠ (outer.junction
      ⟨(before ++ [last]).length-1,by simp⟩).val % 2 := by
    rw [lastRayIndex,exitSide]
    omega
  obtain ⟨enter,enterLt,_,enterAfter,enterPage,outside,block,balanced,covered⟩ :=
    route.balanced_block_before_far_end_with_entry marked aRays bRays starts ends exitAt offSide exitWalls
  let enterCut := floor.junction enter
  let blockStart := enterCut.val+1
  let blockLength := k-(enter.val+1)
  have blockEnd : blockStart+blockLength = exit.val := by
    simp only [blockStart,blockLength,enterCut,junction]
    omega
  have enterSide : enterCut.val%2 = (east.val+1)%2 := by
    rw [lastRayIndex] at enterPage
    exact enterPage.trans (by omega)
  have outerEndGap : outer.gap (Fin.last (before ++ [last]).length) = east.castSucc := Fin.ext outerEnd
  have blockInside (p : Fin (blockLength+1)) : InsideTunnel (wallInterval layout.wallRank (block.gap p))
      (wallInterval layout.wallRank east.castSucc) := by
    simpa only [ContainsGap,outerEndGap] using covered _ (block.gap_mem p)
  have entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank enterCut.castSucc)
      (wallInterval layout.wallRank east.castSucc) := by
    simpa only [ContainsGap,outerEndGap] using outside
  let floorIndex (i : Fin blockLength) : Fin floorRays.length := ⟨enter.val+1+i.val,by
      have small : i.val < k - (enter.val+1) := i.isLt
      omega⟩
  have atCut (i : Fin blockLength) : floor.junction (floorIndex i) = block.cut i :=
    Fin.ext (by simp [junction,RayRun.cut,floorIndex,Nat.add_assoc])
  have tailFit := matchTerminal block enterCut rfl enterSide blockEnd.symm blockInside entryOutside
    (fun i => ⟨floorIndex i,atCut i⟩) balanced
  obtain ⟨matching,positions,labels,levels⟩ := forward_projection_match outer floor layout outerReads floorReads
    sameStart phase route starts ends exposed
  have matchAt : (matching lastRay).val ≤ enter.val := by
    let hit := route.forwardCrossing starts ends lastRay
    rw [positions]
    change hit.cut.val ≤ enter.val
    by_contra! late
    have later := enterAfter (Fin.succ ⟨enter.val,enterLt⟩) (by simp)
    have bound := hit.before (Fin.succ ⟨enter.val,enterLt⟩) (by
      change enter.val+1 ≤ hit.cut.val
      omega)
    rw [later] at bound
    exact (Nat.not_le_of_gt lastRay.isLt) bound
  let under := floorRays.take (enter.val+1)
  let beyond := floorRays.drop k
  have readBlock (i : Fin blockLength) : block.rayAt i = floorRays.get (floorIndex i) := by
    rw [RayRun.rayAt, ← atCut i, floorReads]
    cases floorRays.get (floorIndex i) <;> rfl
  have blockRead : List.ofFn block.rayAt = (floorRays.drop (enter.val+1)).take blockLength := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,List.length_drop,blockLength]
      exact (min_eq_left (by omega)).symm
    · intro i h₁ _
      have valid : i < blockLength := by simpa using h₁
      simp only [List.getElem_ofFn,List.getElem_take,List.getElem_drop]
      exact readBlock ⟨i,valid⟩
  have prefixBalance := balance_take_of_forward_projection_at_exterior_end outer floor layout outerReads floorReads
    sameStart phase route starts ends exposed exitAt.symm (by rw [outerEnd,exitSide]) exitWalls
  have prefixRead : floorRays.take k = under ++ List.ofFn block.rayAt := by
    rw [blockRead,← List.take_add,show enter.val+1+blockLength = k by dsimp [blockLength]; omega]
  have underBalance : balance under = balance descent := by
    rwa [prefixRead,balance_append,balanced,Int.add_zero] at prefixBalance
  let chosen (i : Fin descent.length) : Fin under.length := ⟨(matching i).val, by
    have hi : i ≤ lastRay := by
      have := i.isLt
      change i.val < (before ++ [last]).length at this
      simp only [List.length_append,List.length_singleton] at this
      change i.val ≤ before.length
      omega
    have le := matching.monotone hi
    change (matching i).val ≤ (matching lastRay).val at le
    simp only [under,List.length_take,Nat.lt_min]
    exact ⟨Nat.lt_succ_of_le (le.trans matchAt),(matching i).isLt⟩⟩
  let matchUnder := OrderEmbedding.ofStrictMono chosen (fun _ _ lt => matching.strictMono lt)
  have underRead (i : Fin descent.length) : descent.get i = under.get (matchUnder i) := by
    change descent.get i = under[(matching i).val]'(chosen i).isLt
    rw [List.getElem_take]
    exact labels i
  have underLevel (i : Fin descent.length) :
      balance (descent.take i.val) = balance (under.take (matchUnder i).val) := by
    change balance (descent.take i.val) = balance (under.take (matching i).val)
    have bounded : (matching i).val ≤ enter.val+1 := by
      have h := (chosen i).isLt
      simp only [chosen,under,List.length_take,Nat.lt_min] at h
      exact h.1.le
    simp only [under,List.take_take,min_eq_left bounded]
    exact levels i
  have fitUnder : Arrangable 0 0 descent under := by
    simpa only [underBalance,sub_self] using arrangable_of_equal_prefix_balances matchUnder underRead underLevel
  have split : floorRays = under ++ List.ofFn block.rayAt ++ beyond := by
    rw [← prefixRead]
    exact (List.take_append_drop k floorRays).symm
  have endBalance : balance (descent ++ beyond) = 0 := by
    rw [split,balance_append,balance_append,underBalance,balanced,Int.add_zero] at floorBalance
    rw [balance_append]
    exact floorBalance
  exact ⟨under,List.ofFn block.rayAt,beyond,split,fitUnder,balanced,tailFit,endBalance⟩


open ComponentAssembly in
/-- The terminal ray uses the floor block after the last entrance
to the final host of the first descent. -/
theorem RayProjection.floor_matches_of_exterior_end
    {w : List Junction} {first : Bool} {before floorRays : List Ray} {last label : Ray}
    {outer : JunctionInterval w.length (before ++ [last]).length}
    {floor : JunctionInterval w.length floorRays.length}
    {layout : TunnelWallOrder first w.get} {k : Nat} {within : k ≤ floorRays.length}
    (route : outer.RayProjection (floor.takePrefix k within) layout)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (sameStart : outer.start % 2 = floor.start % 2)
    (phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0))
    (exposed : route.StartWallExposedAt 0)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last (before ++ [last]).length)
    (floorBefore : floor.start + floorRays.length ≤ outer.start) (floorBalance : balance floorRays = 0)
    {east : Fin w.length} (eastKind : w.get east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val)
    {exit : Fin w.length} (exitAt : exit.val = floor.start+k)
    (exitSide : exit.val % 2 = east.val % 2)
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last (before ++ [last]).length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last (before ++ [last]).length))).val <
        (layout.wallRank (a,exit.succ)).val)
    (exitInside : InsideTunnel (wallInterval layout.wallRank exit.castSucc)
      (wallInterval layout.wallRank east.succ))
    (terminal : JunctionInterval w.length ([label] : List Ray).length)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (([label] : List Ray).get j).junction)
    (terminalStart : terminal.start = east.val + 1) (opposite : last ≠ label)
    (directionLast : GluingCandidate.goingRight w (terminal.junction 0).val = true)
    (directionFloor : ∀ j, GluingCandidate.goingRight w (floor.junction j).val = false) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-label.turn) [label] block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have outerEndGap : outer.gap (Fin.last (before ++ [last]).length) = east.castSucc := Fin.ext outerEnd
  let final := terminal.junction 0
  have next : east.val+1 = final.val := terminalStart.symm
  have finalEndGap : terminal.gap (Fin.last 1) = final.succ := Fin.ext (by simp [gap,junction,final])
  have finalInside : InsideTunnel (wallInterval layout.wallRank final.succ)
      (wallInterval layout.wallRank east.castSucc) := by
    have nested := opposite_terminal_ray_stays_in_last_host before opposite outer terminal layout
      outerReads terminalReads eastKind outerEnd terminalStart (Fin.last 1)
    rwa [ContainsGap,finalEndGap,outerEndGap] at nested
  have fit := route.floor_matches_of_exterior_end_with_match outerReads floorReads sameStart phase exposed starts ends
      floorBalance outerEnd exitAt exitSide exitWalls (ending := [label]) ?_
  · simpa only [balance,List.foldr,Int.add_zero] using fit
  · intro start length block enter enterAt enterSide endAt inside outside cuts balanced
    have startPos : 0 < start := by omega
    have enterGap : (⟨start-1,by have := east.isLt; omega⟩ : Gap w) = enter.castSucc :=
      Fin.ext (by change start-1 = enter.val; omega)
    have endGap : block.gap (Fin.last length) = exit.castSucc := Fin.ext endAt.symm
    have tailFit := terminal_single_ray_matches_floor_block_at_exterior_end block layout eastKind (terminalReads 0)
      next startPos (by omega) (by omega) endAt exitSide inside (enterGap.symm ▸ outside)
      (endGap.symm ▸ exitInside) (by simpa only [outerEndGap] using exitWalls) finalInside directionLast
      (fun i => by obtain ⟨j,atCut⟩ := cuts i; exact atCut ▸ directionFloor j)
    simpa only [balanced,zero_sub,balance,List.foldr,Int.add_zero,List.get_cons_zero] using tailFit

open ComponentAssembly in
/-- A terminal run confined to the final host matches the balanced floor block. -/
private theorem RayProjection.floor_matches_of_exterior_end_of_confined_terminal
    {w : List Junction} {first : Bool} {before floorRays ending : List Ray} {last : Ray}
    {outer : JunctionInterval w.length (before ++ [last]).length}
    {floor : JunctionInterval w.length floorRays.length}
    {layout : TunnelWallOrder first w.get} {k : Nat} {within : k ≤ floorRays.length}
    (route : outer.RayProjection (floor.takePrefix k within) layout)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (sameStart : outer.start % 2 = floor.start % 2)
    (phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0))
    (exposed : route.StartWallExposedAt 0)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last (before ++ [last]).length)
    (floorBefore : floor.start + floorRays.length ≤ outer.start) (floorBalance : balance floorRays = 0)
    {east : Fin w.length} (eastKind : w.get east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val)
    {exit : Fin w.length} (exitAt : exit.val = floor.start+k)
    (exitSide : exit.val % 2 = east.val % 2)
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (layout.wallRank (false,outer.gap (Fin.last (before ++ [last]).length))).val ∨
      (layout.wallRank (true,outer.gap (Fin.last (before ++ [last]).length))).val <
        (layout.wallRank (a,exit.succ)).val)
    (exitInside : InsideTunnel (wallInterval layout.wallRank exit.castSucc)
      (wallInterval layout.wallRank east.succ))
    (terminal : JunctionInterval w.length ending.length)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (terminalStart : terminal.start = east.val + 1) (markedEnding : ending ≠ [])
    (terminalInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (terminalPhase : tunnelPhase first w.get exit.castSucc = tunnelPhase first w.get (terminal.gap 0)) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-balance ending) ending block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have outerEndGap : outer.gap (Fin.last (before ++ [last]).length) = east.castSucc := Fin.ext outerEnd
  refine route.floor_matches_of_exterior_end_with_match outerReads floorReads sameStart phase exposed starts ends
      floorBalance outerEnd exitAt exitSide exitWalls ?_
  intro blockStart blockLength block enterCut enterAt enterSide exitAtBlock blockInside entryOutside _ balanced
  let blockRays := List.ofFn block.rayAt
  have blockSize : blockRays.length = blockLength := List.length_ofFn
  let blockInterval : JunctionInterval w.length blockRays.length :=
    ⟨blockStart,blockSize.symm ▸ block.bound⟩
  have blockReads (j : Fin blockRays.length) : w.get (blockInterval.junction j) = (blockRays.get j).junction := by
    let i := j.cast blockSize
    have atCut : blockInterval.junction j = block.cut i := rfl
    have ray := block.rays (block.cut i)
      (by change blockStart ≤ blockStart+i.val; omega)
      (by change blockStart+i.val < blockStart+blockLength; exact Nat.add_lt_add_left i.isLt _)
    rw [atCut]
    have atRay : blockRays.get j = block.rayAt i := by
      simp only [blockRays,List.get_eq_getElem,List.getElem_ofFn]
      rfl
    rw [atRay]
    cases read : w.get (block.cut i) <;> simp only [read,RayRun.rayAt,Ray.junction,Junction.switchWalls,reduceCtorEq,↓reduceIte, Bool.false_eq_true] at ray ⊢
  have terminalZero : terminal.gap 0 = east.succ := Fin.ext (by simp [gap,terminalStart])
  have blockLast : blockInterval.gap (Fin.last blockRays.length) = exit.castSucc :=
    Fin.ext (by change blockStart+blockRays.length = exit.val; rw [blockSize,exitAtBlock])
  have endIn : terminal.ContainsGap layout 0 (blockInterval.gap (Fin.last blockRays.length)) := by
    simpa only [ContainsGap,blockLast,terminalZero] using exitInside
  have marked : 0 < (before ++ [last]).length := by simp
  have tailFit := terminal_run_matches_reversed_floor_block terminal blockInterval layout terminalReads blockReads
    (List.length_pos_of_ne_nil markedEnding) eastKind terminalStart
    (by change blockStart+blockRays.length < east.val; rw [blockSize,← exitAtBlock]; omega)
    enterAt (by change exit.val = blockStart+blockRays.length; rw [blockSize,exitAtBlock]) exitSide
    (enterSide.trans (congrArg (· % 2) terminalStart.symm))
    (blockLast.symm ▸ terminalPhase) terminalInside
    (fun p => blockInside (p.cast (congrArg (·+1) blockSize))) endIn
    (by simpa only [outerEndGap,wallInterval] using exitWalls) entryOutside
  change Arrangable 0 (balance (List.ofFn block.rayAt) - balance ending) ending _ at tailFit
  simpa only [balanced,zero_sub] using tailFit


/-- The ray-exit case of the terminal matching construction. -/
theorem RayProjection.floor_matches_of_far_exit
    {w : List Junction} {first : Bool} {before floorRays : List Ray} {last label : Ray}
    {outer : JunctionInterval w.length (before ++ [last]).length}
    {floor : JunctionInterval w.length floorRays.length}
    {layout : TunnelWallOrder first w.get} {k : Nat} {within : k ≤ floorRays.length}
    (route : outer.RayProjection (floor.takePrefix k within) layout)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (sameStart : outer.start % 2 = floor.start % 2)
    (phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0))
    (exposed : route.StartWallExposedAt 0)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last k) = Fin.last (before ++ [last]).length)
    (floorBefore : floor.start + floorRays.length ≤ outer.start) (floorBalance : balance floorRays = 0)
    {east : Fin w.length} (eastKind : w.get east = .east)
    (outerEnd : outer.start + (before ++ [last]).length = east.val)
    (exit : Fin floorRays.length) (exitAt : exit.val = k)
    (exitSide : (floor.junction exit).val % 2 = east.val % 2)
    (leaves : ¬ outer.ContainsGap layout (Fin.last (before ++ [last]).length) (floor.junction exit).succ)
    (exitInside : InsideTunnel (wallInterval layout.wallRank (floor.junction exit).castSucc)
      (wallInterval layout.wallRank east.succ))
    (terminal : JunctionInterval w.length ([label] : List Ray).length)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (([label] : List Ray).get j).junction)
    (terminalStart : terminal.start = east.val + 1) (opposite : last ≠ label)
    (directionLast : GluingCandidate.goingRight w (terminal.junction 0).val = true)
    (directionFloor : ∀ j, GluingCandidate.goingRight w (floor.junction j).val = false) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-label.turn) [label] block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have position : (floor.junction exit).val = floor.start+k := by simp [junction,exitAt]
  have exitStart : (floor.takePrefix k within).gap (Fin.last k) = (floor.junction exit).castSucc :=
    Fin.ext position.symm
  have held := route.contains (Fin.last k)
  rw [ContainsGap,exitStart,ends] at held
  have ray : (w.get (floor.junction exit)).switchWalls = true := by
    rw [floorReads]
    cases floorRays.get exit <;> rfl
  have apart := disjoint_of_leaving_host layout held leaves (ray_tunnels_disjoint layout ray)
  exact route.floor_matches_of_exterior_end outerReads floorReads sameStart phase exposed starts ends
    floorBefore floorBalance eastKind outerEnd position exitSide
    (layout.wall_outside_of_disjoint_or_enclosing (apart.imp id Or.inl)) exitInside
    terminal terminalReads terminalStart opposite directionLast directionFloor

/-- A balanced floor suffix has a projection from the first through the
last host, ending at an exterior junction before the terminal descent. -/
structure UnmarkedFloorProjection
    {w : List Junction} {first : Bool} {a b : Nat}
    (outer : JunctionInterval w.length a) (floor : JunctionInterval w.length b)
    (layout : TunnelWallOrder first w.get) (finalEast : Fin w.length) where
  count : Nat
  within : count ≤ b
  route : outer.RayProjection (floor.takePrefix count within) layout
  starts : route.host 0 = 0
  finishes : route.host (Fin.last count) = Fin.last a
  exit : Fin w.length
  exitAt : exit.val = floor.start+count
  exitPage : exit.val % 2 = finalEast.val % 2
  exitWalls : ∀ side, (layout.wallRank (side,exit.succ)).val <
      (wallInterval layout.wallRank (outer.gap (Fin.last a))).1 ∨
    (wallInterval layout.wallRank (outer.gap (Fin.last a))).2 <
      (layout.wallRank (side,exit.succ)).val
  finalInside : InsideTunnel (wallInterval layout.wallRank exit.castSucc)
    (wallInterval layout.wallRank finalEast.succ)
  sameStart : outer.start % 2 = floor.start % 2
  phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0)
  exposed : route.StartWallExposedAt 0

open TunnelWallOrder in
theorem exists_unmarked_floor_projection
    {w : List Junction} {first : Bool} {before floorRays : List Ray} {last : Ray}
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (floor : JunctionInterval w.length floorRays.length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1) (floorEnd : floor.start+floorRays.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStart : outer.start = east.val+1)
    (outerEnd : outer.start+(before ++ [last]).length = finalEast.val)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (begins : outer.ContainsGap layout 0 (floor.gap 0)) :
    Nonempty (UnmarkedFloorProjection outer floor layout finalEast) := by
  have aRays (j : Fin (before ++ [last]).length) : (w.get (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases (before ++ [last]).get j <;> rfl
  have bRays (j : Fin floorRays.length) : (w.get (floor.junction j)).switchWalls = true := by
    rw [floorReads]
    cases floorRays.get j <;> rfl
  have even := RayChain.even_length_of_balance floorBalance
  have sameStart : outer.start % 2 = floor.start % 2 := by omega
  have phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (floor.gap 0) := by
    have outerPort : outer.gap 0 = east.succ := Fin.ext (by simpa [gap] using outerStart)
    have floorPort : floor.gap (Fin.last floorRays.length) = west.castSucc := Fin.ext floorEnd
    have corner : east.castSucc = west.succ := Fin.ext adjacent.symm
    have rise : (w.get west).switchWalls = false := by rw [westKind]; rfl
    have fall : (w.get east).switchWalls = false := by rw [eastKind]; rfl
    rw [outerPort,tunnelPhase_succ,fall,Bool.xor_false,corner,tunnelPhase_succ,rise,Bool.xor_false,← floorPort,
      RayProjection.phase_along_ray_run floor bRays (Fin.last floorRays.length)]
    simp [even]
  have marked : 0 < (before ++ [last]).length := by simp
  obtain ⟨k,within,route,head,tail,stops⟩ := exists_forward_projection_to_ray_or_west
    outer floor layout marked aRays bRays westKind eastKind adjacent outerStart floorEnd inside begins
  let t := wallInterval layout.wallRank
  let far := outer.gap (Fin.last (before ++ [last]).length)
  have farGap : far = finalEast.castSucc := Fin.ext outerEnd
  have finalTurn : (w.get finalEast).switchWalls = false := by rw [finalKind]; rfl
  have exitConditions : ∃ exit : Fin w.length, exit.val = floor.start+k ∧ exit.val%2 = finalEast.val%2 ∧
      (BelowTunnel (t exit.succ) (t far) ∨ BelowTunnel (t far) (t exit.succ) ∨
        InsideTunnel (t far) (t exit.succ)) ∧
      InsideTunnel (t exit.castSucc) (t finalEast.succ) := by
    rcases stops with ⟨exit,atExit,page,leaves⟩ | ⟨full,page,encloses⟩
    · let cut := floor.junction exit
      have cutAt : cut.val = floor.start+k := by simp [cut,junction,atExit]
      have cutPage : cut.val%2 = finalEast.val%2 := by simpa only [cut,outerEnd] using page
      have floorGap : (floor.takePrefix k within).gap (Fin.last k) = cut.castSucc := Fin.ext cutAt.symm
      have held := route.contains (Fin.last k)
      rw [ContainsGap,floorGap,tail] at held
      have apart := disjoint_of_leaving_host layout held leaves (ray_tunnels_disjoint layout (bRays exit))
      have distinct : finalEast ≠ cut := by
        intro eq
        have := congrArg Fin.val eq
        omega
      have bands := TunnelForest.turn_ray_regions layout distinct cutPage.symm finalTurn (bRays exit)
      simp only [turnInner,turnOuter,finalKind,ite_true] at bands
      change InsideTunnel (t cut.castSucc) (t far) at held
      change ¬ InsideTunnel (t cut.succ) (t far) at leaves
      rw [farGap] at held leaves
      have nested : InsideTunnel (t cut.castSucc) (t finalEast.succ) := by
        rcases bands with direct | both
        · exact direct.1.resolve_left (fun missing => missing held)
        · exact (leaves both.2.1).elim
      exact ⟨cut,cutAt,cutPage,apart.imp id Or.inl,nested⟩
    · have westAt : west.val = floor.start+k := by rw [full,floorEnd]
      have westPage : west.val%2 = finalEast.val%2 := by simpa only [outerEnd] using page
      have floorGap : (floor.takePrefix k within).gap (Fin.last k) = west.castSucc := Fin.ext westAt.symm
      have held := route.contains (Fin.last k)
      rw [ContainsGap,floorGap,tail] at held
      have distinct : west ≠ finalEast := by
        intro eq
        have := congrArg Fin.val eq
        omega
      have westTurn : (w.get west).switchWalls = false := by rw [westKind]; rfl
      have nested := layout.same_side_turns_force_inside distinct westPage westTurn finalTurn
      simp only [turnOuter,turnInner,westKind,finalKind,show Junction.west ≠ Junction.east by decide,
        ite_true,ite_false] at nested
      rw [← farGap] at nested
      exact ⟨west,westAt,westPage,Or.inr (Or.inr encloses),nested encloses held⟩
  obtain ⟨exit,exitAt,page,apart,exitInside⟩ := exitConditions
  have exposed : route.StartWallExposedAt 0 := by
    intro j parity _ _ b
    let run := floor.takePrefix k within
    have inPrefix (p : Fin (k+1)) : InsideTunnel (wallInterval layout.wallRank (run.gap p))
        (wallInterval layout.wallRank east.castSucc) := inside (p.castLE (Nat.succ_le_succ within))
    exact start_wall_clear_of_external_entry run layout starts east.castSucc j parity
      (inPrefix j.castSucc) (inPrefix j.succ) outside b
  exact ⟨⟨k,within,route,head,tail,exit,exitAt,page,
    (layout.wall_outside_of_disjoint_or_enclosing apart),exitInside,sameStart,phase,exposed⟩⟩

open TunnelWallOrder in
/-- A balanced floor suffix under an unmarked ascent supplies both matches
when the terminal descent stays in the final host. The floor projection
can end at a ray exit or at the enclosing west turn. -/
theorem terminal_floor_matches_of_unmarked_ascent_of_confined_terminal
    {w : List Junction} {first : Bool} {before floorRays ending : List Ray} {last : Ray}
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (floor : JunctionInterval w.length floorRays.length)
    (terminal : JunctionInterval w.length ending.length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1) (floorEnd : floor.start+floorRays.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStart : outer.start = east.val+1)
    (outerEnd : outer.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1) (markedEnding : ending ≠ [])
    (terminalInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank finalEast.castSucc))
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (begins : outer.ContainsGap layout 0 (floor.gap 0)) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-balance ending) ending block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have aRays (j : Fin (before ++ [last]).length) : (w.get (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases (before ++ [last]).get j <;> rfl
  have bRays (j : Fin floorRays.length) : (w.get (floor.junction j)).switchWalls = true := by
    rw [floorReads]
    cases floorRays.get j <;> rfl
  obtain ⟨⟨k,within,route,head,tail,exit,exitAt,page,exitWalls,exitInside,sameStart,phase,exposed⟩⟩ :=
    exists_unmarked_floor_projection outer floor layout outerReads floorReads floorBalance
      westKind eastKind finalKind starts floorEnd adjacent outerStart outerEnd inside outside begins
  have farGap : outer.gap (Fin.last (before ++ [last]).length) = finalEast.castSucc := Fin.ext outerEnd
  have finalTurn : (w.get finalEast).switchWalls = false := by rw [finalKind]; rfl
  have terminalPhase : tunnelPhase first w.get exit.castSucc = tunnelPhase first w.get (terminal.gap 0) := by
    have exitGap : floor.gap ⟨k,by omega⟩ = exit.castSucc := Fin.ext exitAt.symm
    have terminalZero : terminal.gap 0 = finalEast.succ := Fin.ext (by simp [gap,terminalStart])
    have parity : k % 2 = (before ++ [last]).length % 2 := by omega
    rw [← exitGap,RayProjection.phase_along_ray_run floor bRays,
      terminalZero,tunnelPhase_succ,finalTurn,Bool.xor_false,← farGap,
      RayProjection.phase_along_ray_run outer aRays (Fin.last (before ++ [last]).length),phase]
    simp only [Fin.val_last,parity]
  exact route.floor_matches_of_exterior_end_of_confined_terminal outerReads floorReads sameStart phase exposed head tail
    (by omega) floorBalance finalKind outerEnd exitAt page
    exitWalls exitInside
    terminal terminalReads terminalStart markedEnding terminalInside terminalPhase

theorem terminal_floor_matches_of_unmarked_ascent_of_no_initial_match
    {w : List Junction} {first : Bool} {before floorRays ending : List Ray} {last : Ray}
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (floor : JunctionInterval w.length floorRays.length)
    (terminal : JunctionInterval w.length ending.length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1) (floorEnd : floor.start+floorRays.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStart : outer.start = east.val+1)
    (outerEnd : outer.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1) (markedEnding : ending ≠ [])
    (unmatched : ¬ ∃ v, Arrangable 0 v [last] ending)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (begins : outer.ContainsGap layout 0 (floor.gap 0)) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-balance ending) ending block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have hostGap : outer.gap (Fin.last (before ++ [last]).length) = finalEast.castSucc := Fin.ext outerEnd
  have terminalInside (p : Fin (ending.length+1)) : InsideTunnel
      (wallInterval layout.wallRank (terminal.gap p)) (wallInterval layout.wallRank finalEast.castSucc) := by
    have held := terminal_descent_stays_in_last_host_of_no_initial_match before ending unmatched outer terminal layout
      outerReads terminalReads finalKind outerEnd terminalStart p
    rwa [ContainsGap,hostGap] at held
  exact terminal_floor_matches_of_unmarked_ascent_of_confined_terminal outer floor terminal layout
    outerReads floorReads terminalReads floorBalance westKind eastKind finalKind starts floorEnd adjacent
    outerStart outerEnd terminalStart markedEnding terminalInside inside outside begins

theorem terminal_floor_matches_of_unmarked_ascent_and_absent_label
    {w : List Junction} {first : Bool} {before floorRays ending : List Ray} {last : Ray}
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (floor : JunctionInterval w.length floorRays.length)
    (terminal : JunctionInterval w.length ending.length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1) (floorEnd : floor.start+floorRays.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStart : outer.start = east.val+1)
    (outerEnd : outer.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1) (markedEnding : ending ≠ []) (absent : last ∉ ending)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (begins : outer.ContainsGap layout 0 (floor.gap 0))
    :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-balance ending) ending block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 :=
  terminal_floor_matches_of_unmarked_ascent_of_no_initial_match outer floor terminal layout
    outerReads floorReads terminalReads floorBalance westKind eastKind finalKind starts floorEnd adjacent
    outerStart outerEnd terminalStart markedEnding (no_initial_ray_match_of_absent absent) inside outside begins

/-- The terminal match specializes to a single ray of the opposite label. -/
theorem terminal_floor_matches_of_unmarked_ascent
    {w : List Junction} {first : Bool} {before floorRays : List Ray} {last label : Ray}
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (floor : JunctionInterval w.length floorRays.length)
    (terminal : JunctionInterval w.length ([label] : List Ray).length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = ((before ++ [last]).get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (([label] : List Ray).get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry west east finalEast : Fin w.length}
    (westKind : w.get west = .west) (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1) (floorEnd : floor.start+floorRays.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStart : outer.start = east.val+1)
    (outerEnd : outer.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1) (opposite : last ≠ label)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (begins : outer.ContainsGap layout 0 (floor.gap 0))
    (_directionLast : GluingCandidate.goingRight w (terminal.junction 0).val = true)
    (_directionFloor : ∀ j, GluingCandidate.goingRight w (floor.junction j).val = false) :
    ∃ under block beyond, floorRays = under ++ block ++ beyond ∧
      Arrangable 0 0 (before ++ [last]) under ∧ balance block = 0 ∧
      Arrangable 0 (-label.turn) [label] block.reverse ∧ balance ((before ++ [last]) ++ beyond) = 0 := by
  have extracted := terminal_floor_matches_of_unmarked_ascent_and_absent_label outer floor terminal layout
    outerReads floorReads terminalReads floorBalance westKind eastKind finalKind starts floorEnd adjacent
    outerStart outerEnd terminalStart (by simp) (fun mem => opposite (List.mem_singleton.mp mem))
    inside outside begins
  simpa only [balance,List.foldr,Int.add_zero] using extracted

end MapFolding.JunctionInterval
