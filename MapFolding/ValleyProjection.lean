import MapFolding.CyclicWallParity
import MapFolding.TurnForest
import MapFolding.WordIntervalOrders

/-! Follow a wall path through the tunnel interiors of a ray run.
An interior tunnel has an incident ray on either folded side. -/

namespace MapFolding.JunctionInterval

open StackAssembly TunnelWallOrder

variable {n length : Nat} (interval : JunctionInterval n length)

/-- Two consecutive subword columns separated by a cut on a specified
folded side of the original word. -/
def AdjacentOnSide (side : Nat) (p q : Fin (length+1)) : Prop :=
  ∃ k : Fin length, (interval.junction k).val % 2 = side ∧
    ((p = k.castSucc ∧ q = k.succ) ∨ (p = k.succ ∧ q = k.castSucc))

theorem AdjacentOnSide.symm {side : Nat} {p q : Fin (length+1)}
    (near : interval.AdjacentOnSide side p q) : interval.AdjacentOnSide side q p := by
  obtain ⟨k, parity, slots⟩ := near
  exact ⟨k, parity, (slots.imp And.symm And.symm).symm⟩

/-- Each side occurs at an interior column of a ray run. -/
theorem exists_adjacent_on_side_of_interior {side : Nat} (sideBit : side < 2)
    {p : Fin (length+1)} (after : 0 < p.val) (before : p.val < length) :
    ∃ q, interval.AdjacentOnSide side p q := by
  let l : Fin length := ⟨p.val-1, by omega⟩
  let r : Fin length := ⟨p.val, before⟩
  have atLeft : l.succ = p := Fin.ext (by change p.val-1+1 = p.val; omega)
  have atRight : r.castSucc = p := Fin.ext rfl
  by_cases h : (interval.junction l).val % 2 = side
  · exact ⟨l.castSucc, l, h, Or.inr ⟨atLeft.symm, rfl⟩⟩
  · have rSide : (interval.junction r).val % 2 = side := by
      change (interval.start+(p.val-1)) % 2 ≠ side at h
      change (interval.start+p.val) % 2 = side
      omega
    exact ⟨r.succ, r, rSide, Or.inl ⟨atRight.symm, rfl⟩⟩

/-- A step on the side of an incident outer ray stays in the current
tunnel or moves into the tunnel at the other end of that outer ray. -/
theorem follows_ray_on_side {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (rays : ∀ k : Fin length, (word (interval.junction k)).switchWalls = true)
    (j : Fin n) (different : ∀ k : Fin length, interval.junction k ≠ j)
    (p q : Fin (length+1)) (neighbor : interval.AdjacentOnSide (j.val % 2) p q) (reverse : Bool)
    (held : InsideTunnel
      (wallInterval layout.wallRank (if reverse then j.succ else j.castSucc))
      (wallInterval layout.wallRank (interval.gap p))) :
    InsideTunnel (wallInterval layout.wallRank (if reverse then j.castSucc else j.succ))
      (wallInterval layout.wallRank (interval.gap p)) ∨
    InsideTunnel (wallInterval layout.wallRank (if reverse then j.castSucc else j.succ))
      (wallInterval layout.wallRank (interval.gap q)) := by
  obtain ⟨k, side, slots⟩ := neighbor
  have across := ray_interiors_iff_of_noncrossing (different k) side (rays k)
    layout.ordered layout.laminar (layout.step (interval.junction k))
    (layout.links _ _ (different k) side)
  rcases slots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [interval.gap_castSucc, interval.gap_succ] at held ⊢
    cases reverse
    · exact across.mp (Or.inl held)
    · exact across.mpr (Or.inl held)
  · simp only [interval.gap_castSucc, interval.gap_succ] at held ⊢
    cases reverse
    · exact (across.mp (Or.inr held)).symm
    · exact (across.mpr (Or.inr held)).symm

/-- A path currently in an interior tunnel of the ray run can be
followed across its next cut in either traversal direction. -/
theorem follows_ray_of_interior {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (rays : ∀ k : Fin length, (word (interval.junction k)).switchWalls = true)
    (j : Fin n) (different : ∀ k : Fin length, interval.junction k ≠ j)
    {p : Fin (length+1)} (after : 0 < p.val) (before : p.val < length) (reverse : Bool)
    (held : InsideTunnel
      (wallInterval layout.wallRank (if reverse then j.succ else j.castSucc))
      (wallInterval layout.wallRank (interval.gap p))) :
    ∃ q : Fin (length+1), (q = p ∨ interval.AdjacentOnSide (j.val % 2) p q) ∧
      InsideTunnel (wallInterval layout.wallRank (if reverse then j.castSucc else j.succ))
        (wallInterval layout.wallRank (interval.gap q)) := by
  obtain ⟨q, neighbor⟩ := interval.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide)) after before
  rcases interval.follows_ray_on_side layout rays j different p q neighbor reverse held with stays | crosses
  · exact ⟨p, Or.inl rfl, stays⟩
  · exact ⟨q, Or.inr neighbor, crosses⟩

/-- The folded side at an outer column determines at most one neighbor. -/
theorem AdjacentOnSide.unique {side : Nat} {p q r : Fin (length+1)}
    (first : interval.AdjacentOnSide side p q) (second : interval.AdjacentOnSide side p r) :
    q = r := by
  obtain ⟨i, iSide, slotsI⟩ := first
  obtain ⟨j, jSide, slotsJ⟩ := second
  have sameSide : (interval.start+i.val)%2 = (interval.start+j.val)%2 := iSide.trans jSide.symm
  rcases slotsI with ⟨pi, qi⟩ | ⟨pi, qi⟩ <;> rcases slotsJ with ⟨pj, rj⟩ | ⟨pj, rj⟩
  all_goals
    have same := congrArg Fin.val (pi.symm.trans pj)
    simp only [Fin.val_castSucc, Fin.val_succ] at same
    have equal : i = j := Fin.ext (by omega)
    simp_all

theorem AdjacentOnSide.disjoint {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (rays : ∀ k : Fin length, (word (interval.junction k)).switchWalls = true)
    {side : Nat} {p q : Fin (length+1)} (neighbor : interval.AdjacentOnSide side p q) :
    let a := wallInterval layout.wallRank (interval.gap p)
    let b := wallInterval layout.wallRank (interval.gap q)
    BelowTunnel a b ∨ BelowTunnel b a := by
  obtain ⟨i, _, slots⟩ := neighbor
  have step := layout.step (interval.junction i)
  have ray := rays i
  have separated :
      BelowTunnel (wallInterval layout.wallRank (interval.gap i.castSucc))
        (wallInterval layout.wallRank (interval.gap i.succ)) ∨
      BelowTunnel (wallInterval layout.wallRank (interval.gap i.succ))
        (wallInterval layout.wallRank (interval.gap i.castSucc)) := by
    rw [interval.gap_castSucc, interval.gap_succ]
    generalize word (interval.junction i) = label at ray step
    cases label <;> cases phase : tunnelPhase first word (interval.junction i).castSucc <;>
      simp only [Junction.switchWalls, Bool.false_eq_true] at ray <;>
      simp only [phase, TunnelStep, ↓reduceIte] at step <;>
      first | exact Or.inl step | exact Or.inr step
  rcases slots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact separated
  · exact separated.symm

/-- A projection either remains in its current tunnel or follows the
incident outer ray on the same folded side. Both options have a unique
destination, because the two possible host tunnels are disjoint. -/
theorem follows_ray_unique {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (rays : ∀ k : Fin length, (word (interval.junction k)).switchWalls = true)
    {side : Nat} {current p q : Fin (length+1)} {next : Fin (n+1)}
    (fromP : p = current ∨ interval.AdjacentOnSide side current p)
    (fromQ : q = current ∨ interval.AdjacentOnSide side current q)
    (insideP : InsideTunnel (wallInterval layout.wallRank next)
      (wallInterval layout.wallRank (interval.gap p)))
    (insideQ : InsideTunnel (wallInterval layout.wallRank next)
      (wallInterval layout.wallRank (interval.gap q))) :
    p = q := by
  have impossible {a b : Fin (length+1)} (neighbor : interval.AdjacentOnSide side a b)
      (insideA : InsideTunnel (wallInterval layout.wallRank next)
        (wallInterval layout.wallRank (interval.gap a)))
      (insideB : InsideTunnel (wallInterval layout.wallRank next)
        (wallInterval layout.wallRank (interval.gap b))) : False := by
    have ordered := layout.ordered next
    have apart := AdjacentOnSide.disjoint interval layout rays neighbor
    change (wallInterval layout.wallRank next).1 < (wallInterval layout.wallRank next).2 at ordered
    simp only [BelowTunnel, InsideTunnel] at apart insideA insideB
    rcases apart with lower | higher <;> omega
  rcases fromP with rfl | nearP <;> rcases fromQ with rfl | nearQ
  · rfl
  · exact (impossible nearQ insideP insideQ).elim
  · exact (impossible nearP insideQ insideP).elim
  · exact AdjacentOnSide.unique interval nearP nearQ

/-- One column of a ray run contains another tunnel in a layer order. -/
def ContainsGap {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (host : Fin (length+1)) (inner : Fin (n+1)) : Prop :=
  InsideTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank (interval.gap host))

/-- When a middle ray can be followed in two outer runs, the relative
containment of its two host tunnels stays the same. -/
theorem preserves_host_nesting {otherLength : Nat} (other : JunctionInterval n otherLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (outerRays : ∀ k : Fin length, (word (interval.junction k)).switchWalls = true)
    (otherRays : ∀ k : Fin otherLength, (word (other.junction k)).switchWalls = true)
    (differentCuts : ∀ (j : Fin length) (k : Fin otherLength), interval.junction j ≠ other.junction k)
    (differentGaps : ∀ (p : Fin (length+1)) (q : Fin (otherLength+1)), interval.gap p ≠ other.gap q)
    {a b : Fin (length+1)} {c d : Fin (otherLength+1)} {side : Nat} {next : Fin (n+1)}
    (innerMove : b = a ∨ interval.AdjacentOnSide side a b)
    (outerMove : d = c ∨ other.AdjacentOnSide side c d)
    (nested : other.ContainsGap layout c (interval.gap a))
    (innerNext : interval.ContainsGap layout b next) (outerNext : other.ContainsGap layout d next) :
    other.ContainsGap layout d (interval.gap b) := by
  let rank := wallInterval layout.wallRank
  have separated {p q : Fin (n+1)} (apart : BelowTunnel (rank p) (rank q) ∨ BelowTunnel (rank q) (rank p))
      {r : Fin (n+1)} (inP : InsideTunnel (rank r) (rank p)) (inQ : InsideTunnel (rank r) (rank q)) : False := by
    have ordered : (rank r).1 < (rank r).2 := layout.ordered r
    simp only [InsideTunnel, BelowTunnel] at apart inP inQ
    rcases apart with low | high <;> omega
  have inside_trans {p q r : Fin (n+1)}
      (pq : InsideTunnel (rank p) (rank q)) (qr : InsideTunnel (rank q) (rank r)) :
      InsideTunnel (rank p) (rank r) :=
    ⟨qr.1.trans pq.1, pq.2.trans qr.2⟩
  have nextInB : InsideTunnel (rank next) (rank (interval.gap b)) := innerNext
  have nextInD : InsideTunnel (rank next) (rank (other.gap d)) := outerNext
  have aInC : InsideTunnel (rank (interval.gap a)) (rank (other.gap c)) := nested
  rcases outerMove with rfl | movesOutside
  · rcases innerMove with rfl | movesInside
    · exact aInC
    have ordered : (rank next).1 < (rank next).2 := layout.ordered next
    have choices := LaminarTunnels.containers_comparable (layout.laminar (differentGaps b d))
      ordered.le nextInB nextInD
    refine choices.resolve_right fun contains => ?_
    have aInB := inside_trans aInC contains
    have apart := AdjacentOnSide.disjoint interval layout outerRays movesInside
    have well : (rank (interval.gap a)).1 < (rank (interval.gap a)).2 := layout.ordered _
    simp only [InsideTunnel, BelowTunnel, rank] at aInB apart well
    rcases apart with low | high <;> omega
  · have apart := AdjacentOnSide.disjoint other layout otherRays movesOutside
    rcases innerMove with rfl | movesInside
    · exact (separated apart (inside_trans nextInB aInC) nextInD).elim
    obtain ⟨j, page, slots⟩ := movesInside
    have follow (reverse : Bool)
        (source : (if reverse then (interval.junction j).succ else (interval.junction j).castSucc) =
          interval.gap a)
        (target : (if reverse then (interval.junction j).castSucc else (interval.junction j).succ) =
          interval.gap b) : other.ContainsGap layout d (interval.gap b) := by
      have step := other.follows_ray_on_side layout otherRays (interval.junction j)
        (fun k => (differentCuts j k).symm) c d (page ▸ movesOutside) reverse
        (by rw [source]; exact aInC)
      rw [target] at step
      exact step.resolve_left fun stillInC => separated apart (inside_trans nextInB stillInC) nextInD
    rcases slots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact follow false (interval.gap_castSucc j).symm (interval.gap_succ j).symm
    · exact follow true (interval.gap_succ j).symm (interval.gap_castSucc j).symm

/-- The host tunnels of the consecutive gaps in a projected run. -/
structure RayProjection {middleLength : Nat} (middle : JunctionInterval n middleLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word) where
  host : Fin (middleLength+1) → Fin (length+1)
  contains : ∀ p, interval.ContainsGap layout (host p) (middle.gap p)
  follows : ∀ j : Fin middleLength,
    host j.succ = host j.castSucc ∨
      interval.AdjacentOnSide ((middle.junction j).val%2) (host j.castSucc) (host j.succ)

/-- Place a run in a larger word using the position of its containing subword. -/
def shiftedInto {size : Nat} (interval : JunctionInterval n length)
    (subword : JunctionInterval size n) : JunctionInterval size length :=
  ⟨subword.start + interval.start, by have := subword.fits; have := interval.fits; omega⟩

@[simp] theorem shiftedInto_gap {size : Nat} (interval : JunctionInterval n length)
    (subword : JunctionInterval size n) (p : Fin (length + 1)) :
    (interval.shiftedInto subword).gap p = subword.gap (interval.gap p) :=
  Fin.ext (Nat.add_assoc _ _ _)

/-- Pull a projection back from an extension that preserves the relative
order of the walls of its original subword. -/
def RayProjection.of_shift {size middleLength : Nat}
    {middle : JunctionInterval n middleLength}
    {first newFirst : Bool} {labels : Fin n → Junction} {newLabels : Fin size → Junction}
    {layout : TunnelWallOrder first labels} {extended : TunnelWallOrder newFirst newLabels}
    (subword : JunctionInterval size n)
    (compares : ∀ p q : Wall n, (extended.wallRank (subword.wall p)).val <
      (extended.wallRank (subword.wall q)).val ↔ (layout.wallRank p).val < (layout.wallRank q).val)
    (route : (interval.shiftedInto subword).RayProjection (middle.shiftedInto subword) extended) :
    interval.RayProjection middle layout where
  host := route.host
  contains p := by
    have held := route.contains p
    simp only [ContainsGap, InsideTunnel, shiftedInto_gap, wallInterval] at held ⊢
    exact ⟨(compares (false, interval.gap (route.host p)) (false, middle.gap p)).mp held.1,
      (compares (true, middle.gap p) (true, interval.gap (route.host p))).mp held.2⟩
  follows j := by
    rcases route.follows j with same | ⟨k, side, slots⟩
    · exact Or.inl same
    refine Or.inr ⟨k, ?_, slots⟩
    change (subword.start + interval.start + k.val) % 2 =
      (subword.start + middle.start + j.val) % 2 at side
    change (interval.start + k.val) % 2 = (middle.start + j.val) % 2
    omega

/-- Extend a projection to its original runs' positions in a larger
stack whose wall comparisons on the original subword agree. -/
def RayProjection.to_shift {size middleLength : Nat}
    {middle : JunctionInterval n middleLength}
    {first newFirst : Bool} {labels : Fin n → Junction} {newLabels : Fin size → Junction}
    {layout : TunnelWallOrder first labels} {extended : TunnelWallOrder newFirst newLabels}
    (subword : JunctionInterval size n)
    (compares : ∀ p q : Wall n, (extended.wallRank (subword.wall p)).val <
      (extended.wallRank (subword.wall q)).val ↔ (layout.wallRank p).val < (layout.wallRank q).val)
    (route : interval.RayProjection middle layout) :
    (interval.shiftedInto subword).RayProjection (middle.shiftedInto subword) extended where
  host := route.host
  contains p := by
    have held := route.contains p
    simp only [ContainsGap, InsideTunnel, shiftedInto_gap, wallInterval] at held ⊢
    exact ⟨(compares (false, interval.gap (route.host p)) (false, middle.gap p)).mpr held.1,
      (compares (true, middle.gap p) (true, interval.gap (route.host p))).mpr held.2⟩
  follows j := by
    rcases route.follows j with same | ⟨k, side, slots⟩
    · exact Or.inl same
    refine Or.inr ⟨k, ?_, slots⟩
    change (interval.start + k.val) % 2 = (middle.start + j.val) % 2 at side
    change (subword.start + interval.start + k.val) % 2 =
      (subword.start + middle.start + j.val) % 2
    omega

namespace RayProjection

variable {interval} {middleLength otherLength : Nat} {middle : JunctionInterval n middleLength}
  {other : JunctionInterval n otherLength}
  {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}

/-- At an east turn, a host incident to a ray on the same folded side
contains the outside of the turn as well as its inside. -/
theorem hosts_east_outer_of_incidence (route : interval.RayProjection middle layout)
    (rays : ∀ j, (word (interval.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east) (middleStart : middle.start = east.val + 1)
    (different : ∀ j, interval.junction j ≠ east)
    (neighbor : ∃ q, interval.AdjacentOnSide (east.val % 2) (route.host 0) q) :
    interval.ContainsGap layout (route.host 0) east.castSucc := by
  obtain ⟨_, j, side, slots⟩ := neighbor
  have incident : interval.gap (route.host 0) = (interval.junction j).castSucc ∨
      interval.gap (route.host 0) = (interval.junction j).succ := by
    rcases slots with ⟨atHost, _⟩ | ⟨atHost, _⟩
    · exact Or.inl (atHost ▸ interval.gap_castSucc j)
    · exact Or.inr (atHost ▸ interval.gap_succ j)
  have inner : middle.gap 0 = east.succ := Fin.ext (by simpa only [gap, Fin.val_zero, Nat.add_zero, Fin.val_succ] using middleStart)
  have turn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have covers := route.contains 0
  rw [inner] at covers
  have force := layout.same_side_ray_turn_force_inside (different j) side (rays j) turn incident
  simp only [turnInner, turnOuter, eastKind, ↓reduceIte] at force
  exact force covers

/-- Two nested projections cannot change the outer host while the inner
host stays fixed. -/
theorem outer_stays_of_inner_stays (low : interval.RayProjection middle layout)
    (high : other.RayProjection middle layout)
    (outerRays : ∀ j, (word (other.junction j)).switchWalls = true)
    {j : Fin middleLength}
    (before : other.ContainsGap layout (high.host j.castSucc) (interval.gap (low.host j.castSucc)))
    (after : other.ContainsGap layout (high.host j.succ) (interval.gap (low.host j.succ)))
    (stays : low.host j.succ = low.host j.castSucc) :
    high.host j.succ = high.host j.castSucc := by
  rw [stays] at after
  exact other.follows_ray_unique layout outerRays (high.follows j) (Or.inl rfl) after before

/-- The entire projection is determined by its first host. -/
theorem host_eq_of_start (a b : interval.RayProjection middle layout)
    (rays : ∀ j : Fin length, (word (interval.junction j)).switchWalls = true)
    (start : a.host 0 = b.host 0) (p : Fin (middleLength+1)) : a.host p = b.host p := by
  induction p using Fin.induction with
  | zero => exact start
  | succ j same =>
    exact interval.follows_ray_unique layout rays (a.follows j) (same.symm ▸ b.follows j)
      (a.contains j.succ) (b.contains j.succ)

/-- Two projections retain their initial containment order throughout
the middle run. -/
theorem nesting_of_start (a : interval.RayProjection middle layout) (b : other.RayProjection middle layout)
    (aRays : ∀ j : Fin length, (word (interval.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin otherLength, (word (other.junction j)).switchWalls = true)
    (cuts : ∀ (j : Fin length) (k : Fin otherLength), interval.junction j ≠ other.junction k)
    (gaps : ∀ (p : Fin (length+1)) (q : Fin (otherLength+1)), interval.gap p ≠ other.gap q)
    (nested : other.ContainsGap layout (b.host 0) (interval.gap (a.host 0))) (p : Fin (middleLength+1)) :
    other.ContainsGap layout (b.host p) (interval.gap (a.host p)) := by
  induction p using Fin.induction with
  | zero => exact nested
  | succ j ih =>
    exact interval.preserves_host_nesting other layout aRays bRays cuts gaps
      (a.follows j) (b.follows j) ih (a.contains j.succ) (b.contains j.succ)

end RayProjection

end MapFolding.JunctionInterval

namespace MapFolding.TunnelWallOrder

open StackAssembly TunnelInsertion

theorem same_side_link_between {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {j k : Fin n} (different : j ≠ k)
    (side : j.val%2 = k.val%2) (a b : Bool) :
    let left := link word j a
    let right := link word k b
    BetweenWalls (layout.wallRank left.1).val (layout.wallRank left.2).val (layout.wallRank right.1).val ↔
      BetweenWalls (layout.wallRank left.1).val (layout.wallRank left.2).val (layout.wallRank right.2).val := by
  have split (p q : Bool) : (j.val + p.toNat) ≠ (k.val + q.toNat) := by
    have ne := Fin.val_injective.ne different
    cases p <;> cases q <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have wallNe {x y : Wall n} (h : x.2.val ≠ y.2.val) :
      (layout.wallRank x).val ≠ (layout.wallRank y).val :=
    fun eq => h (congrArg (fun p : Wall n => p.2.val) (layout.distinct (Fin.ext eq)))
  exact (not_alternates_iff_between_walls (wallNe (split false false)) (wallNe (split false true))
    (wallNe (split true false)) (wallNe (split true true))).mp (layout.links j k different side a b)

private theorem wall_between_iff_inside {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {p q : Fin (n+1)} (different : p ≠ q) (a : Bool) :
    BetweenWalls (layout.wallRank (false,q)).val (layout.wallRank (true,q)).val (layout.wallRank (a,p)).val ↔
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) := by
  have pWell := layout.ordered p
  have qWell := layout.ordered q
  rcases layout.laminar different with low | high | inside | around <;> cases a <;>
    simp only [BetweenWalls, InsideTunnel, BelowTunnel, wallInterval] at * <;> omega

theorem valley_end_links_clear {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {east west j : Fin n}
    (eastKind : word east = .east) (westKind : word west = .west)
    (eastBefore : east < j) (westAfter : j < west)
    (eastSide : east.val%2 = j.val%2) (westSide : west.val%2 = j.val%2)
    (rises : InsideTunnel (wallInterval layout.wallRank east.castSucc) (wallInterval layout.wallRank west.succ))
    (startIn : InsideTunnel (wallInterval layout.wallRank east.succ) (wallInterval layout.wallRank east.castSucc))
    (nested : InsideTunnel (wallInterval layout.wallRank west.castSucc) (wallInterval layout.wallRank east.succ))
    (sameBand : InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank east.castSucc) ↔
      InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank east.castSucc))
    (a b : Bool) :
    ¬ Alternates (layout.wallRank (a,east.succ)).val (layout.wallRank (a,west.castSucc)).val
      (layout.wallRank (link word j b).1).val (layout.wallRank (link word j b).2).val := by
  let e := link word j b
  let rank := fun (p : Wall n) => (layout.wallRank p).val
  have afterE : east.val + 1 < j.val := by change east.val < j.val at eastBefore; omega
  have beforeW : j.val + 1 < west.val := by change j.val < west.val at westAfter; omega
  have different {x y : Wall n} (h : x.2.val ≠ y.2.val) : rank x ≠ rank y :=
    fun eq => h (congrArg (fun p : Wall n => p.2.val) (layout.distinct (Fin.ext eq)))
  have distinctStart : j.castSucc ≠ east.castSucc := fun eq => eastBefore.ne (Fin.ext (congrArg Fin.val eq).symm)
  have distinctEnd : j.succ ≠ east.castSucc := by
    intro eq
    have values := congrArg Fin.val eq
    change j.val+1 = east.val at values
    omega
  have left := layout.same_side_link_between eastBefore.ne eastSide a b
  have right := layout.same_side_link_between westAfter.ne.symm westSide a b
  have band :
      BetweenWalls (rank (false,east.castSucc)) (rank (true,east.castSucc)) (rank e.1) ↔
      BetweenWalls (rank (false,east.castSucc)) (rank (true,east.castSucc)) (rank e.2) :=
    (layout.wall_between_iff_inside distinctStart b).trans
      (sameBand.trans (layout.wall_between_iff_inside distinctEnd (b ^^ (word j).switchWalls)).symm)
  have well := layout.ordered west.castSucc
  change rank (false,west.castSucc) < rank (true,west.castSucc) at well
  have beginLeft : rank (a,east.succ) ≠ rank e.1 := different (by change east.val+1 ≠ j.val; omega)
  have beginRight : rank (a,east.succ) ≠ rank e.2 := different (by change east.val+1 ≠ j.val+1; omega)
  refine (not_alternates_iff_between_walls beginLeft beginRight
    (different (by change west.val ≠ j.val; omega))
    (different (by change west.val ≠ j.val+1; omega))).mpr ?_
  change BetweenWalls (rank (a,east.castSucc)) (rank (a ^^ (word east).switchWalls,east.succ)) (rank e.1) ↔
    BetweenWalls (rank (a,east.castSucc)) (rank (a ^^ (word east).switchWalls,east.succ)) (rank e.2) at left
  change BetweenWalls (rank (a,west.castSucc)) (rank (a ^^ (word west).switchWalls,west.succ)) (rank e.1) ↔
    BetweenWalls (rank (a,west.castSucc)) (rank (a ^^ (word west).switchWalls,west.succ)) (rank e.2) at right
  simp only [eastKind, westKind, Junction.switchWalls, Bool.xor_false] at left right
  change rank (false,west.succ) < rank (false,east.castSucc) ∧
    rank (true,east.castSucc) < rank (true,west.succ) at rises
  change rank (false,east.castSucc) < rank (false,east.succ) ∧
    rank (true,east.succ) < rank (true,east.castSucc) at startIn
  change rank (false,east.succ) < rank (false,west.castSucc) ∧
    rank (true,west.castSucc) < rank (true,east.succ) at nested
  cases a <;> simp only [BetweenWalls] at left right band ⊢ <;> omega

/-- If two valley turns are on the same folded side and the east outer
tunnel lies between the two tunnels of the west turn, some middle ray on
that side crosses the boundary of the east outer tunnel. Otherwise the
two end tunnels of the odd middle run can be joined without crossing,
which would close an odd ray run with one turn. -/
theorem valley_exists_boundary_crossing_on_turn_side {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {east west : Fin n}
    (before : east < west) (side : east.val%2 = west.val%2)
    (eastKind : word east = .east) (westKind : word west = .west)
    (rays : ∀ j : Fin n, east < j → j < west → (word j).switchWalls = true)
    (rises : InsideTunnel (wallInterval layout.wallRank east.castSucc) (wallInterval layout.wallRank west.succ))
    (finishHeld : InsideTunnel (wallInterval layout.wallRank west.castSucc) (wallInterval layout.wallRank east.castSucc)) :
    ∃ j : Fin n, east < j ∧ j < west ∧ j.val%2 = east.val%2 ∧
      ¬ (InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank east.castSucc) ↔
        InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank east.castSucc)) := by
  by_contra noCross
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have westTurn : (word west).switchWalls = false := by rw [westKind]; rfl
  have startIn : InsideTunnel (wallInterval layout.wallRank east.succ) (wallInterval layout.wallRank east.castSucc) := by
    simpa only [turnInner, turnOuter, eastKind, ↓reduceIte] using layout.turn_inner_inside east eastTurn
  have nested : InsideTunnel (wallInterval layout.wallRank west.castSucc) (wallInterval layout.wallRank east.succ) := by
    have notEast : Junction.west ≠ .east := by decide
    have force := layout.same_side_turns_force_inside before.ne.symm side.symm westTurn eastTurn
    simp only [turnInner, turnOuter, eastKind, westKind, notEast, ↓reduceIte] at force
    exact force rises finishHeld
  let m := west.val - (east.val+1)
  have lastAt : east.val+1+m = west.val := by change east.val < west.val at before; unfold m; omega
  have odd : m%2=1 := by omega
  let middle : JunctionInterval n m := ⟨east.val+1, by rw [lastAt]; exact west.isLt.le⟩
  let order := middle.restrictPartialWallOrder (PartialWallOrder.restrict layout middle.columns)
  have firstGap : middle.gap 0 = east.succ := rfl
  have lastGap : middle.gap (Fin.last m) = west.castSucc := Fin.ext lastAt
  have reads (j : Fin m) : east < middle.junction j ∧ middle.junction j < west := by
    have bound := j.isLt
    change east.val < east.val+1+j.val ∧ east.val+1+j.val < west.val
    omega
  apply order.not_nested_ends_of_odd_closed_ray_run (fun j => rays _ (reads j).1 (reads j).2) odd _ (Or.inl ?_)
  · intro j page a b
    let k := middle.junction j
    have onSide : east.val % 2 = k.val % 2 := by change _ = (east.val+1+j.val)%2; omega
    have same : InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank east.castSucc) ↔
        InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank east.castSucc) := by
      by_contra different
      exact noCross ⟨k, (reads j).1, (reads j).2, onSide.symm, different⟩
    have clear := layout.valley_end_links_clear eastKind westKind (reads j).1 (reads j).2 onSide
      (side.symm.trans onSide) rises startIn nested same a b
    change ¬ Alternates (layout.wallRank (a,middle.gap 0)).val (layout.wallRank (a,middle.gap (Fin.last m))).val
      (layout.wallRank (b,middle.gap j.castSucc)).val
      (layout.wallRank (b ^^ (word k).switchWalls,middle.gap j.succ)).val
    simpa only [firstGap, lastGap, middle.gap_castSucc, middle.gap_succ, link] using clear
  · change InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last m)))
      (wallInterval layout.wallRank (middle.gap 0))
    rwa [lastGap, firstGap]

/-- A ray leaving an east turn's outer tunnel on the turn's side must
start inside its inner tunnel. The two inner tunnels can be joined on
that side without crossing any retained ray that stays in the outer
tunnel. -/
theorem east_turn_exit_links_clear {n : Nat} {word : Fin n → Junction} {first : Bool}
    (layout : TunnelWallOrder first word) {east k : Fin n}
    (before : east < k) (side : east.val%2 = k.val%2)
    (eastKind : word east = .east) (exitRay : (word k).switchWalls = true)
    (held : InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank east.castSucc))
    (exits : ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank east.castSucc)) :
    InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank east.succ) ∧
    ∀ j : Fin n, east < j → j < k → east.val%2 = j.val%2 →
      InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank east.castSucc) →
      InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank east.castSucc) →
      ∀ a b, ¬ Alternates (layout.wallRank (a,east.succ)).val (layout.wallRank (a,k.castSucc)).val
        (layout.wallRank (link word j b).1).val (layout.wallRank (link word j b).2).val := by
  let rank := fun (p : Wall n) => (layout.wallRank p).val
  let intervals := wallInterval layout.wallRank
  have turn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have inside : InsideTunnel (intervals east.succ) (intervals east.castSucc) := by
    simpa only [turnInner, turnOuter, eastKind, ↓reduceIte] using layout.turn_inner_inside east turn
  have regions := TunnelForest.turn_ray_regions layout before.ne side turn exitRay
  simp only [turnOuter, turnInner, eastKind, ↓reduceIte] at regions
  have nested : InsideTunnel (intervals k.castSucc) (intervals east.succ) := by
    rcases regions with separate | both
    · exact separate.1.resolve_left (fun outside => outside held)
    · exact (exits both.2.1).elim
  refine ⟨nested, ?_⟩
  change InsideTunnel (intervals k.castSucc) (intervals east.castSucc) at held
  have kWell : (intervals k.castSucc).1 < (intervals k.castSucc).2 := layout.ordered _
  have exitWell : (intervals k.succ).1 < (intervals k.succ).2 := layout.ordered _
  have outside : BelowTunnel (intervals east.castSucc) (intervals k.succ) ∨
      BelowTunnel (intervals k.succ) (intervals east.castSucc) := by
    have different : east.castSucc ≠ k.succ := by
      intro eq
      have values := congrArg Fin.val eq
      change east.val = k.val+1 at values
      exact before.not_ge (by change k.val ≤ east.val; omega)
    rcases layout.laminar different with low | high | encloses | enclosed
    · exact Or.inl low
    · exact Or.inr high
    · have kApart := layout.step k
      change TunnelStep _ _ (intervals k.castSucc) (intervals k.succ) at kApart
      change InsideTunnel (intervals east.castSucc) (intervals k.succ) at encloses
      generalize word k = label at exitRay kApart
      cases label <;> cases face : tunnelPhase first word k.castSucc <;>
        simp only [Junction.switchWalls, Bool.false_eq_true] at exitRay <;>
        simp only [face, TunnelStep, Bool.false_eq_true, ↓reduceIte, BelowTunnel] at kApart <;>
        simp only [InsideTunnel] at held encloses <;> omega
    · exact (exits enclosed).elim
  intro j after earlier page jLeft jRight a b
  let e := link word j b
  have afterE : east.val + 1 < j.val := by change east.val < j.val at after; omega
  have beforeK : j.val + 1 < k.val := by change j.val < k.val at earlier; omega
  have different {x y : Wall n} (ne : x.2.val ≠ y.2.val) : rank x ≠ rank y :=
    fun eq => ne (congrArg (fun p : Wall n => p.2.val) (layout.distinct (Fin.ext eq)))
  have beginLeft : rank (a,east.succ) ≠ rank e.1 := different (by change east.val+1 ≠ j.val; omega)
  have beginRight : rank (a,east.succ) ≠ rank e.2 := different (by change east.val+1 ≠ j.val+1; omega)
  have finishLeft : rank (a,k.castSucc) ≠ rank e.1 := different (by change k.val ≠ j.val; omega)
  have finishRight : rank (a,k.castSucc) ≠ rank e.2 := different (by change k.val ≠ j.val+1; omega)
  have fromTurn := layout.same_side_link_between after.ne page a b
  have fromRay := layout.same_side_link_between earlier.ne.symm (side.symm.trans page) a b
  have within {p : Fin (n+1)} (heldP : InsideTunnel (intervals p) (intervals east.castSucc)) (wall : Bool) :
      rank (false,east.castSucc) < rank (wall,p) ∧ rank (wall,p) < rank (true,east.castSucc) := by
    have well := layout.ordered p
    change rank (false,p) < rank (true,p) at well
    change rank (false,east.castSucc) < rank (false,p) ∧ rank (true,p) < rank (true,east.castSucc) at heldP
    cases wall <;> omega
  have x : rank (false,east.castSucc) < rank e.1 ∧ rank e.1 < rank (true,east.castSucc) :=
    within jLeft b
  have y : rank (false,east.castSucc) < rank e.2 ∧ rank e.2 < rank (true,east.castSucc) :=
    within jRight (b ^^ (word j).switchWalls)
  refine (not_alternates_iff_between_walls beginLeft beginRight finishLeft finishRight).mpr ?_
  change BetweenWalls (rank (a,east.castSucc)) (rank (a ^^ (word east).switchWalls,east.succ)) (rank e.1) ↔
    BetweenWalls (rank (a,east.castSucc)) (rank (a ^^ (word east).switchWalls,east.succ)) (rank e.2) at fromTurn
  change BetweenWalls (rank (a,k.castSucc)) (rank (a ^^ (word k).switchWalls,k.succ)) (rank e.1) ↔
    BetweenWalls (rank (a,k.castSucc)) (rank (a ^^ (word k).switchWalls,k.succ)) (rank e.2) at fromRay
  simp only [turn, exitRay, Bool.xor_false, Bool.xor_true] at fromTurn fromRay
  change rank (false,k.castSucc) < rank (true,k.castSucc) at kWell
  change rank (false,east.castSucc) < rank (false,east.succ) ∧ rank (true,east.succ) < rank (true,east.castSucc) at inside
  change rank (false,east.succ) < rank (false,k.castSucc) ∧ rank (true,k.castSucc) < rank (true,east.succ) at nested
  change BelowTunnel (intervals east.castSucc) (intervals k.succ) ∨
    BelowTunnel (intervals k.succ) (intervals east.castSucc) at outside
  suffices cut :
      BetweenWalls (rank (a,east.succ)) (rank (a,k.castSucc)) (rank e.1) ↔
      BetweenWalls (rank (a,east.succ)) (rank (a,k.castSucc)) (rank e.2) from cut
  rcases outside with low | high <;> cases a <;>
    simp only [intervals, BelowTunnel, wallInterval, rank, BetweenWalls, Bool.not_false, Bool.not_true] at * <;> omega

end MapFolding.TunnelWallOrder
