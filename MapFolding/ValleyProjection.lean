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

namespace RayProjection

variable {interval} {middleLength otherLength : Nat} {middle : JunctionInterval n middleLength}
  {other : JunctionInterval n otherLength}
  {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}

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
