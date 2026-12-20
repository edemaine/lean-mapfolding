import MapFolding.TunnelInsertion
import Mathlib.Tactic

/-! The endpoints of a noncrossing perfect matching have opposite
parity in their wall order. -/

namespace MapFolding

open StackAssembly TunnelInsertion TunnelWallOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of walls strictly below the given wall. -/
def wallPosition (coord : α → Nat) (a : α) : Nat :=
  (Finset.univ.filter fun b => coord b < coord a).card

/-- A perfect matching on a finite set of wall coordinates. -/
structure WallMatching (coord : α → Nat) where
  mate : α → α
  paired : Function.Involutive mate
  different : ∀ a, mate a ≠ a
  noncrossing : ∀ a b, b ≠ a → b ≠ mate a →
    ¬ Alternates (coord a) (coord (mate a)) (coord b) (coord (mate b))

omit [Fintype α] [DecidableEq α] in
private theorem even_card_of_pairs (coord : α → Nat) (inj : Function.Injective coord)
    {mate : α → α} (paired : Function.Involutive mate) (different : ∀ a, mate a ≠ a)
    (s : Finset α) (closed : ∀ a ∈ s, mate a ∈ s) : s.card % 2 = 0 := by
  let low := s.filter fun a => coord a < coord (mate a)
  let high := s.filter fun a => ¬ coord a < coord (mate a)
  have sizes : low.card + high.card = s.card := Finset.card_filter_add_card_filter_not _
  have equal : low.card = high.card := by
    refine Finset.card_bij (fun a _ => mate a) ?_ (fun _ _ _ _ same => paired.injective same) ?_
    · intro a mem
      obtain ⟨inS, lower⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨closed a inS, by rw [paired a]; omega⟩
    · intro a mem
      obtain ⟨inS, upper⟩ := Finset.mem_filter.mp mem
      have ne : coord (mate a) ≠ coord a := inj.ne (different a)
      exact ⟨mate a, Finset.mem_filter.mpr ⟨closed a inS, by rw [paired a]; omega⟩, paired a⟩
  omega

/-- Matched endpoints have opposite parity because the walls strictly
between them pair with each other. -/
theorem WallMatching.position_parity_ne {coord : α → Nat} (pairing : WallMatching coord)
    (inj : Function.Injective coord) (a : α) :
    wallPosition coord a % 2 ≠ wallPosition coord (pairing.mate a) % 2 := by
  have ascending (u : α) (up : coord u < coord (pairing.mate u)) :
      wallPosition coord u % 2 ≠ wallPosition coord (pairing.mate u) % 2 := by
    let v := pairing.mate u
    let between := Finset.univ.filter fun b => coord u < coord b ∧ coord b < coord v
    have closed (b : α) (mem : b ∈ between) : pairing.mate b ∈ between := by
      obtain ⟨_, lo, hi⟩ := Finset.mem_filter.mp mem
      have ub : u ≠ b := inj.ne_iff.mp (Nat.ne_of_lt lo)
      have vb : v ≠ b := inj.ne_iff.mp (Nat.ne_of_gt hi)
      have uMate : u ≠ pairing.mate b := by
        intro equal
        apply vb
        change pairing.mate u = b
        rw [equal, pairing.paired b]
      have vMate : v ≠ pairing.mate b := by
        intro equal
        apply ub
        have same := congrArg pairing.mate equal
        change pairing.mate (pairing.mate u) = pairing.mate (pairing.mate b) at same
        rwa [pairing.paired u, pairing.paired b] at same
      have unchanged := (not_alternates_iff_between_walls
        (inj.ne ub) (inj.ne uMate) (inj.ne vb) (inj.ne vMate)).mp
        (pairing.noncrossing u b ub.symm vb.symm)
      have start : BetweenWalls (coord u) (coord v) (coord b) := Or.inl ⟨lo, hi⟩
      have finish := unchanged.mp start
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases finish with forward | backward
      · exact forward
      · change coord u < coord v at up
        omega
    have even := even_card_of_pairs coord inj pairing.paired pairing.different between closed
    let below := Finset.univ.filter fun b => coord b < coord u
    let higher := Finset.univ.filter fun b => coord b < coord v
    have parts : higher = (insert u between) ∪ below := by
      ext b
      simp only [higher, between, below, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro less
        rcases lt_trichotomy (coord b) (coord u) with low | same | high
        · exact Or.inr low
        · exact Or.inl (Or.inl (inj same))
        · exact Or.inl (Or.inr ⟨high, less⟩)
      · rintro ((rfl | ⟨_, high⟩) | low)
        · exact up
        · exact high
        · exact low.trans up
    have absent : u ∉ between := by simp [between]
    have apart : Disjoint (insert u between) below := by
      refine Finset.disjoint_left.mpr ?_
      intro b left right
      have low := (Finset.mem_filter.mp right).2
      rcases Finset.mem_insert.mp left with rfl | later
      · exact (lt_irrefl _ low)
      · exact Nat.lt_asymm (Finset.mem_filter.mp later).2.1 low
    have count := congrArg Finset.card parts
    rw [Finset.card_union_of_disjoint apart, Finset.card_insert_of_notMem absent] at count
    change wallPosition coord v = between.card + 1 + wallPosition coord u at count
    change wallPosition coord u % 2 ≠ wallPosition coord v % 2
    omega
  by_cases up : coord a < coord (pairing.mate a)
  · exact ascending a up
  · have other : coord (pairing.mate a) < coord (pairing.mate (pairing.mate a)) := by
      rw [pairing.paired]
      exact lt_of_le_of_ne (Nat.le_of_not_gt up) (inj.ne (pairing.different a))
    have backwards := ascending (pairing.mate a) other
    rw [pairing.paired] at backwards
    exact backwards.symm

private def ClosedRayEdge {n : Nat} (side : Nat) (a b : Wall n) : Prop :=
  (∃ j : Fin n, j.val%2 = side ∧ b.1 = !a.1 ∧
    ((a.2 = j.castSucc ∧ b.2 = j.succ) ∨ (a.2 = j.succ ∧ b.2 = j.castSucc))) ∨
  (side = 1 ∧ b.1 = a.1 ∧
    ((a.2 = 0 ∧ b.2 = Fin.last n) ∨ (a.2 = Fin.last n ∧ b.2 = 0)))

private theorem ClosedRayEdge.symm {n side : Nat} {a b : Wall n} (h : ClosedRayEdge side a b) :
    ClosedRayEdge side b a := by
  rcases h with ⟨j, page, flip, endpoints⟩ | ⟨page, same, endpoints⟩
  · refine Or.inl ⟨j, page, ?_, ?_⟩
    · rw [flip, Bool.not_not]
    · exact (endpoints.imp And.symm And.symm).symm
  · exact Or.inr ⟨page, same.symm, (endpoints.imp And.symm And.symm).symm⟩

private theorem ClosedRayEdge.ne {n side : Nat} (odd : n%2=1) {a b : Wall n}
    (h : ClosedRayEdge side a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨j, _, flip, _⟩ | ⟨_, _, endpoints⟩
  · cases a.1 <;> simp_all
  · have same : (0 : Fin (n+1)) = Fin.last n := by
      rcases endpoints with ⟨lo, hi⟩ | ⟨hi, lo⟩ <;> exact lo.symm.trans hi
    have zero : 0 = n := congrArg Fin.val same
    omega

private theorem ClosedRayEdge.unique {n side : Nat} (odd : n%2=1) {a b c : Wall n}
    (hb : ClosedRayEdge side a b) (hc : ClosedRayEdge side a c) : b = c := by
  rcases hb with ⟨j, pageJ, flipB, endsB⟩ | ⟨pageJ, flipB, endsB⟩ <;>
    rcases hc with ⟨k, pageK, flipC, endsC⟩ | ⟨pageK, flipC, endsC⟩ <;>
    rcases endsB with ⟨ab, bb⟩ | ⟨ab, bb⟩ <;> rcases endsC with ⟨ac, cc⟩ | ⟨ac, cc⟩
  all_goals
    have aVal := congrArg Fin.val (ab.symm.trans ac)
    have bVal := congrArg Fin.val bb
    have cVal := congrArg Fin.val cc
    simp only [Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at aVal bVal cVal
  all_goals
    first
    | exact Prod.ext (flipB.trans flipC.symm) (Fin.ext (by omega))
    | exfalso; omega

private theorem ClosedRayEdge.exists_mate {n side : Nat} (odd : n%2=1) (bit : side<2)
    (a : Wall n) : ∃ b, ClosedRayEdge side a b := by
  by_cases page : a.2.val%2 = side
  · by_cases final : a.2.val = n
    · exact ⟨(a.1, 0), Or.inr ⟨by omega, rfl, Or.inr ⟨Fin.ext final, rfl⟩⟩⟩
    let j : Fin n := ⟨a.2.val, by have := a.2.isLt; omega⟩
    exact ⟨(!a.1, j.succ), Or.inl ⟨j, page, rfl, Or.inl ⟨Fin.ext rfl, rfl⟩⟩⟩
  · by_cases initial : a.2.val = 0
    · exact ⟨(a.1, Fin.last n), Or.inr ⟨by omega, rfl, Or.inl ⟨Fin.ext initial, rfl⟩⟩⟩
    let j : Fin n := ⟨a.2.val-1, by have := a.2.isLt; omega⟩
    have jPage : j.val%2 = side := by change (a.2.val-1)%2 = side; omega
    have atRight : a.2 = j.succ := Fin.ext (by change a.2.val = a.2.val-1+1; omega)
    exact ⟨(!a.1, j.castSucc), Or.inl ⟨j, jPage, rfl, Or.inr ⟨atRight, rfl⟩⟩⟩

private theorem alternates_swap_right {a b c d : Nat} :
    Alternates a b c d ↔ Alternates a b d c := by simp only [Alternates, min_comm c d, max_comm c d]

private theorem alternates_swap_left {a b c d : Nat} :
    Alternates a b c d ↔ Alternates b a c d := by simp only [Alternates, min_comm a b, max_comm a b]

private theorem alternates_exchange {a b c d : Nat} :
    Alternates a b c d ↔ Alternates c d a b := Or.comm

omit [Fintype α] [DecidableEq α] in
private theorem WallMatching.ofRelation {coord : α → Nat} (edge : α → α → Prop)
    (total : ∀ a, ∃ b, edge a b)
    (unique : ∀ {a b c}, edge a b → edge a c → b = c)
    (symm : ∀ {a b}, edge a b → edge b a)
    (diff : ∀ {a b}, edge a b → a ≠ b)
    (links : ∀ {a b c d}, edge a b → edge c d → c ≠ a → c ≠ b →
      ¬ Alternates (coord a) (coord b) (coord c) (coord d)) :
    ∃ pairing : WallMatching coord, ∀ {a b}, edge a b → pairing.mate a = b := by
  classical
  let mate a := (total a).choose
  have picked (a : α) : edge a (mate a) := (total a).choose_spec
  refine ⟨⟨mate, ?_, fun a => (diff (picked a)).symm, ?_⟩, ?_⟩
  · intro a
    exact unique (picked (mate a)) (symm (picked a))
  · intro a c ca cb
    exact links (picked a) (picked c) ca cb
  · intro a b ab
    exact unique (picked a) ab

namespace TunnelInsertion.PartialWallOrder

variable {n : Nat} {first : Bool} {word : Fin n → Junction}
  (old : PartialWallOrder first word Finset.univ)

private theorem coord_injective : Function.Injective old.coord := by
  intro a b same
  exact old.distinct (Finset.mem_univ a.2) (Finset.mem_univ b.2) same

private theorem ray_links_at_one_cut (j : Fin n) (ray : (word j).switchWalls = true) (a b : Bool) :
    ¬ linkCrosses old.coord (link word j a) (link word j b) := by
  have step := old.step j ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have l := old.ordered j.castSucc (Finset.mem_univ _)
  have r := old.ordered j.succ (Finset.mem_univ _)
  have apart : BelowTunnel (coordinateInterval old.coord j.castSucc) (coordinateInterval old.coord j.succ) ∨
      BelowTunnel (coordinateInterval old.coord j.succ) (coordinateInterval old.coord j.castSucc) := by
    generalize word j = letter at ray step
    cases letter <;> cases phase : tunnelPhase first word j.castSucc <;>
      simp only [Junction.switchWalls, Bool.false_eq_true] at ray <;>
      simp only [phase, TunnelStep, ↓reduceIte] at step <;>
      first | exact Or.inl step | exact Or.inr step
  rcases apart with below | above <;> cases a <;> cases b <;>
    simp only [linkCrosses, link, ray, Bool.xor_true, Bool.not_false, Bool.not_true,
      Alternates, coordinateInterval, BelowTunnel] at * <;> omega

private theorem ClosedRayEdge.read {side : Nat} {a b : Wall n}
    (edge : ClosedRayEdge side a b) :
    (∃ j : Fin n, ∃ w : Bool, j.val%2 = side ∧
      ((a,b) = ((w,j.castSucc),(!w,j.succ)) ∨ (b,a) = ((w,j.castSucc),(!w,j.succ)))) ∨
    (side = 1 ∧ ∃ w : Bool,
      (a,b) = ((w,0),(w,Fin.last n)) ∨ (b,a) = ((w,0),(w,Fin.last n))) := by
  rcases edge with ⟨j, page, flip, ⟨left, right⟩ | ⟨right, left⟩⟩ |
    ⟨page, same, ⟨left, right⟩ | ⟨right, left⟩⟩
  · exact Or.inl ⟨j, a.1, page, Or.inl (Prod.ext (Prod.ext rfl left) (Prod.ext flip right))⟩
  · have flip' : a.1 = !b.1 := by rw [flip, Bool.not_not]
    exact Or.inl ⟨j, b.1, page, Or.inr (Prod.ext (Prod.ext rfl left) (Prod.ext flip' right))⟩
  · exact Or.inr ⟨page, a.1, Or.inl (Prod.ext (Prod.ext rfl left) (Prod.ext same right))⟩
  · exact Or.inr ⟨page, b.1, Or.inr (Prod.ext (Prod.ext rfl left) (Prod.ext same.symm right))⟩

private theorem noncrossing_of_oriented_ends {a b c d u v x y : Wall n}
    (firstJoin : (a,b) = (u,v) ∨ (b,a) = (u,v))
    (secondJoin : (c,d) = (x,y) ∨ (d,c) = (x,y))
    (clear : ¬ Alternates (old.coord u) (old.coord v) (old.coord x) (old.coord y)) :
    ¬ Alternates (old.coord a) (old.coord b) (old.coord c) (old.coord d) := by
  rcases firstJoin with same | same <;> rcases secondJoin with eq | eq
  all_goals
    cases same
    cases eq
  · exact clear
  · exact alternates_swap_right.not.mp clear
  · exact alternates_swap_left.not.mp clear
  · exact alternates_swap_left.not.mp (alternates_swap_right.not.mp clear)

private theorem closed_ray_edges_noncrossing (rays : ∀ j : Fin n, (word j).switchWalls = true)
    (nested : InsideTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0) ∨
      InsideTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n)))
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    {side : Nat} {a b c d : Wall n} (left : ClosedRayEdge side a b) (right : ClosedRayEdge side c d) :
    ¬ Alternates (old.coord a) (old.coord b) (old.coord c) (old.coord d) := by
  have together (j k : Fin n) (page : j.val%2=k.val%2) (u v : Bool) :
      ¬ Alternates (old.coord (u,j.castSucc)) (old.coord (!u,j.succ))
        (old.coord (v,k.castSucc)) (old.coord (!v,k.succ)) := by
    by_cases same : j = k
    · subst k
      simpa only [linkCrosses, link, rays j, Bool.xor_true] using old.ray_links_at_one_cut j (rays j) u v
    · simpa only [linkCrosses, link, rays j, rays k, Bool.xor_true] using
        old.links j k ⟨Finset.mem_univ _, Finset.mem_univ _⟩ ⟨Finset.mem_univ _, Finset.mem_univ _⟩ same page u v
  have join (j : Fin n) (page : j.val%2=1) (u v : Bool) :
      ¬ Alternates (old.coord (u,0)) (old.coord (u,Fin.last n))
        (old.coord (v,j.castSucc)) (old.coord (!v,j.succ)) := by
    simpa only [link, rays j, Bool.xor_true] using clear j page u v
  have ends (u v : Bool) :
      ¬ Alternates (old.coord (u,0)) (old.coord (u,Fin.last n))
        (old.coord (v,0)) (old.coord (v,Fin.last n)) := by
    have l := old.ordered 0 (Finset.mem_univ _)
    have r := old.ordered (Fin.last n) (Finset.mem_univ _)
    rcases nested with nested | nested <;> cases u <;> cases v <;>
      simp only [Alternates, coordinateInterval, InsideTunnel] at * <;> omega
  rcases ClosedRayEdge.read left with ⟨j, u, pageJ, root⟩ | ⟨pageJ, u, root⟩ <;>
    rcases ClosedRayEdge.read right with ⟨k, v, pageK, target⟩ | ⟨pageK, v, target⟩
  · exact old.noncrossing_of_oriented_ends root target (together j k (pageJ.trans pageK.symm) u v)
  · exact old.noncrossing_of_oriented_ends root target (alternates_exchange.not.mp (join j (pageJ.trans pageK) v u))
  · exact old.noncrossing_of_oriented_ends root target (join k (pageK.trans pageJ) u v)
  · exact old.noncrossing_of_oriented_ends root target (ends u v)

private def tunnelWallMatching : WallMatching old.coord where
  mate p := (!p.1, p.2)
  paired p := Prod.ext (Bool.not_not p.1) rfl
  different := by
    rintro ⟨a, i⟩ same
    have eq := congrArg Prod.fst same
    change (!a) = a at eq
    cases a <;> simp at eq
  noncrossing := by
    rintro ⟨a, i⟩ ⟨b, j⟩ different apart crossing
    have columns : i ≠ j := by
      intro eq
      subst j
      cases a <;> cases b <;> first | exact different rfl | exact apart rfl
    have first := old.ordered i (Finset.mem_univ _)
    have second := old.ordered j (Finset.mem_univ _)
    have laminar := old.laminar (Finset.mem_univ _) (Finset.mem_univ _) columns
    rcases laminar with low | high | inside | inside <;> cases a <;> cases b <;>
      simp only [Alternates, Bool.not_false, Bool.not_true, coordinateInterval, InsideTunnel, BelowTunnel] at * <;> omega

/-- The ends of an odd ray chain cannot be joined by a turn on the
otherwise free folded side. Both pages and the tunnel walls would give
noncrossing perfect matchings on the same ordered set of walls. A ray
preserves the parity of the lower wall of its tunnel and a turn reverses it. -/
theorem not_nested_ends_of_odd_closed_ray_run
    (rays : ∀ j : Fin n, (word j).switchWalls = true) (odd : n%2=1)
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2)) :
    ¬ (InsideTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0) ∨
      InsideTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n))) := by
  intro nested
  have page (side : Nat) (bit : side<2) :
      ∃ pairing : WallMatching old.coord,
        ∀ {a b}, ClosedRayEdge side a b → pairing.mate a = b := by
    exact WallMatching.ofRelation (ClosedRayEdge side) (ClosedRayEdge.exists_mate odd bit)
      (ClosedRayEdge.unique odd) ClosedRayEdge.symm (ClosedRayEdge.ne odd)
      (fun a b _ _ => old.closed_ray_edges_noncrossing rays nested clear a b)
  have flips {side : Nat} (bit : side<2) {a b : Wall n} (edge : ClosedRayEdge side a b) :
      wallPosition old.coord a % 2 ≠ wallPosition old.coord b % 2 := by
    obtain ⟨pairs, mateEq⟩ := page side bit
    simpa only [mateEq edge] using pairs.position_parity_ne old.coord_injective a
  have same (j : Fin n) :
      wallPosition old.coord (false,j.castSucc) % 2 = wallPosition old.coord (false,j.succ) % 2 := by
    have first : wallPosition old.coord (false,j.castSucc) % 2 ≠ wallPosition old.coord (true,j.succ) % 2 :=
      flips (Nat.mod_lt _ (by decide)) (Or.inl ⟨j, rfl, rfl, Or.inl ⟨rfl,rfl⟩⟩)
    have second := (old.tunnelWallMatching).position_parity_ne old.coord_injective (false, j.succ)
    change wallPosition old.coord (false,j.succ) % 2 ≠ wallPosition old.coord (true,j.succ) % 2 at second
    omega
  have alignment (p : Fin (n+1)) :
      wallPosition old.coord (false, 0) % 2 = wallPosition old.coord (false,p) % 2 := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (same j)
  have closure : ClosedRayEdge 1 (false, 0) (false, Fin.last n) :=
    Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  exact flips (show 1 < 2 by decide) closure (alignment (Fin.last n))

end TunnelInsertion.PartialWallOrder

end MapFolding
