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

private def ClosedWallEdge {n : Nat} (swaps : Bool) (word : Fin n → Junction) (side : Nat) (a b : Wall n) : Prop :=
  (∃ j : Fin n, j.val%2 = side ∧ b.1 = (a.1 ^^ (word j).switchWalls) ∧
    ((a.2 = j.castSucc ∧ b.2 = j.succ) ∨ (a.2 = j.succ ∧ b.2 = j.castSucc))) ∨
  (side = 1 ∧ b.1 = (a.1 ^^ swaps) ∧
    ((a.2 = 0 ∧ b.2 = Fin.last n) ∨ (a.2 = Fin.last n ∧ b.2 = 0)))

private theorem ClosedWallEdge.symm {n side : Nat} {swaps : Bool} {word : Fin n → Junction} {a b : Wall n} (h : ClosedWallEdge swaps word side a b) :
    ClosedWallEdge swaps word side b a := by
  rcases h with ⟨j, page, flip, endpoints⟩ | ⟨page, same, endpoints⟩
  · refine Or.inl ⟨j, page, ?_, ?_⟩
    · rw [flip]; cases a.1 <;> cases (word j).switchWalls <;> rfl
    · exact (endpoints.imp And.symm And.symm).symm
  · refine Or.inr ⟨page, ?_, (endpoints.imp And.symm And.symm).symm⟩
    rw [same]
    cases a.1 <;> cases swaps <;> rfl

private theorem ClosedWallEdge.ne {n side : Nat} {swaps : Bool} {word : Fin n → Junction} (odd : n%2=1) {a b : Wall n}
    (h : ClosedWallEdge swaps word side a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨j, _, _, endpoints⟩ | ⟨_, _, endpoints⟩
  · rcases endpoints with ⟨l,r⟩ | ⟨r,l⟩ <;>
      have value := congrArg Fin.val (l.symm.trans r) <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at value <;> omega
  · have same : (0 : Fin (n+1)) = Fin.last n := by
      rcases endpoints with ⟨lo, hi⟩ | ⟨hi, lo⟩ <;> exact lo.symm.trans hi
    have zero : 0 = n := congrArg Fin.val same
    omega

private theorem ClosedWallEdge.unique {n side : Nat} {swaps : Bool} {word : Fin n → Junction} (odd : n%2=1) {a b c : Wall n}
    (hb : ClosedWallEdge swaps word side a b) (hc : ClosedWallEdge swaps word side a c) : b = c := by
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
    | have eq : j = k := Fin.ext (by omega)
      subst k
      exact Prod.ext (flipB.trans flipC.symm) (Fin.ext (by omega))
    | exact Prod.ext (flipB.trans flipC.symm) (Fin.ext (by omega))
    | exfalso; omega

private theorem ClosedWallEdge.exists_mate {n side : Nat} {swaps : Bool} {word : Fin n → Junction} (odd : n%2=1) (bit : side<2)
    (a : Wall n) : ∃ b, ClosedWallEdge swaps word side a b := by
  by_cases page : a.2.val%2 = side
  · by_cases final : a.2.val = n
    · exact ⟨(a.1 ^^ swaps, 0), Or.inr ⟨by omega, rfl, Or.inr ⟨Fin.ext final, rfl⟩⟩⟩
    let j : Fin n := ⟨a.2.val, by have := a.2.isLt; omega⟩
    exact ⟨(a.1 ^^ (word j).switchWalls, j.succ), Or.inl ⟨j, page, rfl, Or.inl ⟨Fin.ext rfl, rfl⟩⟩⟩
  · by_cases initial : a.2.val = 0
    · exact ⟨(a.1 ^^ swaps, Fin.last n), Or.inr ⟨by omega, rfl, Or.inl ⟨Fin.ext initial, rfl⟩⟩⟩
    let j : Fin n := ⟨a.2.val-1, by have := a.2.isLt; omega⟩
    have jPage : j.val%2 = side := by change (a.2.val-1)%2 = side; omega
    have atRight : a.2 = j.succ := Fin.ext (by change a.2.val = a.2.val-1+1; omega)
    exact ⟨(a.1 ^^ (word j).switchWalls, j.castSucc), Or.inl ⟨j, jPage, rfl, Or.inr ⟨atRight, rfl⟩⟩⟩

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

private theorem links_at_one_cut (j : Fin n) (a b : Bool) :
    ¬ linkCrosses old.coord (link word j a) (link word j b) := by
  have step := old.step j ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have l := old.ordered j.castSucc (Finset.mem_univ _)
  have r := old.ordered j.succ (Finset.mem_univ _)
  cases kind : word j <;> cases phase : tunnelPhase first word j.castSucc <;> cases a <;> cases b <;>
    simp only [kind, phase, TunnelStep, ↓reduceIte, linkCrosses, link, Junction.switchWalls,
      Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Alternates, coordinateInterval, BelowTunnel, InsideTunnel] at step ⊢ <;> omega

private theorem ClosedWallEdge.read {swaps : Bool} {side : Nat} {a b : Wall n}
    (edge : ClosedWallEdge swaps word side a b) :
    (∃ j : Fin n, ∃ w : Bool, j.val%2 = side ∧
      ((a,b) = link word j w ∨ (b,a) = link word j w)) ∨
    (side = 1 ∧ ∃ w : Bool,
      (a,b) = ((w,0),(w ^^ swaps,Fin.last n)) ∨ (b,a) = ((w,0),(w ^^ swaps,Fin.last n))) := by
  rcases edge with ⟨j, page, flip, ⟨left, right⟩ | ⟨right, left⟩⟩ |
    ⟨page, same, ⟨left, right⟩ | ⟨right, left⟩⟩
  · exact Or.inl ⟨j, a.1, page, Or.inl (Prod.ext (Prod.ext rfl left) (Prod.ext flip right))⟩
  · have swap : a.1 = (b.1 ^^ (word j).switchWalls) := by
      rw [flip]; cases a.1 <;> cases (word j).switchWalls <;> rfl
    exact Or.inl ⟨j, b.1, page, Or.inr (Prod.ext (Prod.ext rfl left) (Prod.ext swap right))⟩
  · exact Or.inr ⟨page, a.1, Or.inl (Prod.ext (Prod.ext rfl left) (Prod.ext same right))⟩
  · have swap : a.1 = (b.1 ^^ swaps) := by
      rw [same]
      cases a.1 <;> cases swaps <;> rfl
    exact Or.inr ⟨page, b.1, Or.inr (Prod.ext (Prod.ext rfl left) (Prod.ext swap right))⟩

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

private theorem closed_wall_edges_noncrossing {swaps : Bool}
    (ends : ∀ u v : Bool,
      ¬ Alternates (old.coord (u,0)) (old.coord (u ^^ swaps,Fin.last n))
        (old.coord (v,0)) (old.coord (v ^^ swaps,Fin.last n)))
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a ^^ swaps,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    {side : Nat} {a b c d : Wall n} (left : ClosedWallEdge swaps word side a b) (right : ClosedWallEdge swaps word side c d) :
    ¬ Alternates (old.coord a) (old.coord b) (old.coord c) (old.coord d) := by
  have together (j k : Fin n) (page : j.val%2=k.val%2) (u v : Bool) :
      ¬ linkCrosses old.coord (link word j u) (link word k v) := by
    by_cases same : j = k
    · subst k
      exact old.links_at_one_cut j u v
    · exact old.links j k ⟨Finset.mem_univ _, Finset.mem_univ _⟩ ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        same page u v
  have join := clear
  rcases ClosedWallEdge.read left with ⟨j, u, pageJ, root⟩ | ⟨pageJ, u, root⟩ <;>
    rcases ClosedWallEdge.read right with ⟨k, v, pageK, target⟩ | ⟨pageK, v, target⟩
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

/-- A noncrossing closure of an odd-length chain by a turn requires
odd turn parity. Closing by a ray requires even turn parity. -/
private theorem turn_parity_of_odd_closed_word (swaps : Bool) (odd : n%2=1)
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a ^^ swaps,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    (ends : ∀ u v : Bool,
      ¬ Alternates (old.coord (u,0)) (old.coord (u ^^ swaps,Fin.last n))
        (old.coord (v,0)) (old.coord (v ^^ swaps,Fin.last n))) :
    (Finset.univ.filter fun j : Fin n => !(word j).switchWalls).card % 2 =
      if swaps then 0 else 1 := by
  have page (side : Nat) (bit : side<2) :
      ∃ pairing : WallMatching old.coord,
        ∀ {a b}, ClosedWallEdge swaps word side a b → pairing.mate a = b := by
    exact WallMatching.ofRelation (ClosedWallEdge swaps word side) (ClosedWallEdge.exists_mate odd bit)
      (ClosedWallEdge.unique odd) ClosedWallEdge.symm (ClosedWallEdge.ne odd)
      (fun a b _ _ => old.closed_wall_edges_noncrossing ends clear a b)
  have flips {side : Nat} (bit : side<2) {a b : Wall n} (edge : ClosedWallEdge swaps word side a b) :
      wallPosition old.coord a % 2 ≠ wallPosition old.coord b % 2 := by
    obtain ⟨pairs, mateEq⟩ := page side bit
    simpa only [mateEq edge] using pairs.position_parity_ne old.coord_injective a
  let lower (p : Fin (n+1)) := wallPosition old.coord (false,p) % 2
  let count (p : Fin (n+1)) := (Finset.univ.filter fun j : Fin n => j.val < p.val ∧ !(word j).switchWalls).card
  have steps (j : Fin n) : lower j.succ =
      (lower j.castSucc + if (word j).switchWalls then 0 else 1) % 2 := by
    have edge : ClosedWallEdge swaps word (j.val % 2) (false,j.castSucc) ((word j).switchWalls,j.succ) :=
      Or.inl ⟨j, rfl, by simp, Or.inl ⟨rfl,rfl⟩⟩
    have cross := flips (Nat.mod_lt _ (by decide : 0 < 2)) edge
    have pair := (old.tunnelWallMatching).position_parity_ne old.coord_injective (false,j.succ)
    change wallPosition old.coord (false,j.succ) % 2 ≠ wallPosition old.coord (true,j.succ) % 2 at pair
    cases swap : (word j).switchWalls <;> simp only [swap, Bool.false_eq_true, ↓reduceIte, lower] at cross ⊢ <;> omega
  have counts (j : Fin n) : count j.succ = count j.castSucc + (if (word j).switchWalls then 0 else 1) := by
    have pieces : (Finset.univ.filter fun k : Fin n => k.val < j.succ.val ∧ !(word k).switchWalls) =
        if (word j).switchWalls then
          (Finset.univ.filter fun k : Fin n => k.val < j.castSucc.val ∧ !(word k).switchWalls)
        else insert j (Finset.univ.filter fun k : Fin n => k.val < j.castSucc.val ∧ !(word k).switchWalls) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      by_cases same : k = j
      · subst k
        cases r : (word j).switchWalls <;> simp [r]
      · have ne : k.val ≠ j.val := fun eq => same (Fin.ext eq)
        have lt : k.val < j.val + 1 ↔ k.val < j.val := by omega
        cases (word j).switchWalls <;> simp [same, lt]
    dsimp only [count]
    rw [pieces]
    by_cases ray : (word j).switchWalls = true
    · simp only [ite_eq_left ray, Nat.add_zero]
    · rw [ite_eq_right ray, ite_eq_right ray, Finset.card_insert_of_notMem]
      simp
  have alignment (p : Fin (n+1)) : lower p = (lower 0 + count p) % 2 := by
    induction p using Fin.induction with
    | zero => simp [count, lower]
    | succ j ih => rw [steps, counts, ih]; omega
  have closure : ClosedWallEdge swaps word 1 (false, 0) (swaps, Fin.last n) :=
    Or.inr ⟨rfl, by simp, Or.inl ⟨rfl, rfl⟩⟩
  have different := flips (show 1 < 2 by decide) closure
  have wallPair := (old.tunnelWallMatching).position_parity_ne old.coord_injective (false,Fin.last n)
  change lower 0 ≠ wallPosition old.coord (swaps,Fin.last n) % 2 at different
  change lower (Fin.last n) ≠ wallPosition old.coord (true,Fin.last n) % 2 at wallPair
  have endCount : count (Fin.last n) = (Finset.univ.filter fun j : Fin n => !(word j).switchWalls).card := by
    simp [count]
  have endAlign := alignment (Fin.last n)
  rw [endCount] at endAlign
  have loBound : lower 0 % 2 = lower 0 := Nat.mod_mod _ _
  have loLt : lower 0 < 2 := by unfold lower; omega
  cases swaps
  · change lower 0 ≠ lower (Fin.last n) at different
    simp only [Bool.false_eq_true,ite_false]
    omega
  · simp only [ite_true]
    omega

/-- If an odd-length chain closes by a turn, it has odd turn parity. -/
theorem odd_turn_count_of_odd_closed_word (odd : n%2=1)
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    (nested : InsideTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0) ∨
      InsideTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n))) :
    Odd (Finset.univ.filter fun j : Fin n => !(word j).switchWalls).card := by
  rw [Nat.odd_iff]
  refine old.turn_parity_of_odd_closed_word false odd (by simpa only [Bool.xor_false] using clear) ?_
  intro u v
  have l := old.ordered 0 (Finset.mem_univ _)
  have r := old.ordered (Fin.last n) (Finset.mem_univ _)
  rcases nested with nested | nested <;> cases u <;> cases v <;>
    simp only [Bool.xor_false,Alternates,coordinateInterval,InsideTunnel] at * <;> omega

/-- For disjoint endpoint tunnels, a link that clears the two equal-wall
connections also clears the crossed-wall connections. The two pairs of
endpoints are in consecutive order, so alternating membership in the
link's interior is impossible. -/
private theorem clear_crossed_closure_of_disjoint (odd : n%2=1)
    (disjoint : BelowTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n)) ∨
      BelowTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0))
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    (j : Fin n) (page : j.val%2=1) (a b : Bool) :
    ¬ Alternates (old.coord (a,0)) (old.coord (a ^^ true,Fin.last n))
      (old.coord (link word j b).1) (old.coord (link word j b).2) := by
  let e := link word j b
  let low := old.coord e.1
  let high := old.coord e.2
  have noEnd {u v : Wall n} (different : u.2.val ≠ v.2.val) : old.coord u ≠ old.coord v :=
    fun eq => different (congrArg (fun wall : Wall n => wall.2.val) (old.coord_injective eq))
  have leftNotZero (a : Bool) : low ≠ old.coord (a,0) := noEnd (by
    change j.val ≠ 0
    omega)
  have leftNotLast (a : Bool) : low ≠ old.coord (a,Fin.last n) := noEnd (by
    change j.val ≠ n
    exact j.isLt.ne)
  have rightNotZero (a : Bool) : high ≠ old.coord (a,0) := noEnd (by
    change j.val+1 ≠ 0
    omega)
  have rightNotLast (a : Bool) : high ≠ old.coord (a,Fin.last n) := noEnd (by
    change j.val+1 ≠ n
    omega)
  have clearSame (a : Bool) :
      BetweenWalls low high (old.coord (a,0)) ↔ BetweenWalls low high (old.coord (a,Fin.last n)) :=
    (not_alternates_iff_between_walls (leftNotZero a) (leftNotLast a)
      (rightNotZero a) (rightNotLast a)).mp
      (alternates_exchange.not.mp (clear j page a b))
  apply alternates_exchange.not.mpr
  apply (not_alternates_iff_between_walls (leftNotZero a) (leftNotLast (a ^^ true))
    (rightNotZero a) (rightNotLast (a ^^ true))).mpr
  have startOrdered := old.ordered 0 (Finset.mem_univ _)
  have finishOrdered := old.ordered (Fin.last n) (Finset.mem_univ _)
  have lower := clearSame false
  have upper := clearSame true
  cases a <;> rcases disjoint with before | after <;>
    simp only [Bool.xor_true,Bool.not_false,Bool.not_true,BelowTunnel,coordinateInterval,BetweenWalls] at * <;>
    omega

/-- An odd chain with disjoint endpoints and clear equal-wall closing
links has even turn parity. Its crossed-wall closure is a ray. -/
theorem even_turn_count_of_odd_disjoint_closure (odd : n%2=1)
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2))
    (disjoint : BelowTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n)) ∨
      BelowTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0)) :
    Even (Finset.univ.filter fun j : Fin n => !(word j).switchWalls).card := by
  rw [Nat.even_iff]
  refine old.turn_parity_of_odd_closed_word true odd
    (fun j page a b => old.clear_crossed_closure_of_disjoint odd disjoint clear j page a b) ?_
  intro u v
  have l := old.ordered 0 (Finset.mem_univ _)
  have r := old.ordered (Fin.last n) (Finset.mem_univ _)
  rcases disjoint with before | after <;> cases u <;> cases v <;>
    simp only [Bool.xor_true,Bool.not_false,Bool.not_true,Alternates,coordinateInterval,BelowTunnel] at * <;> omega

/-- An odd chain of rays cannot be closed by a turn on its free folded side. -/
theorem not_nested_ends_of_odd_closed_ray_run
    (rays : ∀ j : Fin n, (word j).switchWalls = true) (odd : n%2=1)
    (clear : ∀ j : Fin n, j.val%2=1 → ∀ a b,
      ¬ Alternates (old.coord (a,0)) (old.coord (a,Fin.last n))
        (old.coord (link word j b).1) (old.coord (link word j b).2)) :
    ¬ (InsideTunnel (coordinateInterval old.coord (Fin.last n)) (coordinateInterval old.coord 0) ∨
      InsideTunnel (coordinateInterval old.coord 0) (coordinateInterval old.coord (Fin.last n))) := by
  intro nested
  have impossible := old.odd_turn_count_of_odd_closed_word odd clear nested
  simp [rays] at impossible

end TunnelInsertion.PartialWallOrder

end MapFolding
