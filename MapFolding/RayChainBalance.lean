import MapFolding.RayChainOrder

/-! The signed balance of a noncrossing ray chain with exposed ends
is determined by its length parity and the order of its endpoints.
Closing the chain allows contraction of the alternating circuit. -/

namespace MapFolding.RayChain

open RayMatching TunnelWallOrder List

private abbrev Arc := Nat × Nat

private def vertices (arcs : List Arc) : List Nat :=
  arcs.flatMap fun (a,b) => [a,b]

private def Noncrossing (arcs : List Arc) : Prop :=
  ∀ {p q}, p ∈ arcs → q ∈ arcs → p ≠ q → ¬ Alternates p.1 p.2 q.1 q.2

private def directionOf (p : Arc) : Int :=
  if p.1 < p.2 then 1 else -1

private def total (arcs : List Arc) : Int :=
  (arcs.map directionOf).sum

private def bridgesTo (endAt : Nat) : List Arc → List Arc
  | [] => []
  | [p] => [(p.2, endAt)]
  | p :: q :: rest => (p.2, q.1) :: bridgesTo endAt (q :: rest)

private def bridges : List Arc → List Arc
  | [] => []
  | p :: rest => bridgesTo p.1 (p :: rest)

private theorem bridgesTo_append {p : Arc} (xs ys : List Arc) (endAt : Nat) :
    bridgesTo endAt (xs ++ p :: ys) =
      bridgesTo p.1 xs ++ bridgesTo endAt (p :: ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simpa only [List.cons_append, bridgesTo, List.cons.injEq, true_and] using ih

private theorem bridges_rotate (xs ys : List Arc) :
    (bridges (xs ++ ys)).Perm (bridges (ys ++ xs)) := by
  cases xs with
  | nil => simp
  | cons p xs =>
    cases ys with
    | nil => simp
    | cons q ys =>
      change (bridgesTo p.1 ((p :: xs) ++ q :: ys)).Perm
        (bridgesTo q.1 ((q :: ys) ++ p :: xs))
      rw [bridgesTo_append, bridgesTo_append]
      exact List.perm_append_comm

private theorem total_append (xs ys : List Arc) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

private theorem total_perm {xs ys : List Arc} (h : xs.Perm ys) : total xs = total ys :=
  (h.map _).sum_eq

private theorem endpoints_mem {p : Arc} {ps : List Arc} (mem : p ∈ ps) :
    p.1 ∈ vertices ps ∧ p.2 ∈ vertices ps := by
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨p, mem, by simp⟩

private theorem vertices_append (xs ys : List Arc) :
    vertices (xs ++ ys) = vertices xs ++ vertices ys := by
  simp [vertices]

private theorem endpoints_distinct {ps : List Arc} (unique : (vertices ps).Nodup)
    {p : Arc} (mem : p ∈ ps) : p.1 ≠ p.2 := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  rw [vertices_append] at unique
  have rest := (List.nodup_append.mp unique).2.1
  change (p.1 :: p.2 :: vertices after).Nodup at rest
  exact fun same => (List.nodup_cons.mp rest).1 (same ▸ List.mem_cons_self)

private theorem endpoints_apart {ps : List Arc} (unique : (vertices ps).Nodup)
    {p q : Arc} (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    change (a.1 :: a.2 :: vertices ps).Nodup at unique
    obtain ⟨noFirst, tail⟩ := List.nodup_cons.mp unique
    obtain ⟨noSecond, rest⟩ := List.nodup_cons.mp tail
    rcases List.mem_cons.mp hp with eq | hp
    · subst p
      rcases List.mem_cons.mp hq with eq | hq
      · exact (ne eq.symm).elim
      · obtain ⟨q₁,q₂⟩ := endpoints_mem hq
        exact ⟨fun eq => noFirst (List.mem_cons_of_mem _ (eq ▸ q₁)),
          fun eq => noFirst (List.mem_cons_of_mem _ (eq ▸ q₂)),
          fun eq => noSecond (eq ▸ q₁), fun eq => noSecond (eq ▸ q₂)⟩
    · rcases List.mem_cons.mp hq with eq | hq
      · subst q
        obtain ⟨p₁,p₂⟩ := endpoints_mem hp
        exact ⟨fun eq => noFirst (List.mem_cons_of_mem _ (eq ▸ p₁)),
          fun eq => noSecond (eq ▸ p₁),
          fun eq => noFirst (List.mem_cons_of_mem _ (eq ▸ p₂)), fun eq => noSecond (eq ▸ p₂)⟩
      · exact ih rest hp hq

private theorem signed_contraction {a b u v : Nat}
    (ab : a ≠ b) (uv : u ≠ v) (ua : u ≠ a) (ub : u ≠ b) (va : v ≠ a) (vb : v ≠ b)
    (adjacentU : ¬ BetweenWalls a b u) (adjacentV : ¬ BetweenWalls a b v)
    (noCross : ¬ Alternates u a b v) :
    directionOf (u,a) + directionOf (b,v) =
      directionOf (u,v) + directionOf (a,b) := by
  unfold directionOf Alternates BetweenWalls at *
  dsimp at *
  by_cases ua' : u ≤ a <;> by_cases bv' : b ≤ v <;>
    simp only [Nat.min_def, Nat.max_def, ua', bv', ↓reduceIte] at noCross
  all_goals repeat' first | split
  all_goals omega

private theorem bridgesTo_mem {endAt : Nat} {xs : List Arc} {p : Arc}
    (m : p ∈ bridgesTo endAt xs) : p.1 ∈ vertices xs ∧ (p.2 = endAt ∨ p.2 ∈ vertices xs) := by
  induction xs with
  | nil => simp [bridgesTo] at m
  | cons x xs ih =>
    cases xs with
    | nil =>
      have eq : p = (x.2, endAt) := List.mem_singleton.mp m
      subst p
      simp [vertices]
    | cons y xs =>
      rcases List.mem_cons.mp m with rfl | rest
      · simp [vertices]
      · have ⟨head, finish⟩ := ih rest
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ head),
          finish.imp_right (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩

private theorem bridgesTo_change_end (xs : List Arc) (p : Arc) (v a : Nat) :
    bridgesTo v (xs ++ [p]) = bridgesTo p.1 xs ++ [(p.2,v)] ∧
      bridgesTo a (xs ++ [p]) = bridgesTo p.1 xs ++ [(p.2,a)] := by
  simp [bridgesTo_append, bridgesTo]

private theorem mem_vertices_iff {p : Nat} {ps : List Arc} :
    p ∈ vertices ps ↔ ∃ q ∈ ps, p = q.1 ∨ p = q.2 := by
  simp [vertices]

private def width (p : Arc) : Nat :=
  max p.1 p.2 - min p.1 p.2

private theorem exists_adjacent_arc {ps : List Arc} {fixed : Arc}
    (unique : (vertices ps).Nodup) (openTop : Noncrossing ps)
    (exterior : ∀ p ∈ ps, p ≠ fixed → ¬ BetweenWalls p.1 p.2 fixed.1)
    (atLeastTwo : ∃ p ∈ ps, p ≠ fixed) :
    ∃ p ∈ ps, p ≠ fixed ∧ ∀ u ∈ vertices ps, ¬ BetweenWalls p.1 p.2 u := by
  classical
  let eligible (n : Nat) : Prop := ∃ p ∈ ps, p ≠ fixed ∧ width p = n
  have has : ∃ n, eligible n := by
    obtain ⟨p, mem, different⟩ := atLeastTwo
    exact ⟨width p, p, mem, different, rfl⟩
  obtain ⟨p, mem, different, least⟩ := Nat.find_spec has
  refine ⟨p, mem, different, ?_⟩
  intro u um between
  obtain ⟨q, qm, atLeft | atRight⟩ := mem_vertices_iff.mp um
  all_goals
    have neq : p ≠ q := by
      intro eq
      subst q
      first | simp [atLeft, BetweenWalls] at between | simp [atRight, BetweenWalls] at between
    obtain ⟨q1, q2⟩ := endpoints_mem qm
    obtain ⟨pq₁, pq₂, qp₁, qp₂⟩ := endpoints_apart unique mem qm neq
    have same := (not_alternates_iff_between_walls pq₁ pq₂ qp₁ qp₂).mp (openTop mem qm neq)
    have both : BetweenWalls p.1 p.2 q.1 ∧ BetweenWalls p.1 p.2 q.2 := by
      rw [same]
      first | exact ⟨same.mp (atLeft ▸ between), same.mp (atLeft ▸ between)⟩ | exact ⟨atRight ▸ between, atRight ▸ between⟩
    have qNotFixed : q ≠ fixed := fun eq => exterior p mem different (eq ▸ both.1)
    have bound : width q < width p := by
      simp only [BetweenWalls] at both
      by_cases pp : p.1 ≤ p.2 <;> by_cases qq : q.1 ≤ q.2 <;>
        simp only [width, Nat.max_def, Nat.min_def, pp, qq, ↓reduceIte] <;> omega
    exact Nat.not_lt_of_ge (Nat.find_min' has ⟨q, qm, qNotFixed, rfl⟩) (bound.trans_le least.le)

private theorem vertices_perm (ps : List Arc) :
    (vertices ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd) := by
  induction ps with
  | nil => simp [vertices]
  | cons p tail ih =>
    exact (ih.cons p.2).cons p.1 |>.trans
      ((List.perm_middle (a := p.2) (l₁ := tail.map Prod.fst) (l₂ := tail.map Prod.snd)).symm.cons p.1)

private theorem bridgesTo_proj (n : Nat) (p : Arc) (ps : List Arc) :
    (bridgesTo n (p :: ps)).map Prod.fst = (p :: ps).map Prod.snd ∧
      (bridgesTo n (p :: ps)).map Prod.snd = ps.map Prod.fst ++ [n] := by
  induction ps generalizing p with
  | nil => simp [bridgesTo]
  | cons q qs ih => simp [bridgesTo, (ih q).1, (ih q).2]

private theorem bridges_unique {ps : List Arc} (unique : (vertices ps).Nodup) :
    (vertices (bridges ps)).Nodup := by
  cases ps with
  | nil => simp [bridges, vertices]
  | cons p ps =>
    apply (vertices_perm _).nodup_iff.mpr
    change ((bridgesTo p.1 (p :: ps)).map Prod.fst ++ (bridgesTo p.1 (p :: ps)).map Prod.snd).Nodup
    obtain ⟨one, two⟩ := bridgesTo_proj p.1 p ps
    rw [one, two]
    apply List.perm_append_comm.nodup_iff.mpr
    rw [List.append_assoc]
    apply (List.perm_middle (a := p.1) (l₁ := ps.map Prod.fst) (l₂ := (p :: ps).map Prod.snd)).nodup_iff.mpr
    exact (vertices_perm _).nodup_iff.mp unique

private theorem noncrossing_perm {xs ys : List Arc} (h : xs.Perm ys) :
    Noncrossing xs → Noncrossing ys :=
  fun safe _ _ x y ne => safe (h.mem_iff.mpr x) (h.mem_iff.mpr y) ne

private theorem merged_bridge_noncrossing {a b u v : Nat} {inside : List Arc}
    (unique : (vertices ((b,v) :: inside ++ [(u,a)])).Nodup)
    (safe : Noncrossing ((b,v) :: inside ++ [(u,a)]))
    (adjacent : ∀ x ∈ vertices inside, ¬ BetweenWalls a b x) :
    Noncrossing (inside ++ [(u,v)]) := by
  have whole {p : Arc} (mem : p ∈ inside) : p ∈ (b,v) :: inside ++ [(u,a)] :=
    List.mem_cons_of_mem _ (List.mem_append_left _ mem)
  have first : (b,v) ∈ (b,v) :: inside ++ [(u,a)] := List.mem_cons_self
  have last : (u,a) ∈ (b,v) :: inside ++ [(u,a)] := by simp
  have clear {p : Arc} (mem : p ∈ inside) : ¬ Alternates p.1 p.2 u v := by
    have diffOne : p ≠ (b,v) := by
      intro eq
      have separated : b ∉ vertices (inside ++ [(u,a)]) := by
        intro h
        exact (List.nodup_cons.mp unique).1 (List.mem_cons_of_mem _ h)
      have atB : b ∈ vertices inside := by
        rw [← (show p.1 = b from congrArg Prod.fst eq)]
        exact (endpoints_mem mem).1
      exact separated (vertices_append _ _ ▸ List.mem_append_left _ atB)
    have diffTwo : p ≠ (u,a) := by
      intro eq
      rw [show vertices ((b,v) :: inside ++ [(u,a)]) =
        [b,v] ++ vertices inside ++ [u,a] by simp [vertices]] at unique
      have distinct := (List.nodup_append.mp unique).2.2
      have atU : u ∈ vertices inside := by
        rw [← (show p.1 = u from congrArg Prod.fst eq)]
        exact (endpoints_mem mem).1
      exact distinct u (List.mem_append_right _ atU) u (by simp) rfl
    obtain ⟨pb, pv, qb, qv⟩ := endpoints_apart unique (whole mem) first diffOne
    obtain ⟨pu, pa, qu, qa⟩ := endpoints_apart unique (whole mem) last diffTwo
    have sidesB := (not_alternates_iff_between_walls pb pv qb qv).mp (safe (whole mem) first diffOne)
    have sidesA := (not_alternates_iff_between_walls pu pa qu qa).mp (safe (whole mem) last diffTwo)
    have side : BetweenWalls p.1 p.2 a ↔ BetweenWalls p.1 p.2 b := by
      have p₁ := adjacent p.1 (endpoints_mem mem).1
      have p₂ := adjacent p.2 (endpoints_mem mem).2
      unfold BetweenWalls at *
      omega
    exact (not_alternates_iff_between_walls pu pv qu qv).mpr (sidesA.trans (side.trans sidesB))
  intro p q px qx ne
  rcases List.mem_append.mp px with ps | pp <;> rcases List.mem_append.mp qx with qs | qq
  · exact safe (whole ps) (whole qs) ne
  · obtain rfl := List.mem_singleton.mp qq
    exact clear ps
  · obtain rfl := List.mem_singleton.mp pp
    exact fun h => clear qs (Or.symm h)
  · exact (ne ((List.mem_singleton.mp pp).trans (List.mem_singleton.mp qq).symm)).elim

/-- For two noncrossing matchings forming an oriented circuit, the
signed turn sum is twice the direction of an exterior arc of the first
matching. Contracting an adjacent arc preserves the sum and the exterior arc. -/
private theorem closed_turn_sum (ps : List Arc) (fixed : Arc)
    (unique : (vertices ps).Nodup) (top : Noncrossing ps) (bottom : Noncrossing (bridges ps))
    (mem : fixed ∈ ps)
    (exterior : ∀ p ∈ ps, p ≠ fixed → ¬ BetweenWalls p.1 p.2 fixed.1) :
    total ps - total (bridges ps) = 2 * directionOf fixed := by
  induction ps using (measure List.length).wf.induction with
  | h ps ih =>
    cases ps with
    | nil => simp at mem
    | cons p ps =>
      by_cases single : ps = []
      · subst ps
        have eq := List.mem_singleton.mp mem
        subst fixed
        have different := endpoints_distinct unique (List.mem_cons_self (a := p))
        simp only [bridges, bridgesTo, total, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Int.add_zero, directionOf]
        by_cases up : p.1 < p.2
        · simp [up, Nat.not_lt_of_ge up.le]
        · simp [up, show p.2 < p.1 by omega]
      · have other : ∃ q ∈ p :: ps, q ≠ fixed := by
          by_cases same : p = fixed
          · obtain ⟨q, rest, shape⟩ := List.exists_cons_of_ne_nil single
            subst ps
            have different : q ≠ p := by
              intro eq
              subst q
              exact (List.nodup_cons.mp unique).1 (by simp)
            exact ⟨q, by simp, different.trans_eq same⟩
          · exact ⟨p, List.mem_cons_self, same⟩
        obtain ⟨⟨a,b⟩, inside, notFixed, adjacent⟩ := exists_adjacent_arc unique top exterior other
        obtain ⟨before, after, parts⟩ := List.append_of_mem inside
        let rest := after ++ before
        let rotated : List Arc := (a,b) :: rest
        have rotation : (p :: ps).Perm rotated := by
          rw [parts]
          exact List.perm_append_comm
        have bottomRotation : (bridges (p :: ps)).Perm (bridges rotated) := by
          rw [parts]
          simpa only [rotated, rest, List.cons_append] using bridges_rotate before ((a,b) :: after)
        have rotateVertices : (vertices (p :: ps)).Perm (vertices rotated) :=
          rotation.flatMap (fun _ _ => List.Perm.refl _)
        have rotatedUnique : (vertices rotated).Nodup := rotateVertices.nodup_iff.mp unique
        have rotatedTop : Noncrossing rotated := noncrossing_perm rotation top
        have rotatedBottom : Noncrossing (bridges rotated) := noncrossing_perm bottomRotation bottom
        have fixedOld : fixed ∈ rest :=
          (List.mem_cons.mp (rotation.mem_iff.mp mem)).resolve_left (fun same => notFixed same.symm)
        have less : rest.length < (p :: ps).length := by
          have len := rotation.length_eq
          change (p :: ps).length = rest.length + 1 at len
          omega
        have adj {z : Nat} (zm : z ∈ vertices rotated) : ¬ BetweenWalls a b z :=
          adjacent z (rotateVertices.mem_iff.mpr zm)
        have ab : a ≠ b := endpoints_distinct rotatedUnique (List.mem_cons_self (a := (a,b)))
        rw [total_perm rotation, total_perm bottomRotation]
        obtain ⟨first, next, readRest⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem fixedOld)
        let endArc := rest.getLast (List.ne_nil_of_mem fixedOld)
        let inner := bridgesTo endArc.1 rest.dropLast
        have oldEnd : rest = rest.dropLast ++ [endArc] :=
          (List.dropLast_append_getLast (List.ne_nil_of_mem fixedOld)).symm
        have reducedBottom : bridges rest = inner ++ [(endArc.2, first.1)] := by
          have defn : bridges rest = bridgesTo first.1 rest := by rw [readRest]; rfl
          rw [defn]
          exact (congrArg (bridgesTo first.1) oldEnd).trans
            (bridgesTo_change_end rest.dropLast endArc first.1 a).1
        have fullBottom : bridges rotated = (b,first.1) :: inner ++ [(endArc.2,a)] := by
          have defn : bridges rotated = (b,first.1) :: bridgesTo a rest := by
            unfold rotated
            rw [readRest]
            rfl
          rw [defn]
          exact congrArg (List.cons (b,first.1)) ((congrArg (bridgesTo a) oldEnd).trans
            (bridgesTo_change_end rest.dropLast endArc first.1 a).2)
        have restSubset {z : Nat} (zm : z ∈ vertices rest) : z ∈ vertices rotated :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zm)
        have uMem : endArc ∈ rest :=
          oldEnd ▸ (by simp : endArc ∈ rest.dropLast ++ [endArc])
        have vMem : first ∈ rest := by rw [readRest]; exact List.mem_cons_self
        have u := restSubset (endpoints_mem uMem).2
        have v := restSubset (endpoints_mem vMem).1
        have une : endArc.2 ≠ a ∧ endArc.2 ≠ b := by
          change (a :: b :: vertices rest).Nodup at rotatedUnique
          obtain ⟨notA, tail⟩ := List.nodup_cons.mp rotatedUnique
          have notB := (List.nodup_cons.mp tail).1
          exact ⟨fun h => notA (List.mem_cons_of_mem _ (h ▸ (endpoints_mem uMem).2)),
            fun h => notB (h ▸ (endpoints_mem uMem).2)⟩
        have vne : first.1 ≠ a ∧ first.1 ≠ b := by
          change (a :: b :: vertices rest).Nodup at rotatedUnique
          obtain ⟨notA, tail⟩ := List.nodup_cons.mp rotatedUnique
          have notB := (List.nodup_cons.mp tail).1
          exact ⟨fun h => notA (List.mem_cons_of_mem _ (h ▸ (endpoints_mem vMem).1)),
            fun h => notB (h ▸ (endpoints_mem vMem).1)⟩
        have uv : endArc.2 ≠ first.1 := by
          by_cases same : endArc = first
          · exact fun h => endpoints_distinct (List.nodup_cons.mp (List.nodup_cons.mp rotatedUnique).2).2 vMem
              ((congrArg Prod.snd same).symm.trans h).symm
          · exact (endpoints_apart (List.nodup_cons.mp (List.nodup_cons.mp rotatedUnique).2).2 uMem vMem same).2.2.1
        have firstLower : (b,first.1) ∈ bridges rotated := fullBottom.symm ▸ List.mem_cons_self
        have lastLower : (endArc.2,a) ∈ bridges rotated :=
          fullBottom.symm ▸ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        have nc := rotatedBottom lastLower firstLower (fun eq => une.2 (congrArg Prod.fst eq))
        have contraction := signed_contraction ab uv une.1 une.2 vne.1 vne.2 (adj u) (adj v) nc
        have fromDropLast {z : Nat} (mem : z ∈ vertices rest.dropLast) : z ∈ vertices rotated := by
          apply restSubset
          exact oldEnd ▸ (vertices_append _ _ ▸ List.mem_append_left _ mem)
        have adjInner (z : Nat) (zm : z ∈ vertices inner) : ¬ BetweenWalls a b z := by
          obtain ⟨q, qm, za | zb⟩ := mem_vertices_iff.mp zm
          · exact adj (fromDropLast (za ▸ (bridgesTo_mem qm).1))
          · rcases (bridgesTo_mem qm).2 with eq | tailMem
            · rw [zb, eq]
              exact adj (restSubset (endpoints_mem uMem).1)
            · exact adj (fromDropLast (zb ▸ tailMem))
        have inheritsTop : Noncrossing rest :=
          fun {_ _} xs ys diff => rotatedTop (List.mem_cons_of_mem _ xs) (List.mem_cons_of_mem _ ys) diff
        have inheritsBottom : Noncrossing (bridges rest) := by
          rw [reducedBottom]
          exact merged_bridge_noncrossing (fullBottom ▸ bridges_unique rotatedUnique)
            (fullBottom ▸ rotatedBottom) adjInner
        have inheritsUnique : (vertices rest).Nodup :=
          (List.nodup_cons.mp (List.nodup_cons.mp rotatedUnique).2).2
        have reduced := ih rest less inheritsUnique inheritsTop inheritsBottom fixedOld
          (fun arc am different => exterior arc
            (rotation.mem_iff.mpr (List.mem_cons_of_mem _ am)) different)
        rw [reducedBottom, total_append] at reduced
        rw [fullBottom, show rotated = [(a,b)] ++ rest by rfl, total_append,
          show (b,first.1) :: inner ++ [(endArc.2,a)] = [(b,first.1)] ++ (inner ++ [(endArc.2,a)]) by rfl,
          total_append, total_append]
        simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at reduced ⊢
        omega

/-- Group successive ranks into the links at the even-numbered cuts. -/
private def pairRanks (r : Nat → Nat) (i : Nat) : Nat → List Arc
  | 0 => []
  | n + 1 => (r i, r (i+1)) :: pairRanks r (i+2) n

private theorem pairRanks_mem {r : Nat → Nat} {i k : Nat} {p : Arc} :
    p ∈ pairRanks r i k ↔ ∃ j < k, p = (r (i+2*j), r (i+2*j+1)) := by
  induction k generalizing i with
  | zero => simp [pairRanks]
  | succ k ih =>
    simp only [pairRanks, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨j+1, by omega, ?_⟩
        congr 1 <;> congr 1 <;> omega
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => simp
      | succ j =>
        refine Or.inr ⟨j, by omega, ?_⟩
        congr 1 <;> congr 1 <;> omega

private theorem vertices_pairRanks (r : Nat → Nat) (i k : Nat) :
    vertices (pairRanks r i k) = (List.range (2*k)).map (fun j => r (i+j)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have range : List.range (2 * (k+1)) = 0 :: 1 :: (List.range (2*k)).map (· + 2) := by
      rw [show 2 * (k+1) = (2*k+1)+1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      rfl
    rw [range]
    simp only [pairRanks, vertices, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, Nat.add_zero, List.cons.injEq, true_and, List.map_map]
    rw [show (pairRanks r (i+2) k).flatMap (fun (a,b) => [a,b]) = _ from ih (i+2)]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    omega

private theorem bridgesTo_pairRanks (r : Nat → Nat) (i k m finish : Nat) :
    bridgesTo finish (pairRanks r i k ++ [(r (i+2*k),m)]) =
      pairRanks r (i+1) k ++ [(m,finish)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have reindex : i + 2 * (k+1) = i + 2 + 2*k := by omega
    have tailNonempty : ∃ rest : Nat × List Arc,
        pairRanks r (i+2) k ++ [(r (i+2+2*k),m)] = (r (i+2), rest.1) :: rest.2 := by
      cases k with
      | zero => exact ⟨(m, []), by simp [pairRanks]⟩
      | succ k => exact ⟨(r (i+2+1), _), rfl⟩
    obtain ⟨⟨height, tail⟩, tailShape⟩ := tailNonempty
    simp only [pairRanks, List.cons_append, reindex]
    rw [tailShape]
    simp only [bridgesTo]
    rw [← tailShape, ih]

private theorem noncrossing_append_exposed {ps : List Arc} {a high : Nat} (safe : Noncrossing ps)
    (outer : ∀ p ∈ ps, p.1 < high ∧ p.2 < high)
    (exposed : ∀ p ∈ ps, ¬ BetweenWalls p.1 p.2 a)
    (up : a < high) : Noncrossing (ps ++ [(a,high)]) := by
  have clear {p : Arc} (pm : p ∈ ps) : ¬ Alternates p.1 p.2 a high := by
    have ends := outer p pm
    have free := exposed p pm
    unfold Alternates BetweenWalls at *
    rw [Nat.min_eq_left up.le, Nat.max_eq_right up.le]
    by_cases order : p.1 ≤ p.2
    · rw [Nat.min_eq_left order, Nat.max_eq_right order]
      omega
    · have reverse : p.2 ≤ p.1 := by omega
      rw [Nat.min_eq_right reverse, Nat.max_eq_left reverse]
      omega
  intro p q pm qm ne
  rcases List.mem_append.mp pm with pm | pLast <;> rcases List.mem_append.mp qm with qm | qLast
  · exact safe pm qm ne
  · obtain rfl := List.mem_singleton.mp qLast
    exact clear pm
  · obtain rfl := List.mem_singleton.mp pLast
    exact fun h => clear qm (Or.symm h)
  · exact (ne ((List.mem_singleton.mp pLast).trans (List.mem_singleton.mp qLast).symm)).elim

private theorem noncrossing_append_exposed_reverse {ps : List Arc} {a high : Nat} (safe : Noncrossing ps)
    (outer : ∀ p ∈ ps, p.1 < high ∧ p.2 < high)
    (exposed : ∀ p ∈ ps, ¬ BetweenWalls p.1 p.2 a)
    (up : a < high) : Noncrossing (ps ++ [(high,a)]) := by
  have withClosure : Noncrossing (ps ++ [(a,high)]) := noncrossing_append_exposed safe outer exposed up
  have same {p : Arc} : Alternates p.1 p.2 a high ↔ Alternates p.1 p.2 high a := by
    simp only [Alternates, Nat.min_comm a high, Nat.max_comm a high]
  intro p q pm qm ne
  rcases List.mem_append.mp pm with pm | pLast <;> rcases List.mem_append.mp qm with qm | qLast
  · exact safe pm qm ne
  · obtain rfl := List.mem_singleton.mp qLast
    have diff : p ≠ (a, high) := fun eq => (outer p pm).2.ne (congrArg Prod.snd eq)
    exact fun bad => withClosure (List.mem_append_left _ pm) (by simp) diff (same.mpr bad)
  · obtain rfl := List.mem_singleton.mp pLast
    have diff : q ≠ (a, high) := fun eq => (outer q qm).2.ne (congrArg Prod.snd eq)
    exact fun bad => withClosure (List.mem_append_left _ qm) (by simp) diff (same.mpr (Or.symm bad))
  · exact (ne ((List.mem_singleton.mp pLast).trans (List.mem_singleton.mp qLast).symm)).elim

private theorem pairRanks_shift (r : Nat → Nat) (i k shift : Nat) :
    pairRanks (fun j => r (shift+j)) i k = pairRanks r (shift+i) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [pairRanks, ih, Nat.add_assoc]

private theorem total_pairRanks_balance {first : Bool} (r : Nat → Nat) (rays : List Ray) (k extra : Nat)
    (small : extra ≤ 1) (length : rays.length = 2*k + extra)
    (steps : ∀ j < rays.length, directionOf (r j,r (j+1)) =
      if direction first rays j then 1 else -1) :
    total (pairRanks r 0 (k+extra)) - total (pairRanks r 1 k) =
      if first then -balance rays else balance rays := by
  induction k generalizing rays r with
  | zero =>
    rcases (show extra = 0 ∨ extra = 1 by omega) with rfl | rfl
    · have empty := List.length_eq_zero_iff.mp (by simpa using length)
      subst rays
      cases first <;> simp [pairRanks, total, balance]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using length)
      have step := steps 0 (by simp)
      cases first <;> cases a <;>
        simp_all [total, pairRanks, balance, Ray.turn, direction]
  | succ k ih =>
    cases rays with
    | nil => simp at length; omega
    | cons a rays =>
      cases rays with
      | nil => simp at length; omega
      | cons b rays =>
        have remaining : rays.length = 2*k + extra := by simp at length; omega
        have more (j : Nat) (hj : j < rays.length) :
            directionOf (r (2+j),r (2+(j+1))) = if direction first rays j then 1 else -1 := by
          have samePhase : (2+j)%2 = j%2 := by omega
          rw [← Nat.add_assoc]
          simpa [direction, show 2+j = j+2 by omega, samePhase, Nat.add_mod] using
            steps (j+2) (by simp; omega)
        have reduced := ih (fun j => r (2+j)) rays remaining more
        rw [pairRanks_shift, pairRanks_shift] at reduced
        rw [show k + 1 + extra = k + extra + 1 by omega]
        have firstStep := steps 0 (by simp)
        have secondStep := steps 1 (by simp)
        simp only [pairRanks, total, List.map_cons, List.sum_cons] at firstStep secondStep ⊢
        simp only [direction, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at firstStep secondStep
        simp only [total] at reduced
        cases first <;> cases a <;> cases b <;>
          simp [Ray.turn, balance] at firstStep secondStep reduced ⊢ <;> omega

private theorem rank_bound (rank : Nat → Nat) (n : Nat) :
    ∀ j ≤ n, rank j < ((List.range (n+1)).map rank).sum + 1 := by
  intro j bounded
  have mem : rank j ∈ (List.range (n+1)).map rank :=
    List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have bound := List.le_sum_of_mem mem
  omega

/-- An even ray chain whose tunnel order exposes both ends has zero
signed balance. Closing the chain through an extremal position makes
the two noncrossing matchings into a single circuit. -/
theorem balance_eq_zero_of_order_of_even_length {first : Bool} {rays : List Ray}
    (even : rays.length % 2 = 0) (order : Order rays.length (direction first rays)) :
    balance rays = 0 := by
  let n := rays.length
  let k := n / 2
  let top := pairRanks order.rank 0 k
  let bottom := pairRanks order.rank 1 k
  let high := ((List.range (n+1)).map order.rank).sum + 1
  let fixed := (order.rank n, high)
  let closed := top ++ [fixed]
  have size : n = 2*k := by dsimp [k]; change n % 2 = 0 at even; omega
  have below {j : Nat} (hj : j ≤ n) : order.rank j < high := rank_bound order.rank n j hj
  have verticesTop : vertices top = (List.range n).map order.rank := by
    simpa [top, size, Nat.zero_add] using vertices_pairRanks order.rank 0 k
  have verticesClosed : vertices closed = (List.range (n+1)).map order.rank ++ [high] := by
    rw [show closed = top ++ [fixed] by rfl, vertices_append, verticesTop, List.range_succ, List.map_append]
    simp [vertices, fixed, List.append_assoc]
  have unique : (vertices closed).Nodup := by
    rw [verticesClosed]
    apply List.nodup_append.mpr
    refine ⟨List.Nodup.map_on ?_ List.nodup_range, by simp, ?_⟩
    · intro x hx y hy eq
      exact order.distinct (by have := List.mem_range.mp hx; omega) (by have := List.mem_range.mp hy; omega) eq
    · intro x hx y hy same
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain rfl := List.mem_singleton.mp hy
      exact (below (by have := List.mem_range.mp hj; omega)).ne same
  have bridgeList : bridges closed = bottom ++ [(high, order.rank 0)] := by
    have defn : bridges closed = bridgesTo (order.rank 0) closed := by
      cases shape : k with
      | zero =>
        have empty : n = 0 := by omega
        simp [closed, top, shape, pairRanks, bridges, fixed, empty]
      | succ k => simp [closed, top, shape, pairRanks, bridges]
    rw [defn]
    have last : order.rank (0 + 2*k) = order.rank n := by rw [Nat.zero_add, ← size]
    simpa only [last] using bridgesTo_pairRanks order.rank 0 k high (order.rank 0)
  have oddOrEven (offset : Nat) (lo : offset ≤ 1) :
      Noncrossing (pairRanks order.rank offset k) := by
    intro p q pm qm ne
    obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
    obtain ⟨j, hj, rfl⟩ := pairRanks_mem.mp qm
    exact order.links (by omega) (by omega) (by intro eq; exact ne (by rw [eq]))
      (by omega)
  have safeTop : Noncrossing closed := by
    refine noncrossing_append_exposed (ps := top) (oddOrEven 0 (by decide)) ?_ ?_ (below le_rfl)
    · intro p pm
      obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
      exact ⟨below (by omega), below (by omega)⟩
    · intro p pm
      obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
      simpa only [Nat.zero_add, n] using order.finishFree (2*i) (by omega) (by omega)
  have safeBottom : Noncrossing (bridges closed) := by
    rw [bridgeList]
    refine noncrossing_append_exposed_reverse (ps := bottom)
      (oddOrEven 1 (by decide)) ?_ ?_ (below (Nat.zero_le _))
    · intro p pm
      obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
      exact ⟨below (by omega), below (by omega)⟩
    · intro p pm
      obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
      exact order.startFree (1+2*i) (by omega) (by omega)
  have closedBalance := closed_turn_sum closed fixed unique safeTop safeBottom
    (List.mem_append_right _ List.mem_cons_self) (by
      intro p pm ne
      have inTop := (List.mem_append.mp pm).resolve_right (fun same => ne (List.mem_singleton.mp same))
      obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp inTop
      simpa only [fixed, Nat.zero_add] using order.finishFree (2*i) (by omega) (by omega))
  have closeTop : directionOf fixed = 1 := ite_eq_left (below le_rfl)
  have closeBottom : directionOf (high, order.rank 0) = -1 :=
    ite_eq_right (Nat.not_lt_of_ge (below (Nat.zero_le _)).le)
  rw [bridgeList, show closed = top ++ [fixed] by rfl, total_append, total_append] at closedBalance
  simp only [show ∀ p, total [p] = directionOf p by simp [total], closeTop, closeBottom] at closedBalance
  have steps (j : Nat) (hj : j < rays.length) :
      directionOf (order.rank j, order.rank (j+1)) = if direction first rays j then 1 else -1 := by
    have ordered := order.step j hj
    cases dir : direction first rays j
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at ordered ⊢
      exact ite_eq_right (Nat.not_lt_of_ge ordered.le)
    · simp only [dir, ↓reduceIte] at ordered ⊢
      exact ite_eq_left ordered
  have counts := total_pairRanks_balance order.rank rays k 0 (by decide) (by simpa using size) steps
  change total top - total bottom = _ at counts
  cases first <;> simp at counts <;> omega

private theorem bridgesTo_pairRanks_end (rank : Nat → Nat) (i k : Nat) :
    bridgesTo (rank (i+2*k)) (pairRanks rank i k) = pairRanks rank (i+1) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp only [pairRanks, bridgesTo]
    | succ k =>
      have endpoint : i + 2*(k+1+1) = i+2+2*(k+1) := by omega
      have more : bridgesTo (rank (i + 2*(k+1+1))) (pairRanks rank (i+2) (k+1)) =
          pairRanks rank (i+1+2) (k+1) := by
        rw [endpoint, ih]
      rw [show pairRanks rank i (k+1+1) =
        (rank i, rank (i+1)) :: (rank (i+2), rank (i+2+1)) :: pairRanks rank (i+2+2) k from rfl]
      change (rank (i+1), rank (i+2)) :: bridgesTo (rank (i+2*(k+1+1)))
        (pairRanks rank (i+2) (k+1)) = _
      rw [more]
      rfl

/-- For an odd ray chain exposing both ends, the signed balance is one
unit, with its sign determined by the order of the two end tunnels. -/
theorem balance_eq_endpoint_sign_of_order_of_odd_length {first : Bool} {rays : List Ray}
    (odd : rays.length % 2 = 1) (order : Order rays.length (direction first rays)) :
    balance rays = if first ^^ decide (order.rank 0 < order.rank rays.length) then 1 else -1 := by
  let n := rays.length
  let k := n / 2
  let fixed := (order.rank n, order.rank 0)
  let top := fixed :: pairRanks order.rank 1 k
  let bottom := pairRanks order.rank 0 (k+1)
  have size : n = 2*k+1 := by dsimp [k]; change n % 2 = 1 at odd; omega
  have indices : vertices top = order.rank n :: (List.range n).map order.rank := by
    change order.rank n :: order.rank 0 :: vertices (pairRanks order.rank 1 k) = _
    rw [vertices_pairRanks, size, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Nat.add_comm 1, Nat.succ_eq_add_one, Function.comp_def]
  have unique : (vertices top).Nodup := by
    rw [indices, List.nodup_cons]
    refine ⟨?_, List.Nodup.map_on ?_ List.nodup_range⟩
    · intro mem
      obtain ⟨j, hj, equal⟩ := List.mem_map.mp mem
      have less := List.mem_range.mp hj
      exact less.ne (order.distinct less.le le_rfl equal)
    · intro i hi j hj same
      exact order.distinct (List.mem_range.mp hi).le (List.mem_range.mp hj).le same
  have bridgeList : bridges top = bottom := by
    cases hk : k with
    | zero =>
      have eq : n = 1 := by omega
      simp [bridges, bridgesTo, top, bottom, pairRanks, hk, fixed, eq]
    | succ m =>
      have hb : n = 1+2*(m+1) := by omega
      simp only [top, bottom, hk, fixed]
      change (order.rank 0, order.rank 1) ::
        bridgesTo (order.rank n) (pairRanks order.rank 1 (m+1)) =
        (order.rank 0, order.rank 1) :: pairRanks order.rank 2 (m+1)
      rw [hb, bridgesTo_pairRanks_end]
  have safe {offset count : Nat} (limit : offset + 2*count ≤ n+1) :
      Noncrossing (pairRanks order.rank offset count) := by
    intro p q pm qm ne
    obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
    obtain ⟨j, hj, rfl⟩ := pairRanks_mem.mp qm
    exact order.links (by omega) (by omega) (by intro eq; exact ne (by rw [eq])) (by omega)
  have noBetween {p : Arc} (pm : p ∈ pairRanks order.rank 1 k) :
      ¬ BetweenWalls p.1 p.2 fixed.1 ∧ ¬ BetweenWalls p.1 p.2 fixed.2 := by
    obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
    exact ⟨order.finishFree (1+2*i) (by omega) (by omega),
      order.startFree (1+2*i) (by omega) (by omega)⟩
  have clear {p : Arc} (pm : p ∈ pairRanks order.rank 1 k) :
      ¬ Alternates p.1 p.2 fixed.1 fixed.2 := by
    obtain ⟨i, hi, rfl⟩ := pairRanks_mem.mp pm
    have separate (j : Nat) (hj : 0 < j ∧ j < n) :
        order.rank j ≠ order.rank n ∧ order.rank j ≠ order.rank 0 := by
      exact ⟨fun eq => hj.2.ne (order.distinct hj.2.le le_rfl eq),
        fun eq => hj.1.ne' (order.distinct hj.2.le (Nat.zero_le _) eq)⟩
    have distinctA := separate (1+2*i) (by omega)
    have distinctB := separate (1+2*i+1) (by omega)
    refine (not_alternates_iff_between_walls distinctA.1 distinctA.2 distinctB.1 distinctB.2).mpr ?_
    have neither := noBetween pm
    exact ⟨fun inside => (neither.1 inside).elim, fun inside => (neither.2 inside).elim⟩
  have safeTop : Noncrossing top := by
    intro p q pm qm ne
    rcases List.mem_cons.mp pm with rfl | pm <;> rcases List.mem_cons.mp qm with rfl | qm
    · exact (ne rfl).elim
    · exact fun bad => clear qm (Or.symm bad)
    · exact clear pm
    · exact safe (by omega) pm qm ne
  have safeBottom : Noncrossing (bridges top) := bridgeList ▸ safe (by omega)
  have sum := closed_turn_sum top fixed unique safeTop safeBottom List.mem_cons_self (by
    intro p pm ne
    exact (noBetween ((List.mem_cons.mp pm).resolve_left ne)).1)
  have steps (j : Nat) (hj : j < rays.length) :
      directionOf (order.rank j, order.rank (j+1)) = if direction first rays j then 1 else -1 := by
    have step := order.step j hj
    cases dir : direction first rays j <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at step ⊢
    · exact ite_eq_right (Nat.not_lt_of_ge step.le)
    · exact ite_eq_left step
  have counts := total_pairRanks_balance order.rank rays k 1 (by decide) size steps
  rw [bridgeList] at sum
  change total (fixed :: pairRanks order.rank 1 k) - total bottom = _ at sum
  simp only [total, List.map_cons, List.sum_cons] at sum
  change directionOf fixed + total (pairRanks order.rank 1 k) - total bottom =
    2 * directionOf fixed at sum
  have apart : order.rank 0 ≠ order.rank n := by
    intro eq
    have indices := order.distinct (Nat.zero_le _) le_rfl eq
    omega
  change total bottom - total (pairRanks order.rank 1 k) = _ at counts
  change balance rays = if first ^^ decide (order.rank 0 < order.rank n) then 1 else -1
  by_cases up : order.rank 0 < order.rank n
  · have reverse : ¬ order.rank n < order.rank 0 := Nat.not_lt_of_ge up.le
    cases first <;> simp only [directionOf, fixed, reverse, up, decide_true,
      Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at sum counts ⊢ <;> omega
  · have reverse : order.rank n < order.rank 0 := lt_of_le_of_ne (Nat.le_of_not_gt up) apart.symm
    cases first <;> simp only [directionOf, fixed, reverse, up, decide_false,
      Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at sum counts ⊢ <;> omega

/-- The same odd-chain equation, expressed directly in terms of the
directions of the links. It also applies to a wall path with turns. -/
theorem alternating_sum_eq_endpoint_sign_of_odd_order {n : Nat} {advance : Nat → Bool}
    (odd : n % 2 = 1) (order : Order n advance) :
    (List.ofFn fun i : Fin n => if advance i.val ^^ decide (i.val % 2 = 1) then (1 : Int) else -1).sum =
      if order.rank 0 < order.rank n then 1 else -1 := by
  let labels := List.ofFn fun i : Fin n =>
    if advance i.val ^^ decide (i.val % 2 = 1) then Ray.north else Ray.south
  have length : labels.length = n := List.length_ofFn
  have reads (j : Nat) (bound : j < n) : direction false labels j = advance j := by
    unfold direction labels
    rw [List.getElem?_ofFn, dite_eq_left bound]
    cases adv : advance j <;> by_cases side : j % 2 = 1 <;> simp_all
  let other : Order labels.length (direction false labels) := {
    rank := order.rank
    distinct := fun a b => order.distinct (length ▸ a) (length ▸ b)
    step := fun j hj => by
      rw [reads j (length ▸ hj)]
      exact order.step j (length ▸ hj)
    links := fun a b => order.links (length ▸ a) (length ▸ b)
    startFree := fun j hj => order.startFree j (length ▸ hj)
    finishFree := fun j hj side => by
      rw [length]
      exact order.finishFree j (length ▸ hj) (length ▸ side)
  }
  have sums (rays : List Ray) : balance rays = (rays.map Ray.turn).sum := by
    induction rays with
    | nil => rfl
    | cons a tail ih => simp [balance, ih]
  have count := balance_eq_endpoint_sign_of_order_of_odd_length (length.symm ▸ odd) other
  change balance labels = if false ^^ decide (order.rank 0 < order.rank labels.length) then 1 else -1 at count
  rw [length, sums] at count
  simp only [labels, List.map_ofFn] at count
  have color (i : Fin n) :
      Ray.turn (if advance i.val ^^ decide (i.val % 2 = 1) then Ray.north else Ray.south) =
        if advance i.val ^^ decide (i.val % 2 = 1) then 1 else -1 := by split <;> rfl
  simpa only [Function.comp_def, color, Bool.false_xor, decide_eq_true_eq] using count

/-- For a chain of even length, balance is equivalent to the existence
of a noncrossing layer order with both end tunnels exposed. -/
theorem exists_order_iff_balance_of_even_length (first : Bool) (rays : List Ray)
    (even : rays.length % 2 = 0) :
    Nonempty (Order rays.length (direction first rays)) ↔ balance rays = 0 :=
  ⟨fun ⟨order⟩ => balance_eq_zero_of_order_of_even_length even order, exists_order_of_balance first rays⟩

end MapFolding.RayChain
