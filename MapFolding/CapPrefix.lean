import MapFolding.SuffixWallOrder

namespace MapFolding

open StackAssembly TunnelWallOrder

/-- Both initial walls lie between the same existing links on the page
where a preceding junction would attach. -/
def TunnelWallOrder.InitialWallsSameRegion {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) : Prop :=
  ∀ k : Fin n, k.val % 2 = 1 → ∀ b : Bool,
    let e := link word k b
    BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (false,0)).val ↔
    BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (true,0)).val

private theorem prepend_phase {n : Nat} (word : Fin n → Junction) (j : Junction) (phase : Bool)
    (k : Fin (n+1)) :
    tunnelPhase phase (Fin.cases j word) k.succ = tunnelPhase (phase ^^ j.switchWalls) word k := by
  induction k using Fin.induction with
  | zero => rw [tunnelPhase_succ]; rfl
  | succ k ih =>
    rw [tunnelPhase_succ, tunnelPhase_succ]
    change (tunnelPhase phase (Fin.cases j word) k.castSucc.succ ^^ (word k).switchWalls) = _
    exact congrArg (fun b => b ^^ (word k).switchWalls) ih

set_option maxHeartbeats 1200000 in
private theorem prepend_of_initial_region
    {n : Nat} {phase : Bool} {word : Fin n → Junction} {j : Junction} (noEast : j ≠ .east)
    (layout : TunnelWallOrder (phase ^^ j.switchWalls) word) (region : layout.InitialWallsSameRegion)
    (positive : 0 < n)
    (cap : ∀ p ≠ Fin.last n, InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank (Fin.last n))) :
    ∃ extended : TunnelWallOrder phase (Fin.cases j word), extended.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last (n+1), InsideTunnel (wallInterval extended.wallRank p)
        (wallInterval extended.wallRank (Fin.last (n+1))) := by
  let labels : Fin (n+1) → Junction := Fin.cases j word
  let rank (a : Bool) (p : Fin (n+1)) := (layout.wallRank (a,p)).val
  let low := rank false 0
  let high := rank true 0
  have oldOrdered (p : Fin (n+1)) : rank false p < rank true p := layout.ordered p
  let above := match j with
    | .north => phase
    | .south => !phase
    | _ => false
  let anchor (a : Bool) : Nat := if a then high else low
  let base := if j = .west then 4*low+3 else if above then 4*high+3 else 4*low
  let new (a : Bool) : Nat := base + a.toNat
  let coord (p : Wall (n+1)) : Nat :=
    Fin.cases (new p.1) (fun t => 4 * rank p.1 t + 2) p.2
  have fresh (a : Bool) : coord (a,0) = new a := rfl
  have retained (a : Bool) (p : Fin (n+1)) : coord (a,p.succ) = 4*rank a p+2 := rfl
  have scale {a b : Bool} {p q : Fin (n+1)} :
      coord (a,p.succ) < coord (b,q.succ) ↔ rank a p < rank b q := by
    rw [retained,retained]
    omega
  have lowHigh : low < high := oldOrdered 0
  have offset (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have pair (a : Bool) : (if j = .west then 4*low+3 ≤ new a ∧ new a ≤ 4*low+4
      else if above then 4*high+3 ≤ new a ∧ new a ≤ 4*high+4
      else 4*low ≤ new a ∧ new a ≤ 4*low+1) := by
    have bound := offset a
    by_cases west : j = .west <;> cases side : above <;>
      simp only [new,base,west,side,Bool.false_eq_true,↓reduceIte] <;> omega
  have noSplit (a b c : Bool) (p : Fin (n+1)) :
      (new a < coord (c,p.succ) ↔ new b < coord (c,p.succ)) ∧
      (coord (c,p.succ) < new a ↔ coord (c,p.succ) < new b) ∧
      new a ≠ coord (c,p.succ) := by
    rw [retained]
    have ha := pair a
    have hb := pair b
    by_cases west : j = .west <;> cases side : above <;>
      simp only [west,side,Bool.false_eq_true,↓reduceIte] at ha hb <;> omega
  have adjacent (a c : Bool) {p : Fin (n+1)} (positive : p ≠ 0) :
      let r := anchor (decide (j ≠ .west) && above)
      (new a < coord (c,p.succ) ↔ r < rank c p) ∧
      (coord (c,p.succ) < new a ↔ rank c p < r) := by
    intro r
    have neL : rank c p ≠ low := fun eq =>
      positive (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
    have neH : rank c p ≠ high := fun eq =>
      positive (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
    rw [retained]
    have ha := pair a
    change (new a < 4*rank c p+2 ↔ anchor (decide (j ≠ .west) && above) < rank c p) ∧
      (4*rank c p+2 < new a ↔ rank c p < anchor (decide (j ≠ .west) && above))
    by_cases west : j = .west <;> cases side : above <;>
      simp [west,side,anchor] at ha ⊢ <;> omega
  have ordered (p : Fin (n+2)) : coord (false,p) < coord (true,p) := by
    cases p using Fin.cases with
    | zero => simp [fresh,new]
    | succ p => exact scale.mpr (oldOrdered p)
  have injective : Function.Injective coord := by
    rintro ⟨a,p⟩ ⟨b,q⟩ same
    cases p using Fin.cases <;> cases q using Fin.cases
    · rw [fresh,fresh] at same
      have bits : a.toNat = b.toNat := Nat.add_left_cancel same
      have eq : a = b := by
        cases a <;> cases b
        · rfl
        · change 0 = 1 at bits
          omega
        · change 1 = 0 at bits
          omega
        · rfl
      rw [eq]
    · exact ((noSplit a a b _).2.2 same).elim
    · exact ((noSplit b b a _).2.2 same.symm).elim
    · rename_i p q
      rw [retained,retained] at same
      have eq : rank a p = rank b q := by omega
      have walls := layout.distinct (Fin.ext eq)
      exact congrArg (fun p : Wall n => (p.1,p.2.succ)) walls
  have freshLaminar (p : Fin (n+1)) :
      LaminarTunnels (coordinateInterval coord 0) (coordinateInterval coord p.succ) := by
    have lo := noSplit false true false p
    have hi := noSplit false true true p
    have ord := ordered p.succ
    unfold LaminarTunnels BelowTunnel InsideTunnel coordinateInterval
    simp only [fresh]
    omega
  have laminar (p q : Fin (n+2)) (ne : p ≠ q) :
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q) := by
    cases p using Fin.cases <;> cases q using Fin.cases
    · exact (ne rfl).elim
    · exact freshLaminar _
    · exact (freshLaminar _).symm
    · simpa only [LaminarTunnels,BelowTunnel,InsideTunnel,coordinateInterval,scale,wallInterval,rank] using
        (layout.laminar (fun eq => ne (congrArg Fin.succ eq)))
  have step (k : Fin (n+1)) :
      TunnelStep (labels k) (tunnelPhase phase labels k.castSucc)
        (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ) := by
    cases k using Fin.cases with
    | zero =>
      change TunnelStep j phase (new false,new true) (4*low+2,4*high+2)
      have l := pair false
      have h := pair true
      cases j <;> cases phase <;>
        simp [above,TunnelStep,BelowTunnel,InsideTunnel] at noEast l h ⊢ <;>
        omega
    | succ k =>
      have ph : tunnelPhase phase labels k.succ.castSucc =
          tunnelPhase (phase ^^ j.switchWalls) word k.castSucc := prepend_phase word j phase k.castSucc
      rw [ph]
      change TunnelStep (word k) _ (coordinateInterval coord k.castSucc.succ)
        (coordinateInterval coord k.succ.succ)
      cases tag : word k <;> cases below : tunnelPhase (phase ^^ j.switchWalls) word k.castSucc <;>
        simpa only [tag,below,TunnelStep,coordinateInterval,BelowTunnel,InsideTunnel,
          Bool.false_eq_true,↓reduceIte,scale,wallInterval,rank] using layout.step k
  let liftWall (p : Wall n) : Wall (n+1) := (p.1,p.2.succ)
  have liftLink (k : Fin n) (a : Bool) :
      link labels k.succ a = (liftWall (link word k a).1,liftWall (link word k a).2) := rfl
  have firstLink (a : Bool) :
      link labels 0 a = ((a,0),(a ^^ j.switchWalls,(0 : Fin (n+1)).succ)) := rfl
  have boundary (k : Fin n) (page : k.val % 2 = 1) (a b : Bool) :
      ¬ linkCrosses coord (link labels 0 a) (link labels k.succ b) := by
    rw [firstLink,liftLink]
    let l := (link word k b).1
    let r := (link word k b).2
    have before : l.2 ≠ 0 := by
      intro zero
      have val : k.val = 0 := congrArg Fin.val zero
      omega
    have after : r.2 ≠ 0 := Fin.succ_ne_zero k
    let c := a ^^ j.switchWalls
    let seam := decide (j ≠ .west) && above
    have lh := adjacent a l.1 before
    have rh := adjacent a r.1 after
    have within : BetweenWalls (rank l.1 l.2) (rank r.1 r.2) (anchor seam) ↔
        BetweenWalls (rank l.1 l.2) (rank r.1 r.2) (rank c 0) := by
      have same : BetweenWalls (rank l.1 l.2) (rank r.1 r.2) low ↔
          BetweenWalls (rank l.1 l.2) (rank r.1 r.2) high := region k page b
      have anchorEq (x : Bool) : anchor x = rank x 0 := by cases x <;> rfl
      rw [← anchorEq c]
      cases c <;> cases seam <;> simp only [anchor,Bool.false_eq_true,↓reduceIte] <;>
        first | exact same | exact same.symm
    have inNew : BetweenWalls (coord (liftWall l)) (coord (liftWall r)) (new a) ↔
        BetweenWalls (rank l.1 l.2) (rank r.1 r.2) (anchor seam) := by
      exact or_congr (and_congr lh.2 rh.1) (and_congr rh.2 lh.1)
    have inOld : BetweenWalls (coord (liftWall l)) (coord (liftWall r))
        (coord (c,(0 : Fin (n+1)).succ)) ↔ BetweenWalls (rank l.1 l.2) (rank r.1 r.2) (rank c 0) :=
      or_congr (and_congr scale scale) (and_congr scale scale)
    change ¬ Alternates (new a) (coord (c,(0 : Fin (n+1)).succ)) (coord (liftWall l)) (coord (liftWall r))
    have eq := inNew.trans (within.trans inOld.symm)
    unfold BetweenWalls Alternates at *
    omega
  have links (j k : Fin (n+1)) (ne : j ≠ k) (page : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link labels j a) (link labels k b) := by
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact (ne rfl).elim
    · exact boundary _ (by simp only [Fin.val_zero,Fin.val_succ] at page; omega) a b
    · exact fun cross => boundary _ (by simp only [Fin.val_zero,Fin.val_succ] at page; omega) b a cross.symm
    · rename_i j k
      rw [liftLink,liftLink]
      exact (not_congr (alternates_of_comparisons (f := fun p : Wall n => coord (liftWall p))
        (g := fun p => (layout.wallRank p).val) (fun p q => scale) _ _ _ _)).mpr
          (layout.links j k (fun eq => ne (congrArg Fin.succ eq)) (by simp only [Fin.val_succ] at page; omega) a b)
  obtain ⟨extended,compare⟩ := exists_wall_order_of_coordinates coord injective ordered
    (fun ne => laminar _ _ ne) step links
  refine ⟨extended,?_,?_⟩
  · intro k page b
    cases k using Fin.cases with
    | zero => simp at page
    | succ k =>
      rw [liftLink]
      let l := (link word k b).1
      let r := (link word k b).2
      have ll := noSplit false true l.1 l.2
      have rr := noSplit false true r.1 r.2
      simp only [BetweenWalls, ← Fin.lt_def, compare,fresh]
      exact or_congr (and_congr ll.2.1 rr.1) (and_congr rr.2.1 ll.1)
  · intro p ne
    have last : Fin.last (n+1) = (Fin.last n).succ := rfl
    rw [last] at ne ⊢
    cases p using Fin.cases with
    | zero =>
      have notStart : (0 : Fin (n+1)) ≠ Fin.last n := by
        intro eq
        have val := congrArg Fin.val eq
        simp at val
        omega
      obtain ⟨before,after⟩ := cap 0 notStart
      change rank false (Fin.last n) < low at before
      change high < rank true (Fin.last n) at after
      have l := pair false
      have h := pair true
      simp only [InsideTunnel,wallInterval,← Fin.lt_def,compare,fresh,retained]
      by_cases west : j = .west <;> cases side : above <;>
        simp only [west,side,Bool.false_eq_true,↓reduceIte] at l h <;> omega
    | succ q =>
      have inside := cap q (fun e => ne (congrArg Fin.succ e))
      simpa only [InsideTunnel,wallInterval,← Fin.lt_def,compare,scale,rank] using inside

/-- A nonempty capped stack can be preceded by rays and west turns if
its initial walls share a region on the joining page. The new initial
walls share a region and the original cap continues to enclose every
column. -/
theorem TunnelWallOrder.prepend_no_east_with_initial_region_and_cap
    {word : List Junction} (positive : word ≠ [])
    (start : ∃ (phase : Bool) (layout : TunnelWallOrder phase word.get), layout.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last word.length, InsideTunnel (wallInterval layout.wallRank p)
        (wallInterval layout.wallRank (Fin.last word.length)))
    (leading : List Junction) (noEast : .east ∉ leading) :
    ∃ (phase : Bool) (layout : TunnelWallOrder phase (leading ++ word).get), layout.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last (leading ++ word).length, InsideTunnel (wallInterval layout.wallRank p)
        (wallInterval layout.wallRank (Fin.last (leading ++ word).length)) := by
  induction leading with
  | nil => exact start
  | cons j leading ih =>
    obtain ⟨oldPhase,layout,region,cap⟩ := ih (fun mem => noEast (List.mem_cons_of_mem _ mem))
    let middle := leading ++ word
    let phase := oldPhase ^^ j.switchWalls
    have initial : (phase ^^ j.switchWalls) = oldPhase := by
      cases oldPhase <;> cases j <;> rfl
    have labels : Fin.cases j middle.get = (j :: middle).get := by
      funext k
      cases k using Fin.cases <;> rfl
    have positive : 0 < middle.length := by
      simp only [middle,List.length_append]
      have := List.length_pos_of_ne_nil positive
      omega
    have prepared : ∃ layout : TunnelWallOrder (phase ^^ j.switchWalls) middle.get,
        layout.InitialWallsSameRegion ∧ ∀ p ≠ Fin.last middle.length,
          InsideTunnel (wallInterval layout.wallRank p)
            (wallInterval layout.wallRank (Fin.last middle.length)) := by
      rw [initial]
      exact ⟨layout,region,cap⟩
    obtain ⟨old,oldRegion,oldCap⟩ := prepared
    have ready := prepend_of_initial_region (phase := phase) (j := j)
      (fun eq => noEast (eq ▸ List.mem_cons_self)) old oldRegion positive oldCap
    rw [labels] at ready
    obtain ⟨result,newRegion,newCap⟩ := ready
    exact ⟨phase,result,newRegion,newCap⟩

end MapFolding
