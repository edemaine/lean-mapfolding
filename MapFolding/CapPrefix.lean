import MapFolding.WordIntervalOrders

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

open TunnelInsertion in
/-- Two slots inside the cap at which an east turn can be prepended.
The old page opposite that turn must place the slots in one region. -/
structure TunnelWallOrder.CappedEastSlots
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (lo hi : Nat) : Prop where
  insideCap : (layout.wallRank (false,Fin.last n)).val < lo ∧
    hi ≤ (layout.wallRank (true,Fin.last n)).val
  initialInside : lo ≤ (layout.wallRank (false,0)).val ∧ (layout.wallRank (true,0)).val < hi
  laminar : ∀ p : Fin (n+1),
    BetweenSlot (layout.wallRank (false,p)).val (layout.wallRank (true,p)).val lo ↔
    BetweenSlot (layout.wallRank (false,p)).val (layout.wallRank (true,p)).val hi
  join : ∀ k : Fin n, k.val % 2 = 1 → ∀ a b : Bool,
    let e := link word k b
    BetweenSlot (layout.wallRank e.1).val (layout.wallRank e.2).val (if a then hi else lo) ↔
    BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a,0)).val
  initialRegion : ∀ k : Fin n, k.val % 2 = 0 → ∀ b : Bool,
    let e := link word k b
    BetweenSlot (layout.wallRank e.1).val (layout.wallRank e.2).val lo ↔
    BetweenSlot (layout.wallRank e.1).val (layout.wallRank e.2).val hi

open TunnelInsertion JunctionInterval in
/-- Insert the initial east turn at the specified slots inside the cap. -/
theorem TunnelWallOrder.prepend_east_of_capped_slots
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word)
    (cap : ∀ p ≠ Fin.last n, InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank (Fin.last n)))
    {lo hi : Nat} (fit : layout.CappedEastSlots lo hi) :
    ∃ extended : TunnelWallOrder first (Fin.cases .east word), extended.InitialWallsSameRegion ∧
      ∀ p ≠ Fin.last (n+1), InsideTunnel (wallInterval extended.wallRank p)
        (wallInterval extended.wallRank (Fin.last (n+1))) := by
  let labels : Fin (n+1) → Junction := Fin.cases .east word
  let suffix : JunctionInterval (n+1) n := ⟨1,by omega⟩
  have columns (p : Fin (n+2)) : p ∈ suffix.columns ↔ p ≠ 0 := by
    rw [suffix.mem_columns_iff_bounds]
    have size := p.isLt
    change 1 ≤ p.val ∧ p.val ≤ 1+n ↔ p ≠ 0
    constructor
    · intro h eq
      subst p
      exact (by omega : ¬ 1 ≤ 0) h.1
    · intro ne
      have pos := Fin.pos_iff_ne_zero.mpr ne
      exact ⟨by omega,by omega⟩
  have gap (p : Fin (n+1)) : suffix.gap p = p.succ := Fin.ext (by simp [suffix,JunctionInterval.gap,Nat.add_comm])
  have cut (k : Fin n) : suffix.junction k = k.succ := Fin.ext (by simp [suffix,JunctionInterval.junction,Nat.add_comm])
  have phase : tunnelPhase first labels (suffix.gap 0) = first := by
    rw [gap,tunnelPhase_succ]
    cases first <;> rfl
  have letters : suffix.letters labels = word := by
    funext k
    change labels (suffix.junction k) = word k
    rw [cut]
    rfl
  let typeEq : TunnelWallOrder first word =
      TunnelWallOrder (tunnelPhase first labels (suffix.gap 0)) (suffix.letters labels) :=
    congrArg₂ (fun f w => TunnelWallOrder f w) phase.symm letters.symm
  let oldLayout := cast typeEq layout
  obtain ⟨old,oldCoord⟩ := suffix.exists_partial_wall_order oldLayout
  have reads (a : Bool) (p : Fin (n+1)) :
      old.coord (a,p.succ) = (layout.wallRank (a,p)).val := by
    rw [← gap]
    exact (oldCoord (a,p)).trans (by
      have transported {f g : Bool} {u v : Fin n → Junction} (h : f = g) (read : u = v)
          (source : TunnelWallOrder g v) :
          ((cast (congrArg₂ (fun f w => TunnelWallOrder f w) h.symm read.symm) source).wallRank (a,p)).val =
            (source.wallRank (a,p)).val := by subst f; subst u; rfl
      exact transported phase letters layout)
  have absent : (0 : Fin (n+2)) ∉ suffix.columns := fun mem => (columns 0).mp mem rfl
  have incident {j : Fin (n+1)} (h : IncidentCut suffix.columns 0 j) : j = 0 := by
    rcases h with ⟨eq,_⟩ | ⟨eq,_⟩
    · apply Fin.ext
      exact congrArg (fun p : Fin (n+2) => p.val) eq
    · exact (Fin.succ_ne_zero j eq).elim
  have turns : EnclosingTurns suffix.columns 0 labels := by
    intro j h
    obtain rfl := incident h
    rfl
  have safe : InsertionSlots old 0 ∅ lo hi := by
    have ordered := layout.ordered 0
    refine ⟨by have := fit.initialInside; omega,?_,by simp,?_,?_⟩
    · intro p pm
      cases p using Fin.cases with
      | zero => exact (absent pm).elim
      | succ p => simpa only [reads] using fit.laminar p
    · intro j h
      obtain rfl := incident h
      change lo ≤ old.coord (false,(0 : Fin (n+1)).succ) ∧ old.coord (true,(0 : Fin (n+1)).succ) < hi
      simpa only [reads] using fit.initialInside
    · intro j k inc retained same a b
      obtain rfl := incident inc
      obtain ⟨s,rfl⟩ := suffix.junction_of_retained retained
      have side : s.val % 2 = 1 := by
        change 0 % 2 = (1+s.val) % 2 at same
        omega
      rw [cut]
      change BetweenSlot (old.coord (b,s.castSucc.succ))
          (old.coord (b ^^ (word s).switchWalls,s.succ.succ)) (if a then hi else lo) ↔
        BetweenWalls (old.coord (b,s.castSucc.succ)) (old.coord (b ^^ (word s).switchWalls,s.succ.succ))
          (old.coord (a,(0 : Fin (n+1)).succ))
      simpa only [link,reads] using fit.join s side a b
  let new := insertTunnel old absent turns safe
  have active (p : Fin (n+2)) : p ∈ insert 0 suffix.columns := by
    by_cases eq : p = 0
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((columns p).mpr eq))
  obtain ⟨extended,compares⟩ := new.complete active
  have compare (p q : Wall (n+1)) :
      (extended.wallRank p).val < (extended.wallRank q).val ↔ new.coord p < new.coord q :=
    compares (active p.2) (active q.2)
  have oldRank (a : Bool) (p : Fin (n+1)) :
      new.coord (a,p.succ) = 3 * (layout.wallRank (a,p)).val + 3 := by
    change insertCoord old.coord 0 lo hi (a,p.succ) = _
    simp [insertCoord,Fin.succ_ne_zero,reads]
  have newLow : new.coord (false,0) = 3*lo+1 := rfl
  have newHigh : new.coord (true,0) = 3*hi+2 := rfl
  refine ⟨extended,?_,?_⟩
  · intro k page b
    cases k using Fin.cases with
    | zero => simp at page
    | succ k =>
      have parity : k.val % 2 = 0 := by simp only [Fin.val_succ] at page; omega
      have same := fit.initialRegion k parity b
      change BetweenWalls (extended.wallRank (b,k.castSucc.succ)).val
          (extended.wallRank (b ^^ (word k).switchWalls,k.succ.succ)).val (extended.wallRank (false,0)).val ↔
        BetweenWalls (extended.wallRank (b,k.castSucc.succ)).val
          (extended.wallRank (b ^^ (word k).switchWalls,k.succ.succ)).val (extended.wallRank (true,0)).val
      simp only [BetweenWalls,compare,newLow,newHigh,oldRank]
      simp only [link] at same
      unfold BetweenSlot at same
      omega
  · intro q ne
    cases q using Fin.cases with
    | zero =>
      have limits := fit.insideCap
      have capAt : Fin.last (n+1) = (Fin.last n).succ := rfl
      simp only [InsideTunnel,wallInterval,capAt,compare,oldRank,newLow,newHigh]
      omega
    | succ p =>
      have limits := cap p (fun eq => ne (congrArg Fin.succ eq))
      have capAt : Fin.last (n+1) = (Fin.last n).succ := rfl
      simp only [InsideTunnel,wallInterval,capAt,compare,oldRank] at *
      omega

/-- A set of old columns occupying one interval inside the cap. The
initial tunnel belongs to the set. A joining-page link crossing the
interval has its inner endpoint inside the initial tunnel. -/
structure TunnelWallOrder.CappedEastBand
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (band : Finset (Fin (n+1))) : Prop where
  initial : 0 ∈ band
  noCap : Fin.last n ∉ band
  separated : ∀ q ∉ band, q ≠ Fin.last n →
    (∀ p ∈ band, BelowTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank p)) ∨
    (∀ p ∈ band, BelowTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q))
  internal : ∀ k : Fin n, k.val % 2 = 1 → ∀ b : Bool,
    let e := link word k b
    e.1.2 ∈ band → e.2.2 ∈ band → ∀ a : Bool,
      ¬ BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a,0)).val
  boundary : ∀ k : Fin n, k.val % 2 = 1 → ∀ b : Bool,
    let e := link word k b
    ∀ p q : Wall n, ((p = e.1 ∧ q = e.2) ∨ (p = e.2 ∧ q = e.1)) →
      p.2 ∈ band → q.2 ∉ band →
      (layout.wallRank (false,0)).val < (layout.wallRank p).val ∧
      (layout.wallRank p).val < (layout.wallRank (true,0)).val
  otherPage : ∀ k : Fin n, k.val % 2 = 0 → (k.castSucc ∈ band ↔ k.succ ∈ band)

open TunnelInsertion in
/-- The boundaries of a contiguous band supply the slots for a new
east turn when the links satisfy the stated port conditions. -/
theorem TunnelWallOrder.CappedEastBand.exists_slots
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {band : Finset (Fin (n+1))}
    (fit : layout.CappedEastBand band)
    (cap : ∀ p ≠ Fin.last n, InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank (Fin.last n))) :
    ∃ lo hi, layout.CappedEastSlots lo hi := by
  let rank (p : Wall n) := (layout.wallRank p).val
  obtain ⟨l,lm,left⟩ := Finset.exists_min_image band (fun p => rank (false,p)) ⟨0,fit.initial⟩
  obtain ⟨r,rm,right⟩ := Finset.exists_max_image band (fun p => rank (true,p)) ⟨0,fit.initial⟩
  let lo := rank (false,l)
  let hi := rank (true,r) + 1
  have capL := (cap l (fun e => fit.noCap (e ▸ lm))).1
  have capR := (cap r (fun e => fit.noCap (e ▸ rm))).2
  change rank (false,Fin.last n) < lo at capL
  change rank (true,r) < rank (true,Fin.last n) at capR
  have inside {p : Wall n} (mem : p.2 ∈ band) : lo ≤ rank p ∧ rank p < hi := by
    have l := left p.2 mem
    have r := right p.2 mem
    have ord : rank (false,p.2) < rank (true,p.2) := layout.ordered _
    rcases p with ⟨a,q⟩
    cases a <;> exact ⟨by exact l.trans (by first | exact le_rfl | exact ord.le),by
      first | exact Nat.lt_succ_of_le r | exact ord.trans (Nat.lt_succ_of_le r)⟩
  have outside {p : Wall n} (absent : p.2 ∉ band) : rank p < lo ∨ hi ≤ rank p := by
    rcases p with ⟨a,q⟩
    by_cases atCap : q = Fin.last n
    · subst q
      cases a
      · exact Or.inl capL
      · exact Or.inr (Nat.succ_le_of_lt capR)
    · rcases fit.separated q absent atCap with below | above
      · have h : rank (true,q) < lo := below l lm
        cases a
        · exact Or.inl ((layout.ordered q).trans h)
        · exact Or.inl h
      · have h : rank (true,r) < rank (false,q) := above r rm
        cases a
        · exact Or.inr (Nat.succ_le_of_lt h)
        · exact Or.inr (Nat.succ_le_of_lt (h.trans (layout.ordered q)))
  have pL := (inside (p := (false,0)) fit.initial).1
  have pR := (inside (p := (true,0)) fit.initial).2
  have ordered : rank (false,0) < rank (true,0) := layout.ordered _
  refine ⟨lo,hi,⟨capL,Nat.succ_le_of_lt capR⟩,⟨pL,pR⟩,?_,?_,?_⟩
  · intro q
    by_cases mem : q ∈ band
    · have low := inside (p := (false,q)) mem
      have high := inside (p := (true,q)) mem
      change BetweenSlot (rank (false,q)) (rank (true,q)) lo ↔
        BetweenSlot (rank (false,q)) (rank (true,q)) hi
      unfold BetweenSlot
      omega
    · have low := outside (p := (false,q)) mem
      have high := outside (p := (true,q)) mem
      change BetweenSlot (rank (false,q)) (rank (true,q)) lo ↔
        BetweenSlot (rank (false,q)) (rank (true,q)) hi
      unfold BetweenSlot
      omega
  · intro k page a b e
    change BetweenSlot (rank e.1) (rank e.2) (if a then hi else lo) ↔
      BetweenWalls (rank e.1) (rank e.2) (rank (a,0))
    by_cases leftMem : e.1.2 ∈ band <;> by_cases rightMem : e.2.2 ∈ band
    · have left := inside leftMem
      have right := inside rightMem
      have free := fit.internal k page b leftMem rightMem a
      change ¬ BetweenWalls (rank e.1) (rank e.2) (rank (a,0)) at free
      cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> unfold BetweenSlot BetweenWalls at * <;> omega
    · have left := inside leftMem
      have right := outside rightMem
      have side := fit.boundary k page b e.1 e.2 (Or.inl ⟨rfl,rfl⟩) leftMem rightMem
      change rank (false,0) < rank e.1 ∧ rank e.1 < rank (true,0) at side
      cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> unfold BetweenSlot BetweenWalls <;> omega
    · have left := outside leftMem
      have right := inside rightMem
      have side := fit.boundary k page b e.2 e.1 (Or.inr ⟨rfl,rfl⟩) rightMem leftMem
      change rank (false,0) < rank e.2 ∧ rank e.2 < rank (true,0) at side
      cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> unfold BetweenSlot BetweenWalls <;> omega
    · have left := outside leftMem
      have right := outside rightMem
      cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> unfold BetweenSlot BetweenWalls <;> omega
  · intro k page b e
    change BetweenSlot (rank e.1) (rank e.2) lo ↔ BetweenSlot (rank e.1) (rank e.2) hi
    have sides : e.1.2 ∈ band ↔ e.2.2 ∈ band := fit.otherPage k page
    by_cases mem : e.1.2 ∈ band
    · have left := inside mem
      have right := inside (sides.mp mem)
      unfold BetweenSlot
      omega
    · have left := outside mem
      have right := outside (fun h => mem (sides.mpr h))
      unfold BetweenSlot
      omega

end MapFolding
