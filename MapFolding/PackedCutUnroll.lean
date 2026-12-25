import MapFolding.PackedPeakCut

/-! Unroll across any rank cut between outermost tunnels without any
chain or fork-free hypothesis. Because a rank cut partitions the roots
into only two sides, `Copies.Order.planar` applies automatically.
Differencing the resulting signed flux at `depth s u` and `depth s u + 1`
yields a root-constant algebraic potential for every root `u`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b u : Column w} {i j : Fin w.length} {d f : Bool}
    {r : Column w → Column w} {t : Nat}

/-- Side of the rank threshold `t` occupied by the root of `a`. -/
def cutSide (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (a : Column w) : Nat :=
  if depth s (r a) < t then 0 else 1

/-- Copy index obtained by reflecting across page `p` whenever the word
crosses the rank threshold `t`. -/
def cutTag (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat) :
    Column w → Int :=
  Fin.induction 0 fun i k =>
    if cutSide s r t i.castSucc = cutSide s r t i.succ then k
    else ((i.val % 2 : Nat) : Int) - k

theorem cutTag_step (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (i : Fin w.length) :
    cutTag s r t i.succ =
      if cutSide s r t i.castSucc = cutSide s r t i.succ then cutTag s r t i.castSucc
      else ((i.val % 2 : Nat) : Int) - cutTag s r t i.castSucc :=
  Fin.induction_succ ..

def sideBlock (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (x : Walls w) : Nat :=
  cutSide s r t x.2

def sideCopy (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (x : Walls w) : Int :=
  cutTag s r t x.2

private theorem cutSide_lt_two (s : TunnelWallOrder first w.get)
    (r : Column w → Column w) (t : Nat) (a : Column w) :
    cutSide s r t a = 0 ∨ cutSide s r t a = 1 := by
  unfold cutSide
  split <;> simp

private theorem Forest.cutOrder (F : Forest s r) (t : Nat) :
    ∃ rank : Walls w → Fin (2*(w.length+1)), Function.Injective rank ∧
      Copies.Order (oldRank s) (sideBlock s r t) (sideCopy s r t) (fun x => (rank x).val) := by
  let key := fun x : Walls w => toLex (sideBlock s r t x,toLex (sideCopy s r t x,oldRank s x))
  have inj : Function.Injective key := by
    intro a b eq
    exact s.distinct (Fin.ext (congrArg Prod.snd
      (toLex.injective (congrArg Prod.snd (toLex.injective eq)))))
  obtain ⟨rank,dist,cmp⟩ := exists_rank_of_coordinates (n := 2*(w.length+1))
    (by simp [Walls,Column,Fintype.card_prod]) inj
  refine ⟨rank,dist,?_,?_⟩
  · rintro ⟨d,a⟩ ⟨f,b⟩ lt
    have dlt : depth s (r a) < depth s (r b) := by
      simp only [sideBlock,cutSide] at lt
      split at lt <;> split at lt <;> omega
    have ne : r a ≠ r b := fun eq => dlt.ne (congrArg (depth s) eq)
    exact (F.apart ne).order (F.under a) (F.under b) d f dlt
  · intro x y
    rw [← Fin.lt_def,cmp]
    simp only [key,Prod.Lex.toLex_lt_toLex]

private theorem cutTag_link (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (i : Fin w.length) (d f : Bool) :
    Copies.Link (sideBlock s r t) (sideCopy s r t) ((i.val % 2 : Nat) : Int)
      (d,i.castSucc) (f,i.succ) := by
  simp only [Copies.Link,sideBlock,sideCopy,cutTag_step]
  by_cases eq : cutSide s r t i.castSucc = cutSide s r t i.succ
  · simp [eq]
  · simp only [ite_eq_right eq]
    exact .inr ⟨eq,by omega⟩

private theorem Forest.cutLinks {rank : Walls w → Fin (2*(w.length+1))}
    (o : Copies.Order (oldRank s) (sideBlock s r t) (sideCopy s r t) (fun x => (rank x).val))
    (ne : i ≠ j) (page : i.val % 2 = j.val % 2) (d f : Bool) :
    ¬ Alternates (rank (d,i.castSucc)).val (rank (d ^^ (w.get i).switchWalls,i.succ)).val
      (rank (f,j.castSucc)).val (rank (f ^^ (w.get j).switchWalls,j.succ)).val := by
  have k := cutTag_link s r t j f (f ^^ (w.get j).switchWalls)
  rw [← page] at k
  refine o.planar (cutTag_link s r t i _ _) k ?_ (s.links i j ne page d f)
  intro a b x y _ _ eq diff diff'
  have ha := cutSide_lt_two s r t a.2
  have hb := cutSide_lt_two s r t b.2
  have hx := cutSide_lt_two s r t x.2
  have hy := cutSide_lt_two s r t y.2
  simp only [sideBlock] at eq diff diff' ⊢
  omega

/-- Unroll a stack across an arbitrary rank threshold `t` between roots,
requiring no chain or fork-free hypothesis. -/
theorem Forest.cutUnroll (F : Forest s r) (t : Nat) :
    ∃ z : TunnelWallOrder first w.get,
      ∀ a b, Inner z a b ↔ Inner s a b ∧ cutTag s r t a = cutTag s r t b := by
  obtain ⟨rank,dist,o⟩ := F.cutOrder t
  have cmp {a b} (same : cutSide s r t a = cutSide s r t b → cutTag s r t a = cutTag s r t b)
      (d f) : (rank (d,a)).val < (rank (f,b)).val ↔ wallAt s d a < wallAt s f b :=
    o.same (x := (d,a)) (y := (f,b)) same
  have both {a b} (same : cutSide s r t a = cutSide s r t b → cutTag s r t a = cutTag s r t b) :
      (BelowTunnel (wallInterval rank a) (wallInterval rank b) ↔
        BelowTunnel (wallInterval s.wallRank a) (wallInterval s.wallRank b)) ∧
      (InsideTunnel (wallInterval rank a) (wallInterval rank b) ↔ Inner s a b) := by
    have rev : cutSide s r t b = cutSide s r t a → cutTag s r t b = cutTag s r t a :=
      fun eq => (same eq.symm).symm
    exact ⟨cmp same true false,and_congr (cmp rev false false) (cmp same true true)⟩
  have sep {a b} (eq : cutSide s r t a = cutSide s r t b) (lt : cutTag s r t a < cutTag s r t b) :
      BelowTunnel (wallInterval rank a) (wallInterval rank b) :=
    o.across (x := (true,a)) (y := (false,b)) eq lt
  have ord (a) : rank (false,a) < rank (true,a) :=
    (cmp (a := a) (b := a) (fun _ => rfl) false true).mpr (s.ordered a)
  have lam {a b} (ne : a ≠ b) : LaminarTunnels (wallInterval rank a) (wallInterval rank b) := by
    by_cases h : cutSide s r t a = cutSide s r t b → cutTag s r t a = cutTag s r t b
    · have k := both (a := b) (b := a) (fun eq => (h eq.symm).symm)
      exact (s.laminar ne).imp (both h).1.mpr (Or.imp k.1.mpr (Or.imp (both h).2.mpr k.2.mpr))
    push Not at h
    rcases lt_or_gt_of_ne h.2 with lt | lt
    · exact .inl (sep h.1 lt)
    · exact .inr (.inl (sep h.1.symm lt))
  have step (j : Fin w.length) : TunnelStep (w.get j) (tunnelPhase first w.get j.castSucc)
      (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have h : cutSide s r t j.castSucc = cutSide s r t j.succ →
        cutTag s r t j.castSucc = cutTag s r t j.succ := by
      intro eq
      rw [cutTag_step,ite_eq_left eq]
    have k := both (a := j.succ) (b := j.castSucc) (fun eq => (h eq.symm).symm)
    cases letter : w.get j <;> cases ph : tunnelPhase first w.get j.castSucc <;>
      simpa only [letter,ph,TunnelStep,↓reduceIte,Bool.false_eq_true,(both h).1,(both h).2,
        k.1,k.2,Inner] using s.step j
  let z : TunnelWallOrder first w.get :=
    ⟨rank,dist,ord,fun ne => lam ne,step,fun _ _ ne page => Forest.cutLinks o ne page⟩
  refine ⟨z,?_⟩
  intro a b
  constructor
  · intro h
    have same : cutSide s r t a = cutSide s r t b → cutTag s r t a = cutTag s r t b := by
      intro eq
      by_contra diff
      have ol := ord a
      have or' := ord b
      have sub : InsideTunnel (wallInterval rank a) (wallInterval rank b) := h
      have dis := (lt_or_gt_of_ne diff).imp (sep eq) (sep eq.symm)
      simp only [BelowTunnel,InsideTunnel,wallInterval,Fin.lt_def] at dis sub ol or'
      omega
    have old := (both same).2.mp h
    exact ⟨old,same (congrArg (fun x => if depth s x < t then 0 else 1) (F.same (.inr old)))⟩
  · rintro ⟨old,eq⟩
    exact (both (a := a) (b := b) (fun _ => eq)).2.mpr old

/-- At minimal containments, the cut-unrolling tag is constant on each root subtree. -/
theorem MinimalContainments.cutTag_const (red : MinimalContainments s) (F : Forest s r)
    (t : Nat) (a : Column w) : cutTag s r t a = cutTag s r t (r a) := by
  obtain ⟨z,sub⟩ := F.cutUnroll t
  rcases F.under a with eq | inn
  · exact congrArg _ eq
  · exact ((sub a (r a)).mp (red z (fun _ _ h => ((sub _ _).mp h).1) inn)).2

/-- Signed flux across the rank cut `t`: equals `cutTag` on side 1 and `-cutTag` on side 0. -/
def cutFlux (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (a : Column w) : Int :=
  if cutSide s r t a = 1 then cutTag s r t a else -cutTag s r t a

theorem cutFlux_step (s : TunnelWallOrder first w.get) (r : Column w → Column w) (t : Nat)
    (i : Fin w.length) :
    cutFlux s r t i.succ - cutFlux s r t i.castSucc =
      (i.val % 2 : ℤ) * ((cutSide s r t i.succ : ℤ) - (cutSide s r t i.castSucc : ℤ)) := by
  have h1 := cutSide_lt_two s r t i.castSucc
  have h2 := cutSide_lt_two s r t i.succ
  have step := cutTag_step s r t i
  unfold cutFlux
  rcases h1 with l | l <;> rcases h2 with u | u <;> simp [l,u] at step ⊢ <;> omega

theorem MinimalContainments.cutFlux_const (red : MinimalContainments s) (F : Forest s r)
    (t : Nat) (eq : r a = r b) : cutFlux s r t a = cutFlux s r t b := by
  have hs : cutSide s r t a = cutSide s r t b := by unfold cutSide; rw [eq]
  have ht : cutTag s r t a = cutTag s r t b := by
    rw [red.cutTag_const F t a,red.cutTag_const F t b,eq]
  unfold cutFlux
  rw [hs,ht]

private theorem cutSide_diff (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (a u : Column w) :
    (cutSide s r (depth s u) a : ℤ) - (cutSide s r (depth s u + 1) a : ℤ) =
      if r a = u then 1 else 0 := by
  unfold cutSide
  by_cases eq : r a = u
  · simp [eq]
  · have ne : depth s (r a) ≠ depth s u := fun h => eq (depth_inj s h)
    simp only [eq,↓reduceIte]
    split <;> split <;> omega

/-- At minimal containments, every root `u` admits a root-constant algebraic
potential recording the parity-weighted net crossings into `u`. -/
theorem MinimalContainments.rootPotential (red : MinimalContainments s) (F : Forest s r) :
    ∃ H : Column w → Column w → ℤ,
      (∀ ⦃a b : Column w⦄, r a = r b → ∀ u, H a u = H b u) ∧
      (∀ (i : Fin w.length) (u : Column w),
        H i.succ u - H i.castSucc u =
          (i.val % 2 : ℤ) *
            ((if r i.succ = u then 1 else 0) - (if r i.castSucc = u then 1 else 0))) := by
  refine ⟨fun a u => cutFlux s r (depth s u) a - cutFlux s r (depth s u + 1) a,
    fun _ _ eq u => by dsimp only; rw [red.cutFlux_const F (depth s u) eq,
      red.cutFlux_const F (depth s u + 1) eq],?_⟩
  intro i u
  dsimp only
  have h1 := cutFlux_step s r (depth s u) i
  have h2 := cutFlux_step s r (depth s u + 1) i
  have d1 := cutSide_diff s r i.succ u
  have d2 := cutSide_diff s r i.castSucc u
  have lin :
      (cutFlux s r (depth s u) i.succ - cutFlux s r (depth s u + 1) i.succ) -
      (cutFlux s r (depth s u) i.castSucc - cutFlux s r (depth s u + 1) i.castSucc) =
      (cutFlux s r (depth s u) i.succ - cutFlux s r (depth s u) i.castSucc) -
      (cutFlux s r (depth s u + 1) i.succ - cutFlux s r (depth s u + 1) i.castSucc) := by omega
  rw [lin,h1,h2,← mul_sub,← d1,← d2]
  congr 1
  omega

end MapFolding.RayDiagram.Sweep.Packed
