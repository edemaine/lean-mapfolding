import MapFolding.SweepStack

/-! Overlapping runs inherit a consistent order from the static stack.
At a simultaneous move the two links on the same page prevent a reversal. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {x : WordPoint w → Nat} {a b c d : Column w} {t : Nat}

theorem Placement.unique (p : Placement s x) (ha : Live x t a) (hb : Live x t b)
    (same : gapRun w a = gapRun w b) : a = b := by
  by_contra ne
  exact DiagramCut.gap_run_ne_of_overlap p.gaps ne (ha.overlap hb) same

def Move (x : WordPoint w → Nat) (t : Nat) (a b : Column w) (j : Fin w.length) : Prop :=
  (w.get j).switchWalls = true ∧ x (markerPoint j) = t+1 ∧
  (a = j.castSucc ∧ b = j.succ ∨ a = j.succ ∧ b = j.castSucc)

theorem Placement.move (p : Placement s x) (ha : Live x t a) (hb : Live x (t+1) b)
    (same : gapRun w a = gapRun w b) (ne : a ≠ b) : ∃ j, Move x t a b j := by
  have endA : x (gapRight w a) = t+1 := by
    by_contra diff
    exact ne (p.unique (t := t+1) (by unfold Live at ha ⊢; omega) hb same)
  have startB : x (gapLeft w b) = t+1 := by
    by_contra diff
    exact ne (p.unique ha (by unfold Live at hb ⊢; omega) same)
  have no : ¬ IsStation w (gapRight w a) := fun st =>
    station_not_two_sided p.gaps p.turn_overlap (p.stations st (endA.trans startB.symm)) st
  obtain ⟨j, mark, ray⟩ := exists_ray_of_not_station no
  have atJ := (congrArg x mark).trans endA
  have run := endpoint_run (Or.inr rfl) mark ray
  obtain ⟨le,ri⟩ := adjacent_ray_gaps j ray
  obtain ⟨l,r⟩ := adjacent_ray_runs j ray
  have old := p.gaps (leftTunnelColumn w j)
  have new := p.gaps (rightTunnelColumn w j)
  have u := (congrArg x le).trans atJ
  have v := (congrArg x ri).trans atJ
  have A := p.unique ha (by unfold Live; omega) (run.trans l.symm)
  have B := p.unique hb (by unfold Live; omega) (same.symm.trans (run.trans r.symm))
  refine ⟨j, ray, atJ, ?_⟩
  rw [A,B]
  cases e : goingRight w j.val <;> simp [leftTunnelColumn, rightTunnelColumn, e]

theorem Move.apart {j : Fin w.length} (m : Move x t a b j) (layout : TunnelWallOrder first w.get) :
    let f := wallInterval layout.wallRank
    BelowTunnel (f a) (f b) ∨ BelowTunnel (f b) (f a) := by
  have sep := layout.disjoint_ray_columns j m.1
  rcases m.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases dir : goingRight w j.val <;>
    simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using sep

theorem Move.not_inner {j : Fin w.length} (m : Move x t a b j) (layout : TunnelWallOrder first w.get) :
    ¬ Inner layout a b ∧ ¬ Inner layout b a := by
  have h1 : (wallInterval layout.wallRank a).1 < (wallInterval layout.wallRank a).2 := layout.ordered _
  have h2 : (wallInterval layout.wallRank b).1 < (wallInterval layout.wallRank b).2 := layout.ordered _
  have sep := m.apart layout
  simp only [Inner, InsideTunnel, BelowTunnel] at sep ⊢
  omega

theorem Placement.preserve (p : Placement s x) (ha : Live x t a) (hb : Live x t b)
    (hc : Live x (t+1) c) (hd : Live x (t+1) d)
    (ac : gapRun w a = gapRun w c) (bd : gapRun w b = gapRun w d)
    (ab : Inner s a b) : Inner s c d := by
  have diff : gapRun w a ≠ gapRun w b := by
    intro eq
    obtain rfl := p.unique ha hb eq
    exact ab.asymm ab
  have ne : c ≠ d := fun eq => diff (ac.trans ((congrArg (gapRun w) eq).trans bd.symm))
  refine (p.chain ne (hc.overlap hd)).resolve_right fun dc => ?_
  by_cases stay : a = c
  · subst c
    by_cases other : b = d
    · subst d; exact ab.asymm dc
    obtain ⟨k, mk⟩ := p.move hb hd bd other
    exact (mk.not_inner s).2 (dc.trans ab)
  obtain ⟨j, mj⟩ := p.move ha hc ac stay
  by_cases other : b = d
  · subst d; exact (mj.not_inner s).1 (ab.trans dc)
  obtain ⟨k, mk⟩ := p.move hb hd bd other
  have jk : k ≠ j := by
    rintro rfl
    rcases mj.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases mk.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [← ray_same_run k mk.1] at diff
  have parity := p.page k j mk.1 mj.1 (mk.2.1.trans mj.2.1.symm)
  have across := ray_interiors_iff_of_noncrossing jk parity mk.1 s.ordered s.laminar
    (s.step k) (s.links _ _ jk parity)
  have hit : Inner s c b ∨ Inner s c d := by
    rcases mj.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases mk.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact across.mp (Or.inl ab)
    · exact (across.mp (Or.inr ab)).symm
    · exact across.mpr (Or.inl ab)
    · exact (across.mpr (Or.inr ab)).symm
  exact (mk.not_inner s).2 (dc.trans (hit.resolve_right dc.asymm))

def BelowAt (s : TunnelWallOrder first w.get) (x : WordPoint w → Nat)
    (t : Nat) (i j : RunIndex w) : Prop :=
  ∃ a b, gapRun w a = i ∧ gapRun w b = j ∧ Live x t a ∧ Live x t b ∧ Inner s a b

variable {i j k : RunIndex w}

theorem BelowAt.irrefl (p : Placement s x) (bad : BelowAt s x t i i) : False := by
  obtain ⟨a,b,rfl,eq,ha,hb,ab⟩ := bad
  obtain rfl := p.unique ha hb eq.symm
  exact ab.asymm ab

theorem BelowAt.trans (p : Placement s x) (ab : BelowAt s x t i j)
    (bc : BelowAt s x t j k) : BelowAt s x t i k := by
  obtain ⟨a,b,ai,bj,ha,hb,less⟩ := ab
  obtain ⟨b',c,bj',ck,hb',hc,next⟩ := bc
  obtain rfl := p.unique hb hb' (bj.trans bj'.symm)
  exact ⟨a,c,ai,ck,ha,hc,less.trans next⟩

/-- A run meets a slab iff the midpoint belongs to its span. Double
the coordinates to test this with natural numbers. -/
theorem Placement.span (p : Placement s x) (g : Column w) (u : Nat) :
    (x (runLeftPoint g).val ≤ u ∧ u ≤ x (runRightPoint g).val - 1) ↔
    ∃ a, gapRun w a = gapRun w g ∧ Live x u a := by
  constructor
  · intro bounds
    have pos := runEndpoints_ordered_of_gaps p.gaps g
    obtain ⟨a,e,lo,hi⟩ := covered_run_has_ordered_gap (x := fun q => 2*x q)
      (fun i => by have := p.gaps i; omega) g (v := 2*u+1) (by omega)
    exact ⟨a,e,by unfold Live; omega⟩
  · rintro ⟨a,e,lo,hi⟩
    obtain ⟨l,r⟩ := Horizontal.gap_in_run_span_of_gaps p.gaps a
    obtain ⟨le,ri⟩ := run_endpoints_eq e
    rw [le] at l
    rw [ri] at r
    omega

theorem Placement.agree (p : Placement s x) {u : Nat}
    (active : ∀ v, min t u ≤ v → v ≤ max t u →
      (∃ a, gapRun w a = i ∧ Live x v a) ∧ (∃ b, gapRun w b = j ∧ Live x v b))
    (base : BelowAt s x t i j) : BelowAt s x u i j := by
  have forward {m n : Nat} {r q : RunIndex w} (le : m ≤ n)
      (both : ∀ v, m ≤ v → v ≤ n →
        (∃ a, gapRun w a = r ∧ Live x v a) ∧ (∃ b, gapRun w b = q ∧ Live x v b))
      (start : BelowAt s x m r q) : BelowAt s x n r q := by
    induction n, le using Nat.le_induction with
    | base => exact start
    | succ v mv ih =>
      obtain ⟨a,b,ar,bq,ha,hb,ab⟩ := ih (fun z hz lz => both z hz (Nat.le.step lz))
      obtain ⟨⟨c,cr,hc⟩,⟨d,dq,hd⟩⟩ := both (v+1) (Nat.le.step mv) le_rfl
      exact ⟨c,d,cr,dq,hc,hd,p.preserve ha hb hc hd (ar.trans cr.symm) (bq.trans dq.symm) ab⟩
  rcases le_total t u with le | le
  · exact forward le (by simpa [min_eq_left le, max_eq_right le] using active) base
  obtain ⟨⟨a,ai,ha⟩,⟨b,bj,hb⟩⟩ := active u (min_le_right _ _) (le_max_right _ _)
  have ne : a ≠ b := by
    rintro rfl
    have eq := ai.symm.trans bj
    rw [← eq] at base
    exact base.irrefl p
  refine ⟨a,b,ai,bj,ha,hb,(p.chain ne (ha.overlap hb)).resolve_right fun ba => ?_⟩
  have rev : BelowAt s x t j i := forward le
    (fun z hz lz => (active z ((min_le_right _ _).trans hz) (lz.trans (le_max_left _ _))).symm)
    ⟨b,a,bj,ai,hb,ha,ba⟩
  exact (base.trans p rev).irrefl p

theorem Placement.acyclic (p : Placement s x) : Relation.Acyclic (RunOrder s x) := by
  choose rep repRun using gapRun_surjective w
  let l (i : RunIndex w) := x (runLeftPoint (rep i)).val
  let r (i : RunIndex w) := x (runRightPoint (rep i)).val - 1
  have span (i : RunIndex w) (t : Nat) :
      (l i ≤ t ∧ t ≤ r i) ↔ ∃ a, gapRun w a = i ∧ Live x t a := by
    have eq := p.span (rep i) t
    rw [repRun] at eq
    exact eq
  have present {i j : RunIndex w} {t : Nat} (lt : BelowAt s x t i j) :
      l i ≤ t ∧ t ≤ r i ∧ l j ≤ t ∧ t ≤ r j := by
    obtain ⟨a,b,ai,bj,ha,hb,_⟩ := lt
    obtain ⟨lo,hi⟩ := (span i t).mpr ⟨a,ai,ha⟩
    exact ⟨lo,hi,(span j t).mpr ⟨b,bj,hb⟩⟩
  have eq : RunOrder s x = fun i j =>
      ∃ t, l i ≤ t ∧ t ≤ r i ∧ l j ≤ t ∧ t ≤ r j ∧ BelowAt s x t i j := by
    funext i j
    apply propext
    constructor
    · rintro ⟨a,b,ai,bj,ov,ab⟩
      let t := max (x (gapLeft w a)) (x (gapLeft w b))
      have lt : BelowAt s x t i j :=
        ⟨a,b,ai,bj,⟨le_max_left _ _,max_lt (p.gaps a) ov.2⟩,
          ⟨le_max_right _ _,max_lt ov.1 (p.gaps b)⟩,ab⟩
      obtain ⟨lo,hi,lo',hi'⟩ := present lt
      exact ⟨t,lo,hi,lo',hi',lt⟩
    · rintro ⟨t,_,_,_,_,a,b,ai,bj,ha,hb,ab⟩
      exact ⟨a,b,ai,bj,ha.overlap hb,ab⟩
  rw [eq]
  apply SlabOrder.acyclic_of_slab_orders l r (BelowAt s x) _
    (fun _ _ bad => bad.irrefl p) (fun ab bc => ab.trans p bc)
  · intro t u i j li ri lj rj li' ri' lj' rj' base
    exact p.agree (fun v lo hi =>
      ⟨(span i v).mp ⟨(le_min li li').trans lo,hi.trans (max_le ri ri')⟩,
       (span j v).mp ⟨(le_min lj lj').trans lo,hi.trans (max_le rj rj')⟩⟩) base
  · intro i
    have := runEndpoints_ordered_of_gaps p.gaps (rep i)
    unfold l r
    omega

theorem Placement.solve (p : Placement s x) : solveWordCached w = true :=
  p.accepted p.acyclic

/-- It suffices to find a placeable stack for each remaining word.
The supplied stack need not itself admit the placement. -/
theorem solveAssignment_complete_of_placements
    (place : ∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      TunnelWallOrder false w.get →
      ∃ (s : TunnelWallOrder false w.get) (x : WordPoint w → Nat), Placement s x)
    {n : Nat} (mv : Assignment (n+1)) (folded : FlatFoldable mv) :
    solveAssignment mv = true := by
  refine solveAssignment_complete_iff_ray_endpoints.mpr ?_ mv folded
  intro w start finish east west flat
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder false w.get).mp flat
  obtain ⟨_,_,p⟩ := place w start finish east west layout
  exact p.solve

end MapFolding.RayDiagram.Sweep
