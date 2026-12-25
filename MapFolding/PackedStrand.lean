import MapFolding.PackedGather

/-! A strand running through a tunnel separates its two flanks.
Count its walls below a test wall modulo two. Pairs on either page
cancel, leaving only the endpoint on that page. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {e : Swap w} {t : Nat} {A : Column w → Prop}

variable {p q : Nat} {S : Finset (Column w)}

/-- All columns in S except x are paired internally on page p. -/
structure StrandEnd (s : TunnelWallOrder first w.get) (g : Column w) (S : Finset (Column w))
    (p : Nat) (x : Column w) : Prop where
  inside : ∀ a ∈ S, Inner s a g
  mem : x ∈ S
  exit : Outlet s g p x
  pair : ∀ a ∈ S, a ≠ x → ∃ i : Fin w.length, i.val % 2 = p ∧ ∃ b ∈ S, Ends i a b

private theorem Ends.mate_unique (l : Ends i a b) (r : Ends j a c)
    (page : i.val % 2 = j.val % 2) : b = c := by
  have eq := l.reverse.unique page (r.imp And.left And.left)
  subst j
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;>
    first | rfl | (have := congrArg Fin.val e; simp at this)

theorem StrandEnd.unique (h : StrandEnd s g S p x) (ma : a ∈ S)
    (l : Ends i a b) (page : i.val % 2 = p) (nb : b ∉ S) : a = x := by
  by_contra ne
  obtain ⟨j,m,c,mc,r⟩ := h.pair _ ma ne
  exact nb ((l.mate_unique r (page.trans m.symm)).symm ▸ mc)

theorem StrandEnd.closed (h : StrandEnd s g S p x) (ma : a ∈ S)
    (l : Ends i a b) (page : i.val % 2 = p) (bg : Inner s b g) : b ∈ S := by
  by_contra nb
  have eq := h.unique ma l page nb
  subst a
  obtain ⟨j,c,m,r,out⟩ := h.exit.link
  exact out ((l.mate_unique r (page.trans m.symm)) ▸ bg)

private theorem StrandEnd.sum (h : StrandEnd s g S p x) (F : Column w → ZMod 2)
    (pair : ∀ ⦃i a b⦄, Ends i a b → i.val % 2 = p → a ∈ S → b ∈ S → F a = F b) :
    ∑ a ∈ S, F a = F x := by
  have ex (a) (m : a ∈ S.erase x) :
      ∃ b ∈ S.erase x, ∃ i : Fin w.length, Ends i a b ∧ i.val % 2 = p := by
    obtain ⟨ne,ma⟩ := Finset.mem_erase.mp m
    obtain ⟨i,k,b,mb,e⟩ := h.pair a ma ne
    have diff : b ≠ x := by
      rintro rfl
      obtain ⟨j,c,l,r,out⟩ := h.exit.link
      exact out ((e.reverse.mate_unique r (k.trans l.symm)) ▸ h.inside a ma)
    exact ⟨b,Finset.mem_erase.mpr ⟨diff,mb⟩,i,e,k⟩
  choose mate mem edge using ex
  have zero : ∑ a ∈ S.erase x, F a = 0 := by
    refine Finset.sum_involution mate ?_ ?_ mem ?_
    · intro a m
      obtain ⟨i,e,k⟩ := edge a m
      rw [pair e k (Finset.mem_erase.mp m).2 (Finset.mem_erase.mp (mem a m)).2]
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
    · intro a m _
      obtain ⟨i,e,_⟩ := edge a m
      exact e.different.symm
    · intro a m
      obtain ⟨i,e,k⟩ := edge a m
      obtain ⟨j,r,l⟩ := edge _ (mem a m)
      exact r.mate_unique e.reverse (l.trans k.symm)
  simpa [zero] using (Finset.add_sum_erase S F h.mem).symm

/-- An interval running between outlets on opposite pages. -/
theorem strand_ends (l : Outlet s g p x) (r : Outlet s g q y)
    (diff : p ≠ q) (seg : InteriorSegment s g x y) :
    ∃ S, StrandEnd s g S p x ∧ StrandEnd s g S q y := by
  let S := Finset.univ.filter fun a : Column w =>
    min x.val y.val ≤ a.val ∧ a.val ≤ max x.val y.val
  have mem (a) : a ∈ S ↔ min x.val y.val ≤ a.val ∧ a.val ≤ max x.val y.val := by
    simp [S]
  have inner (a) (m : a ∈ S) : Inner s a g := seg a ((mem a).mp m).1 ((mem a).mp m).2
  have build {u v : Column w} {p q} (L : Outlet s g p u) (R : Outlet s g q v)
      (different : p ≠ q)
      (range : ∀ a, a ∈ S ↔ min u.val v.val ≤ a.val ∧ a.val ≤ max u.val v.val) :
      StrandEnd s g S p u := by
    refine ⟨inner,(range _).mpr (by omega),L,?_⟩
    intro a ma ne
    obtain ⟨i,b,m,e,out⟩ := L.link
    obtain ⟨j,c,n,f,out'⟩ := R.link
    have ab := mt (inner b) out
    have ac := mt (inner c) out'
    rw [range] at ma ab ac
    have step (k : Fin w.length) (e : Ends k u b) :
        (b.val = k.val ∧ u.val = k.val + 1) ∨ (u.val = k.val ∧ b.val = k.val + 1) := by
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have one := step i e
    have two : (c.val = j.val ∧ v.val = j.val + 1) ∨ (v.val = j.val ∧ c.val = j.val + 1) := by
      rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have notu : a.val ≠ u.val := fun k => ne (Fin.ext k)
    have bound : p < 2 := by omega
    have last : a.val = max u.val v.val → a.val % 2 ≠ p := by
      intro hi eq
      rcases two with h | h <;> omega
    have first' : a.val = min u.val v.val → a.val % 2 = p := by
      intro lo
      rcases two with h | h <;> omega
    by_cases d : a.val % 2 = p
    · let k : Fin w.length := ⟨a.val,by omega⟩
      refine ⟨k,d,k.succ,(range _).mpr ?_,.inl ⟨Fin.ext rfl,rfl⟩⟩
      simp only [Fin.val_succ,k]; omega
    · let k : Fin w.length := ⟨a.val-1,by omega⟩
      refine ⟨k,?_,k.castSucc,(range _).mpr ?_,.inr ⟨Fin.ext ?_,rfl⟩⟩ <;>
        simp only [Fin.val_succ,Fin.val_castSucc,k] <;> omega
  exact ⟨S,build l r diff mem,build r l (Ne.symm diff)
    (fun a => by rw [mem,min_comm,max_comm])⟩

def strandWall (s : TunnelWallOrder first w.get) (d : Bool) (a : Column w) :=
  wallAt s (tunnelPhase d w.get a) a

def shade (s : TunnelWallOrder first w.get) (S : Finset (Column w)) (d : Bool) (t : Nat) :
    ZMod 2 := ∑ a ∈ S, if strandWall s d a < t then 1 else 0

private theorem Ends.strand (l : Ends i a b) (d : Bool) :
    (tunnelPhase d w.get a ^^ (w.get i).switchWalls) = tunnelPhase d w.get b := by
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [tunnelPhase_succ,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem delta {a b c d : Nat} (ne : a ≠ c) (ne' : a ≠ d)
    (diff : b ≠ c) (diff' : b ≠ d) (h : BetweenWalls a b c ↔ BetweenWalls a b d) :
    (if c < a then 1 else 0 : ZMod 2) - (if c < b then 1 else 0) =
    (if d < a then 1 else 0 : ZMod 2) - (if d < b then 1 else 0) := by
  unfold BetweenWalls at h
  split_ifs <;> first | rfl | omega

private theorem StrandEnd.change (h : StrandEnd s g S p x)
    (l : Ends i a b) (m : i.val % 2 = p) (na : a ∉ S) (nb : b ∉ S)
    (d f : Bool) :
    let A := wallAt s f a
    let B := wallAt s (f ^^ (w.get i).switchWalls) b
    shade s S d A - shade s S d B =
      (if strandWall s d x < A then 1 else 0) - (if strandWall s d x < B then 1 else 0) := by
  dsimp only [shade]
  rw [← Finset.sum_sub_distrib]
  apply h.sum
  intro j u v r n mu mv
  have diff {a u} (na : a ∉ S) (mu : u ∈ S) (f : Bool) :
      wallAt s f a ≠ strandWall s d u := by
    intro eq
    have k : a = u := congrArg Prod.snd (s.distinct (Fin.ext eq))
    exact na (k.symm ▸ mu)
  have ne : i ≠ j := by
    rintro rfl
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
  have e := l.between (s := s) r ne (m.trans n.symm) f (tunnelPhase d w.get u)
  rw [r.strand] at e
  exact delta (diff na mu _) (diff na mv _) (diff nb mu _) (diff nb mv _) e

private theorem within (ag : Inner s a g) (d : Bool) :
    wallAt s false g < wallAt s d a ∧ wallAt s d a < wallAt s true g := by
  have oa := s.ordered a
  cases d <;> simp only [wallAt,Inner,InsideTunnel,wallInterval,Fin.lt_def] at ag oa ⊢ <;> omega

private theorem without (bg : ¬ Inner s b g) (d : Bool) :
    wallAt s d b ≤ wallAt s false g ∨ wallAt s true g ≤ wallAt s d b := by
  by_cases ne : b = g
  · subst b; cases d <;> omega
  have l := s.laminar ne
  have ob := s.ordered b
  cases d <;> simp only [wallAt,Inner,InsideTunnel,wallInterval,BelowTunnel,Fin.lt_def]
    at bg l ob ⊢ <;> omega

theorem StrandEnd.constant (h : StrandEnd s g S p x)
    (l : Ends i a b) (m : i.val % 2 = p) (na : a ∉ S)
    (ag : Inner s a g) (bg : Inner s b g) (d f : Bool) :
    shade s S d (wallAt s f a) =
      shade s S d (wallAt s (f ^^ (w.get i).switchWalls) b) := by
  obtain ⟨j,c,n,r,out⟩ := h.exit.link
  have nb : b ∉ S := fun mb => na (h.closed mb l.reverse m ag)
  have ne : i ≠ j := by
    rintro rfl
    have := h.mem
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
  have bt := l.between (s := s) r ne (m.trans n.symm) f (tunnelPhase d w.get x)
  rw [r.strand] at bt
  have lo := within ag f
  have hi := within bg (f ^^ (w.get i).switchWalls)
  have off := without out (tunnelPhase d w.get c)
  have diff {a} (n : a ∉ S) (f : Bool) : wallAt s f a ≠ strandWall s d x := by
    intro eq
    have k : a = x := congrArg Prod.snd (s.distinct (Fin.ext eq))
    exact n (k.symm ▸ h.mem)
  have e := diff na f
  have e' := diff nb (f ^^ (w.get i).switchWalls)
  apply sub_eq_zero.mp
  rw [h.change l m na nb]
  unfold strandWall at *
  unfold BetweenWalls at bt
  split_ifs <;> first | exact sub_self _ | omega

theorem StrandEnd.at_outlet (h : StrandEnd s g S p x) (o : Outlet s g p a)
    (na : a ∉ S) (d f : Bool) :
    shade s S d (wallAt s f a) = if strandWall s d x < wallAt s f a then 1 else 0 := by
  obtain ⟨i,b,m,l,out⟩ := o.link
  have nb := mt (h.inside b) out
  let r := wallAt s (f ^^ (w.get i).switchWalls) b
  have off := without out (f ^^ (w.get i).switchWalls)
  have eq : shade s S d r = if strandWall s d x < r then 1 else 0 := by
    apply h.sum
    intro j a c e _ ma mc
    have lo := within (h.inside _ ma) (tunnelPhase d w.get a)
    have hi := within (h.inside _ mc) (tunnelPhase d w.get c)
    unfold strandWall r
    split_ifs <;> first | rfl | omega
  have k := h.change l m na nb d f
  dsimp only at k
  unfold r at eq
  rw [eq] at k
  exact sub_left_inj.mp k

theorem strand_both (s : TunnelWallOrder first w.get) (x : Column w) (f : Bool) :
    ∃ d, strandWall s d x = wallAt s f x := by
  have opposite : tunnelPhase false w.get x ≠ tunnelPhase true w.get x := by
    induction x using Fin.induction with
    | zero => simp [tunnelPhase]
    | succ i ih =>
      rw [tunnelPhase_succ,tunnelPhase_succ]
      cases (w.get i).switchWalls <;> simp [ih]
  unfold strandWall
  by_cases eq : tunnelPhase false w.get x = f
  · exact ⟨false,by rw [eq]⟩
  refine ⟨true,?_⟩
  have : tunnelPhase true w.get x = f := by
    cases f <;> cases l : tunnelPhase false w.get x <;> cases r : tunnelPhase true w.get x <;>
      simp_all
  rw [this]

end MapFolding.RayDiagram.Sweep.Packed
