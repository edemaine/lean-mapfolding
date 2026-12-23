import MapFolding.TerminalReturnShortcut

/-! Locate the crossing links of a ray between the tunnels of an opening exit. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly JunctionInterval

/-- A link from outside the larger tunnel to one of its interior points
clears both same-wall joins exactly when its interior point lies between
the walls of the smaller tunnel. -/
private theorem clear_nested_wall_joins_iff {lo hi low high outside point : Nat}
    (ordered : low < high) (nestedLow : lo < low) (nestedHigh : high < hi)
    (external : outside < lo ∨ hi < outside) (internal : lo < point ∧ point < hi) :
    (¬ Alternates outside point low lo ∧ ¬ Alternates outside point high hi) ↔
      low ≤ point ∧ point ≤ high := by
  have lower : lo ≤ low := nestedLow.le
  have upper : high ≤ hi := nestedHigh.le
  rcases external with before | after
  · have swap : outside ≤ point := by omega
    simp only [Alternates,min_eq_left swap,max_eq_right swap,min_eq_right lower,max_eq_left lower,
      min_eq_left upper,max_eq_right upper]
    omega
  · have swap : point ≤ outside := by omega
    simp only [Alternates,min_eq_right swap,max_eq_left swap,min_eq_right lower,max_eq_left lower,
      min_eq_left upper,max_eq_right upper]
    omega

-- The possibility that the inside endpoint is first only changes the
-- order in which the two endpoints of the original link are read.
private theorem clear_nested_tunnel_joins_iff
    {n : Nat} {first : Bool} {word : Fin n → Junction} {kept : Fin n}
    {small large external internal : Fin (n+1)}
    (layout : TunnelWallOrder first word)
    (nested : InsideTunnel (wallInterval layout.wallRank small) (wallInterval layout.wallRank large))
    (outside : BelowTunnel (wallInterval layout.wallRank external) (wallInterval layout.wallRank large) ∨
      BelowTunnel (wallInterval layout.wallRank large) (wallInterval layout.wallRank external))
    (inside : InsideTunnel (wallInterval layout.wallRank internal) (wallInterval layout.wallRank large))
    (distinct : internal ≠ small)
    (ports : (kept.castSucc = external ∧ kept.succ = internal) ∨
      (kept.castSucc = internal ∧ kept.succ = external)) :
    (∀ a b, let e := link word kept a
      ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,small)).val (layout.wallRank (b,large)).val) ↔
    InsideTunnel (wallInterval layout.wallRank internal) (wallInterval layout.wallRank small) := by
  let r := fun a p => (layout.wallRank (a,p)).val
  have outWall (a : Bool) : r a external < r false large ∨ r true large < r a external := by
    have ordered := layout.ordered external
    cases a <;> rcases outside with low | high <;>
      simp only [r,BelowTunnel,wallInterval] at * <;> omega
  have inWall (a : Bool) : r false large < r a internal ∧ r a internal < r true large := by
    have ordered := layout.ordered internal
    cases a <;> simp only [r,InsideTunnel,wallInterval] at * <;> omega
  have clear (a b : Bool) :
      (∀ side, ¬ Alternates (r a external) (r b internal) (r side small) (r side large)) ↔
        r false small ≤ r b internal ∧ r b internal ≤ r true small := by
    have rule := clear_nested_wall_joins_iff (layout.ordered small) nested.1 nested.2 (outWall a) (inWall b)
    refine (Iff.intro (fun h => ⟨h false,h true⟩) (fun h s => ?_)).trans rule
    cases s
    · exact h.1
    · exact h.2
  have rankNe (a b : Bool) : r a internal ≠ r b small := by
    intro same
    exact distinct (congrArg Prod.snd (layout.distinct (Fin.ext same)))
  have wallsInside :
      (∀ a, r false small ≤ r a internal ∧ r a internal ≤ r true small) ↔
        InsideTunnel (wallInterval layout.wallRank internal) (wallInterval layout.wallRank small) := by
    constructor
    · intro h
      exact ⟨(h false).1.lt_of_ne (rankNe false false).symm, (h true).2.lt_of_ne (rankNe true true)⟩
    · intro h a
      have order := layout.ordered internal
      cases a <;> simp only [r,InsideTunnel,wallInterval] at * <;> omega
  rw [← wallsInside]
  let sw := (word kept).switchWalls
  rcases ports with ⟨left,right⟩ | ⟨left,right⟩
  · constructor
    · intro h b
      apply (clear (b ^^ sw) b).mp
      intro a
      simpa only [link,left,right,← show (word kept).switchWalls = sw from rfl,Bool.xor_assoc,
        Bool.xor_self,Bool.xor_false] using h (b ^^ sw) a
    · intro all a
      have h := (clear a (a ^^ sw)).mpr (all (a ^^ sw))
      simpa only [link,left,right,r,sw] using h
  · have exchange (x y u v : Nat) : Alternates x y u v ↔ Alternates y x u v := by
      simp only [Alternates,Nat.min_comm x y,Nat.max_comm x y]
    constructor
    · intro h a
      apply (clear (a ^^ sw) a).mp
      intro b crossing
      exact h a b (by simpa only [link,left,right,r,sw] using (exchange _ _ _ _).mp crossing)
    · intro all a b
      dsimp only
      intro crossing
      exact (clear (a ^^ sw) a).mpr (all a) b
        ((exchange _ _ _ _).mp (by simpa only [link,left,right,r,sw] using crossing))


/-- A cut joining the interior of a large tunnel to a separate tunnel
clears both joins to a smaller tunnel exactly when its interior endpoint
lies inside the smaller tunnel. -/
theorem clear_bridge_iff_inside_small_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction} {kept : Fin n}
    {small large other : Fin (n+1)} (layout : TunnelWallOrder first word)
    (leftDistinct : kept.castSucc ≠ small) (rightDistinct : kept.succ ≠ small)
    (separated : BelowTunnel (wallInterval layout.wallRank other) (wallInterval layout.wallRank large) ∨
      BelowTunnel (wallInterval layout.wallRank large) (wallInterval layout.wallRank other))
    (nested : InsideTunnel (wallInterval layout.wallRank small) (wallInterval layout.wallRank large))
    (bridge :
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank other) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank large)) ∨
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank large) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank other))) :
    (∀ a b, let e := link word kept a
      ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,small)).val (layout.wallRank (b,large)).val) ↔
    InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank small) ∨
      InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank small) := by
  have apart {column : Fin (n+1)}
      (other : InsideTunnel (wallInterval layout.wallRank column) (wallInterval layout.wallRank other)) :
      BelowTunnel (wallInterval layout.wallRank column) (wallInterval layout.wallRank large) ∨
        BelowTunnel (wallInterval layout.wallRank large) (wallInterval layout.wallRank column) := by
    rcases separated with lo | hi
    · exact Or.inl (other.2.trans lo)
    · exact Or.inr (hi.trans other.1)
  have outsideSmall {column : Fin (n+1)}
      (other : BelowTunnel (wallInterval layout.wallRank column) (wallInterval layout.wallRank large) ∨
        BelowTunnel (wallInterval layout.wallRank large) (wallInterval layout.wallRank column)) :
      ¬ InsideTunnel (wallInterval layout.wallRank column) (wallInterval layout.wallRank small) := by
    intro caught
    have order := layout.ordered column
    rcases other with lo | hi <;>
      simp only [InsideTunnel,BelowTunnel,wallInterval] at * <;> omega
  rcases bridge with ⟨left,right⟩ | ⟨left,right⟩
  · rw [or_iff_right (outsideSmall (apart left))]
    exact clear_nested_tunnel_joins_iff layout nested (apart left) right rightDistinct (Or.inl ⟨rfl,rfl⟩)
  · rw [or_iff_left (outsideSmall (apart right))]
    exact clear_nested_tunnel_joins_iff layout nested (apart right) left leftDistinct (Or.inr ⟨rfl,rfl⟩)

/-- A bridge that reaches outside the smaller tunnel crosses at least
one wall join of the shortcut. -/
theorem exists_crossing_of_bridge_outside_small_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction} {kept : Fin n}
    {small large other : Fin (n+1)} (layout : TunnelWallOrder first word)
    (leftDistinct : kept.castSucc ≠ small) (rightDistinct : kept.succ ≠ small)
    (separated : BelowTunnel (wallInterval layout.wallRank other) (wallInterval layout.wallRank large) ∨
      BelowTunnel (wallInterval layout.wallRank large) (wallInterval layout.wallRank other))
    (nested : InsideTunnel (wallInterval layout.wallRank small) (wallInterval layout.wallRank large))
    (bridge :
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank other) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank large)) ∨
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank large) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank other)))
    (outsideLeft : ¬ InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank small))
    (outsideRight : ¬ InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank small)) :
    ∃ a b, let e := link word kept a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,small)).val (layout.wallRank (b,large)).val := by
  classical
  by_contra noCrossing
  have clear := (clear_bridge_iff_inside_small_tunnel layout leftDistinct rightDistinct separated nested bridge).mp
    (fun a b h => noCrossing ⟨a,b,h⟩)
  exact clear.elim outsideLeft outsideRight

/-- A ray joining the two tunnels of the exit clears a nested opening
shortcut exactly when its endpoint on the retained side lies inside the
corresponding smaller entry tunnel. -/
theorem opening_bridge_clear_iff_inside_entry
    {n : Nat} {first : Bool} {word : Fin n → Junction} {kept entry exit : Fin n}
    (layout : TunnelWallOrder first word)
    (keptEntry : kept ≠ entry) (page : kept.val%2 = entry.val%2)
    (exitRay : (word exit).switchWalls = true)
    (nested : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank exit.succ))
    (bridge :
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank exit.castSucc) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank exit.succ)) ∨
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank exit.succ) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank exit.castSucc))) :
    (∀ a b, let e := link word kept a
      ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b,exit.succ)).val) ↔
    InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank entry.castSucc) ∨
      InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank entry.castSucc) := by
  have leftDistinct : kept.castSucc ≠ entry.castSucc := fun same => keptEntry (Fin.castSucc_injective _ same)
  have rightDistinct : kept.succ ≠ entry.castSucc := by
    intro same
    have idx : kept.val+1 = entry.val := congrArg Fin.val same
    omega
  exact clear_bridge_iff_inside_small_tunnel layout leftDistinct rightDistinct
    (ray_tunnels_disjoint layout exitRay) nested bridge

end MapFolding.TunnelWallOrder
