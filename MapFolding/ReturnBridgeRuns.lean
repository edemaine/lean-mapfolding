import MapFolding.OpeningReturnDichotomy
import MapFolding.AlternatingRayRun

/-! An alternating ray run moves monotonically through its tunnels. A
bridge returning to an earlier tunnel forces a repeated ray label. -/

namespace MapFolding.AlternatingRayContraction

open JunctionInterval TunnelWallOrder StackAssembly

/-- Two separated cuts of a monotone alternating run cannot both join
the two interiors of a single ray. -/
theorem AlternatingRun.no_two_bridges
    {n start length : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {a b reference : Fin n}
    (run : AlternatingRun word start length)
    (starts : start ≤ a.val) (apart : a.val+1 < b.val) (ends : b.val < start+length)
    (ray : (word reference).switchWalls = true)
    (firstBridge : layout.JoinsTunnelInteriors a reference)
    (secondBridge : layout.JoinsTunnelInteriors b reference) : False := by
  obtain ⟨asc,order⟩ := run.tunnels_monotone layout (by omega)
  have firstStep := order a.castSucc a.succ starts (Nat.lt_succ_self _) (by simp only [Fin.val_succ]; omega)
  have middle := order a.succ b.castSucc (by simp only [Fin.val_succ]; omega) apart (by simp only [Fin.val_castSucc]; omega)
  have secondStep := order b.castSucc b.succ (by simp only [Fin.val_castSucc]; omega) (Nat.lt_succ_self _) (by simp only [Fin.val_succ]; omega)
  have widthALeft := layout.ordered a.castSucc
  have widthARight := layout.ordered a.succ
  have widthBLeft := layout.ordered b.castSucc
  have widthBRight := layout.ordered b.succ
  have separated := ray_tunnels_disjoint layout ray
  rcases firstBridge with ⟨al,ar⟩ | ⟨al,ar⟩ <;>
    rcases secondBridge with ⟨bl,br⟩ | ⟨bl,br⟩ <;>
    rcases separated with l | r <;> cases asc <;>
    simp only [Bool.false_eq_true,↓reduceIte,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at * <;>
    omega

/-- An alternating run cannot return through the two tunnels of its
first ray. -/
theorem AlternatingRun.no_bridge_back
    {n length : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {a b : Fin n}
    (run : AlternatingRun word a.val length)
    (apart : a.val+1 < b.val) (ends : b.val < a.val+length)
    (bridge : layout.JoinsTunnelInteriors b a) : False := by
  obtain ⟨asc,order⟩ := run.tunnels_monotone layout (by omega)
  have firstStep := order a.castSucc a.succ le_rfl (Nat.lt_succ_self _) (by simp only [Fin.val_succ]; omega)
  have laterLeft := order a.succ b.castSucc (Nat.le_succ _) apart (by simp only [Fin.val_castSucc]; omega)
  have laterRight := order a.succ b.succ (Nat.le_succ _) (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
  have widthALeft := layout.ordered a.castSucc
  have widthARight := layout.ordered a.succ
  have widthBLeft := layout.ordered b.castSucc
  have widthBRight := layout.ordered b.succ
  rcases bridge with ⟨lo,hi⟩ | ⟨hi,lo⟩ <;> cases asc <;>
    simp only [Bool.false_eq_true,↓reduceIte,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at * <;>
    omega

/-- A ray interval that does not alternate contains consecutive equal labels. -/
theorem exists_equal_ray_pair_of_not_alternating {n start length : Nat} {word : Fin n → Junction}
    (fits : start+length ≤ n)
    (rays : ∀ j : Fin n, start ≤ j.val → j.val < start+length → (word j).switchWalls = true)
    (notAlternating : ¬ AlternatingRun word start length) :
    ∃ j : Fin n, start ≤ j.val ∧ ∃ h : j.val+1 < start+length,
      word j = word ⟨j.val+1,h.trans_le fits⟩ := by
  classical
  by_contra missing
  apply notAlternating
  refine ⟨fits,rays,?_⟩
  intro j lo hi
  let k : Fin n := ⟨j.val+1,hi.trans_le fits⟩
  have jRay := rays j lo (by omega)
  have kRay := rays k (by dsimp [k]; omega) hi
  have different : word j ≠ word k := fun same => missing ⟨j,lo,hi,same⟩
  change word k = (word j).reflectRows
  generalize ha : word j = a at jRay different ⊢
  generalize hb : word k = b at kRay different ⊢
  cases a <;> cases b <;> simp_all [Junction.switchWalls,Junction.reflectRows]


/-- The closed span between two cuts contains two consecutive rays with
the same label. -/
def HasEqualRayPairBetween {n : Nat} (word : Fin n → Junction) (a b : Fin n) : Prop :=
  ∃ j : Fin n, a ≤ j ∧ ∃ within : j.val+1 ≤ b.val,
    (word j).switchWalls = true ∧ word j = word ⟨j.val+1,within.trans_lt b.isLt⟩

private theorem HasEqualRayPairBetween.of_not_alternating
    {n : Nat} {word : Fin n → Junction} {a b : Fin n} (ordered : a ≤ b)
    (rays : ∀ i : Fin n, a ≤ i → i ≤ b → (word i).switchWalls = true)
    (notAlternating : ¬ AlternatingRun word a.val (b.val+1-a.val)) :
    HasEqualRayPairBetween word a b := by
  have indices : a.val ≤ b.val := ordered
  have endAt : a.val+(b.val+1-a.val) = b.val+1 := by omega
  have spanRays (j : Fin n) (lo : a.val ≤ j.val) (hi : j.val < a.val+(b.val+1-a.val)) :
      (word j).switchWalls = true := rays j lo (by rw [endAt] at hi; exact Nat.le_of_lt_succ hi)
  obtain ⟨j,lo,hi,same⟩ := exists_equal_ray_pair_of_not_alternating
    (by rw [endAt]; exact Nat.succ_le_of_lt b.isLt) spanRays notAlternating
  exact ⟨j,lo,by rw [endAt] at hi; exact Nat.le_of_lt_succ hi,
    spanRays j lo (Nat.lt_of_succ_lt hi),same⟩

/-- Two same-page bridges into the same ray force equal adjacent labels
if the span between the bridges consists entirely of rays. -/
theorem HasEqualRayPairBetween.of_two_bridges
    {n : Nat} {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}
    {a b border : Fin n}
    (ordered : a < b) (page : a.val%2 = b.val%2)
    (rays : ∀ i : Fin n, a ≤ i → i ≤ b → (word i).switchWalls = true)
    (borderRay : (word border).switchWalls = true)
    (aBridge : layout.JoinsTunnelInteriors a border) (bBridge : layout.JoinsTunnelInteriors b border) :
    HasEqualRayPairBetween word a b := by
  have lt : a.val < b.val := ordered
  apply HasEqualRayPairBetween.of_not_alternating ordered.le rays
  intro run
  exact run.no_two_bridges le_rfl (by omega) (by omega) borderRay aBridge bBridge

/-- A later ray bridging both tunnels of an earlier same-page ray forces
equal adjacent labels if the whole intervening span consists of rays. -/
theorem HasEqualRayPairBetween.of_returning_bridge
    {n : Nat} {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}
    {a b : Fin n}
    (ordered : a < b) (page : a.val%2 = b.val%2)
    (rays : ∀ i : Fin n, a ≤ i → i ≤ b → (word i).switchWalls = true)
    (bridge : layout.JoinsTunnelInteriors b a) :
    HasEqualRayPairBetween word a b := by
  have lt : a.val < b.val := ordered
  apply HasEqualRayPairBetween.of_not_alternating ordered.le rays
  intro run
  exact run.no_bridge_back (by omega) (by omega) bridge


end MapFolding.AlternatingRayContraction
