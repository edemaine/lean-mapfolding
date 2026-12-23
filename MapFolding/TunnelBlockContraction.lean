import MapFolding.ValleyProjection

/-! Contract a block in a static wall order by placing two new seam walls.
All walls away from the seam retain their relative order. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

variable {n d : Nat}

/-- Index of a retained cut after deleting the cuts from the seam onward. -/
def eraseBlockCut (seam j : Fin n) (d : Nat) : Fin (n+d) :=
  ⟨if j.val < seam.val then j.val else j.val+d, by split_ifs <;> have := j.isLt <;> omega⟩

/-- Index of a retained column when the left endpoint survives contraction. -/
def eraseBlockColumn (seam : Fin n) (d : Nat) (p : Fin (n+1)) : Fin (n+d+1) :=
  ⟨if p.val ≤ seam.val then p.val else p.val+d, by split_ifs <;> have := p.isLt <;> omega⟩

/-- The retained junctions in their original order. -/
def eraseBlockWord (seam : Fin n) (word : Fin (n+d) → Junction) : Fin n → Junction :=
  word ∘ (eraseBlockCut seam · d)

theorem eraseBlockCut_injective (seam : Fin n) (d : Nat) :
    Function.Injective (eraseBlockCut seam · d) := by
  intro i j eq
  have same := congrArg Fin.val eq
  unfold eraseBlockCut at same
  simp only at same
  apply Fin.ext
  split_ifs at same <;> omega

private theorem eraseBlockColumn_injective (seam : Fin n) (d : Nat) :
    Function.Injective (eraseBlockColumn seam d) := by
  intro i j eq
  have same := congrArg Fin.val eq
  unfold eraseBlockColumn at same
  simp only at same
  apply Fin.ext
  split_ifs at same <;> omega

theorem eraseBlockCut_side (seam j : Fin n) (even : Even d) :
    (eraseBlockCut seam j d).val % 2 = j.val % 2 := by
  have even' := Nat.even_iff.mp even
  change (if j.val < seam.val then j.val else j.val+d) % 2 = _
  split_ifs <;> omega

private theorem eraseBlockColumn_succ (seam j : Fin n) (d : Nat) :
    eraseBlockColumn seam d j.succ = (eraseBlockCut seam j d).succ := by
  apply Fin.ext
  change (if j.val+1 ≤ seam.val then j.val+1 else j.val+1+d) =
    (if j.val < seam.val then j.val else j.val+d)+1
  split_ifs <;> omega

private theorem eraseBlockColumn_castSucc (seam j : Fin n) (d : Nat) (ne : j ≠ seam) :
    eraseBlockColumn seam d j.castSucc = (eraseBlockCut seam j d).castSucc := by
  apply Fin.ext
  have ne' := Fin.val_injective.ne ne
  change (if j.val ≤ seam.val then j.val else j.val+d) = if j.val < seam.val then j.val else j.val+d
  split_ifs <;> omega

/-- Deleting a block with equal phases at its two ends preserves
the phase of every retained cut. -/
theorem eraseBlock_phase {first : Bool} {word : Fin (n+d) → Junction} (seam : Fin n)
    (phase : tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) =
      tunnelPhase first word (eraseBlockCut seam seam d).castSucc) (j : Fin n) :
    tunnelPhase first (eraseBlockWord seam word) j.castSucc =
      tunnelPhase first word (eraseBlockCut seam j d).castSucc := by
  have same (p : Fin (n+1)) : tunnelPhase first (eraseBlockWord seam word) p =
      tunnelPhase first word (eraseBlockColumn seam d p) := by
    induction p using Fin.induction with
    | zero =>
      have atZero : eraseBlockColumn seam d 0 = 0 :=
        Fin.ext (by change (if 0 ≤ seam.val then 0 else 0+d) = 0; simp)
      rw [atZero]
      rfl
    | succ i ih =>
      rw [tunnelPhase_succ, ih, eraseBlockColumn_succ, tunnelPhase_succ]
      change (tunnelPhase first word (eraseBlockColumn seam d i.castSucc) ^^ (word (eraseBlockCut seam i d)).switchWalls) =
        (tunnelPhase first word (eraseBlockCut seam i d).castSucc ^^ (word (eraseBlockCut seam i d)).switchWalls)
      by_cases eq : i = seam
      · subst i
        rw [phase]
      · rw [eraseBlockColumn_castSucc seam i d eq]
  rw [same]
  by_cases eq : j = seam
  · subst j
    exact phase
  · rw [eraseBlockColumn_castSucc seam j d eq]

/-- Lift a shortened wall order's coordinates from the retained columns. -/
def eraseBlockCoord {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n) (p : Wall n) : Nat :=
  (layout.wallRank (p.1, eraseBlockColumn seam d p.2)).val

private theorem retainedLink_left {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam j : Fin n) (side : Bool) (ne : j ≠ seam) :
    layout.eraseBlockCoord seam (link (eraseBlockWord seam word) j side).1 =
      (layout.wallRank (link word (eraseBlockCut seam j d) side).1).val := by
  simp only [eraseBlockCoord, link, eraseBlockColumn_castSucc seam j d ne]

private theorem retainedLink_right {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam j : Fin n) (side : Bool) :
    layout.eraseBlockCoord seam (link (eraseBlockWord seam word) j side).2 =
      (layout.wallRank (link word (eraseBlockCut seam j d) side).2).val := by
  simp only [eraseBlockCoord, link, eraseBlockColumn_succ, eraseBlockWord, Function.comp_apply]


private theorem eraseBlockLinkSymm {word : Fin n → Junction} (coord : Wall n → Nat)
    (j k : Fin n) (a b : Bool) :
    linkCrosses coord (link word j a) (link word k b) ↔
      linkCrosses coord (link word k b) (link word j a) := by
  exact or_comm

private theorem differentRetainedLinkEndpoints {word : Fin n → Junction} {coord : Wall n → Nat}
    (injective : Function.Injective coord) {j k : Fin n} (ne : j ≠ k) (same : j.val % 2 = k.val % 2)
    (a b : Bool) :
    let left := link word j a
    let right := link word k b
    coord left.1 ≠ coord right.1 ∧ coord left.1 ≠ coord right.2 ∧
      coord left.2 ≠ coord right.1 ∧ coord left.2 ≠ coord right.2 := by
  obtain ⟨ax, ay, bx, byne⟩ := separated_cuts ne same
  have away {x y : Wall n} (different : x.2 ≠ y.2) : coord x ≠ coord y :=
    fun eq => different (congrArg (fun p : Wall n => p.2) (injective eq))
  exact ⟨away ax, away ay, away bx, away byne⟩

/-- Reindex the positions of a wall order along an equality of sizes. -/
def castLength {m k : Nat} {first : Bool} {word : Fin k → Junction} (eq : m = k)
    (layout : TunnelWallOrder first word) :
    TunnelWallOrder first (fun j : Fin m => word (j.cast eq)) := by
  subst m
  exact layout

/-- Casting the index preserves the phase at the corresponding column. -/
theorem phase_castLength {m k : Nat} (eq : m = k) (first : Bool) (word : Fin k → Junction)
    (p : Fin (m+1)) :
    tunnelPhase first (fun j : Fin m => word (j.cast eq)) p =
      tunnelPhase first word (p.cast (congrArg (· + 1) eq)) := by
  subst m
  rfl

private theorem phase_eq_prefix_ray_count (first : Bool) (w : List Junction)
    (p : Fin (w.length+1)) :
    tunnelPhase first w.get p = (first ^^ decide (((w.take p.val).countP Junction.switchWalls) % 2 = 1)) := by
  induction p using Fin.induction with
  | zero => cases first <;> rfl
  | succ j ih =>
    rw [tunnelPhase_succ, ih]
    simp only [Fin.val_castSucc, Fin.val_succ, List.take_succ_eq_append_getElem j.isLt,
      List.countP_append, List.countP_singleton]
    change (_ ^^ (w[j.val]).switchWalls) = (first ^^ decide
      (((w.take j.val).countP Junction.switchWalls + if (w[j.val]).switchWalls then 1 else 0) % 2 = 1))
    cases ray : (w[j.val]).switchWalls
    · simp
    · have toggled (t : Nat) : decide ((t+1)%2=1) = !decide (t%2=1) := by
        by_cases odd : t%2=1 <;> simp [odd, show (t+1)%2=1 ↔ t%2≠1 by omega]
      simp only [ite_true, toggled]
      cases first <;> cases decide (((w.take j.val).countP Junction.switchWalls) % 2 = 1) <;> decide

/-- Equal parity of the preceding ray counts gives equal wall phases. -/
theorem phase_eq_of_prefix_ray_parity {first : Bool} {w v : List Junction}
    {a : Fin (w.length + 1)} {b : Fin (v.length + 1)}
    (same : ((w.take a.val).countP Junction.switchWalls) % 2 =
      ((v.take b.val).countP Junction.switchWalls) % 2) :
    tunnelPhase first w.get a = tunnelPhase first v.get b := by
  rw [phase_eq_prefix_ray_count, phase_eq_prefix_ray_count, same]

/-- The phase of a column depends only on the letters before it. -/
theorem phase_eq_of_take_eq {first : Bool} {w v : List Junction}
    {a : Fin (w.length+1)} {b : Fin (v.length+1)}
    (same : w.take a.val = v.take b.val) :
    tunnelPhase first w.get a = tunnelPhase first v.get b := by
  rw [phase_eq_prefix_ray_count,phase_eq_prefix_ray_count,same]

private theorem concat_bounds (leading removed trailing : List Junction) :
    (leading ++ trailing).length + removed.length = (leading ++ removed ++ trailing).length := by
  simp only [List.length_append, Nat.add_assoc]
  rw [Nat.add_comm trailing.length removed.length]

/-- Use the original cut indexing after writing its length as retained
cuts plus removed cuts. -/
def blockWord (leading removed trailing : List Junction) :
    Fin ((leading ++ trailing).length + removed.length) → Junction :=
  fun j => (leading ++ removed ++ trailing).get (j.cast (concat_bounds leading removed trailing))

/-- The index of the first cut leaving the retained left column. -/
def blockSeam (leading trailing : List Junction) (nonempty : trailing ≠ []) :
    Fin (leading ++ trailing).length :=
  ⟨leading.length, by simp only [List.length_append]; exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil nonempty)⟩

/-- The indexed erasure reads back to the two retained lists. -/
theorem eraseBlockWord_blockWord (leading removed trailing : List Junction) (nonempty : trailing ≠ []) :
    eraseBlockWord (blockSeam leading trailing nonempty) (blockWord leading removed trailing) =
      (leading ++ trailing).get := by
  funext j
  by_cases left : j.val < leading.length
  · have maps : (eraseBlockCut (blockSeam leading trailing nonempty) j removed.length).val = j.val :=
      ite_eq_left left
    simp only [eraseBlockWord, Function.comp_apply, blockWord, List.get_eq_getElem, Fin.val_cast, maps,
      List.getElem_append_left left,
      List.getElem_append_left (show j.val < (leading ++ removed).length by simp only [List.length_append]; omega)]
  · have maps : (eraseBlockCut (blockSeam leading trailing nonempty) j removed.length).val = j.val + removed.length :=
      ite_eq_right left
    have old : (leading ++ removed).length ≤ j.val+removed.length := by simp only [List.length_append]; omega
    simp only [eraseBlockWord, Function.comp_apply, blockWord, List.get_eq_getElem, Fin.val_cast, maps,
      List.getElem_append_right old, List.getElem_append_right (Nat.le_of_not_gt left)]
    exact congrArg trailing.get (Fin.ext (by simp only [List.length_append]; omega))

/-- Replace the first retained letter after an erased block. -/
theorem replace_block_seam_word (lead removed tail : List Junction) (old replacement : Junction) :
    let seam := blockSeam lead (old :: tail) (by simp)
    let eqLength : (lead ++ old :: tail).length = (lead ++ replacement :: tail).length := by
      simp only [List.length_append,List.length_cons]
    (fun j => if j = seam then replacement else eraseBlockWord seam (blockWord lead removed (old :: tail)) j) =
      fun j => (lead ++ replacement :: tail).get (j.cast eqLength) := by
  dsimp only
  rw [eraseBlockWord_blockWord]
  funext j
  by_cases before : j.val < lead.length
  · have notSeam : j ≠ blockSeam lead (old :: tail) (by simp) := fun eq => before.ne (congrArg Fin.val eq)
    simp only [notSeam,ite_false,List.get_eq_getElem,Fin.val_cast,List.getElem_append_left before]
  · have after : lead.length ≤ j.val := Nat.le_of_not_gt before
    by_cases atSeam : j = blockSeam lead (old :: tail) (by simp)
    · subst j
      simp [blockSeam,List.get_eq_getElem,List.getElem_append_right]
    · have distinct : j.val ≠ lead.length := fun eq => atSeam (Fin.ext eq)
      have pos : 0 < j.val-lead.length := by omega
      simp only [atSeam,ite_false,List.get_eq_getElem,Fin.val_cast,
        List.getElem_append_right after,List.getElem_cons,Nat.ne_of_gt pos,dite_false]

/-- Read the contracted layout as a flat fold of the shortened list. -/
theorem flatFoldable_of_replaced_block_word {first : Bool}
    (lead removed tail : List Junction) (old replacement : Junction)
    (layout : let seam := blockSeam lead (old :: tail) (by simp)
      TunnelWallOrder first
        (fun j => if j = seam then replacement else eraseBlockWord seam (blockWord lead removed (old :: tail)) j)) :
    FlatFoldable (Assignment.fromJunctions first (lead ++ replacement :: tail).get) := by
  dsimp only at layout
  rw [replace_block_seam_word lead removed tail old replacement] at layout
  have lengths : (lead ++ replacement :: tail).length = (lead ++ old :: tail).length := by
    simp only [List.length_append,List.length_cons]
  have shortened : TunnelWallOrder first (lead ++ replacement :: tail).get := castLength lengths layout
  exact ⟨shortened.toRank,shortened.toRank_valid⟩

/-- An even ray count makes the two sides of the deleted block have equal phases. -/
theorem eraseBlock_phase_of_even_rays (first : Bool) (leading removed trailing : List Junction)
    (nonempty : trailing ≠ []) (even : Even (removed.countP Junction.switchWalls)) :
    let seam := blockSeam leading trailing nonempty
    let word := blockWord leading removed trailing
    tunnelPhase first word (eraseBlockColumn seam removed.length seam.castSucc) =
      tunnelPhase first word (eraseBlockCut seam seam removed.length).castSucc := by
  dsimp only
  unfold blockWord
  rw [phase_castLength, phase_castLength, phase_eq_prefix_ray_count, phase_eq_prefix_ray_count]
  have left : (eraseBlockColumn (blockSeam leading trailing nonempty) removed.length
      (blockSeam leading trailing nonempty).castSucc).val = leading.length := by
    simp [eraseBlockColumn, blockSeam]
  have right : (eraseBlockCut (blockSeam leading trailing nonempty) (blockSeam leading trailing nonempty)
      removed.length).val = leading.length+removed.length := by
    simp [eraseBlockCut, blockSeam]
  simp only [Fin.val_cast, Fin.val_castSucc, left, right]
  have cutLeft : ((leading ++ removed ++ trailing).take leading.length) = leading := by
    rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
  have cutRight : ((leading ++ removed ++ trailing).take (leading.length + removed.length)) =
      leading ++ removed := by
    rw [← List.length_append, List.take_append_of_le_length le_rfl, List.take_length]
  rw [cutLeft, cutRight, List.countP_append]
  have parity := Nat.even_iff.mp even
  rw [Nat.add_mod, parity, Nat.add_zero, Nat.mod_mod]

/-- The two cuts which meet the new seam, when both are present. -/
def EraseBlockSeamCut (seam j : Fin n) : Prop :=
  j.castSucc = seam.castSucc ∨ j.succ = seam.castSucc

/-- Preserve each retained wall coordinate away from the new seam. -/
def eraseBlockWithSeamCoord {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n) (space : Nat → Nat) (walls : Bool → Nat) (p : Wall n) : Nat :=
  if p.2 = seam.castSucc then walls p.1 else space (layout.eraseBlockCoord seam p)

/-- A crease at the new seam may move its incident wall within the
region cut out by each retained crease on the same folded side. -/
def EraseBlockSeamPortsCompatible {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n) (space : Nat → Nat) (walls : Bool → Nat) : Prop :=
  ∀ j k : Fin n, EraseBlockSeamCut seam j → ¬ EraseBlockSeamCut seam k → j.val % 2 = k.val % 2 →
    ∀ a b : Bool,
      let kept := link word (eraseBlockCut seam k d) a
      let old := link word (eraseBlockCut seam j d) b
      let changed := link (eraseBlockWord seam word) j b
      let lo := space (layout.wallRank kept.1).val
      let hi := space (layout.wallRank kept.2).val
      (BetweenWalls lo hi (layout.eraseBlockWithSeamCoord seam space walls changed.1) ↔
        BetweenWalls lo hi (space (layout.wallRank old.1).val)) ∧
      (BetweenWalls lo hi (layout.eraseBlockWithSeamCoord seam space walls changed.2) ↔
        BetweenWalls lo hi (space (layout.wallRank old.2).val))

private theorem only_one_seam_cut_of_same_side (seam : Fin n) {j k : Fin n}
    (ne : j ≠ k) (parity : j.val % 2 = k.val % 2) (atSeam : EraseBlockSeamCut seam j) :
    ¬ EraseBlockSeamCut seam k := by
  have different := Fin.val_injective.ne ne
  intro other
  rcases atSeam with near | near <;> rcases other with far | far <;>
    have x := congrArg Fin.val near <;> have y := congrArg Fin.val far <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at x y <;> omega

private theorem coordinate_injective_of_laminar (coord : Wall n → Nat)
    (ordered : ∀ j, (coordinateInterval coord j).1 < (coordinateInterval coord j).2)
    (laminar : ∀ {j k}, j ≠ k → LaminarTunnels (coordinateInterval coord j) (coordinateInterval coord k)) :
    Function.Injective coord := by
  rintro ⟨a,j⟩ ⟨b,k⟩ eq
  by_cases same : j = k
  · subst k
    have holds : coord (false, j) < coord (true, j) := ordered j
    cases a <;> cases b <;> first | rfl | exact False.elim (by omega)
  · have distinct := (laminar same).wall_ne (ordered j) (ordered k) a b
    cases a <;> cases b <;> exact (distinct eq).elim

private theorem eraseBlockWithSeam_far_left {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam j : Fin n) (space : Nat → Nat) (walls : Bool → Nat)
    (far : ¬ EraseBlockSeamCut seam j) (side : Bool) :
    layout.eraseBlockWithSeamCoord seam space walls (link (eraseBlockWord seam word) j side).1 =
      space (layout.wallRank (link word (eraseBlockCut seam j d) side).1).val := by
  have distinct : j.castSucc ≠ seam.castSucc := fun eq => far (Or.inl eq)
  have ne : j ≠ seam := fun eq => distinct (congrArg Fin.castSucc eq)
  have keeps : layout.eraseBlockWithSeamCoord seam space walls (link (eraseBlockWord seam word) j side).1 =
      space (layout.eraseBlockCoord seam (link (eraseBlockWord seam word) j side).1) :=
    ite_eq_right distinct
  exact keeps.trans (congrArg space (retainedLink_left layout seam j side ne))

private theorem eraseBlockWithSeam_far_right {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam j : Fin n) (space : Nat → Nat) (walls : Bool → Nat)
    (far : ¬ EraseBlockSeamCut seam j) (side : Bool) :
    layout.eraseBlockWithSeamCoord seam space walls (link (eraseBlockWord seam word) j side).2 =
      space (layout.wallRank (link word (eraseBlockCut seam j d) side).2).val := by
  have distinct : j.succ ≠ seam.castSucc := fun eq => far (Or.inr eq)
  have keeps : layout.eraseBlockWithSeamCoord seam space walls (link (eraseBlockWord seam word) j side).2 =
      space (layout.eraseBlockCoord seam (link (eraseBlockWord seam word) j side).2) :=
    ite_eq_right distinct
  exact keeps.trans (congrArg space (retainedLink_right layout seam j side))

/-- Contract an even-length block with equal boundary phases, placing the
two new seam walls in chosen positions. Away from the seam, every wall's
order is inherited from the original stack. -/
theorem exists_wall_order_of_erase_block_with_seam {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n) (space : Nat → Nat)
    (spacing : StrictMono space) (walls : Bool → Nat) (even : Even d)
    (phase : tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) =
      tunnelPhase first word (eraseBlockCut seam seam d).castSucc)
    (ordered : walls false < walls true)
    (laminarAtSeam : ∀ p ≠ seam.castSucc, LaminarTunnels (walls false,walls true)
      (Prod.map space space (wallInterval layout.wallRank (eraseBlockColumn seam d p))))
    (seamSteps : ∀ j, EraseBlockSeamCut seam j →
      TunnelStep (eraseBlockWord seam word j) (tunnelPhase first (eraseBlockWord seam word) j.castSucc)
        (coordinateInterval (layout.eraseBlockWithSeamCoord seam space walls) j.castSucc)
        (coordinateInterval (layout.eraseBlockWithSeamCoord seam space walls) j.succ))
    (ports : layout.EraseBlockSeamPortsCompatible seam space walls) :
    ∃ result : TunnelWallOrder first (eraseBlockWord seam word), ∀ a b,
      result.wallRank a < result.wallRank b ↔
        layout.eraseBlockWithSeamCoord seam space walls a < layout.eraseBlockWithSeamCoord seam space walls b := by
  let coord := layout.eraseBlockWithSeamCoord seam space walls
  have cmp (x y : Nat) : space x < space y ↔ x < y := spacing.lt_iff_lt
  have between (x y z : Nat) : BetweenWalls (space x) (space y) (space z) ↔ BetweenWalls x y z := by
    simp only [BetweenWalls, cmp]
  have replaced : coordinateInterval coord seam.castSucc = (walls false, walls true) := by
    simp [coordinateInterval, coord, eraseBlockWithSeamCoord]
  have retained (p : Fin (n+1)) (away : p ≠ seam.castSucc) :
      coordinateInterval coord p = Prod.map space space (wallInterval layout.wallRank (eraseBlockColumn seam d p)) := by
    simp [coordinateInterval, coord, eraseBlockWithSeamCoord, away, eraseBlockCoord, wallInterval]
  have orderedAll (p : Fin (n+1)) : (coordinateInterval coord p).1 < (coordinateInterval coord p).2 := by
    by_cases atSeam : p = seam.castSucc
    · rw [atSeam, replaced]; exact ordered
    · rw [retained p atSeam]; exact (cmp _ _).mpr (layout.ordered _)
  have laminarAll {p q : Fin (n+1)} (different : p ≠ q) :
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q) := by
    by_cases atSeam : p = seam.castSucc
    · subst p
      rw [replaced, retained q different.symm]
      exact laminarAtSeam q different.symm
    by_cases other : q = seam.castSucc
    · subst q
      rw [replaced, retained p atSeam]
      exact (laminarAtSeam p atSeam).symm
    rw [retained p atSeam, retained q other]
    simpa only [Prod.map, LaminarTunnels, BelowTunnel, InsideTunnel, cmp] using
      layout.laminar ((eraseBlockColumn_injective seam d).ne different)
  have injective := coordinate_injective_of_laminar coord orderedAll laminarAll
  have moved (j k : Fin n) (ne : k ≠ j) (same : k.val % 2 = j.val % 2)
      (atSeam : EraseBlockSeamCut seam j) (far : ¬ EraseBlockSeamCut seam k) (a b : Bool) :
      ¬ linkCrosses coord (link (eraseBlockWord seam word) k a) (link (eraseBlockWord seam word) j b) := by
    have original := layout.same_side_link_between ((eraseBlockCut_injective seam d).ne ne)
      ((eraseBlockCut_side seam k even).trans (same.trans (eraseBlockCut_side seam j even).symm)) a b
    obtain ⟨ax,ay,bx,byne⟩ := differentRetainedLinkEndpoints injective ne same a b
    apply (not_alternates_iff_between_walls ax ay bx byne).mpr
    dsimp only [coord]
    rw [eraseBlockWithSeam_far_left layout seam k space walls far a,
      eraseBlockWithSeam_far_right layout seam k space walls far a]
    have adjusted := ports j k atSeam far same.symm a b
    apply adjusted.1.trans
    apply Iff.trans _ adjusted.2.symm
    simpa only [between] using original
  apply exists_wall_order_of_coordinates coord injective orderedAll laminarAll
  · intro j
    by_cases atSeam : EraseBlockSeamCut seam j
    · exact seamSteps j atSeam
    have before : j.castSucc ≠ seam.castSucc := fun h => atSeam (Or.inl h)
    have after : j.succ ≠ seam.castSucc := fun h => atSeam (Or.inr h)
    have ne : j ≠ seam := fun h => before (congrArg Fin.castSucc h)
    change TunnelStep (word (eraseBlockCut seam j d)) (tunnelPhase first (eraseBlockWord seam word) j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ)
    rw [eraseBlock_phase seam phase, retained _ before, retained _ after,
      eraseBlockColumn_castSucc seam j d ne, eraseBlockColumn_succ]
    cases kind : word (eraseBlockCut seam j d) <;>
      cases phase : tunnelPhase first word (eraseBlockCut seam j d).castSucc <;>
      simpa only [Prod.map, kind, phase, TunnelStep, InsideTunnel, BelowTunnel, cmp] using
        layout.step (eraseBlockCut seam j d)
  · intro j k ne same a b
    by_cases atSeam : EraseBlockSeamCut seam j
    · rw [eraseBlockLinkSymm]
      exact moved j k ne.symm same.symm atSeam (only_one_seam_cut_of_same_side seam ne same atSeam) b a
    by_cases other : EraseBlockSeamCut seam k
    · exact moved k j ne same other atSeam a b
    unfold linkCrosses
    dsimp only [coord]
    rw [eraseBlockWithSeam_far_left layout seam j space walls atSeam a,
      eraseBlockWithSeam_far_right layout seam j space walls atSeam a,
      eraseBlockWithSeam_far_left layout seam k space walls other b,
      eraseBlockWithSeam_far_right layout seam k space walls other b]
    apply (not_congr (alternates_of_comparisons (f := space) (g := id) cmp _ _ _ _)).mpr
    exact layout.links _ _ ((eraseBlockCut_injective seam d).ne ne)
      ((eraseBlockCut_side seam j even).trans (same.trans (eraseBlockCut_side seam k even).symm)) a b

/-- Read a static wall order in the indexing used by block contraction. -/
def blockLayout {first : Bool} (leading removed trailing : List Junction)
    (layout : TunnelWallOrder first (leading ++ removed ++ trailing).get) :
    TunnelWallOrder first (blockWord leading removed trailing) :=
  castLength (concat_bounds leading removed trailing) layout

/-- Space the retained ranks and choose two walls for the contracted column.
Only the adjacent steps and the same-side links at that column need checking. -/
structure BlockSeamPlacement {n d : Nat} {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n) where
  space : Nat → Nat
  spacing : StrictMono space
  walls : Bool → Nat
  ordered : walls false < walls true
  laminar : ∀ p ≠ seam.castSucc, LaminarTunnels (walls false,walls true)
    (Prod.map space space (wallInterval layout.wallRank (eraseBlockColumn seam d p)))
  steps : ∀ j, EraseBlockSeamCut seam j →
    TunnelStep (eraseBlockWord seam word j) (tunnelPhase first (eraseBlockWord seam word) j.castSucc)
      (coordinateInterval (layout.eraseBlockWithSeamCoord seam space walls) j.castSucc)
      (coordinateInterval (layout.eraseBlockWithSeamCoord seam space walls) j.succ)
  ports : layout.EraseBlockSeamPortsCompatible seam space walls

/-- A seam placement contracts a block with even numbers of cuts and rays
while preserving the order of the other walls. -/
theorem flatFoldable_of_block_seam {first : Bool} (leading removed trailing : List Junction)
    (nonempty : trailing ≠ [])
    (layout : TunnelWallOrder first (leading ++ removed ++ trailing).get)
    (evenLength : Even removed.length) (evenRays : Even (removed.countP Junction.switchWalls))
    (placement : (blockLayout leading removed trailing layout).BlockSeamPlacement
      (blockSeam leading trailing nonempty)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ trailing).get) := by
  obtain ⟨shortcut, _⟩ := exists_wall_order_of_erase_block_with_seam
    (blockLayout leading removed trailing layout) (blockSeam leading trailing nonempty)
    placement.space placement.spacing placement.walls evenLength
    (eraseBlock_phase_of_even_rays first leading removed trailing nonempty evenRays)
    placement.ordered placement.laminar placement.steps placement.ports
  rw [eraseBlockWord_blockWord leading removed trailing nonempty] at shortcut
  exact ⟨shortcut.toRank, shortcut.toRank_valid⟩

/-- Replace a block by one junction between its original outer columns.
The shortcut preserves the ending phase. The other cuts retain their
original phases and wall order. -/
theorem exists_wall_order_of_shortcut
    {first : Bool} {word : Fin (n+d) → Junction} (layout : TunnelWallOrder first word)
    (seam : Fin n) (even : Even d)
    (shortcut : Junction)
    (endPhase : (tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) ^^ shortcut.switchWalls) =
      tunnelPhase first word (eraseBlockColumn seam d seam.succ))
    (step : TunnelStep shortcut (tunnelPhase first word (eraseBlockColumn seam d seam.castSucc))
      (wallInterval layout.wallRank (eraseBlockColumn seam d seam.castSucc))
      (wallInterval layout.wallRank (eraseBlockColumn seam d seam.succ)))
    (clear : ∀ j : Fin n, j ≠ seam → j.val%2 = seam.val%2 → ∀ a b,
      let kept := link word (eraseBlockCut seam j d) a
      ¬ Alternates (layout.wallRank kept.1).val (layout.wallRank kept.2).val
        (layout.wallRank (b,eraseBlockColumn seam d seam.castSucc)).val
        (layout.wallRank (b ^^ shortcut.switchWalls,eraseBlockColumn seam d seam.succ)).val) :
    ∃ result : TunnelWallOrder first (fun j => if j = seam then shortcut else eraseBlockWord seam word j),
      ∀ a b, result.wallRank a < result.wallRank b ↔
        layout.eraseBlockCoord seam a < layout.eraseBlockCoord seam b := by
  let shortened (j : Fin n) := if j = seam then shortcut else eraseBlockWord seam word j
  let coord := layout.eraseBlockCoord seam
  have left_ne {j : Fin n} (ne : j ≠ seam) :
      eraseBlockColumn seam d j.castSucc = (eraseBlockCut seam j d).castSucc :=
    eraseBlockColumn_castSucc seam j d ne
  have switch {j : Fin n} (ne : j ≠ seam) :
      (shortened j).switchWalls = (word (eraseBlockCut seam j d)).switchWalls := by
    simp only [shortened,ite_eq_right ne,eraseBlockWord,Function.comp_apply]
  have phases (p : Fin (n+1)) :
      tunnelPhase first shortened p = tunnelPhase first word (eraseBlockColumn seam d p) := by
    induction p using Fin.induction with
    | zero =>
      have col : eraseBlockColumn seam d 0 = 0 := Fin.ext (by simp [eraseBlockColumn])
      rw [col]
      rfl
    | succ j ih =>
      rw [tunnelPhase_succ,ih]
      by_cases eq : j = seam
      · subst j
        simpa only [shortened,ite_true] using endPhase
      · rw [switch eq,left_ne eq,eraseBlockColumn_succ,tunnelPhase_succ]
  have interval (p : Fin (n+1)) :
      coordinateInterval coord p = wallInterval layout.wallRank (eraseBlockColumn seam d p) := rfl
  have ordered (p : Fin (n+1)) : (coordinateInterval coord p).1 < (coordinateInterval coord p).2 := layout.ordered _
  have laminar {i j : Fin (n+1)} (different : i ≠ j) :
      LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j) :=
    layout.laminar ((eraseBlockColumn_injective seam d).ne different)
  have injective := coordinate_injective_of_laminar coord ordered laminar
  have transportedLeft (j : Fin n) (ne : j ≠ seam) (a : Bool) :
      coord (link shortened j a).1 = (layout.wallRank (link word (eraseBlockCut seam j d) a).1).val := by
    change (layout.wallRank (a,eraseBlockColumn seam d j.castSucc)).val = _
    rw [left_ne ne]
    rfl
  have transportedRight (j : Fin n) (ne : j ≠ seam) (a : Bool) :
      coord (link shortened j a).2 = (layout.wallRank (link word (eraseBlockCut seam j d) a).2).val := by
    change (layout.wallRank (a ^^ (shortened j).switchWalls,eraseBlockColumn seam d j.succ)).val = _
    rw [switch ne,eraseBlockColumn_succ]
    rfl
  have seamClear (j : Fin n) (ne : j ≠ seam) (page : j.val%2 = seam.val%2) (a b : Bool) :
      ¬ linkCrosses coord (link shortened j a) (link shortened seam b) := by
    unfold linkCrosses
    rw [transportedLeft j ne a,transportedRight j ne a]
    change ¬ Alternates _ _ (layout.wallRank (b,eraseBlockColumn seam d seam.castSucc)).val
      (layout.wallRank (b ^^ (shortened seam).switchWalls,eraseBlockColumn seam d seam.succ)).val
    simp only [shortened,ite_true]
    exact clear j ne page a b
  change ∃ result : TunnelWallOrder first shortened, _
  apply exists_wall_order_of_coordinates coord injective ordered laminar
  · intro j
    rw [phases,interval,interval]
    by_cases eq : j = seam
    · subst j
      simpa only [shortened,ite_true] using step
    · rw [left_ne eq,eraseBlockColumn_succ]
      simpa only [shortened,ite_eq_right eq,eraseBlockWord,Function.comp_apply] using layout.step (eraseBlockCut seam j d)
  · intro j k ne same a b
    by_cases jAt : j = seam
    · subst j
      rw [eraseBlockLinkSymm]
      exact seamClear k ne.symm same.symm b a
    by_cases kAt : k = seam
    · subst k
      exact seamClear j jAt same a b
    unfold linkCrosses
    rw [transportedLeft j jAt a,transportedRight j jAt a,transportedLeft k kAt b,transportedRight k kAt b]
    exact layout.links _ _ ((eraseBlockCut_injective seam d).ne ne)
      ((eraseBlockCut_side seam j even).trans (same.trans (eraseBlockCut_side seam k even).symm)) a b

/-- Keep the two outer columns of an odd ray block and replace the block
by a ray. Once the shortcut step and its crossings have been checked,
all other cuts keep their original phases and wall order. -/
theorem exists_wall_order_of_ray_shortcut
    {first : Bool} {word : Fin (n+d) → Junction} (layout : TunnelWallOrder first word)
    (seam : Fin n) (even : Even d)
    (phase : tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) =
      tunnelPhase first word (eraseBlockCut seam seam d).castSucc)
    (oldRay : (word (eraseBlockCut seam seam d)).switchWalls = true)
    (shortcut : Junction) (shortcutRay : shortcut.switchWalls = true)
    (step : TunnelStep shortcut (tunnelPhase first word (eraseBlockColumn seam d seam.castSucc))
      (wallInterval layout.wallRank (eraseBlockColumn seam d seam.castSucc))
      (wallInterval layout.wallRank (eraseBlockColumn seam d seam.succ)))
    (clear : ∀ j : Fin n, j ≠ seam → j.val%2 = seam.val%2 → ∀ a b,
      let kept := link word (eraseBlockCut seam j d) a
      ¬ Alternates (layout.wallRank kept.1).val (layout.wallRank kept.2).val
        (layout.wallRank (b,eraseBlockColumn seam d seam.castSucc)).val
        (layout.wallRank (!b,eraseBlockColumn seam d seam.succ)).val) :
    ∃ result : TunnelWallOrder first (fun j => if j = seam then shortcut else eraseBlockWord seam word j),
      ∀ a b, result.wallRank a < result.wallRank b ↔
        layout.eraseBlockCoord seam a < layout.eraseBlockCoord seam b := by
  have ending : (tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) ^^ shortcut.switchWalls) =
      tunnelPhase first word (eraseBlockColumn seam d seam.succ) := by
    rw [phase,eraseBlockColumn_succ,tunnelPhase_succ,oldRay,shortcutRay]
  exact exists_wall_order_of_shortcut layout seam even shortcut ending step
    (by simpa only [shortcutRay,Bool.xor_true] using clear)

end MapFolding.TunnelWallOrder
