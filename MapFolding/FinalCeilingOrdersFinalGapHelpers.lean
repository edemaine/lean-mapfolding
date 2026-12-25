import MapFolding.FinalCeilingOrdersVisibleRay

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

def FinalCeilingOrdersInternal.prefixEmbed {v w : List Junction} (length : v.length + 1 = w.length) (p : Gap v) : Gap w :=
  p.castSucc.cast (congrArg (· + 1) length)

def FinalCeilingOrdersInternal.prefixCutMap {v w : List Junction} (length : v.length + 1 = w.length) (k : Fin v.length) :
    Fin w.length :=
  k.castSucc.cast length

theorem FinalCeilingOrdersInternal.betweenOuterSlot_of_band {v : List Junction} {first : Bool}
    (before : TunnelWallOrder first v.get) {port base l r : Gap v} {k : Fin v.length}
    (inner : InsideTunnel (wallInterval before.wallRank port) (wallInterval before.wallRank base))
    (isLeft : Bool)
    (ll : k.castSucc = if isLeft then l else r)
    (rr : k.succ = if isLeft then r else l)
    (lo : InsideTunnel (wallInterval before.wallRank l) (wallInterval before.wallRank port))
    (hi : InsideTunnel (wallInterval before.wallRank base) (wallInterval before.wallRank r))
    (a b : Bool) :
    let e := link v.get k b
    BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
        (before.wallRank (a, base)).val a ↔
      TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
        (before.wallRank (a, port)).val := by
  let wide := before.ordered l
  cases isRay : (v.get k).switchWalls
  · cases isLeft <;> cases a <;> cases b <;>
      simp only [link, isRay, Bool.xor_false, BetweenOuterSlot, TunnelWallOrder.BetweenWalls,
        Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
      simp only [InsideTunnel, wallInterval] at lo hi inner <;> omega
  · have sep := before.disjoint_ray_columns k isRay
    cases isLeft <;> cases dir : goingRight v k.val <;>
      simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false] at ll rr sep <;>
      rw [ll, rr] at sep <;>
      simp only [BelowTunnel, InsideTunnel, wallInterval] at sep lo hi inner <;>
      rcases sep with sep | sep <;> omega

theorem FinalCeilingOrdersInternal.betweenOuterSlot_of_end {v : List Junction} {first : Bool}
    (before : TunnelWallOrder first v.get) {port base inside : Gap v} {k : Fin v.length}
    (leftAnchor : Bool)
    (ll : k.castSucc = if leftAnchor then base else inside)
    (rr : k.succ = if leftAnchor then inside else base)
    (portInside : InsideTunnel (wallInterval before.wallRank port) (wallInterval before.wallRank inside))
    (innerInside : InsideTunnel (wallInterval before.wallRank inside) (wallInterval before.wallRank base))
    (a b : Bool) :
    let e := link v.get k b
    BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
        (before.wallRank (a, base)).val a ↔
      TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
        (before.wallRank (a, port)).val := by
  have ordered := before.ordered port
  have insideOrdered := before.ordered inside
  cases isRay : (v.get k).switchWalls
  · cases leftAnchor <;> cases a <;> cases b <;>
      simp only [link, isRay, Bool.xor_false, BetweenOuterSlot, TunnelWallOrder.BetweenWalls,
        Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
      simp only [InsideTunnel, wallInterval] at portInside innerInside <;> omega
  · have sep := before.disjoint_ray_columns k isRay
    cases leftAnchor <;> cases dir : goingRight v k.val <;>
      simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false] at ll rr sep <;>
      rw [ll, rr] at sep <;>
      simp only [BelowTunnel, InsideTunnel, wallInterval] at sep innerInside <;>
      rcases sep with sep | sep <;> omega

theorem FinalCeilingOrdersInternal.freeInPrefix_aux {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (stations : ∀ s t, IsStation v s → xs s = xs t → s = t)
    (validPrefix : check (drawWord xs hs) = true)
    {first : Bool} (before : TunnelWallOrder first v.get)
    (nested : RespectsTunnelNesting before xs hs)
    (read : w = v ++ [.west]) (length : v.length + 1 = w.length)
    {turn : Fin w.length} (endVal : turn.val = v.length)
    (prefixGeometry : ∀ p : Gap v,
      hs (gapRun v p) = h (gapRun w (FinalCeilingOrdersInternal.prefixEmbed length p)) ∧
      xs (gapLeft v p) = x (gapLeft w (FinalCeilingOrdersInternal.prefixEmbed length p)) ∧
      xs (gapRight v p) = x (gapRight w (FinalCeilingOrdersInternal.prefixEmbed length p)) ∧
      xs p.succ = x (FinalCeilingOrdersInternal.prefixEmbed length p).succ)
    (nestAlong : ∀ {p q : Gap w}, Rising x h p q → ∀ a b : Gap v,
      FinalCeilingOrdersInternal.prefixEmbed length a = p → FinalCeilingOrdersInternal.prefixEmbed length b = q →
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b))
    (i : Gap v) (k : Fin v.length) (free : GapExposesLink x h (FinalCeilingOrdersInternal.prefixEmbed length i) (FinalCeilingOrdersInternal.prefixCutMap length k))
    (a b : Bool) :
    let e := link v.get k b
    ¬ TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
      (before.wallRank (a, i)).val := by
  let embed := FinalCeilingOrdersInternal.prefixEmbed length
  let cut := FinalCeilingOrdersInternal.prefixCutMap length
  have left (k : Fin v.length) : embed k.castSucc = (cut k).castSucc := Fin.ext rfl
  have right (k : Fin v.length) : embed k.succ = (cut k).succ := Fin.ext rfl
  have cutLabel (k : Fin v.length) : w.get (cut k) = v.get k := by
    change w.get (k.castSucc.cast length) = v.get k
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_of_eq read, List.getElem_append_left k.isLt]
  have prefixCut (r : Fin w.length) (ne : r ≠ turn) : ∃ k : Fin v.length, cut k = r := by
    refine ⟨⟨r.val, ?_⟩, Fin.ext rfl⟩
    have small := r.isLt
    have unequal : r.val ≠ v.length := fun eq => ne (Fin.ext (eq.trans endVal.symm))
    omega
  have atLeft := left k
  have atRight := right k
  let j := cut k
  rcases free with pass | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
  · have marker : (embed k.castSucc).succ = markerPoint j := Fin.ext rfl
    have original : InGap xs (markerPoint k) i := by
      unfold InGap at pass ⊢
      rw [(prefixGeometry _).2.1, (prefixGeometry _).2.2.1]
      have atMarker := (prefixGeometry k.castSucc).2.2.2
      rw [marker] at atMarker
      rw [show markerPoint k = k.castSucc.succ from rfl, atMarker]
      exact pass
    exact RayStationStack.through_gap_exposed ord inj (fun {s t} => stations s t) validPrefix
      (fun p => (before.wallRank p).val) before.ordered (fun ov lt => nested _ _ lt ov) original b a
  · have insideLeft := nestAlong l k.castSucc i atLeft rfl
    have insideRight := nestAlong r k.succ i atRight rfl
    have leftOrder := before.ordered k.castSucc
    have rightOrder := before.ordered k.succ
    change ¬ TunnelWallOrder.BetweenWalls _ _ (before.wallRank (a, i)).val
    cases a <;> cases b <;> cases isRay : (v.get k).switchWalls <;>
      simp only [link, isRay, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls] at insideLeft insideRight ⊢ <;> omega
  · have insideLeft := nestAlong l i k.castSucc rfl atLeft
    have insideRight := nestAlong r i k.succ rfl atRight
    have portOrder := before.ordered i
    change ¬ TunnelWallOrder.BetweenWalls _ _ (before.wallRank (a, i)).val
    cases isRay : (v.get k).switchWalls
    · cases a <;> cases b <;>
        simp only [link, isRay, Bool.xor_false, InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls]
          at insideLeft insideRight ⊢ <;> omega
    · have separated := before.disjoint_ray_columns k isRay
      cases dir : goingRight v k.val <;>
        simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ite_true, ite_false,
          BelowTunnel, InsideTunnel, wallInterval] at separated insideLeft insideRight <;>
        rcases separated with sep | sep <;> omega
  · obtain ⟨r, far, host, rayK, rayR, opposite, _, along, apart⟩ := rayPair
    have turnLabel : w.get turn = .west := by
      change w[turn.val] = .west
      simp [List.getElem_of_eq read, endVal, List.getElem_append_right]
    have oldR : r ≠ turn := by
      intro eq
      rw [eq, turnLabel] at rayR
      contradiction
    obtain ⟨r, rfl⟩ := prefixCut r oldR
    have phase (i : Gap v) : tunnelPhase first v.get i = tunnelPhase first w.get (embed i) := by
      induction i using Fin.induction with
      | zero =>
        rw [show embed 0 = 0 from Fin.ext rfl]
        rfl
      | succ i ih =>
        rw [tunnelPhase_succ, ih, left i, right i, tunnelPhase_succ, cutLabel]
    have side (i : Fin v.length) (choose : Bool) :
        rayEndBelow first w.get (cut i) choose = rayEndBelow first v.get i choose := by
      rw [rayEndBelow, rayEndBelow, ← left i, ← phase, cutLabel]
    have endAt (i : Fin v.length) (choose : Bool) :
        embed (rayEnd i choose) = rayEnd (cut i) choose := by
      cases choose
      · exact left i
      · exact right i
    have carry (i j : Gap v) (connected : embed i = embed j ∨ Rising x h (embed i) (embed j)) :
        i = j ∨ InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank j) :=
      connected.imp (fun eq => Fin.ext (congrArg (fun p : Gap w => p.val) eq))
        (fun path => nestAlong path i j rfl rfl)
    have ends := carry (rayEnd k far) (rayEnd r host) (by rwa [endAt, endAt])
    have outside := carry i (rayEnd r (!host)) (by rwa [endAt])
    have comp := opposite first
    rw [side, side] at comp
    exact ray_side_exposes_link (fun w => (before.wallRank w).val) (before.ordered i)
      (fun _ => before.ordered _) (cutLabel k ▸ rayK) (cutLabel r ▸ rayR)
      (before.step k) (before.step r) comp ends outside a b

theorem FinalCeilingOrdersInternal.exposedFromTurn_aux {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {turn : Fin w.length}
    (terminal : turn.succ = Fin.last w.length)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (read : w = v ++ [.west]) (length : v.length + 1 = w.length)
    {first : Bool} (before : TunnelWallOrder first v.get)
    (nestAlong : ∀ {p q : Gap w}, Rising x h p q → ∀ a b : Gap v,
      FinalCeilingOrdersInternal.prefixEmbed length a = p → FinalCeilingOrdersInternal.prefixEmbed length b = q →
      InsideTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b))
    (turnExposure : EndpointTurnExposure x h turn turn.succ turn.castSucc) :
    before.TerminalPageExposed := by
  let g := Fin.last w.length
  let embed := FinalCeilingOrdersInternal.prefixEmbed length
  let cut := FinalCeilingOrdersInternal.prefixCutMap length
  have embedVal (p : Gap v) : (embed p).val = p.val := rfl
  have embedLast : embed (Fin.last v.length) = turn.castSucc := Fin.ext (by
    have atEnd := congrArg Fin.val terminal
    simp only [Fin.val_succ, Fin.val_last] at atEnd
    rw [embedVal, Fin.val_last, Fin.val_castSucc]
    omega)
  have embedNe (p : Gap v) : embed p ≠ g := by
    intro eq
    have val := congrArg Fin.val eq
    rw [embedVal, Fin.val_last] at val
    omega
  have isPrefix (p : Gap w) (ne : p ≠ g) : ∃ q, embed q = p := by
    have i : p.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
      (fun eq => ne (Fin.ext eq))
    exact ⟨⟨p.val, by omega⟩, Fin.ext rfl⟩
  have endVal : turn.val = v.length := by
    have ends := congrArg Fin.val embedLast
    simpa only [embedVal, Fin.val_last, Fin.val_castSucc] using ends.symm
  have oldCut (k : Fin v.length) : cut k ≠ turn := by
    intro eq
    exact k.isLt.ne ((congrArg Fin.val eq).trans endVal)
  have cutSide (k : Fin v.length) (side : k.val % 2 = v.length % 2) :
      (cut k).val % 2 = turn.val % 2 := by simpa only [cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc, endVal] using side
  have left (k : Fin v.length) : embed k.castSucc = (cut k).castSucc := Fin.ext rfl
  have right (k : Fin v.length) : embed k.succ = (cut k).succ := Fin.ext rfl
  have cutLabel (k : Fin v.length) : w.get (cut k) = v.get k := by
    change w.get (k.castSucc.cast length) = v.get k
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc]
    rw [List.getElem_of_eq read, List.getElem_append_left k.isLt]
  have prefixCut (r : Fin w.length) (ne : r ≠ turn) : ∃ k : Fin v.length, cut k = r := by
    refine ⟨⟨r.val, ?_⟩, Fin.ext rfl⟩
    have small := r.isLt
    have unequal : r.val ≠ v.length := fun eq => ne (Fin.ext (eq.trans endVal.symm))
    omega
  obtain ⟨j, outer, inner, jNe, jPage, jTurn, jEnds, band, portIn, all, sep⟩ := turnExposure
  obtain ⟨j, rfl⟩ := prefixCut j jNe
  have jSide : j.val % 2 = v.length % 2 := by simpa only [cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc, endVal] using jPage
  have retained (p : Gap w) (incident : p = (cut j).castSucc ∨ p = (cut j).succ) : p ≠ g := by
    rcases incident with same | same
    · exact ((left j).trans same.symm) ▸ embedNe j.castSucc
    · exact ((right j).trans same.symm) ▸ embedNe j.succ
  have outerOld : outer ≠ g := retained _ (jEnds.elim (fun e => Or.inl e.1.symm) (fun e => Or.inr e.2.symm))
  have innerOld : inner ≠ g := retained _ (jEnds.elim (fun e => Or.inr e.2.symm) (fun e => Or.inl e.1.symm))
  obtain ⟨outer, rfl⟩ := isPrefix outer outerOld
  obtain ⟨inner, rfl⟩ := isPrefix inner innerOld
  have ends : (j.castSucc = outer ∧ j.succ = inner) ∨
      (j.castSucc = inner ∧ j.succ = outer) := by
    rw [← left, ← right] at jEnds
    exact jEnds.elim
      (fun e => Or.inl ⟨Fin.ext (congrArg (fun i : Gap w => i.val) e.1), Fin.ext (congrArg (fun i : Gap w => i.val) e.2)⟩)
      (fun e => Or.inr ⟨Fin.ext (congrArg (fun i : Gap w => i.val) e.1), Fin.ext (congrArg (fun i : Gap w => i.val) e.2)⟩)
  have turnLabel : (v.get j).switchWalls = false := cutLabel j ▸ jTurn
  have band := nestAlong band inner outer rfl rfl
  let port := Fin.last v.length
  have portIn := nestAlong portIn port inner embedLast rfl
  have bounds {p q : Gap v} (sub : embed p = embed q ∨ Rising x h (embed p) (embed q)) :
      (before.wallRank (false, q)).val ≤ (before.wallRank (false, p)).val ∧
      (before.wallRank (true, p)).val ≤ (before.wallRank (true, q)).val := by
    rcases sub with same | rise
    · have eq : p = q := Fin.ext (congrArg (fun i : Gap w => i.val) same)
      subst q
      exact ⟨le_rfl, le_rfl⟩
    · have fits := nestAlong rise p q rfl rfl
      exact ⟨fits.1.le, fits.2.le⟩
  have separate {p q : Gap v} (apart : SeparatedByRay x h (embed p) (embed q)) :
      ¬ InsideTunnel (wallInterval before.wallRank q) (wallInterval before.wallRank p) := by
    obtain ⟨r, ray, opposite⟩ := apart
    have rNe : r ≠ turn := by
      intro eq
      have west := (highest_column_incident_turns order highest).1 turn terminal
      rw [eq, west] at ray
      contradiction
    obtain ⟨r, rfl⟩ := prefixCut r rNe
    rw [← left, ← right] at opposite
    have pair : BelowTunnel (wallInterval before.wallRank r.castSucc) (wallInterval before.wallRank r.succ) ∨
        BelowTunnel (wallInterval before.wallRank r.succ) (wallInterval before.wallRank r.castSucc) := by
      have ordered := before.disjoint_ray_columns r (cutLabel r ▸ ray)
      cases dir : goingRight v r.val <;>
        simpa [leftTunnelColumn, rightTunnelColumn, dir, or_comm] using ordered
    have disjoint {a b : Gap v} (firstPair : embed p = embed a ∨ Rising x h (embed p) (embed a))
        (secondPair : embed q = embed b ∨ Rising x h (embed q) (embed b))
        (order : BelowTunnel (wallInterval before.wallRank a) (wallInterval before.wallRank b) ∨
          BelowTunnel (wallInterval before.wallRank b) (wallInterval before.wallRank a)) :
        ¬ InsideTunnel (wallInterval before.wallRank q) (wallInterval before.wallRank p) := by
      have fitP := bounds firstPair
      have fitQ := bounds secondPair
      have p := before.ordered p
      have q := before.ordered q
      rcases order with low | high <;>
        simp only [BelowTunnel, InsideTunnel, wallInterval] at * <;> omega
    exact opposite.elim (fun e => disjoint e.1 e.2 pair)
      (fun e => disjoint e.1 e.2 (pair.elim Or.inr Or.inl))
  have outsideInner {a b : Gap w} (cert : GapCannotNest x h turn a b) :
      ∀ {p q : Gap v}, embed p = a → embed q = b →
        ¬ InsideTunnel (wallInterval before.wallRank p) (wallInterval before.wallRank q) := by
    have unembed {a b : Gap v} (eq : embed a = embed b) : a = b :=
      Fin.ext (congrArg (fun i : Gap w => i.val) eq)
    have beforeCut (forward : Bool) (k : Fin v.length) :
        embed (traversalBefore forward k) = traversalBefore forward (cut k) := by
      cases forward
      · exact right k
      · exact left k
    have afterCut (forward : Bool) (k : Fin v.length) :
        embed (traversalAfter forward k) = traversalAfter forward (cut k) := by
      cases forward
      · exact left k
      · exact right k
    induction cert with
    | separated apart =>
      intro p q ep eq
      exact separate (ep.symm ▸ eq.symm ▸ apart)
    | reversedContainment rise =>
      intro p q ep eq inside
      exact Nat.lt_asymm (nestAlong rise q p eq ep).1 inside.1
    | @ofInside a b c rise _ ih =>
      intro p q ep eq inside
      have aOld : a ≠ g := by
        intro same
        have low := rise.height_lt
        rw [same, ← ep] at low
        exact low.not_gt (highest _ (embedNe p))
      obtain ⟨a, ea⟩ := isPrefix a aOld
      have under := nestAlong rise a p ea ep
      exact ih ea eq ⟨inside.1.trans under.1, under.2.trans inside.2⟩
    | turn s r host sOld rOld page sTurn rRay arms atRay l rr =>
      intro q p eq ep
      obtain ⟨s, rfl⟩ := prefixCut s sOld
      obtain ⟨r, rfl⟩ := prefixCut r rOld
      have hostOld : host ≠ g := by
        rcases arms with ⟨link, _⟩ | ⟨_, link⟩
        · exact ((left s).trans link) ▸ embedNe s.castSucc
        · exact ((right s).trans link) ▸ embedNe s.succ
      obtain ⟨host, rfl⟩ := isPrefix host hostOld
      have ends' : (s.castSucc = host ∧ s.succ = q) ∨ (s.castSucc = q ∧ s.succ = host) := by
        rw [← left, ← right, ← eq] at arms
        exact arms.imp (fun e => ⟨unembed e.1, unembed e.2⟩) (fun e => ⟨unembed e.1, unembed e.2⟩)
      have atRay' : p = r.castSucc ∨ p = r.succ := by
        rw [← left, ← right, ← ep] at atRay
        exact atRay.imp unembed unembed
      have sTurn' : (v.get s).switchWalls = false := cutLabel s ▸ sTurn
      have rRay' : (v.get r).switchWalls = true := cutLabel r ▸ rRay
      have ne : s ≠ r := by
        rintro rfl
        rw [sTurn'] at rRay'
        contradiction
      have page' : s.val % 2 = r.val % 2 := by
        simpa only [cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc] using page
      exact before.turn_inner_not_inside_ray_gap ne page' sTurn' rRay' ends'
        (nestAlong l r.castSucc host (left r) rfl) (nestAlong rr r.succ host (right r) rfl) atRay'
    | oppositeTurns forward k t j r e kOld tOld jOld rOld eOld sequence ray labels tTurn jTurn
        eNe page probe aIn bIn cIn dIn atQ =>
      intro p q ep eq
      obtain ⟨k, rfl⟩ := prefixCut k kOld
      obtain ⟨t, rfl⟩ := prefixCut t tOld
      obtain ⟨j, rfl⟩ := prefixCut j jOld
      obtain ⟨r, rfl⟩ := prefixCut r rOld
      obtain ⟨e, rfl⟩ := prefixCut e eOld
      have sequence' : ConsecutiveFour forward k t j r := by
        simpa only [ConsecutiveFour, cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc] using sequence
      have matchRays : v.get k = v.get r ∨ ∃ next : Fin v.length, ConsecutiveJunctions forward r next ∧
          v.get r = v.get next ∧ (v.get r).switchWalls = true := by
        rcases labels with same | ⟨next, nextOld, follows, same, isRay⟩
        · exact Or.inl ((cutLabel k).symm.trans (same.trans (cutLabel r)))
        · obtain ⟨next, rfl⟩ := prefixCut next nextOld
          refine Or.inr ⟨next, ?_, (cutLabel r).symm.trans (same.trans (cutLabel next)),
            cutLabel r ▸ isRay⟩
          simpa only [ConsecutiveJunctions, cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc] using follows
      have eNe' : e ≠ r := fun eq => eNe (congrArg cut eq)
      have page' : r.val % 2 = e.val % 2 := by
        simpa only [cut, FinalCeilingOrdersInternal.prefixCutMap, Fin.val_cast, Fin.val_castSucc] using page
      have probe' : (e.castSucc = p ∧ e.succ = traversalBefore forward k) ∨
          (e.castSucc = traversalBefore forward k ∧ e.succ = p) := by
        rw [← left, ← right, ← ep, ← beforeCut] at probe
        exact probe.imp (fun e => ⟨unembed e.1, unembed e.2⟩) (fun e => ⟨unembed e.1, unembed e.2⟩)
      have qIs : q = traversalBefore forward r := unembed (eq.trans (atQ.trans (beforeCut _ _).symm))
      subst q
      have atA (s : Fin v.length) (side : Bool)
          (path : Rising x h (if side then (cut s).castSucc else (cut s).succ) (traversalAfter forward (cut t))) :
          InsideTunnel (wallInterval before.wallRank (if side then s.castSucc else s.succ))
            (wallInterval before.wallRank (traversalAfter forward t)) := by
        cases side
        · exact nestAlong path _ _ (right s) (afterCut _ _)
        · exact nestAlong path _ _ (left s) (afterCut _ _)
      have kL := atA k true aIn
      have kR := atA k false bIn
      have rL := atA r true cIn
      have rR := atA r false dIn
      apply before.not_nested_across_two_turns sequence' (cutLabel k ▸ ray) matchRays
        (cutLabel t ▸ tTurn) (cutLabel j ▸ jTurn) eNe' page' probe'
      all_goals cases forward <;> first | exact kL | exact kR | exact rL | exact rR
  intro k side a b
  by_cases same : k = j
  · subst k
    change ¬ TunnelWallOrder.BetweenWalls (before.wallRank (b, j.castSucc)).val
      (before.wallRank (b ^^ (v.get j).switchWalls, j.succ)).val (before.wallRank (a, port)).val
    rw [turnLabel, Bool.xor_false]
    have width := before.ordered port
    rcases ends with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r] <;> cases a <;> cases b <;>
      simp only [InsideTunnel, wallInterval, TunnelWallOrder.BetweenWalls] at band portIn ⊢ <;> omega
  · have page : j.val % 2 = k.val % 2 := jSide.trans side.symm
    have separated := TunnelWallOrder.separated_cuts (Ne.symm same) page
    have old (p : Gap v) (ne : p ≠ outer) :=
      nestAlong (all (embed p) ((embedNe p).trans_eq terminal.symm)
        (fun eq => ne (Fin.ext (congrArg (fun i : Gap w => i.val) eq)))) p outer rfl rfl
    have kOldL : k.castSucc ≠ outer := ends.elim
      (fun e => e.1 ▸ separated.1.symm) (fun e => e.2 ▸ separated.2.2.1.symm)
    have kOldR : k.succ ≠ outer := ends.elim
      (fun e => e.1 ▸ separated.2.1.symm) (fun e => e.2 ▸ separated.2.2.2.symm)
    have apart := sep (cut k) (oldCut k) (fun eq => same (Fin.ext (congrArg (fun i : Fin w.length => i.val) eq))) (cutSide k side)
    rw [← left, ← right] at apart
    exact before.walls_exposed_of_turn_bands (Ne.symm same) page turnLabel ends band portIn
      (old _ kOldL) (old _ kOldR) (apart.imp (fun c => outsideInner c rfl rfl) (fun c => outsideInner c rfl rfl)) a b

theorem FinalCeilingOrdersInternal.wordBefore_aux {v : List Junction} {first : Bool}
    (before : TunnelWallOrder first v.get) (needs : Gap v → Prop)
    (attachPrefix :
      before.TerminalPageExposed ∨
      (∀ i : Gap v, needs i → i ≠ Fin.last v.length →
        InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank (Fin.last v.length))) ∨
      ∃ q : Gap v, InsideTunnel (wallInterval before.wallRank (Fin.last v.length)) (wallInterval before.wallRank q) ∧
        (∀ i : Gap v, needs i → i = q ∨
          InsideTunnel (wallInterval before.wallRank i) (wallInterval before.wallRank q)) ∧
        ∀ k : Fin v.length, k.val % 2 = v.length % 2 →
          ∀ a b, let e := link v.get k b
            BetweenOuterSlot (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, q)).val a ↔
              TunnelWallOrder.BetweenWalls (before.wallRank e.1).val (before.wallRank e.2).val
                (before.wallRank (a, Fin.last v.length)).val)
    {m : Nat} (len : v.length + 1 = m) (letters : Fin m → Junction)
    (readPrefix : (fun i : Fin v.length => letters (i.castSucc.cast len)) = v.get)
    (west : letters ((Fin.last v.length).cast len) = .west) :
    let e (p : Gap v) : Fin (m + 1) := p.castSucc.cast (congrArg (· + 1) len)
    ∃ full : TunnelWallOrder first letters,
      (∀ p q : Wall v.length, full.wallRank (p.1, e p.2) < full.wallRank (q.1, e q.2) ↔
        before.wallRank p < before.wallRank q) ∧
      ∀ i : Gap v, needs i →
        InsideTunnel (wallInterval full.wallRank (e i)) (wallInterval full.wallRank (Fin.last m)) := by
  subst m
  simp only [Fin.cast_eq_self] at readPrefix west ⊢
  change letters ∘ Fin.castSucc = v.get at readPrefix
  have castRanks {a b : Fin v.length → Junction} (eq : a = b) (layout : TunnelWallOrder first a) :
      (cast (congrArg (TunnelWallOrder first) eq) layout).wallRank = layout.wallRank := by
    cases eq
    rfl
  let base : TunnelWallOrder first (letters ∘ Fin.castSucc) :=
    cast (congrArg (TunnelWallOrder first) readPrefix.symm) before
  have same : base.wallRank = before.wallRank := castRanks readPrefix.symm before
  rcases attachPrefix with exposed | paths | ⟨anchor, portInside, encloses, clear⟩
  · have free : base.TerminalPageExposed := by
      unfold TunnelWallOrder.TerminalPageExposed at exposed ⊢
      simpa only [same, readPrefix] using exposed
    obtain ⟨full, compare, encloses⟩ := TunnelWallOrder.exists_enclosing_terminal_west_preserving_order west base free
    exact ⟨full, by simpa only [same] using compare, fun i _ => encloses _ (Fin.castSucc_ne_last i)⟩
  · obtain ⟨full, compare, preserves⟩ := base.exists_layout_after_terminal_turn false west
    refine ⟨full, by simpa only [same] using compare, ?_⟩
    intro i overlap
    by_cases near : i = Fin.last v.length
    · subst i
      have step := full.step (Fin.last v.length)
      rw [west] at step
      exact step
    · exact (preserves i near).mpr (by simpa only [same] using paths i overlap near)
  · obtain ⟨full, compare, wrapped⟩ := base.exists_layout_after_terminal_west_around_anchor west anchor
      (Or.inr (by simpa only [same] using portInside))
      (by simpa only [same, readPrefix] using clear)
    exact ⟨full, by simpa only [same] using compare,
      fun i overlap => wrapped i (by simpa only [same] using encloses i overlap)⟩

end MapFolding.ComponentAssembly
