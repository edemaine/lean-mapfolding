import MapFolding.PairedCeilingAssembly
import MapFolding.RoofWallMerge

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram DiagramSeparator ComponentAssembly StackAssembly TunnelInsertion

private def rankPiece (ascending : Bool) (i : Fin 3) : Fin 3 :=
  if ascending then i else i.rev

private theorem rankPiece_twice (ascending : Bool) (i : Fin 3) : rankPiece ascending (rankPiece ascending i) = i := by
  cases ascending <;> simp [rankPiece, Fin.rev_rev]

private theorem rankPiece_injective (ascending : Bool) : Function.Injective (rankPiece ascending) :=
  fun a b eq => (rankPiece_twice ascending a).symm.trans ((congrArg (rankPiece ascending) eq).trans
    (rankPiece_twice ascending b))

private def pairedRoofFrame {v : List Junction} {x : WordPoint v → Nat} {left right : Nat}
    {first ascending : Bool} (layout : PartialWallOrder first v.get Finset.univ)
    (roof : Fin 3 → Gap v)
    (across : ∀ p q : Wall v.length, twoCutIndex x left right p.2 < twoCutIndex x left right q.2 →
      if ascending then layout.coord p < layout.coord q else layout.coord q < layout.coord p) :
    RoofFrame (Wall v.length) := by
  let part (p : Wall v.length) := rankPiece ascending (twoCutIndex x left right p.2)
  refine ⟨part, layout.coord, fun i => layout.coord (false, roof (rankPiece ascending i)),
    fun i => layout.coord (true, roof (rankPiece ascending i)),
    fun i => layout.ordered _ (Finset.mem_univ _), ?_⟩
  intro p q pq
  change rankPiece ascending (twoCutIndex x left right p.2) < rankPiece ascending (twoCutIndex x left right q.2) at pq
  cases direction : ascending
  · simp only [rankPiece, direction, Bool.false_eq_true, ite_false, Fin.rev_lt_rev] at pq
    simpa only [direction, Bool.false_eq_true, ite_false] using across q p pq
  · simp only [rankPiece, direction, ite_true] at pq
    simpa only [direction, ite_true] using across p q pq

private theorem pairedRoofFrame_rank_at_copy {v : List Junction} {x : WordPoint v → Nat} {left right : Nat}
    {first ascending : Bool} {layout : PartialWallOrder first v.get Finset.univ}
    {roof : Fin 3 → Gap v}
    {across : ∀ p q : Wall v.length, twoCutIndex x left right p.2 < twoCutIndex x left right q.2 →
      if ascending then layout.coord p < layout.coord q else layout.coord q < layout.coord p}
    (correct : ∀ i, twoCutIndex x left right (roof i) = i) (i : Fin 3) :
    let frame := pairedRoofFrame layout roof across
    frame.rank (false, roof i) = frame.roofLow (frame.part (false,roof i)) ∧
      frame.rank (true, roof i) = frame.roofHigh (frame.part (true,roof i)) := by
  change layout.coord (false,roof i) =
      layout.coord (false,roof (rankPiece ascending (rankPiece ascending (twoCutIndex x left right (roof i))))) ∧ _
  have rep : rankPiece ascending (rankPiece ascending (twoCutIndex x left right (roof i))) = i := by
    rw [correct, rankPiece_twice]
  exact ⟨congrArg (fun k => layout.coord (false, roof k)) rep.symm,
    congrArg (fun k => layout.coord (true, roof k)) rep.symm⟩

private theorem pairedRoofFrame_copy_keys {v : List Junction} {x : WordPoint v → Nat} {left right : Nat}
    {first ascending : Bool} {layout : PartialWallOrder first v.get Finset.univ}
    {roof : Fin 3 → Gap v}
    {across : ∀ p q : Wall v.length, twoCutIndex x left right p.2 < twoCutIndex x left right q.2 →
      if ascending then layout.coord p < layout.coord q else layout.coord q < layout.coord p}
    (correct : ∀ i, twoCutIndex x left right (roof i) = i) (a : Bool) (i k : Fin 3) :
    (pairedRoofFrame layout roof across).key (a,roof i) = (pairedRoofFrame layout roof across).key (a,roof k) := by
  cases a
  · rw [RoofFrame.key_at_lower_roof (pairedRoofFrame_rank_at_copy correct i).1,
      RoofFrame.key_at_lower_roof (pairedRoofFrame_rank_at_copy correct k).1]
  · rw [RoofFrame.key_at_upper_roof (pairedRoofFrame_rank_at_copy correct i).2,
      RoofFrame.key_at_upper_roof (pairedRoofFrame_rank_at_copy correct k).2]

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram DiagramSeparator ComponentAssembly StackAssembly TunnelInsertion TunnelWallOrder RoofFrame

/-- An internal link of an active piece cannot straddle a wall
used by its ghost junction on the same page. -/
private theorem active_internal_link_of_ghost {v : List Junction} {first : Bool}
    (layout : PartialWallOrder first v.get Finset.univ)
    (frame : RoofFrame (Wall v.length)) (rankEq : frame.rank = layout.coord)
    {j ghost : Fin v.length} (different : j ≠ ghost) (page : j.val % 2 = ghost.val % 2)
    {inactive : Fin 3} {a : Bool}
    (active : frame.part (a,j.castSucc) ≠ inactive)
    (internal : frame.part (a,j.castSucc) = frame.part (a ^^ (v.get j).switchWalls,j.succ))
    {roof : Gap v} (incident : roof = ghost.castSucc ∨ roof = ghost.succ)
    (differentPart : frame.part (false,ghost.castSucc) ≠ frame.part (false,ghost.succ))
    (sameColumn : ∀ b p, frame.part (b,p) = frame.part (false,p))
    (samePiece : frame.part (false,roof) = frame.part (a,j.castSucc))
    (lower : frame.rank (false,roof) = frame.roofLow (frame.part (a,j.castSucc)))
    (upper : frame.rank (true,roof) = frame.roofHigh (frame.part (a,j.castSucc))) :
    ActiveLink frame inactive (link v.get j a).1 (link v.get j a).2 := by
  let p := (link v.get j a).1
  let q := (link v.get j a).2
  change ActiveLink frame inactive p q
  change frame.part p ≠ inactive at active
  change frame.part p = frame.part q at internal
  change frame.part (false,roof) = frame.part p at samePiece
  change frame.rank (false,roof) = frame.roofLow (frame.part p) at lower
  change frame.rank (true,roof) = frame.roofHigh (frame.part p) at upper
  have distinct : Function.Injective frame.rank := by
    rw [rankEq]
    exact fun p q eq => layout.distinct (Finset.mem_univ p.2) (Finset.mem_univ q.2) eq
  have ⟨pl, pr, ql, qr⟩ := separated_cuts different page
  have pNe : p.2 ≠ roof := by
    rcases incident with rfl | rfl
    · exact pl
    · exact pr
  have qNe : q.2 ≠ roof := by
    rcases incident with rfl | rfl
    · exact ql
    · exact qr
  have pLow : frame.rank p ≠ frame.roofLow (frame.part p) := by
    rw [← lower]
    exact fun eq => pNe (congrArg Prod.snd (distinct eq))
  have pHigh : frame.rank p ≠ frame.roofHigh (frame.part p) := by
    rw [← upper]
    exact fun eq => pNe (congrArg Prod.snd (distinct eq))
  have qLow : frame.rank q ≠ frame.roofLow (frame.part p) := by
    rw [← lower]
    exact fun eq => qNe (congrArg Prod.snd (distinct eq))
  have qHigh : frame.rank q ≠ frame.roofHigh (frame.part p) := by
    rw [← upper]
    exact fun eq => qNe (congrArg Prod.snd (distinct eq))
  have outgoing (b : Bool) : ∃ dest : Wall v.length, frame.part dest ≠ frame.part p ∧
      ¬ Alternates (frame.rank p) (frame.rank q) (frame.rank (b,roof)) (frame.rank dest) := by
    rcases incident with rfl | rfl
    · let dest := (b ^^ (v.get ghost).switchWalls, ghost.succ)
      refine ⟨dest, ?_, ?_⟩
      · rw [sameColumn, ← samePiece]
        exact differentPart.symm
      · rw [rankEq]
        exact layout.links j ghost ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩ different page a b
    · let tag := b ^^ (v.get ghost).switchWalls
      let dest := (tag, ghost.castSucc)
      refine ⟨dest, ?_, ?_⟩
      · rw [sameColumn, ← samePiece]
        exact differentPart
      · rw [rankEq]
        have swap {a b c d : Nat} : Alternates a b c d ↔ Alternates a b d c := by
          unfold Alternates
          rw [min_comm c d, max_comm c d]
        apply swap.not.mp
        have no := layout.links j ghost ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩ different page a tag
        simpa only [linkCrosses, link, p, q, dest, tag, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using no
  obtain ⟨lowDest, lowNe, lowClear⟩ := outgoing false
  obtain ⟨highDest, highNe, highClear⟩ := outgoing true
  rw [lower] at lowClear
  rw [upper] at highClear
  exact active_internal_link active internal pLow pHigh qLow qHigh lowNe highNe lowClear highClear

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open RayDiagram ComponentAssembly DiagramSeparator GluingCandidate

private def pairedAddedJunction {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (i : Fin 2) : Fin m :=
  ⟨g.val + i.val, by have := g.isLt; have := i.isLt; omega⟩

private theorem addedJunction_left {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (i : Fin 2) :
    (pairedAddedJunction size g i).castSucc = pairedRoofCopy size g i.castSucc := Fin.ext rfl

private theorem addedJunction_right {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (i : Fin 2) :
    (pairedAddedJunction size g i).succ = pairedRoofCopy size g i.succ := Fin.ext (by
      change g.val + i.val + 1 = g.val + (i.val + 1)
      omega)

private theorem copied_nonroof_gap_left {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (j : Fin n)
    (notAt : j.castSucc ≠ g) :
    (pairedOriginalJunction size g j).castSucc = pairedOriginalGap size g j.castSucc := by
  apply Fin.ext
  have different : j.val ≠ g.val := fun eq => notAt (Fin.ext eq)
  change (if j.val < g.val then j.val else j.val + 2) = if j.val ≤ g.val then j.val else j.val + 2
  split_ifs <;> omega

private theorem copied_roof_gap_left {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (j : Fin n)
    (atRoof : j.castSucc = g) :
    (pairedOriginalJunction size g j).castSucc = pairedRoofCopy size g 2 := by
  apply Fin.ext
  simp [pairedOriginalJunction, pairedRoofCopy, ← atRoof]

private theorem copied_gap_right {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (j : Fin n) :
    (pairedOriginalJunction size g j).succ = pairedOriginalGap size g j.succ := by
  apply Fin.ext
  change (if j.val < g.val then j.val else j.val + 2) + 1 =
    if j.val + 1 ≤ g.val then j.val + 1 else j.val + 1 + 2
  split_ifs <;> omega

private theorem copied_junction_parity {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) (j : Fin n) :
    (pairedOriginalJunction size g j).val % 2 = j.val % 2 := by
  change (if j.val < g.val then j.val else j.val + 2) % 2 = j.val % 2
  split_ifs <;> omega

private theorem copied_junction_injective {n m : Nat} (size : m = n + 2) (g : Fin (n + 1)) :
    Function.Injective (pairedOriginalJunction size g) := by
  intro i j eq
  have values := congrArg Fin.val eq
  apply Fin.ext
  change (if i.val < g.val then i.val else i.val + 2) = if j.val < g.val then j.val else j.val + 2 at values
  split_ifs at values <;> omega

private theorem copied_junction_ne_added {n m : Nat} (size : m = n + 2) (g : Fin (n + 1))
    (j : Fin n) (i : Fin 2) : pairedOriginalJunction size g j ≠ pairedAddedJunction size g i := by
  intro same
  have values := congrArg Fin.val same
  have hi := i.isLt
  change (if j.val < g.val then j.val else j.val + 2) = g.val + i.val at values
  split_ifs at values <;> omega

private theorem added_ray_of_equal_heights {v : List Junction}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat} (ord : WordDrawingOrder xs hs)
    {j : Fin v.length} (eq : hs (gapRun v j.castSucc) = hs (gapRun v j.succ)) :
    (v.get j).switchWalls = true := by
  cases kind : v.get j
  · rfl
  · rfl
  · exact ((ord.east j kind).ne eq.symm).elim
  · exact ((ord.west j kind).ne eq).elim

private theorem paired_added_indices {n : Nat} {v : List Junction} (size : v.length = n + 2)
    (g : Fin (n+1)) {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (old : Nat × Nat × Nat) {left right : Nat} (forward : Bool)
    {j k : Fin v.length} (jRay : (v.get j).switchWalls = true) (kRay : (v.get k).switchWalls = true)
    (jAt : xs (markerPoint j) = left) (kAt : xs (markerPoint k) = right)
    (jHeight : hs (gapRun v j.castSucc) = old.1) (kHeight : hs (gapRun v k.castSucc) = old.1) :
    let a := if forward then left else right
    let b := if forward then right else left
    gapDatum xs hs (pairedRoofCopy size g 0) = (old.1,old.2.1,a) →
    gapDatum xs hs (pairedRoofCopy size g 1) = (old.1,a,b) →
    gapDatum xs hs (pairedRoofCopy size g 2) = (old.1,b,old.2.2) →
    j = pairedAddedJunction size g (if forward then 0 else 1) ∧
      k = pairedAddedJunction size g (if forward then 1 else 0) := by
  dsimp only
  intro first mid last
  let u := pairedAddedJunction size g 0
  let t := pairedAddedJunction size g 1
  have uHeight : hs (gapRun v u.castSucc) = old.1 := congrArg Prod.fst first
  have tHeight : hs (gapRun v t.castSucc) = old.1 := congrArg Prod.fst mid
  have uAfter : hs (gapRun v u.succ) = old.1 := congrArg Prod.fst mid
  have tAfter : hs (gapRun v t.succ) = old.1 := congrArg Prod.fst last
  have uRay := added_ray_of_equal_heights ord (uHeight.trans uAfter.symm)
  have tRay := added_ray_of_equal_heights ord (tHeight.trans tAfter.symm)
  have uAt : xs (markerPoint u) = if forward then left else right :=
    congrArg (fun d : Nat × Nat × Nat => d.2.2) first
  have tAt : xs (markerPoint t) = if forward then right else left :=
    congrArg (fun d : Nat × Nat × Nat => d.2.2) mid
  cases forward
  · exact ⟨RayParity.ray_eq_of_same_height_and_x ord.gaps inj jRay tRay (jHeight.trans tHeight.symm) (jAt.trans tAt.symm),
      RayParity.ray_eq_of_same_height_and_x ord.gaps inj kRay uRay (kHeight.trans uHeight.symm) (kAt.trans uAt.symm)⟩
  · exact ⟨RayParity.ray_eq_of_same_height_and_x ord.gaps inj jRay uRay (jHeight.trans uHeight.symm) (jAt.trans uAt.symm),
      RayParity.ray_eq_of_same_height_and_x ord.gaps inj kRay tRay (kHeight.trans tHeight.symm) (kAt.trans tAt.symm)⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate DiagramSeparator ComponentAssembly

private theorem paired_original_gap_injective {n m : Nat} (size : m = n + 2) (g : Fin (n+1)) :
    Function.Injective (pairedOriginalGap size g) := by
  intro p q eq
  have value := congrArg Fin.val eq
  apply Fin.ext
  change (if p.val ≤ g.val then p.val else p.val + 2) = if q.val ≤ g.val then q.val else q.val + 2 at value
  split_ifs at value <;> omega

/-- Away from the roof copies, the block indices correspond to an
unchanged original gap. -/
private theorem paired_nonroof_from_original {n m : Nat} (size : m = n + 2) (g : Fin (n+1))
    (forward : Bool) (p : Fin (m+1)) (away : ∀ i, p ≠ pairedGeometricRoof size g forward i) :
    ∃ q : Fin (n+1), q ≠ g ∧ pairedOriginalGap size g q = p := by
  by_cases before : p.val < g.val
  · let q : Fin (n+1) := ⟨p.val, before.trans g.isLt⟩
    exact ⟨q, fun eq => before.ne (congrArg Fin.val eq), Fin.ext (by simp [pairedOriginalGap, q, before.le])⟩
  by_cases beyond : g.val + 2 < p.val
  · let q : Fin (n+1) := ⟨p.val-2, by have := p.isLt; omega⟩
    have after : g.val < q.val := by dsimp [q]; omega
    refine ⟨q, Fin.ne_of_gt after, Fin.ext ?_⟩
    simp [pairedOriginalGap, Nat.not_le_of_gt after, q]
    omega
  · let i : Fin 3 := ⟨p.val - g.val, by omega⟩
    have read : pairedRoofCopy size g i = p := Fin.ext (by change g.val + (p.val - g.val) = p.val; omega)
    cases forward
    · exact (away i.rev (by rw [pairedGeometricRoof, ite_eq_right Bool.false_ne_true, Fin.rev_rev, read])).elim
    · exact (away i (by rw [pairedGeometricRoof, ite_eq_left rfl, read])).elim

private theorem paired_nonroof_height_lt {w v : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (size : v.length = w.length + 2) {g : Gap w} (forward : Bool)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (data : ∀ p : Gap w, p ≠ g → gapDatum xs hs (pairedOriginalGap size g p) = gapDatum x h p)
    (p : Gap v) (away : ∀ i, p ≠ pairedGeometricRoof size g forward i) :
    hs (gapRun v p) < h (gapRun w g) := by
  obtain ⟨q, ne, eq⟩ := paired_nonroof_from_original size g forward p away
  have same : hs (gapRun v p) = h (gapRun w q) := by rw [← eq]; exact congrArg Prod.fst (data q ne)
  rw [same]
  exact highest q ne

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate DiagramSeparator ComponentAssembly

private theorem gap_heading_of_data {v : List Junction} {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (ord : RayDiagram.WordDrawingOrder xs hs) (p : Gap v) :
    (gapDatum xs hs p).2.1 < (gapDatum xs hs p).2.2 ↔ goingRight v p.val = true := by
  have width := ord.gaps p
  cases heading : goingRight v p.val <;>
    simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨fun before => (width.not_gt before).elim, False.elim⟩
  · exact ⟨fun _ => trivial, fun _ => width⟩

private theorem check_heading_same_run {v : List Junction} {hs : RunIndex v → Nat}
    (inj : Function.Injective hs) {p q : Gap v}
    (same : hs (gapRun v p) = hs (gapRun v q)) : goingRight v p.val = goingRight v q.val := by
  change (runNumber v p.val % 2 == 0) = (runNumber v q.val % 2 == 0)
  exact congrArg (fun z : RunIndex v => z.val % 2 == 0) (inj same)

private theorem paired_roof_headings {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
    (order : RayDiagram.WordDrawingOrder x h) (ord : RayDiagram.WordDrawingOrder xs hs) (inj : Function.Injective hs)
    (size : v.length = w.length + 2) {g : Gap w} {left right : Nat} (apart : left < right) (forward : Bool) :
    let old := gapDatum x h g
    let a := if forward then left else right
    let b := if forward then right else left
    gapDatum xs hs (pairedRoofCopy size g 0) = (old.1,old.2.1,a) →
    gapDatum xs hs (pairedRoofCopy size g 1) = (old.1,a,b) →
    gapDatum xs hs (pairedRoofCopy size g 2) = (old.1,b,old.2.2) →
    goingRight w g.val = forward ∧ ∀ i : Fin 3, goingRight v (pairedRoofCopy size g i).val = forward := by
  dsimp only
  intro first mid last
  let p₀ := pairedRoofCopy size g 0
  let p₁ := pairedRoofCopy size g 1
  let p₂ := pairedRoofCopy size g 2
  let old := gapDatum x h g
  have h₀ : hs (gapRun v p₀) = old.1 := congrArg Prod.fst first
  have h₁ : hs (gapRun v p₁) = old.1 := congrArg Prod.fst mid
  have h₂ : hs (gapRun v p₂) = old.1 := congrArg Prod.fst last
  have dir₁ : goingRight v p₁.val = forward := by
    have dir := gap_heading_of_data ord p₁
    rw [mid] at dir
    cases forward
    · exact Bool.eq_false_iff.mpr (fun yes => apart.not_gt (dir.mpr yes))
    · exact dir.mp apart
  have dir₀ := (check_heading_same_run inj (h₀.trans h₁.symm)).trans dir₁
  have dir₂ := (check_heading_same_run inj (h₂.trans h₁.symm)).trans dir₁
  have values (i : Fin 3) : goingRight v (pairedRoofCopy size g i).val = forward := by
    fin_cases i
    · exact dir₀
    · exact dir₁
    · exact dir₂
  refine ⟨?_,values⟩
  have range₀ := gap_heading_of_data ord p₀
  have range₂ := gap_heading_of_data ord p₂
  rw [dir₀, first] at range₀
  rw [dir₂, last] at range₂
  have orig := gap_heading_of_data order g
  cases forward
  · simp only [Bool.false_eq_true, ite_false, iff_false] at range₀ range₂
    exact Bool.eq_false_iff.mpr (fun yes => by
      have width := orig.mpr yes
      omega)
  · simp only [ite_true, iff_true] at range₀ range₂
    exact orig.mp (range₀.trans (apart.trans range₂))

private theorem paired_ghost_roofs {n : Nat} {v : List Junction}
    (size : v.length = n + 2) (g : Fin (n+1)) (forward : Bool) {j k : Fin v.length}
    (atJ : j = pairedAddedJunction size g (if forward then 0 else 1))
    (atK : k = pairedAddedJunction size g (if forward then 1 else 0))
    (headings : ∀ i : Fin 3, goingRight v (pairedRoofCopy size g i).val = forward) :
    leftTunnelColumn v j = pairedGeometricRoof size g forward 0 ∧
    rightTunnelColumn v j = pairedGeometricRoof size g forward 1 ∧
    leftTunnelColumn v k = pairedGeometricRoof size g forward 1 ∧
    rightTunnelColumn v k = pairedGeometricRoof size g forward 2 := by
  have jHeading : goingRight v j.val = forward := by
    rw [atJ]
    exact headings (if forward then (0 : Fin 2) else 1).castSucc
  have kHeading : goingRight v k.val = forward := by
    rw [atK]
    exact headings (if forward then (1 : Fin 2) else 0).castSucc
  simp only [leftTunnelColumn, rightTunnelColumn, jHeading, kHeading]
  rw [atJ, atK]
  cases forward
  · exact ⟨addedJunction_right size g 1, addedJunction_left size g 1,
      addedJunction_right size g 0, addedJunction_left size g 0⟩
  · exact ⟨addedJunction_left size g 0, addedJunction_right size g 0,
      addedJunction_left size g 1, addedJunction_right size g 1⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram DiagramSeparator ComponentAssembly StackAssembly TunnelInsertion TunnelWallOrder RoofFrame

private theorem columns_of_different_same_page_cuts {v : List Junction} {j k : Fin v.length}
    (different : j ≠ k) (page : j.val % 2 = k.val % 2)
    {p q : Gap v} (pAt : GapIncident p j) (qAt : GapIncident q k) : p ≠ q := by
  have ⟨lc, lr, rc, rr⟩ := separated_cuts different page
  rcases pAt with rfl | rfl <;> rcases qAt with rfl | rfl
  · exact lc
  · exact lr
  · exact rc
  · exact rr

private theorem left_incident {v : List Junction} (j : Fin v.length) :
    GapIncident (leftTunnelColumn v j) j := by
  unfold leftTunnelColumn
  split <;> simp [GapIncident]

private theorem right_incident {v : List Junction} (j : Fin v.length) :
    GapIncident (rightTunnelColumn v j) j := by
  unfold rightTunnelColumn
  split <;> simp [GapIncident]

private theorem left_right_cases {v : List Junction} (j : Fin v.length) :
    (leftTunnelColumn v j = j.castSucc ∧ rightTunnelColumn v j = j.succ) ∨
      (leftTunnelColumn v j = j.succ ∧ rightTunnelColumn v j = j.castSucc) := by
  unfold leftTunnelColumn rightTunnelColumn
  split <;> simp_all

set_option maxHeartbeats 1300000 in
private theorem pairedRoofFrame_classify {v : List Junction} {x : WordPoint v → Nat} {h : RunIndex v → Nat}
    {left right : Nat} {first : Bool} (layout : PartialWallOrder first v.get Finset.univ)
    (ord : WordDrawingOrder x h) (inj : Function.Injective h)
    (stations : ∀ {a b}, IsStation v a → x a = x b → a = b)
    (valid : check (drawWord x h) = true)
    (firstSep : DiagramSeparator x left) (secondSep : DiagramSeparator x right) (apart : left < right)
    {j k : Fin v.length} (jRay : (v.get j).switchWalls = true) (kRay : (v.get k).switchWalls = true)
    (jAt : x (markerPoint j) = left) (kAt : x (markerPoint k) = right)
    (pages : j.val % 2 ≠ k.val % 2)
    (direction : RayStationStack.leftBelow first v j = RayStationStack.leftBelow first v k)
    (roof : Fin 3 → Gap v) (correct : ∀ i, twoCutIndex x left right (roof i) = i)
    (ghosts : leftTunnelColumn v j = roof 0 ∧ rightTunnelColumn v j = roof 1 ∧
      leftTunnelColumn v k = roof 1 ∧ rightTunnelColumn v k = roof 2)
    (across : ∀ p q : Wall v.length, twoCutIndex x left right p.2 < twoCutIndex x left right q.2 →
      if RayStationStack.leftBelow first v j then layout.coord p < layout.coord q else layout.coord q < layout.coord p)
    (nesting : ∀ {p q}, GapOverlap x p q → h (gapRun v p) < h (gapRun v q) →
      InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q))
    (roofAbove : ∀ i p, (∀ k, p ≠ roof k) → h (gapRun v p) < h (gapRun v (roof i)))
    (ends : x (gapRight v (roof 0)) = left ∧ x (gapLeft v (roof 1)) = left ∧
      x (gapRight v (roof 1)) = right ∧ x (gapLeft v (roof 2)) = right)
    (t : Fin v.length) (notJ : t ≠ j) (notK : t ≠ k) :
    let asc := RayStationStack.leftBelow first v j
    let frame := pairedRoofFrame layout roof across
    let inactive := rankPiece asc (if t.val % 2 = j.val % 2 then 2 else 0)
    (∀ a, let ends := link v.get t a
      ActiveLink frame inactive ends.1 ends.2 ∨
        (frame.part ends.1 = inactive ∧ frame.part ends.2 = inactive)) ∧
    (frame.part (false,t.castSucc) = frame.part (false,t.succ) ∨
      ∀ a, frame.slot (a,t.castSucc) = 2 ∧ frame.slot (a,t.succ) = 2) := by
  let asc := RayStationStack.leftBelow first v j
  let frame := pairedRoofFrame layout roof across
  let idx := twoCutIndex x left right
  let inactive := rankPiece asc (if t.val % 2 = j.val % 2 then 2 else 0)
  have part (a : Bool) (p : Gap v) : frame.part (a,p) = rankPiece asc (idx p) := rfl
  have byColumn (a : Bool) (p : Gap v) : frame.part (a,p) = frame.part (false,p) := rfl
  have rankEq : frame.rank = layout.coord := rfl
  have pRank (i : Fin 3) (a : Bool) (p : Gap v) (eq : idx p = i) : frame.part (a,p) = rankPiece asc i := by
    rw [part, eq]
  have lowRoof (i : Fin 3) (p : Gap v) (eq : idx p = i) :
      frame.roofLow (frame.part (false,p)) = layout.coord (false,roof i) := by
    change layout.coord (false, roof (rankPiece asc (rankPiece asc (idx p)))) = _
    rw [rankPiece_twice, eq]
  have highRoof (i : Fin 3) (p : Gap v) (eq : idx p = i) :
      frame.roofHigh (frame.part (false,p)) = layout.coord (true,roof i) := by
    change layout.coord (true, roof (rankPiece asc (rankPiece asc (idx p)))) = _
    rw [rankPiece_twice, eq]
  have sameBand (i : Fin 3) (p : Gap v) (eq : idx p = i) (other : p ≠ roof i)
      (overlap : GapOverlap x p (roof i)) (a : Bool) : frame.slot (a,p) = 2 := by
    have allOther (u : Fin 3) : p ≠ roof u := by
      intro same
      have unique : i = u := eq.symm.trans ((congrArg idx same).trans (correct u))
      exact other (unique.symm ▸ same)
    obtain ⟨lo, hi⟩ := nesting overlap (roofAbove i p allOther)
    apply slot_eq_inside.mpr
    rw [byColumn a p, lowRoof i p eq, highRoof i p eq, rankEq]
    have width := layout.ordered p (Finset.mem_univ _)
    cases a
    · exact ⟨lo, width.trans hi⟩
    · exact ⟨lo.trans width, hi⟩
  have internal (u : Fin v.length) (notU : t ≠ u) (page : t.val % 2 = u.val % 2)
      (a : Bool) (same : idx t.castSucc = idx t.succ)
      (i : Fin 3) (atI : idx t.castSucc = i) (active : rankPiece asc i ≠ inactive)
      (incident : GapIncident (roof i) u)
      (acrossU : idx u.castSucc ≠ idx u.succ) :
      ActiveLink frame inactive (link v.get t a).1 (link v.get t a).2 := by
    apply active_internal_link_of_ghost layout frame rankEq notU page
      ((pRank i a t.castSucc atI).symm ▸ active)
      (by rw [part, part, same]) incident
      (fun equal => acrossU (rankPiece_injective asc equal)) byColumn
    · exact (pRank i false (roof i) (correct i)).trans (pRank i a t.castSucc atI).symm
    · rw [byColumn, lowRoof i t.castSucc atI, rankEq]
    · rw [byColumn, highRoof i t.castSucc atI, rankEq]
  let chain := twoSeparatorChain ord inj (fun {_ _} => stations) valid firstSep secondSep apart
    jRay kRay jAt kAt pages direction
  have both (u : Fin v.length) : RetainedCut (Finset.univ : Finset (Gap v)) u :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have jCross : idx j.castSucc ≠ idx j.succ := by
    have l : idx (leftTunnelColumn v j) = 0 := by rw [ghosts.1]; exact correct 0
    have r : idx (rightTunnelColumn v j) = 1 := by rw [ghosts.2.1]; exact correct 1
    intro eq
    rcases left_right_cases j with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a, eq] at l
      rw [b] at r
      omega
    · rw [a] at l
      rw [b, eq] at r
      omega
  have kCross : idx k.castSucc ≠ idx k.succ := by
    have l : idx (leftTunnelColumn v k) = 1 := by rw [ghosts.2.2.1]; exact correct 1
    have r : idx (rightTunnelColumn v k) = 2 := by rw [ghosts.2.2.2]; exact correct 2
    intro eq
    rcases left_right_cases k with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a, eq] at l
      rw [b] at r
      omega
    · rw [a] at l
      rw [b, eq] at r
      omega
  have outputCross {u : Fin 2}
      (leftIndex : idx (leftTunnelColumn v t) = u.castSucc)
      (rightIndex : idx (rightTunnelColumn v t) = u.succ)
      (leftActive : rankPiece asc u.castSucc ≠ inactive) (rightActive : rankPiece asc u.succ ≠ inactive)
      (leftSlot : ∀ a, frame.slot (a,leftTunnelColumn v t) = 2)
      (rightSlot : ∀ a, frame.slot (a,rightTunnelColumn v t) = 2) :
      (∀ a, let ends := link v.get t a
        ActiveLink frame inactive ends.1 ends.2 ∨
          (frame.part ends.1 = inactive ∧ frame.part ends.2 = inactive)) ∧
      (frame.part (false,t.castSucc) = frame.part (false,t.succ) ∨
        ∀ a, frame.slot (a,t.castSucc) = 2 ∧ frame.slot (a,t.succ) = 2) := by
    have la (a : Bool) : frame.part (a,leftTunnelColumn v t) ≠ inactive :=
      (pRank u.castSucc a _ leftIndex).symm ▸ leftActive
    have ra (a : Bool) : frame.part (a,rightTunnelColumn v t) ≠ inactive :=
      (pRank u.succ a _ rightIndex).symm ▸ rightActive
    have leftOrRight := left_right_cases t
    have inputs (a : Bool) : frame.part (a,t.castSucc) ≠ inactive ∧ frame.part (a,t.succ) ≠ inactive := by
      rcases leftOrRight with ⟨l,r⟩ | ⟨l,r⟩
      · exact ⟨l ▸ la a, r ▸ ra a⟩
      · exact ⟨r ▸ ra a, l ▸ la a⟩
    have slots (a : Bool) : frame.slot (a,t.castSucc) = 2 ∧ frame.slot (a,t.succ) = 2 := by
      rcases leftOrRight with ⟨l,r⟩ | ⟨l,r⟩
      · exact ⟨l ▸ leftSlot a, r ▸ rightSlot a⟩
      · exact ⟨r ▸ rightSlot a, l ▸ leftSlot a⟩
    refine ⟨?_, Or.inr slots⟩
    intro a
    let tag := a ^^ (v.get t).switchWalls
    change ActiveLink frame inactive (a,t.castSucc) (tag,t.succ) ∨
      (frame.part (a,t.castSucc) = inactive ∧ frame.part (tag,t.succ) = inactive)
    exact Or.inl ⟨(inputs a).1, (inputs tag).2, (slots a).1.trans (slots tag).2.symm,
      by rw [(slots a).1]; decide, fun impossible => (impossible (slots a).1).elim⟩
  by_cases same : idx t.castSucc = idx t.succ
  · refine ⟨?_, Or.inl (by rw [part, part, same])⟩
    intro a
    let i := idx t.castSucc
    let tag := a ^^ (v.get t).switchWalls
    change ActiveLink frame inactive (a,t.castSucc) (tag,t.succ) ∨
      (frame.part (a,t.castSucc) = inactive ∧ frame.part (tag,t.succ) = inactive)
    by_cases off : rankPiece asc i = inactive
    · exact Or.inr ⟨off, by rw [part, ← same]; exact off⟩
    · have allCases (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> decide
      have casesI := allCases i
      by_cases pageEq : t.val % 2 = j.val % 2
      · have iNe : i ≠ 2 := fun eq => off (by simp [inactive, pageEq, eq])
        rcases casesI with i₀ | i₁ | i₂
        · exact Or.inl (internal j notJ pageEq a same 0 i₀ (i₀ ▸ off)
            (ghosts.1 ▸ left_incident j) jCross)
        · exact Or.inl (internal j notJ pageEq a same 1 i₁ (i₁ ▸ off)
            (ghosts.2.1 ▸ right_incident j) jCross)
        · exact (iNe i₂).elim
      · have pageK : t.val % 2 = k.val % 2 := by omega
        have iNe : i ≠ 0 := fun eq => off (by simp [inactive, pageEq, eq])
        rcases casesI with i₀ | i₁ | i₂
        · exact (iNe i₀).elim
        · exact Or.inl (internal k notK pageK a same 1 i₁ (i₁ ▸ off)
            (ghosts.2.2.1 ▸ left_incident k) kCross)
        · exact Or.inl (internal k notK pageK a same 2 i₂ (i₂ ▸ off)
            (ghosts.2.2.2 ▸ right_incident k) kCross)
  · obtain ⟨u, ray, leftIndex, rightIndex, station, matchingPage, _⟩ := chain.contacts t (both t) same
    obtain ⟨leftAt, rightAt⟩ := adjacent_ray_gaps t ray
    have xl := ord.gaps (leftTunnelColumn v t)
    have xr := ord.gaps (rightTunnelColumn v t)
    have r₀ := ord.gaps (roof 0)
    have r₁ := ord.gaps (roof 1)
    have r₂ := ord.gaps (roof 2)
    obtain ⟨end₀, start₁, end₁, start₂⟩ := ends
    fin_cases u
    · change idx (leftTunnelColumn v t) = 0 at leftIndex
      change idx (rightTunnelColumn v t) = 1 at rightIndex
      change x (markerPoint t) = left at station
      change t.val % 2 = (j.val % 2 + 0) % 2 at matchingPage
      have samePage : t.val % 2 = j.val % 2 := by omega
      have lNe := columns_of_different_same_page_cuts notJ samePage
        (left_incident t) (ghosts.1 ▸ left_incident j)
      have rNe := columns_of_different_same_page_cuts notJ samePage
        (right_incident t) (ghosts.2.1 ▸ right_incident j)
      refine outputCross (u := 0) leftIndex rightIndex ?_ ?_ (sameBand 0 _ leftIndex lNe ?_) (sameBand 1 _ rightIndex rNe ?_)
      · intro eq
        exact (by decide : (0 : Fin 3) ≠ 2) (rankPiece_injective asc (by simpa [inactive, samePage] using eq))
      · intro eq
        exact (by decide : (1 : Fin 3) ≠ 2) (rankPiece_injective asc (by simpa [inactive, samePage] using eq))
      · unfold GapOverlap
        rw [leftAt, end₀, station]
        exact ⟨by simpa only [leftAt, station] using xl, by simpa only [end₀] using r₀⟩
      · unfold GapOverlap
        rw [rightAt, start₁, station]
        exact ⟨by simpa only [start₁] using r₁, by simpa only [rightAt, station] using xr⟩
    · change idx (leftTunnelColumn v t) = 1 at leftIndex
      change idx (rightTunnelColumn v t) = 2 at rightIndex
      change x (markerPoint t) = right at station
      change t.val % 2 = (j.val % 2 + 1) % 2 at matchingPage
      have neqPage : t.val % 2 ≠ j.val % 2 := by omega
      have samePage : t.val % 2 = k.val % 2 := by omega
      have lNe := columns_of_different_same_page_cuts notK samePage
        (left_incident t) (ghosts.2.2.1 ▸ left_incident k)
      have rNe := columns_of_different_same_page_cuts notK samePage
        (right_incident t) (ghosts.2.2.2 ▸ right_incident k)
      refine outputCross (u := 1) leftIndex rightIndex ?_ ?_ (sameBand 1 _ leftIndex lNe ?_) (sameBand 2 _ rightIndex rNe ?_)
      · intro eq
        exact (by decide : (1 : Fin 3) ≠ 0) (rankPiece_injective asc (by simpa [inactive, neqPage] using eq))
      · intro eq
        exact (by decide : (2 : Fin 3) ≠ 0) (rankPiece_injective asc (by simpa [inactive, neqPage] using eq))
      · unfold GapOverlap
        rw [leftAt, end₁, station]
        exact ⟨by simpa only [leftAt, station] using xl, by simpa only [end₁] using r₁⟩
      · unfold GapOverlap
        rw [rightAt, start₂, station]
        exact ⟨by simpa only [start₂] using r₂, by simpa only [rightAt, station] using xr⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayMatching RayDiagram DiagramSeparator ComponentAssembly StackAssembly TunnelInsertion TunnelWallOrder RoofFrame

set_option maxHeartbeats 1800000 in
/-- Remove the auxiliary pair from the assembled three-piece order
by identifying the two walls of each roof copy. -/
theorem exists_layout_of_paired_highest_ceiling
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w} (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (seen : ∃ j, VisibleToGap x h j g)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  obtain ⟨pair, xs, hs, ord, inj, drawn, valid, onRoof, left, right, j, k, jRay, kRay, atJ, atK,
    consecutive, pages, jLevel, kLevel, old, nested, across⟩ :=
    exists_assembled_paired_ceiling order injective checked covered highest unmarked seen smaller first
  let v := word pair.diagram
  let a := pair.left
  let b := pair.right
  let forward := pair.run.forward
  let asc := RayStationStack.leftBelow first v j
  let idx := twoCutIndex xs a b
  have lower := pair.apart
  obtain ⟨size, retained, labels, firstData, middleData, lastData⟩ := isolatedRayPair_retained_index_data
    order injective checked highest pair onRoof (onRoof.symm ▸ unmarked) ord drawn
  let select := pairedOriginalGap size g
  let cut := pairedOriginalJunction size g
  let roof := pairedGeometricRoof size g forward
  have jHeight : hs (gapRun v j.castSucc) = h (gapRun w g) :=
    jLevel.trans ((congrArg Run.height onRoof).trans (gapSegment_height order injective g))
  have kHeight : hs (gapRun v k.castSucc) = h (gapRun w g) :=
    kLevel.trans ((congrArg Run.height onRoof).trans (gapSegment_height order injective g))
  obtain ⟨auxJ, auxK⟩ := paired_added_indices size g ord inj (gapDatum x h g) forward jRay kRay
    atJ atK jHeight kHeight firstData middleData lastData
  obtain ⟨oldHeading, headings⟩ := paired_roof_headings order ord inj size lower forward firstData middleData lastData
  have ghosts := paired_ghost_roofs size g forward auxJ auxK headings
  obtain ⟨leftMargin, rightMargin, roofGeom⟩ := paired_geometric_roof_intervals order ord inj size lower forward
    firstData middleData lastData
  have roofIndex (i : Fin 3) : idx (roof i) = i := (roofGeom i).2.2.2
  have topAbove (i : Fin 3) (p : Gap v) (notRoof : ∀ k, p ≠ roof k) : hs (gapRun v p) < hs (gapRun v (roof i)) := by
    rw [(roofGeom i).2.2.1]
    exact paired_nonroof_height_lt size forward highest retained p notRoof
  let frame := pairedRoofFrame old roof across
  let lift (p : Wall w.length) := (p.1,select p.2)
  let inactive (page : Nat) := rankPiece asc (if page = j.val % 2 then 2 else 0)
  have frameRank : frame.rank = old.coord := rfl
  have byColumn (p : Gap v) : frame.part (false,p) = frame.part (true,p) := rfl
  have byWall (a : Bool) (p : Gap v) : frame.part (a,p) = rankPiece asc (idx p) := rfl
  have direction : RayStationStack.leftBelow first v j = RayStationStack.leftBelow first v k := by
    obtain ⟨j', k', j'Ray, k'Ray, j'At, k'At, _, _, j'Level, k'Level, dirs⟩ :=
      isolatedRayPair_opposite_pages pair (onRoof.symm ▸ unmarked) valid ord inj drawn
    have sameJ : j' = j := RayParity.ray_eq_of_same_height_and_x ord.gaps inj j'Ray jRay
      (j'Level.trans jLevel.symm) (j'At.trans atJ.symm)
    have sameK : k' = k := RayParity.ray_eq_of_same_height_and_x ord.gaps inj k'Ray kRay
      (k'Level.trans kLevel.symm) (k'At.trans atK.symm)
    simpa [sameJ, sameK] using dirs first
  have stationInj : ∀ {p q}, IsStation v p → xs p = xs q → p = q := by
    intro p q atP eq
    have path := RunConnections.of_check (drawn.symm ▸ valid)
    have memP := mem_stationIndices_iff.mpr atP
    by_cases atQ : IsStation v q
    · have unique := path.stations
      rw [drawWord_stations] at unique
      exact List.inj_on_of_nodup_map unique memP (mem_stationIndices_iff.mpr atQ) eq
    · obtain ⟨t, eqQ, ray⟩ := RayParity.exists_ray_of_not_station atQ
      obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay t).symm.trans ray)
      obtain ⟨r, rm, _, hit⟩ := drawWord_mark_of_order ord read
      exact (path.marks r rm _ hit (by
        rw [drawWord_stations]
        exact List.mem_map.mpr ⟨p, memP, eq.trans (congrArg xs eqQ).symm⟩)).elim
  have endpoints : xs (gapRight v (roof 0)) = a ∧ xs (gapLeft v (roof 1)) = a ∧
      xs (gapRight v (roof 1)) = b ∧ xs (gapLeft v (roof 2)) = b :=
    ⟨(roofGeom 0).2.1, (roofGeom 1).1, (roofGeom 1).2.1, (roofGeom 2).1⟩
  have cutClass (t : Fin w.length) :=
    pairedRoofFrame_classify old ord inj (fun {_ _} => stationInj) (drawn.symm ▸ valid) left right lower
      jRay kRay atJ atK pages direction roof roofIndex ghosts across (fun {_ _} => nested) topAbove endpoints
      (cut t)
      (fun eq => copied_junction_ne_added size g t _ (eq.trans auxJ))
      (fun eq => copied_junction_ne_added size g t _ (eq.trans auxK))
  have phase (t : Fin w.length) : tunnelPhase first v.get (cut t).castSucc = tunnelPhase first w.get t.castSucc := by
    have dir : goingRight v (cut t).val = goingRight w t.val := by
      by_cases atRoof : t.castSucc = g
      · have copy := copied_roof_gap_left size g t atRoof
        have eq := congrArg Fin.val copy
        change (cut t).val = (pairedRoofCopy size g 2).val at eq
        rw [eq, headings 2, ← oldHeading]
        exact congrArg (fun p : Gap w => goingRight w p.val) atRoof.symm
      · have same := retained t.castSucc atRoof
        have h₁ := gap_heading_of_data ord (select t.castSucc)
        have h₂ := gap_heading_of_data order t.castSucc
        have selected := copied_nonroof_gap_left size g t atRoof
        change goingRight v (cut t).castSucc.val = goingRight w t.castSucc.val
        rw [selected]
        apply Bool.eq_iff_iff.mpr
        rw [← h₁, ← h₂, same]
    rw [tunnelPhase_eq_ray_direction first v, tunnelPhase_eq_ray_direction first w]
    change (first ^^ (decide ((cut t).val % 2 = 0) ^^ goingRight v (cut t).val)) =
      (first ^^ (decide (t.val % 2 = 0) ^^ goingRight w t.val))
    rw [copied_junction_parity size g t, dir]
  have roofFirst : select g = roof (if forward then 0 else 2) := by
    cases travel : forward
    · apply Fin.ext
      simp [select, pairedOriginalGap, pairedGeometricRoof, pairedRoofCopy, roof, travel]
    · apply Fin.ext
      simp [select, pairedOriginalGap, pairedGeometricRoof, pairedRoofCopy, roof, travel]
  have roofEnd : pairedRoofCopy size g 2 = roof (if forward then 2 else 0) := by
    unfold roof
    cases travel : forward <;> rfl
  have roofKey (a : Bool) (i : Fin 3) :
      frame.key (lift (a,g)) = frame.key (a,roof i) := by
    change frame.key (a,select g) = _
    rw [roofFirst]
    exact pairedRoofFrame_copy_keys roofIndex a _ i
  have keys (t : Fin w.length) (a : Bool) :
      frame.key (lift (a,t.castSucc)) = frame.key (a,(cut t).castSucc) ∧
      frame.key (lift (a,t.succ)) = frame.key (a,(cut t).succ) := by
    refine ⟨?_, ?_⟩
    · by_cases atRoof : t.castSucc = g
      · rw [copied_roof_gap_left size g t atRoof, atRoof, roofEnd]
        exact roofKey a _
      · rw [copied_nonroof_gap_left size g t atRoof]
    · rw [copied_gap_right size g t]
  have notCopy (p : Gap w) (ne : p ≠ g) (i : Fin 3) : select p ≠ roof i := by
    intro eq
    have value := congrArg Fin.val eq
    have different : p.val ≠ g.val := fun same => ne (Fin.ext same)
    have bound := (if forward then i else i.rev).isLt
    change (if p.val ≤ g.val then p.val else p.val + 2) = g.val + (if forward then i else i.rev).val at value
    split_ifs at value <;> omega
  have partCopy (p : Gap v) : frame.part (false,p) = frame.part (false,roof (idx p)) := by
    rw [byWall, byWall, roofIndex]
  have lowerAt (p : Gap v) : frame.roofLow (frame.part (false,p)) = old.coord (false,roof (idx p)) := by
    change old.coord (false,roof (rankPiece asc (rankPiece asc (idx p)))) = _
    rw [rankPiece_twice]
  have upperAt (p : Gap v) : frame.roofHigh (frame.part (false,p)) = old.coord (true,roof (idx p)) := by
    change old.coord (true,roof (rankPiece asc (rankPiece asc (idx p)))) = _
    rw [rankPiece_twice]
  have oldInj : Function.Injective old.coord := by
    intro p q eq
    exact old.distinct (Finset.mem_univ p.2) (Finset.mem_univ q.2) eq
  have liftedRankInjective : Function.Injective (frame.rank ∘ lift) := by
    intro p q eq
    have exactWall := oldInj (show old.coord (lift p) = old.coord (lift q) from eq)
    have selectEq : select p.2 = select q.2 := congrArg Prod.snd exactWall
    have sideEq := congrArg (fun a : Wall v.length => a.1) exactWall
    exact Prod.ext sideEq ((paired_original_gap_injective size g) selectEq)
  have regular (p : Wall w.length) (ne : p.2 ≠ g) : ¬(frame.slot (lift p) = 1 ∨ frame.slot (lift p) = 3) := by
    have eqPart : frame.part (lift p) = frame.part (false,select p.2) := by rw [byWall, byWall]
    rw [slot_eq_lower_wall, slot_eq_upper_wall, eqPart, lowerAt, upperAt, frameRank]
    rintro (lo | hi)
    · exact notCopy p.2 ne _ (congrArg Prod.snd (oldInj lo))
    · exact notCopy p.2 ne _ (congrArg Prod.snd (oldInj hi))
  have keyOrdered (p : Gap w) : frame.key (lift (false,p)) < frame.key (lift (true,p)) :=
    (lt_within (byColumn (select p))).mpr (old.ordered _ (Finset.mem_univ _))
  have keyDistinct : Function.Injective (frame.key ∘ lift) := by
    intro p q eq
    change frame.key (lift p) = frame.key (lift q) at eq
    by_cases ne : p.2 ≠ g
    · have same := eq_of_key_eq_ordinary (show Function.Injective frame.rank from oldInj)
        (regular p ne) eq
      exact liftedRankInjective (congrArg frame.rank same)
    · by_cases other : q.2 ≠ g
      · have same := eq_of_key_eq_ordinary (show Function.Injective frame.rank from oldInj)
          (regular q other) eq.symm
        exact (liftedRankInjective (congrArg frame.rank same)).symm
      · obtain ⟨a, p⟩ := p
        obtain ⟨b, q⟩ := q
        have pSame : p = g := not_not.mp ne
        have qSame : q = g := not_not.mp other
        subst p q
        cases a <;> cases b
        · rfl
        · exact ((keyOrdered g).ne eq).elim
        · exact ((keyOrdered g).ne eq.symm).elim
        · rfl
  have keyPartLt {p q : Gap v} (same : idx p = idx q) (a b : Bool) :
      frame.key (a,p) < frame.key (b,q) ↔ old.coord (a,p) < old.coord (b,q) :=
    lt_within ((byWall a p).trans ((congrArg (rankPiece asc) same).trans (byWall b q).symm))
  have laminarPart (p q : Gap v) (different : p ≠ q) (same : idx p = idx q) :
      keyBelow frame.key p q ∨ keyBelow frame.key q p ∨ keyInside frame.key p q ∨ keyInside frame.key q p := by
    have localOrder := old.laminar (Finset.mem_univ p) (Finset.mem_univ q) different
    simpa only [LaminarTunnels, keyBelow, keyInside, coordinateInterval, BelowTunnel, InsideTunnel,
      keyPartLt same, keyPartLt same.symm] using localOrder
  have keyLaminar {p q : Gap w} (different : p ≠ q) :
      keyBelow (frame.key ∘ lift) p q ∨ keyBelow (frame.key ∘ lift) q p ∨
        keyInside (frame.key ∘ lift) p q ∨ keyInside (frame.key ∘ lift) q p := by
    by_cases rootP : p = g
    · subst p
      have localOrder := laminarPart (roof (idx (select q))) (select q)
        (notCopy q different.symm _).symm (roofIndex _)
      simpa only [keyBelow, keyInside, Function.comp_apply, ← roofKey false, ← roofKey true, lift] using localOrder
    · by_cases rootQ : q = g
      · subst q
        have localOrder := laminarPart (select p) (roof (idx (select p)))
          (notCopy p different _) (roofIndex _).symm
        simpa only [keyBelow, keyInside, Function.comp_apply, ← roofKey false, ← roofKey true, lift] using localOrder
      · have out := merge_laminar_except_roof (frame := frame) (byColumn (select p)) (byColumn (select q))
          (old.ordered (select p) (Finset.mem_univ _)) (old.ordered (select q) (Finset.mem_univ _))
          (fun _ => old.laminar (Finset.mem_univ _) (Finset.mem_univ _)
            (fun eq => different (paired_original_gap_injective size g eq)))
          (by
            rw [frameRank, lowerAt, upperAt]
            exact old.laminar (Finset.mem_univ _) (Finset.mem_univ _) (notCopy p rootP _))
          (by
            rw [frameRank, lowerAt, upperAt]
            exact old.laminar (Finset.mem_univ _) (Finset.mem_univ _) (notCopy q rootQ _))
        exact out
  have outer (page : Nat) : inactive page = 0 ∨ inactive page = 2 := by
    by_cases same : page = j.val % 2 <;> cases dir : asc <;> simp [inactive, rankPiece, same, dir]
  obtain ⟨layout, cmp⟩ := exists_merged_layout old frame frameRank byColumn lift cut
    (copied_junction_injective size g) labels phase (copied_junction_parity size g) keys (fun t => (cutClass t).2)
    inactive outer (fun t a => by
      have read := (cutClass t).1 a
      change _ ∨ _ at read
      simpa only [cut, copied_junction_parity size g, inactive] using read) keyDistinct keyOrdered keyLaminar
  refine ⟨layout, ?_⟩
  intro p q lowerHeight overlap
  have pOther : p ≠ g := by
    intro same
    subst p
    by_cases root : q = g
    · exact lowerHeight.ne (root ▸ rfl)
    · exact ((highest q root).not_gt lowerHeight)
  have gapExtrema {word' : List Junction} {ys : WordPoint word' → Nat} {heights : RunIndex word' → Nat}
      (drawing : WordDrawingOrder ys heights) (t : Gap word') :
      min (gapDatum ys heights t).2.1 (gapDatum ys heights t).2.2 = ys (gapLeft word' t) ∧
        max (gapDatum ys heights t).2.1 (gapDatum ys heights t).2.2 = ys (gapRight word' t) := by
    have width := drawing.gaps t
    cases heading : goingRight word' t.val
    · simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false] at width ⊢
      exact ⟨min_eq_right width.le, max_eq_left width.le⟩
    · simp only [gapLeft, gapRight, heading, ite_true] at width ⊢
      exact ⟨min_eq_left width.le, max_eq_right width.le⟩
  have readEnds (t : Gap w) (other : t ≠ g) :
      xs (gapLeft v (select t)) = x (gapLeft w t) ∧ xs (gapRight v (select t)) = x (gapRight w t) := by
    have oldEnds := gapExtrema order t
    have newEnds := gapExtrema ord (select t)
    rw [retained t other] at newEnds
    exact ⟨newEnds.1.symm.trans oldEnds.1, newEnds.2.symm.trans oldEnds.2⟩
  have pHeight : hs (gapRun v (select p)) = h (gapRun w p) := congrArg Prod.fst (retained p pOther)
  by_cases qRoof : q = g
  · subst q
    let i := idx (select p)
    have compatible (k : Fin 3) (eq : idx (select p) = k) : GapOverlap xs (select p) (roof k) := by
      let z := select p
      have ⟨pLeft, pRight⟩ := readEnds p pOther
      have width := ord.gaps z
      have rightFalse (k : Fin 3) (eq : idx z = k) (notTwo : k ≠ 2) : rightBlock xs b z = false := by
        cases test : rightBlock xs b z
        · rfl
        · change twoCutIndex xs a b z = k at eq
          rw [twoCutIndex, test] at eq
          change (2 : Fin 3) = k at eq
          exact (notTwo eq.symm).elim
      fin_cases k
      · have flag := rightFalse 0 eq (by decide)
        have before : rightBlock xs a z = false := by
          cases h : rightBlock xs a z
          · rfl
          · change twoCutIndex xs a b z = 0 at eq
            simp only [twoCutIndex, flag, h, Bool.false_eq_true, ite_false, ite_true] at eq
            omega
        have hits : xs (gapRight v z) ≤ a :=
          (left.separated z).resolve_right (of_decide_eq_false before)
        have roofL : xs (gapLeft v (roof 0)) = x (gapLeft w g) := (roofGeom 0).1
        have roofR : xs (gapRight v (roof 0)) = a := (roofGeom 0).2.1
        change xs (gapLeft v z) < xs (gapRight v (roof 0)) ∧ xs (gapLeft v (roof 0)) < xs (gapRight v z)
        exact ⟨(width.trans_le hits).trans_eq roofR.symm, by rw [roofL]; exact overlap.2.trans_eq pRight.symm⟩
      · have flag := rightFalse 1 eq (by decide)
        have atA : rightBlock xs a z = true := by
          cases h : rightBlock xs a z
          · change twoCutIndex xs a b z = 1 at eq
            simp only [twoCutIndex, flag, h, Bool.false_eq_true, ite_false] at eq
            omega
          · rfl
        have hits : xs (gapRight v z) ≤ b :=
          (right.separated z).resolve_right (of_decide_eq_false flag)
        have after : a ≤ xs (gapLeft v z) := of_decide_eq_true atA
        have roofL : xs (gapLeft v (roof 1)) = a := (roofGeom 1).1
        have roofR : xs (gapRight v (roof 1)) = b := (roofGeom 1).2.1
        exact ⟨(width.trans_le hits).trans_eq roofR.symm, roofL.trans_lt (after.trans_lt width)⟩
      · have atB : rightBlock xs b z = true := by
          cases h : rightBlock xs b z
          · change twoCutIndex xs a b z = 2 at eq
            cases t : rightBlock xs a z <;>
              simp only [twoCutIndex, h, t, Bool.false_eq_true, ite_false, ite_true] at eq <;> omega
          · rfl
        have after : b ≤ xs (gapLeft v z) := of_decide_eq_true atB
        have roofL : xs (gapLeft v (roof 2)) = b := (roofGeom 2).1
        have roofR : xs (gapRight v (roof 2)) = x (gapRight w g) := (roofGeom 2).2.1
        change xs (gapLeft v z) < xs (gapRight v (roof 2)) ∧ xs (gapLeft v (roof 2)) < xs (gapRight v z)
        exact ⟨by rw [roofR]; exact pLeft.trans_lt overlap.1, roofL.trans_lt (after.trans_lt width)⟩
    have tall : hs (gapRun v (select p)) < hs (gapRun v (roof i)) :=
      pHeight.symm ▸ (roofGeom i).2.2.1.symm ▸ lowerHeight
    obtain ⟨lo, hi⟩ := nested (compatible i rfl) tall
    have same : idx (roof i) = idx (select p) := roofIndex i
    refine ⟨(cmp (false,g) (false,p)).mpr ?_, (cmp (true,p) (true,g)).mpr ?_⟩
    · rw [roofKey false i]
      exact (keyPartLt same false false).mpr lo
    · rw [roofKey true i]
      exact (keyPartLt same.symm true true).mpr hi
  · have qHeight : hs (gapRun v (select q)) = h (gapRun w q) := congrArg Prod.fst (retained q qRoof)
    have ⟨pLeft,pRight⟩ := readEnds p pOther
    have ⟨qLeft,qRight⟩ := readEnds q qRoof
    have geometry : GapOverlap xs (select p) (select q) := by
      unfold GapOverlap
      rw [pLeft, pRight, qLeft, qRight]
      exact overlap
    have same : idx (select p) = idx (select q) := by
      change twoCutIndex xs pair.left pair.right (select p) = twoCutIndex xs pair.left pair.right (select q)
      rw [twoCutIndex, twoCutIndex, left.same_block_of_overlap geometry, right.same_block_of_overlap geometry]
    have tall : hs (gapRun v (select p)) < hs (gapRun v (select q)) := by rwa [pHeight, qHeight]
    obtain ⟨lo, hi⟩ := nested geometry tall
    exact ⟨(cmp _ _).mpr ((keyPartLt same.symm false false).mpr lo),
      (cmp _ _).mpr ((keyPartLt same true true).mpr hi)⟩

end MapFolding.RayFaceAccounting
