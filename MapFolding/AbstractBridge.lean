import Mathlib.Algebra.Group.Nat.Even
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Policy.Structural
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import MapFolding.Classification

/-! Relate the geometric definition and derived table encodings in the abstract
to the flat-list rectangular grid development. We transfer `P` and `NPComplete`
along polynomial-time round-trip maps between the typed structures and the flat
encodings, then match the abstract's derived encodings by definitional word
equality. -/

namespace MapFolding.AbstractBridge

open MapFolding.Common Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Renaming the creases and sides preserves foldability. It suffices to
exclude one of the two possible interleavings for every ordered pair. -/
theorem folds_iff {m n : ℕ} {Crease Side : Type}
    (a : Common.Assignment m n)
    (ends : Crease → Common.Cell m n × Common.Cell m n) (side : Crease → Side)
    (crease : Segment m n → Crease) (edge : Common.Side → Side)
    (covers : Function.Surjective crease) (distinct : Function.Injective edge)
    (sides : ∀ s, side (crease s) = edge s.side)
    (order : ∀ s, ends (crease s) = if firstBelow a s
      then (s.first, s.second) else (s.second, s.first)) :
    (0 < m ∧ 0 < n ∧
      ∃ r : Common.Ranking m n, Function.Injective r ∧
        (∀ s, r (ends s).1 < r (ends s).2) ∧
        ∀ s t, side s = side t →
          ¬ (r (ends s).1 < r (ends t).1 ∧ r (ends t).1 < r (ends s).2 ∧
             r (ends s).2 < r (ends t).2)) ↔ (0 < m ∧ 0 < n ∧ Common.FlatFoldable a) := by
  have endpoints (s) : ends (crease s) = (lower a s, upper a s) := by
    rw [order, lower, upper]
    split <;> rfl
  rw [flatFoldable_iff_ranking]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun r => ?_))
  rw [validRanking_iff]
  constructor
  · rintro ⟨inj, dir, clear⟩
    refine ⟨fun _ _ h => inj h, fun s => ?_, fun s t h => ?_⟩
    · simpa only [endpoints] using dir (crease s)
    · have eq : side (crease s) = side (crease t) := by rw [sides, sides, h]
      exact not_or_intro (by simpa only [endpoints] using clear _ _ eq)
        (by simpa only [endpoints] using clear _ _ eq.symm)
  · rintro ⟨inj, dir, clear⟩
    refine ⟨fun {_ _} => inj _ _, fun s => ?_, fun s t h => ?_⟩
    · obtain ⟨s, rfl⟩ := covers s
      rw [endpoints]
      exact dir s
    · obtain ⟨s, rfl⟩ := covers s
      obtain ⟨t, rfl⟩ := covers t
      rw [sides, sides] at h
      rw [endpoints, endpoints]
      exact fun cross => clear s t (distinct h) (.inl cross)

section BridgeTypes

open scoped Turing.MultiTapeTM.EncodingPolicy.Structural
  Turing.MultiTapeTM.EncodingPolicy.UnaryNat

inductive BridgeCrease (m n : ℕ) where
  | horizontal (i : Fin (m - 1)) (j : Fin n)
  | vertical (i : Fin m) (j : Fin (n - 1))

derive_table_encoding encBridgeLabels (m : ℕ) (n : ℕ) : BridgeCrease m n → Bool

structure BridgeMap (m : ℕ) where
  n : ℕ
  isMountain : BridgeCrease m n → Bool

derive_encoding encBridgeMap (m : ℕ) : BridgeMap m

structure BridgeRectangle where
  m : ℕ
  n : ℕ
  isMountain : BridgeCrease m n → Bool

derive_encoding encBridgeRectangle : BridgeRectangle

end BridgeTypes

def toAssignment {m n : ℕ} (f : BridgeCrease m n → Bool) : Common.Assignment m n
  | .horizontal i j => f (.horizontal i j)
  | .vertical i j => f (.vertical i j)

def bridgeFolds (m n : ℕ) (f : BridgeCrease m n → Bool) : Prop :=
  0 < m ∧ 0 < n ∧ Common.FlatFoldable (toAssignment f)

def bridgeFixedHeight (m : ℕ) : Set (BridgeMap m) :=
  {x | bridgeFolds m x.n x.isMountain}

def bridgeRectangles : Set BridgeRectangle :=
  {x | bridgeFolds x.m x.n x.isMountain}

def packLabels (m n : ℕ) (f : BridgeCrease m n → Bool) : List Bool :=
  (List.ofFn fun i : Fin (m - 1) => List.ofFn fun j : Fin n => f (.horizontal i j)).flatten ++
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n - 1) => f (.vertical i j)).flatten

def packMap {m : ℕ} (x : BridgeMap m) : Common.Input :=
  (x.n, packLabels m x.n x.isMountain)

def packRect (x : BridgeRectangle) : Common.Rectangle :=
  (x.m, (x.n, packLabels x.m x.n x.isMountain))

def emptyBridgeMap (m : ℕ) : BridgeMap m :=
  ⟨0, fun
    | .horizontal _ j => Fin.elim0 j
    | .vertical _ j => Fin.elim0 j⟩

def emptyBridgeRect : BridgeRectangle :=
  ⟨0, 0, fun
    | .horizontal i _ => Fin.elim0 i
    | .vertical i _ => Fin.elim0 i⟩

def unpackLabels (m n : ℕ) (xs : List Bool) : BridgeCrease m n → Bool
  | .horizontal i j => unflattenFinFn (m - 1) n (xs.take ((m - 1) * n)) false i j
  | .vertical i j => unflattenFinFn m (n - 1) (xs.drop ((m - 1) * n)) false i j

def unpackMap (m : ℕ) (p : Common.Input) : BridgeMap m :=
  if decide (p.2.length = labelCount m p.1) then
    ⟨p.1, unpackLabels m p.1 p.2⟩
  else
    emptyBridgeMap m

def unpackRect (p : Common.Rectangle) : BridgeRectangle :=
  if decide (p.2.2.length = labelCount p.1 p.2.1) then
    ⟨p.1, p.2.1, unpackLabels p.1 p.2.1 p.2.2⟩
  else
    emptyBridgeRect

private theorem length_packLabels (m n : ℕ) (f : BridgeCrease m n → Bool) :
    (packLabels m n f).length = labelCount m n := by
  simp [packLabels, labelCount, List.length_flatten, List.map_ofFn, Function.comp_def]

private theorem row_index_lt {i m j n : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at this
  omega

private theorem readGrid_packLabels (m n : ℕ) (f : BridgeCrease m n → Bool) :
    readGrid m (n, packLabels m n f) = toAssignment f := by
  change @Eq (Common.Assignment m n) _ _
  funext s
  have hlen :
      (List.ofFn fun i : Fin (m - 1) => List.ofFn fun j : Fin n => f (.horizontal i j)).flatten.length =
        (m - 1) * n := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  cases s with
  | horizontal i j =>
    simp only [readGrid, packLabels, toAssignment]
    rw [List.getElem?_append_left (by rw [hlen]; exact row_index_lt i.isLt j.isLt)]
    have := congrFun (congrFun (unflattenFinFn_flatten (fun i j => f (.horizontal i j)) false) i) j
    simpa [unflattenFinFn, List.getD_eq_getElem?_getD] using this
  | vertical i j =>
    simp only [readGrid, packLabels, toAssignment]
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_assoc, Nat.add_sub_cancel_left]
    have := congrFun (congrFun (unflattenFinFn_flatten (fun i j => f (.vertical i j)) false) i) j
    simpa [unflattenFinFn, List.getD_eq_getElem?_getD] using this

private theorem packLabels_unpackLabels {m n : ℕ} {xs : List Bool}
    (h : xs.length = labelCount m n) :
    packLabels m n (unpackLabels m n xs) = xs := by
  have ht : (xs.take ((m - 1) * n)).length = (m - 1) * n := by
    rw [List.length_take, h, labelCount, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hd : (xs.drop ((m - 1) * n)).length = m * (n - 1) := by
    rw [List.length_drop, h, labelCount, Nat.add_sub_cancel_left]
  simp only [packLabels, unpackLabels, flatten_unflattenFinFn false ht,
    flatten_unflattenFinFn false hd, List.take_append_drop]

private theorem bridgeFolds_iff_language (m : ℕ) (x : BridgeMap m) :
    x ∈ bridgeFixedHeight m ↔ language m (packMap x) := by
  simp only [bridgeFixedHeight, Set.mem_ofPred_eq, bridgeFolds, language, packMap,
    length_packLabels, readGrid_packLabels, true_and]

private theorem bridgeFolds_unpackMap_iff (m : ℕ) (p : Common.Input) :
    language m p ↔ unpackMap m p ∈ bridgeFixedHeight m := by
  rw [bridgeFolds_iff_language]
  unfold unpackMap
  by_cases h : p.2.length = labelCount m p.1
  · simp only [decide_eq_true h, ↓reduceIte]
    simp only [packMap, packLabels_unpackLabels h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    simp only [packMap, emptyBridgeMap, language]
    exact ⟨fun ⟨_, _, hl, _⟩ => False.elim (h hl), fun ⟨_, h0, _, _⟩ => False.elim (Nat.lt_irrefl 0 h0)⟩

private theorem bridgeRectFolds_iff_rectangleLanguage (x : BridgeRectangle) :
    x ∈ bridgeRectangles ↔ packRect x ∈ rectangleLanguage := by
  simp only [bridgeRectangles, rectangleLanguage, Set.mem_ofPred_eq, bridgeFolds, language,
    packRect, length_packLabels, readGrid_packLabels, true_and]

private theorem bridgeRectFolds_unpackRect_iff (p : Common.Rectangle) :
    p ∈ rectangleLanguage ↔ unpackRect p ∈ bridgeRectangles := by
  rw [bridgeRectFolds_iff_rectangleLanguage]
  unfold unpackRect
  by_cases h : p.2.2.length = labelCount p.1 p.2.1
  · simp only [decide_eq_true h, ↓reduceIte]
    simp only [packRect, packLabels_unpackLabels h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    simp only [packRect, emptyBridgeRect, rectangleLanguage, Set.mem_ofPred_eq, language]
    exact ⟨fun ⟨_, _, hl, _⟩ => False.elim (h hl), fun ⟨h0, _, _, _⟩ => False.elim (Nat.lt_irrefl 0 h0)⟩

private theorem packMap_polyTime (m : ℕ) :
    ComputableInPolyTime (packMap (m := m)) (encBridgeMap m) encInput := by
  have hlabels : ComputableInPolyTime
      (fun x : BridgeMap m =>
        (encFinFn (m - 1) (encFinFn x.n encBool) (fun i j => x.isMountain (.horizontal i j)),
         encFinFn m (encFinFn (x.n - 1) encBool) (fun i j => x.isMountain (.vertical i j))))
      (encBridgeMap m) (encProd encBits encBits) :=
    (encBridgeMap_isMountain_polyTime m id').of_enc_eq fun _ => rfl
  have hh := flattenFinFn (m := fun _ : BridgeMap m => m - 1) (n := BridgeMap.n)
    (f := fun x i j => x.isMountain (.horizontal i j)) (e := encBool) hlabels.fst'
  have hv := flattenFinFn (m := fun _ : BridgeMap m => m) (n := fun x => x.n - 1)
    (f := fun x i j => x.isMountain (.vertical i j)) (e := encBool) hlabels.snd'
  exact (encBridgeMap_n_polyTime m id').prod ((listAppend encBool).comp (hh.prod hv))

private theorem unpackMap_polyTime (m : ℕ) :
    ComputableInPolyTime (unpackMap m) encInput (encBridgeMap m) := by
  have hn := fst encUnary (encList encBool)
  have hx := snd encUnary (encList encBool)
  have hk := unary_mul' (const (m - 1)) hn
  have hcnt := unary_add' hk (unary_mul' (const m) (unary_sub' hn (const 1)))
  have hcond := decide_eq' ((length_list encBool).comp hx) hcnt
  have hh := unflattenFinFn_word (const (m - 1)) hn (listTakeWithInput hx hk) false
  have hv := unflattenFinFn_word (const m) (unary_sub' hn (const 1)) (listDropWithInput hx hk) false
  have hlabels : ComputableInPolyTime
      (fun p : Common.Input => encBridgeLabels m p.1 (unpackLabels m p.1 p.2))
      encInput encBits :=
    (hh.prod hv).of_enc_eq fun _ => rfl
  have hthen := encBridgeMap_mk_polyTime m (x0 := Prod.fst)
    (x1 := fun p : Common.Input => unpackLabels m p.1 p.2) hn hlabels
  exact ite' hcond hthen (const (encOut := encBridgeMap m) (emptyBridgeMap m))

private theorem packRect_polyTime :
    ComputableInPolyTime packRect encBridgeRectangle Common.encRectangle := by
  have hm := encBridgeRectangle_m_polyTime id'
  have hn := encBridgeRectangle_n_polyTime id'
  have hlabels : ComputableInPolyTime
      (fun x : BridgeRectangle =>
        (encFinFn (x.m - 1) (encFinFn x.n encBool) (fun i j => x.isMountain (.horizontal i j)),
         encFinFn x.m (encFinFn (x.n - 1) encBool) (fun i j => x.isMountain (.vertical i j))))
      encBridgeRectangle (encProd encBits encBits) :=
    (encBridgeRectangle_isMountain_polyTime id').of_enc_eq fun _ => rfl
  have hh := flattenFinFn (m := fun x : BridgeRectangle => x.m - 1) (n := BridgeRectangle.n)
    (f := fun x i j => x.isMountain (.horizontal i j)) (e := encBool) hlabels.fst'
  have hv := flattenFinFn (m := BridgeRectangle.m) (n := fun x => x.n - 1)
    (f := fun x i j => x.isMountain (.vertical i j)) (e := encBool) hlabels.snd'
  exact hm.prod (hn.prod ((listAppend encBool).comp (hh.prod hv)))

private theorem unpackRect_polyTime :
    ComputableInPolyTime unpackRect Common.encRectangle encBridgeRectangle := by
  have hm := fst encUnary encInput
  have hin := snd encUnary encInput
  have hn := (fst encUnary (encList encBool)).comp hin
  have hx := (snd encUnary (encList encBool)).comp hin
  have hm1 := unary_sub' hm (const 1)
  have hn1 := unary_sub' hn (const 1)
  have hk := unary_mul' hm1 hn
  have hcnt := unary_add' hk (unary_mul' hm hn1)
  have hcond := decide_eq' ((length_list encBool).comp hx) hcnt
  have hh := unflattenFinFn_word hm1 hn (listTakeWithInput hx hk) false
  have hv := unflattenFinFn_word hm hn1 (listDropWithInput hx hk) false
  have hlabels : ComputableInPolyTime
      (fun p : Common.Rectangle => encBridgeLabels p.1 p.2.1 (unpackLabels p.1 p.2.1 p.2.2))
      Common.encRectangle encBits :=
    (hh.prod hv).of_enc_eq fun _ => rfl
  have hthen := encBridgeRectangle_mk_polyTime (x0 := Prod.fst) (x1 := fun p => p.2.1)
    (x2 := fun p : Common.Rectangle => unpackLabels p.1 p.2.1 p.2.2) hm hn hlabels
  exact ite' hcond hthen (const (encOut := encBridgeRectangle) emptyBridgeRect)

private theorem bridgeFixedHeight_mem_P {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    bridgeFixedHeight m ∈ P (encBridgeMap m) :=
  PolyTimeReducible.mem_P ⟨packMap, packMap_polyTime m, bridgeFolds_iff_language m⟩
    (fixed_height_classification.1 m hm hm')

private theorem bridgeFixedHeight_npComplete {m : ℕ} (hm : 3 ≤ m) :
    NPComplete (encBridgeMap m) (bridgeFixedHeight m) := by
  have horig := fixed_height_classification.2 m hm
  have hto : PolyTimeReducible (encBridgeMap m) encInput (bridgeFixedHeight m) {x | language m x} :=
    ⟨packMap, packMap_polyTime m, bridgeFolds_iff_language m⟩
  have hfrom : PolyTimeReducible encInput (encBridgeMap m) {x | language m x} (bridgeFixedHeight m) :=
    ⟨unpackMap m, unpackMap_polyTime m, bridgeFolds_unpackMap_iff m⟩
  exact ⟨hto.mem_NP horig.1, horig.2.trans hfrom⟩

private theorem bridgeRectangles_npComplete :
    NPComplete encBridgeRectangle bridgeRectangles := by
  have horig := rectangle_npComplete
  have hto : PolyTimeReducible encBridgeRectangle Common.encRectangle bridgeRectangles rectangleLanguage :=
    ⟨packRect, packRect_polyTime, bridgeRectFolds_iff_rectangleLanguage⟩
  have hfrom : PolyTimeReducible Common.encRectangle encBridgeRectangle rectangleLanguage bridgeRectangles :=
    ⟨unpackRect, unpackRect_polyTime, bridgeRectFolds_unpackRect_iff⟩
  exact ⟨hto.mem_NP horig.1, horig.2.trans hfrom⟩

/-- Lean infers the abstract's types, encodings, and predicates from the
expected theorem statement. The default proof of `agree` runs at the point
of use, where the abstract's inductive types and derived encodings are
available, and matches the bridge's derived encodings by definitional word
equality. -/
theorem mapFolding
    {Crease : ℕ → ℕ → Type}
    {Folds : ∀ m n, (Crease m n → Bool) → Prop}
    {Map : ℕ → Type}
    {encMap : ∀ m, Map m ↪ List Bool}
    {fixedHeight : ∀ m, Set (Map m)}
    {Rect : Type}
    {encRect : Rect ↪ List Bool}
    {rectangles : Set Rect}
    (agree :
      (∀ n, 0 < n → ∀ f : Crease 1 n → Bool, Folds 1 n f) ∧
      (∀ m, ∃ (toB : Map m → BridgeMap m) (ofB : BridgeMap m → Map m),
        (∀ x, encBridgeMap m (toB x) = encMap m x) ∧
        (∀ y, encMap m (ofB y) = encBridgeMap m y) ∧
        (∀ x, x ∈ fixedHeight m ↔ toB x ∈ bridgeFixedHeight m) ∧
        (∀ y, y ∈ bridgeFixedHeight m ↔ ofB y ∈ fixedHeight m)) ∧
      (∃ (toB : Rect → BridgeRectangle) (ofB : BridgeRectangle → Rect),
        (∀ x, encBridgeRectangle (toB x) = encRect x) ∧
        (∀ y, encRect (ofB y) = encBridgeRectangle y) ∧
        (∀ x, x ∈ rectangles ↔ toB x ∈ bridgeRectangles) ∧
        (∀ y, y ∈ bridgeRectangles ↔ ofB y ∈ rectangles)) := by
      have hFolds : ∀ m n (f : MapFolding.Abstract.Crease m n → Bool),
          MapFolding.Abstract.Folds m n f ↔
            (0 < m ∧ 0 < n ∧
              MapFolding.Common.FlatFoldable (fun
                | .horizontal i j => f (.horizontal i j)
                | .vertical i j => f (.vertical i j))) := by
        intro m n f
        refine MapFolding.AbstractBridge.folds_iff (m := m) (n := n)
          (fun | .horizontal i j => f (.horizontal i j) | .vertical i j => f (.vertical i j))
          (MapFolding.Abstract.lowerUpper f) MapFolding.Abstract.side
          (fun | .horizontal i j => .horizontal i j | .vertical i j => .vertical i j)
          (fun | .top => .top | .bottom => .bottom | .left => .left | .right => .right)
          ?_ ?_ ?_ ?_
        · rintro (⟨i, j⟩ | ⟨i, j⟩)
          · exact ⟨.horizontal i j, rfl⟩
          · exact ⟨.vertical i j, rfl⟩
        · intro a b
          cases a <;> cases b <;> simp
        · intro s
          cases s <;>
            simp only [MapFolding.Abstract.side, MapFolding.Common.Segment.side, Nat.even_iff] <;>
            split <;> rfl
        · intro s
          cases s with
          | horizontal i j =>
            cases m with
            | zero => exact Fin.elim0 i
            | succ _ =>
              simp only [MapFolding.Abstract.lowerUpper, decide_eq_decide, Nat.even_iff]
              rfl
          | vertical i j =>
            cases n with
            | zero => exact Fin.elim0 j
            | succ _ =>
              simp only [MapFolding.Abstract.lowerUpper, decide_eq_decide, Nat.even_iff]
              rfl
      refine ⟨?_, ?_, ?_⟩
      · intro n hn f
        exact (hFolds 1 n f).mpr ⟨Nat.zero_lt_one, hn, MapFolding.Common.flatFoldable_oneRow _⟩
      · intro m
        refine ⟨
          fun x => ⟨x.n, fun
            | .horizontal i j => x.isMountain (.horizontal i j)
            | .vertical i j => x.isMountain (.vertical i j)⟩,
          fun y => ⟨y.n, fun
            | .horizontal i j => y.isMountain (.horizontal i j)
            | .vertical i j => y.isMountain (.vertical i j)⟩,
          fun _ => rfl, fun _ => rfl,
          fun x => hFolds m x.n x.isMountain,
          fun y => (hFolds m y.n fun
            | .horizontal i j => y.isMountain (.horizontal i j)
            | .vertical i j => y.isMountain (.vertical i j)).symm⟩
      · refine ⟨
          fun x => ⟨x.m, x.n, fun
            | .horizontal i j => x.isMountain (.horizontal i j)
            | .vertical i j => x.isMountain (.vertical i j)⟩,
          fun y => ⟨y.m, y.n, fun
            | .horizontal i j => y.isMountain (.horizontal i j)
            | .vertical i j => y.isMountain (.vertical i j)⟩,
          fun _ => rfl, fun _ => rfl,
          fun x => hFolds x.m x.n x.isMountain,
          fun y => (hFolds y.m y.n fun
            | .horizontal i j => y.isMountain (.horizontal i j)
            | .vertical i j => y.isMountain (.vertical i j)).symm⟩) :
    (∀ n, 0 < n → ∀ isMountain : Crease 1 n → Bool, Folds 1 n isMountain) ∧
    (∀ m, 1 ≤ m → m ≤ 2 → fixedHeight m ∈ P (encMap m)) ∧
    (∀ m, 3 ≤ m → NPComplete (encMap m) (fixedHeight m)) ∧
    NPComplete encRect rectangles := by
  rcases agree with ⟨hOneRow, hMap, hRect⟩
  refine ⟨hOneRow, ?_, ?_, ?_⟩
  · intro m hm hm'
    obtain ⟨toB, _, htoEnc, _, htoMem, _⟩ := hMap m
    exact PolyTimeReducible.mem_P ⟨toB, .of_eq htoEnc, htoMem⟩ (bridgeFixedHeight_mem_P hm hm')
  · intro m hm
    obtain ⟨toB, ofB, htoEnc, hofEnc, htoMem, hofMem⟩ := hMap m
    have hb := bridgeFixedHeight_npComplete hm
    exact ⟨PolyTimeReducible.mem_NP ⟨toB, .of_eq htoEnc, htoMem⟩ hb.1,
      hb.2.trans ⟨ofB, .of_eq hofEnc, hofMem⟩⟩
  · obtain ⟨toB, ofB, htoEnc, hofEnc, htoMem, hofMem⟩ := hRect
    have hb := bridgeRectangles_npComplete
    exact ⟨PolyTimeReducible.mem_NP ⟨toB, .of_eq htoEnc, htoMem⟩ hb.1,
      hb.2.trans ⟨ofB, .of_eq hofEnc, hofMem⟩⟩

end MapFolding.AbstractBridge
