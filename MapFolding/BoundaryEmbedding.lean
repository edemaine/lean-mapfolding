import MapFolding.BoundaryArrangement
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import Mathlib.Tactic.FinCases

/-! A polygonal drawing of the two-page boundary graph. The perimeter
vertices are placed in order on the real axis. The chord pages lie on
opposite sides of the axis and the closing edge lies above the upper page. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open Cslib.Polygonal Cslib.Complexity
open Graph Graph.RotationCertificate

noncomputable section

private noncomputable def tentRoute (left right slope : ℝ) : Route :=
  ⟨1, ![⟨left, 0⟩, ⟨(left + right) / 2, slope * (right - left) / 2⟩, ⟨right, 0⟩]⟩

private theorem tentRoute_re (left right slope : ℝ) (i : Fin (tentRoute left right slope).segments) (t : ℝ) :
    ((tentRoute left right slope).eval i t).re =
      left + (right - left) * (tentRoute left right slope).position i t / 2 := by
  fin_cases i <;>
    simp [tentRoute, Route.eval, Route.position, AffineMap.lineMap_apply_module, Complex.real_smul] <;> ring

private theorem tentRoute_im {left right slope : ℝ} (order : left ≤ right)
    (i : Fin (tentRoute left right slope).segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let x := ((tentRoute left right slope).eval i t).re
    ((tentRoute left right slope).eval i t).im = slope * min (x - left) (right - x) := by
  dsimp only
  rw [tentRoute_re]
  change Fin 2 at i
  fin_cases i
  · have step := mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr ht.2)
    simp only [Route.position, Nat.cast_zero, zero_add]
    rw [min_eq_left (by nlinarith)]
    simp [tentRoute, Route.eval, AffineMap.lineMap_apply_module, Complex.real_smul]
    ring
  · have step := mul_nonneg (sub_nonneg.mpr order) ht.1
    simp only [Route.position, Nat.cast_one]
    rw [min_eq_right (by nlinarith)]
    simp [tentRoute, Route.eval, AffineMap.lineMap_apply_module, Complex.real_smul]
    ring

private theorem tentRoute_re_mem {left right slope : ℝ} (order : left ≤ right)
    (i : Fin (tentRoute left right slope).segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((tentRoute left right slope).eval i t).re ∈ Set.Icc left right := by
  rw [tentRoute_re]
  obtain ⟨lower, upper⟩ := (tentRoute left right slope).position_mem i ht
  have upper' : (tentRoute left right slope).position i t ≤ 2 := by convert upper using 1; norm_num [tentRoute]
  have nonneg := sub_nonneg.mpr order
  exact ⟨by have := mul_nonneg nonneg lower; linarith,
    by have := mul_le_mul_of_nonneg_left upper' nonneg; linarith⟩

private theorem tentRoute_simple {left right slope : ℝ} (order : left < right) :
    (tentRoute left right slope).IsSimple := by
  intro i j s t _ _ eq
  left
  have re := congrArg Complex.re eq
  simp only [tentRoute_re] at re
  apply mul_left_cancel₀ (sub_ne_zero.mpr order.ne')
  linarith

private theorem tentRoute_atEnd {left right slope : ℝ} (order : left < right)
    (i : Fin (tentRoute left right slope).segments) (t : ℝ) (endTag : Bool) :
    (tentRoute left right slope).AtEnd i t endTag ↔
      ((tentRoute left right slope).eval i t).re = if endTag then right else left := by
  rw [tentRoute_re]
  have nonzero := sub_ne_zero.mpr order.ne'
  cases endTag
  · change _ = 0 ↔ _ = left
    constructor
    · intro eq
      rw [eq, mul_zero, zero_div, add_zero]
    · intro eq
      exact (mul_eq_zero.mp (by linarith : (right - left) * (tentRoute left right slope).position i t = 0)).resolve_left nonzero
  · change _ = (2 : ℝ) ↔ _ = right
    constructor
    · intro eq
      rw [eq]
      ring
    · intro eq
      apply mul_left_cancel₀ nonzero
      linarith

private theorem tentRoute_germ_re (left right slope : ℝ) (b : Bool) :
    ((tentRoute left right slope).germ b).re =
      if b then (left - right) / 2 else (right - left) / 2 := by
  cases b
  · change (left + right) / 2 - left = (right - left) / 2
    ring
  · change (left + right) / 2 - right = (left - right) / 2
    ring

private theorem tentRoute_germ_im (left right slope : ℝ) (b : Bool) :
    ((tentRoute left right slope).germ b).im = slope * (right - left) / 2 := by
  cases b <;> exact sub_zero _

theorem NoncrossingChords.nested_or_disjoint {n : Nat} (page : NoncrossingChords n)
    {a b c d : Fin n} (ab : page.chord a b) (cd : page.chord c d) :
    b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  have first := page.nonalternating ab cd
  have second := page.nonalternating cd ab
  have abOrder := page.ordered ab
  have cdOrder := page.ordered cd
  omega

namespace BoundaryArrangement

variable {n : Nat}

def page (arrangement : BoundaryArrangement n) (above : Bool) : NoncrossingChords n :=
  if above then arrangement.inside else arrangement.outside

abbrev Chord (arrangement : BoundaryArrangement n) : Type :=
  {e : Bool × Fin n × Fin n // (arrangement.page e.1).chord e.2.1 e.2.2}

noncomputable instance (arrangement : BoundaryArrangement n) : Fintype arrangement.Chord :=
  Fintype.ofFinite _

/-- Each regular perimeter edge, the closing perimeter edge, and each
chord on its own page are distinct graph edges. -/
abbrev Edge (arrangement : BoundaryArrangement n) : Type :=
  Fin (n - 1) ⊕ Option arrangement.Chord

namespace Edge

variable {arrangement : BoundaryArrangement n}

def ends : arrangement.Edge → Nat × Nat
  | .inl i => (i.val, i.val + 1)
  | .inr none => (0, n - 1)
  | .inr (some e) => (e.val.2.1.val, e.val.2.2.val)

def slope : arrangement.Edge → ℝ
  | .inl _ => 0
  | .inr none => n
  | .inr (some e) =>
    let width := (e.val.2.2.val : ℝ) - e.val.2.1.val
    if e.val.1 then width else -width

theorem ends_order (hn : 2 ≤ n) (e : arrangement.Edge) : e.ends.1 < e.ends.2 := by
  cases e with
  | inl i => exact Nat.lt_succ_self i.val
  | inr e =>
    cases e with
    | none => change 0 < n - 1; omega
    | some e => exact (arrangement.page e.val.1).ordered e.property

theorem end_lt (hn : 2 ≤ n) (e : arrangement.Edge) (b : Bool) :
    (if b then e.ends.2 else e.ends.1) < n := by
  cases b <;> rcases e with i | (_ | e) <;> simp only [ends, Bool.false_eq_true, ↓reduceIte]
  · have := i.isLt; omega
  · omega
  · exact e.val.2.1.isLt
  · have := i.isLt; omega
  · omega
  · exact e.val.2.2.isLt

private def height (e : arrangement.Edge) (x : ℝ) : ℝ :=
  e.slope * min (x - e.ends.1) (e.ends.2 - x)

private def route (e : arrangement.Edge) : Route :=
  tentRoute e.ends.1 e.ends.2 e.slope

theorem slope_eq_zero_iff (hn : 2 ≤ n) (e : arrangement.Edge) :
    e.slope = 0 ↔ ∃ i, e = .inl i := by
  rcases e with i | (_ | ⟨⟨above, a, b⟩, chord⟩)
  · exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
  · have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp [slope, pos.ne']
  · have lt : (a.val : ℝ) < b.val := by
      exact_mod_cast (show a.val < b.val from (arrangement.page above).ordered chord)
    cases above <;> simp [slope, sub_ne_zero.mpr lt.ne', sub_ne_zero.mpr lt.ne]

private theorem real_order (hn : 2 ≤ n) (e : arrangement.Edge) :
    (e.ends.1 : ℝ) < e.ends.2 := by exact_mod_cast e.ends_order hn

private theorem height_eq_eval_im (hn : 2 ≤ n) (e : arrangement.Edge)
    (i : Fin e.route.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (e.route.eval i t).im = e.height (e.route.eval i t).re :=
  tentRoute_im (e.real_order hn).le i ht

private theorem atEnd_iff_re (hn : 2 ≤ n) (e : arrangement.Edge)
    (i : Fin e.route.segments) (t : ℝ) (b : Bool) :
    e.route.AtEnd i t b ↔ (e.route.eval i t).re = ((if b then e.ends.2 else e.ends.1) : ℕ) := by
  cases b <;> exact tentRoute_atEnd (e.real_order hn) i t _

private theorem re_mem (hn : 2 ≤ n) (e : arrangement.Edge)
    (i : Fin e.route.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (e.route.eval i t).re ∈ Set.Icc (e.ends.1 : ℝ) e.ends.2 :=
  tentRoute_re_mem (e.real_order hn).le i ht

private theorem positive_factor {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < min (x - a) (b - x) :=
  lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

private theorem nested_height_lt {a b c d x outer inner : ℝ} (left : a ≤ c) (right : d ≤ b)
    (hx : x ∈ Set.Ioo c d) (slope : inner < outer) (nonneg : 0 ≤ outer) :
    inner * min (x - c) (d - x) < outer * min (x - a) (b - x) :=
  (mul_lt_mul_of_pos_right slope (positive_factor hx)).trans_le
    (mul_le_mul_of_nonneg_left (min_le_min (sub_le_sub_left left x) (sub_le_sub_right right x)) nonneg)

private theorem path_interiors_disjoint {i j : Fin (n - 1)} (ne : i ≠ j) {x : ℝ}
    (hi : x ∈ Set.Ioo (i.val : ℝ) (↑(i.val + 1) : ℝ))
    (hj : x ∈ Set.Ioo (j.val : ℝ) (↑(j.val + 1) : ℝ)) : False := by
  have before {i j : Fin (n - 1)} (lt : i < j) :
      (↑(i.val + 1) : ℝ) ≤ j.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show i.val < j.val from lt))
  rcases lt_or_gt_of_ne ne with ij | ji
  · exact ((hi.2.trans_le (before ij)).trans hj.1).false
  · exact ((hj.2.trans_le (before ji)).trans hi.1).false

private theorem chord_heights_ne {above below : Bool} {a b c d : Fin n}
    (ab : (arrangement.page above).chord a b) (cd : (arrangement.page below).chord c d)
    (different : above ≠ below ∨ a ≠ c ∨ b ≠ d)
    {x : ℝ} (hx : x ∈ Set.Ioo (a.val : ℝ) b.val) (hy : x ∈ Set.Ioo (c.val : ℝ) d.val) :
    (if above then (b.val : ℝ) - a.val else -(b.val - a.val)) * min (x - a.val) (b.val - x) ≠
      (if below then (d.val : ℝ) - c.val else -(d.val - c.val)) * min (x - c.val) (d.val - x) := by
  have abPos : 0 < (b.val : ℝ) - a.val :=
    sub_pos.mpr (by exact_mod_cast (show a.val < b.val from (arrangement.page above).ordered ab))
  have cdPos : 0 < (d.val : ℝ) - c.val :=
    sub_pos.mpr (by exact_mod_cast (show c.val < d.val from (arrangement.page below).ordered cd))
  by_cases same : above = below
  · subst below
    have differentEnds := different.resolve_left (fun h => h rfl)
    have nested := (arrangement.page above).nested_or_disjoint ab cd
    have noOverlap {p q : Fin n} (order : p ≤ q) : (p.val : ℝ) ≤ q.val := by
      exact_mod_cast (show p.val ≤ q.val from order)
    rcases nested with bc | da | ac | ca
    · exact ((hx.2.trans_le (noOverlap bc)).trans hy.1).false.elim
    · exact ((hy.2.trans_le (noOverlap da)).trans hx.1).false.elim
    · have left := noOverlap ac.1
      have right := noOverlap ac.2
      have less : (d.val : ℝ) - c.val < (b.val : ℝ) - a.val := by
        rcases differentEnds with start | finish
        · have : (a.val : ℝ) < c.val := by exact_mod_cast (lt_of_le_of_ne ac.1 start)
          linarith
        · have : (d.val : ℝ) < b.val := by exact_mod_cast (lt_of_le_of_ne ac.2 finish.symm)
          linarith
      have distinct := (nested_height_lt left right hy less abPos.le).ne'
      cases above
      · exact fun eq => distinct (neg_injective (by simpa only [Bool.false_eq_true, ↓reduceIte, neg_mul] using eq))
      · exact distinct
    · have left := noOverlap ca.1
      have right := noOverlap ca.2
      have less : (b.val : ℝ) - a.val < (d.val : ℝ) - c.val := by
        rcases differentEnds with start | finish
        · have : (c.val : ℝ) < a.val := by exact_mod_cast (lt_of_le_of_ne ca.1 start.symm)
          linarith
        · have : (b.val : ℝ) < d.val := by exact_mod_cast (lt_of_le_of_ne ca.2 finish)
          linarith
      have distinct := (nested_height_lt left right hx less cdPos.le).ne
      cases above
      · exact fun eq => distinct (neg_injective (by simpa only [Bool.false_eq_true, ↓reduceIte, neg_mul] using eq))
      · exact distinct
  · have first := mul_pos abPos (positive_factor hx)
    have second := mul_pos cdPos (positive_factor hy)
    cases above <;> cases below <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, not_true_eq_false] at *
    all_goals linarith

private theorem chord_height_ne_wrap {above : Bool} {a b : Fin n}
    (ab : (arrangement.page above).chord a b)
    {x : ℝ} (hx : x ∈ Set.Ioo (a.val : ℝ) b.val) :
    (if above then (b.val : ℝ) - a.val else -(b.val - a.val)) * min (x - a.val) (b.val - x) ≠
      (n : ℝ) * min (x - 0) ((↑(n - 1) : ℝ) - x) := by
  have aLo : 0 ≤ (a.val : ℝ) := Nat.cast_nonneg _
  have bHi : (b.val : ℝ) ≤ (↑(n - 1) : ℝ) := by
    exact_mod_cast (show b.val ≤ n - 1 by have := b.isLt; omega)
  have bLt : (b.val : ℝ) < n := by exact_mod_cast b.isLt
  have nPos : 0 < (n : ℝ) := (Nat.cast_nonneg _).trans_lt bLt
  have widthPos : 0 < (b.val : ℝ) - a.val :=
    sub_pos.mpr (by exact_mod_cast (show a.val < b.val from (arrangement.page above).ordered ab))
  cases above
  · have chordNegative := mul_neg_of_neg_of_pos (neg_lt_zero.mpr widthPos) (positive_factor hx)
    have wrapPositive := mul_pos nPos (positive_factor ⟨aLo.trans_lt hx.1, hx.2.trans_le bHi⟩)
    exact (chordNegative.trans wrapPositive).ne
  · exact (nested_height_lt aLo bHi hx (by linarith : (b.val : ℝ) - a.val < n) nPos.le).ne

private theorem heights_ne (hn : 2 ≤ n) {e f : arrangement.Edge} (ne : e ≠ f) {x : ℝ}
    (he : x ∈ Set.Ioo (e.ends.1 : ℝ) e.ends.2) (hf : x ∈ Set.Ioo (f.ends.1 : ℝ) f.ends.2) :
    e.height x ≠ f.height x := by
  have factorE := (positive_factor he).ne'
  have factorF := (positive_factor hf).ne'
  by_cases zeroE : e.slope = 0
  · obtain ⟨i, rfl⟩ := (slope_eq_zero_iff hn e).mp zeroE
    by_cases zeroF : f.slope = 0
    · obtain ⟨j, rfl⟩ := (slope_eq_zero_iff hn f).mp zeroF
      exact (path_interiors_disjoint (fun eq => ne (congrArg Sum.inl eq)) he hf).elim
    · simpa only [height, zeroE, zero_mul, ne_comm] using mul_ne_zero zeroF factorF
  by_cases zeroF : f.slope = 0
  · simpa only [height, zeroF, zero_mul] using mul_ne_zero zeroE factorE
  rcases e with i | (_ | ⟨⟨above, a, b⟩, ab⟩) <;> rcases f with j | (_ | ⟨⟨below, c, d⟩, cd⟩)
  · exact (zeroE rfl).elim
  · exact (zeroE rfl).elim
  · exact (zeroE rfl).elim
  · exact (zeroF rfl).elim
  · exact (ne rfl).elim
  · exact (chord_height_ne_wrap cd hf).symm
  · exact (zeroF rfl).elim
  · exact chord_height_ne_wrap ab he
  · apply chord_heights_ne ab cd _ he hf
    contrapose! ne
    obtain ⟨rfl, rfl, rfl⟩ := ne
    rfl

private def axisPoint (v : Nat) : ℂ := ⟨v, 0⟩

private theorem endpoint_eq_axis (e : arrangement.Edge) (b : Bool) :
    e.route.endpoint b = axisPoint (if b then e.ends.2 else e.ends.1) := by
  cases b <;> rfl

private theorem axis_of_not_interior (hn : 2 ≤ n) (e : arrangement.Edge) {x : ℝ}
    (within : x ∈ Set.Icc (e.ends.1 : ℝ) e.ends.2)
    (notInside : x ∉ Set.Ioo (e.ends.1 : ℝ) e.ends.2) :
    ∃ v : ℕ, x = v ∧ e.height x = 0 := by
  have nonneg := sub_nonneg.mpr (e.real_order hn).le
  by_cases start : x = (e.ends.1 : ℝ)
  · exact ⟨_, start, by rw [start]; simp [height, nonneg]⟩
  by_cases finish : x = (e.ends.2 : ℝ)
  · exact ⟨_, finish, by rw [finish]; simp [height, nonneg]⟩
  exact (notInside ⟨lt_of_le_of_ne within.1 (Ne.symm start), lt_of_le_of_ne within.2 finish⟩).elim

private theorem end_of_axis (hn : 2 ≤ n) (e : arrangement.Edge) {v : Nat}
    (within : (v : ℝ) ∈ Set.Icc (e.ends.1 : ℝ) e.ends.2) (zero : e.height v = 0) :
    ∃ (b : Bool), v = if b then e.ends.2 else e.ends.1 := by
  by_cases first : v = e.ends.1
  · exact ⟨false, first⟩
  by_cases last : v = e.ends.2
  · exact ⟨true, last⟩
  have lo : e.ends.1 ≤ v := by exact_mod_cast within.1
  have hi : v ≤ e.ends.2 := by exact_mod_cast within.2
  have inGap : (v : ℝ) ∈ Set.Ioo (e.ends.1 : ℝ) e.ends.2 :=
    ⟨by exact_mod_cast (lt_of_le_of_ne lo (Ne.symm first)), by exact_mod_cast (lt_of_le_of_ne hi last)⟩
  have coeff : e.slope = 0 := (mul_eq_zero.mp zero).resolve_right (positive_factor inGap).ne'
  obtain ⟨i, rfl⟩ := (slope_eq_zero_iff hn e).mp coeff
  simp only [ends] at lo hi first last
  omega

private theorem common_end (hn : 2 ≤ n) {e f : arrangement.Edge} (ne : e ≠ f) {x : ℝ}
    (he : x ∈ Set.Icc (e.ends.1 : ℝ) e.ends.2) (hf : x ∈ Set.Icc (f.ends.1 : ℝ) f.ends.2)
    (equal : e.height x = f.height x) :
    ∃ (b c : Bool) (v : Nat),
      x = v ∧ v = (if b then e.ends.2 else e.ends.1) ∧ v = (if c then f.ends.2 else f.ends.1) := by
  have onAxis : ∃ v : Nat, x = v ∧ e.height x = 0 := by
    by_cases insideE : x ∈ Set.Ioo (e.ends.1 : ℝ) e.ends.2
    · have notF := fun insideF => heights_ne hn ne insideE insideF equal
      obtain ⟨v, hx, hy⟩ := f.axis_of_not_interior hn hf notF
      exact ⟨v, hx, equal.trans hy⟩
    · exact e.axis_of_not_interior hn he insideE
  obtain ⟨v, rfl, zero⟩ := onAxis
  obtain ⟨b, eqB⟩ := e.end_of_axis hn he zero
  obtain ⟨c, eqC⟩ := f.end_of_axis hn hf (equal.symm.trans zero)
  exact ⟨b, c, v, rfl, eqB, eqC⟩

end Edge

def edgeOrder (arrangement : BoundaryArrangement n) :
    Fin (Fintype.card arrangement.Edge) ≃ arrangement.Edge :=
  (Fintype.equivFin arrangement.Edge).symm

/-- The listed multigraph keeps the two page copies of a chord separate,
even when their endpoint names coincide. -/
def graph (arrangement : BoundaryArrangement n) : Graph :=
  ⟨List.range n, List.ofFn fun i => (arrangement.edgeOrder i).ends⟩

def edgeAt (arrangement : BoundaryArrangement n) : Fin arrangement.graph.edges.length ≃ arrangement.Edge :=
  (finCongr List.length_ofFn).trans arrangement.edgeOrder

theorem dart_vertex (arrangement : BoundaryArrangement n) (e : Fin arrangement.graph.edges.length) (b : Bool) :
    Dart.vertex (G := arrangement.graph) (e, b) =
      if b then (arrangement.edgeAt e).ends.2 else (arrangement.edgeAt e).ends.1 := by
  have pair : arrangement.graph.edges.getD e.val (0, 0) = (arrangement.edgeAt e).ends := by
    rw [List.getD_eq_getElem _ _ e.isLt]
    simp only [graph, List.getElem_ofFn, edgeAt]
    rfl
  simp only [Dart.vertex, Graph.edgeEndpoint, pair]

def dartIndex (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) (d : Dart arrangement.graph) : Fin n :=
  ⟨d.vertex, by
    obtain ⟨e, b⟩ := d
    rw [arrangement.dart_vertex]
    exact (arrangement.edgeAt e).end_lt hn b⟩

theorem dartIndex_val (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    (i : Fin arrangement.graph.edges.length) (b : Bool) :
    (arrangement.dartIndex hn (i, b)).val =
      if b then (arrangement.edgeAt i).ends.2 else (arrangement.edgeAt i).ends.1 :=
  arrangement.dart_vertex i b

theorem graph_endpoints_declared (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) :
    ∀ v ∈ arrangement.graph.incidenceVertices, v ∈ arrangement.graph.vertices := by
  intro v mem
  obtain ⟨p, pMem, vMem⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp pMem
  let k : Fin arrangement.graph.edges.length := ⟨i, bound⟩
  change v ∈ [arrangement.graph.edges[k].1, arrangement.graph.edges[k].2] at vMem
  rw [Dart.edge_eq_vertices (G := arrangement.graph) k] at vMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vMem
  change v ∈ List.range n
  rw [List.mem_range]
  rcases vMem with rfl | rfl
  · rw [arrangement.dart_vertex]
    exact (arrangement.edgeAt k).end_lt hn false
  · rw [arrangement.dart_vertex]
    exact (arrangement.edgeAt k).end_lt hn true

theorem graph_connected (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) :
    ∀ u ∈ arrangement.graph.vertices, ∀ v ∈ arrangement.graph.vertices, SameComponent arrangement.graph u v := by
  have mem {i : Nat} (lt : i < n) : i ∈ arrangement.graph.vertices := List.mem_range.mpr lt
  have next {j : Nat} (bound : j + 1 < n) : SameComponent arrangement.graph j (j + 1) := by
    let i : Fin (n - 1) := ⟨j, by omega⟩
    let k := arrangement.edgeAt.symm (.inl i)
    have ends (b : Bool) : Dart.vertex (G := arrangement.graph) (k, b) = if b then j + 1 else j := by
      rw [arrangement.dart_vertex]
      simp [k, Edge.ends, i]
    have distinct : (Dart.vertex (G := arrangement.graph) (k, false)) ≠
        (Dart.reverse (G := arrangement.graph) (k, false)).vertex := by
      change (Dart.vertex (G := arrangement.graph) (k, false)) ≠ Dart.vertex (k, true)
      simpa only [ends, Bool.false_eq_true, ↓reduceIte] using (Nat.lt_succ_self j).ne
    have adjacent := Dart.adj_vertex_reverse (d := (k, false)) distinct
    have adj : arrangement.graph.toSimpleGraph.Adj j (j + 1) := by
      change arrangement.graph.toSimpleGraph.Adj (Dart.vertex (k, false)) (Dart.vertex (k, true)) at adjacent
      simpa only [ends, Bool.false_eq_true, ↓reduceIte] using adjacent
    exact ⟨mem (by omega), mem bound, (Graph.induced_adj.mpr adj).reachable⟩
  have throughZero (j : Nat) (bound : j < n) : SameComponent arrangement.graph 0 j := by
    induction j with
    | zero => exact SameComponent.refl (mem (by omega))
    | succ j ih => exact (ih (by omega)).trans (next bound)
  intro u hu v hv
  exact (throughZero u (List.mem_range.mp hu)).symm.trans (throughZero v (List.mem_range.mp hv))

def drawing (arrangement : BoundaryArrangement n) : PolygonalDrawing arrangement.graph where
  vertex := Edge.axisPoint
  route := fun i => (arrangement.edgeAt i).route
  endpoint_eq := by
    intro i b
    rw [arrangement.dart_vertex]
    exact (arrangement.edgeAt i).endpoint_eq_axis b

theorem drawing_isEmbedding (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) :
    arrangement.drawing.IsEmbedding where
  vertices_injective := by
    intro x _ y _ equal
    have xy : (x : ℝ) = (y : ℝ) := congrArg Complex.re equal
    exact_mod_cast xy
  simple := fun i => tentRoute_simple ((arrangement.edgeAt i).real_order hn)
  vertex_contacts := by
    intro i j t ht v _ equal
    let e := arrangement.edgeAt i
    change e.route.eval j t = Edge.axisPoint v at equal
    have x : (e.route.eval j t).re = (v : ℝ) := congrArg Complex.re equal
    have im : (e.route.eval j t).im = 0 := congrArg Complex.im equal
    have within := e.re_mem hn j ht
    have onAxis := (e.height_eq_eval_im hn j ht).symm.trans im
    rw [x] at within onAxis
    obtain ⟨b, eq⟩ := e.end_of_axis hn within onAxis
    refine ⟨b, (e.atEnd_iff_re hn j t b).mpr ?_, ?_⟩
    · exact x.trans (congrArg (fun v : Nat => (v : ℝ)) eq)
    · exact (arrangement.dart_vertex i b).trans eq.symm
  edge_contacts := by
    intro i j ne k l s t hs ht equal
    let e := arrangement.edgeAt i
    let f := arrangement.edgeAt j
    change e.route.eval k s = f.route.eval l t at equal
    have xEq := congrArg Complex.re equal
    have inE := e.re_mem hn k hs
    have inF := f.re_mem hn l ht
    rw [← xEq] at inF
    have heights := (e.height_eq_eval_im hn k hs).symm.trans
      ((congrArg Complex.im equal).trans (f.height_eq_eval_im hn l ht))
    rw [← xEq] at heights
    obtain ⟨b, c, v, x, eb, fc⟩ := Edge.common_end hn (fun eq => ne (arrangement.edgeAt.injective eq)) inE inF heights
    refine ⟨b, c, (e.atEnd_iff_re hn k s b).mpr ?_, (f.atEnd_iff_re hn l t c).mpr ?_, ?_⟩
    · exact x.trans (congrArg (fun v : Nat => (v : ℝ)) eb)
    · exact xEq.symm.trans (x.trans (congrArg (fun v : Nat => (v : ℝ)) fc))
    · rw [arrangement.dart_vertex, arrangement.dart_vertex]
      exact eb.symm.trans fc

/-- The two-page drawing supplies a genus-zero rotation on the same
indexed graph used for the perimeter and equality edges. -/
theorem exists_planar_rotation (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) :
    ∃ rotation : RotationSystem arrangement.graph, rotation.NumericalGenusZero := by
  exact (RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing
    (arrangement.graph_endpoints_declared hn)).mpr ⟨_, arrangement.drawing_isEmbedding hn⟩

/-- The actual clockwise rotation of the polygonal boundary drawing. -/
def drawingRotation (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) : RotationSystem arrangement.graph :=
  (arrangement.drawing_isEmbedding hn).rotation

theorem drawingRotation_planar (arrangement : BoundaryArrangement n) (hn : 2 ≤ n) :
    (arrangement.drawingRotation hn).NumericalGenusZero :=
  (arrangement.drawing_isEmbedding hn).numericalGenusZero
    (arrangement.graph_endpoints_declared hn) (arrangement.drawing_isEmbedding hn).realizes_rotation

/-- The two ends of a regular perimeter edge, indexed in boundary order. -/
def regularDart (arrangement : BoundaryArrangement n) (i : Fin (n - 1)) (b : Bool) :
    Dart arrangement.graph :=
  (arrangement.edgeAt.symm (.inl i), b)

theorem regularDart_vertex (arrangement : BoundaryArrangement n) (i : Fin (n - 1)) (b : Bool) :
    (arrangement.regularDart i b).vertex = if b then i.val + 1 else i.val := by
  simp [regularDart, dart_vertex, Edge.ends]

private theorem regularDart_direction (arrangement : BoundaryArrangement n) (i : Fin (n - 1)) (b : Bool) :
    arrangement.drawing.direction (arrangement.regularDart i b) =
      if b then (Real.pi : Real.Angle) else 0 := by
  have re : (arrangement.drawing.germ (arrangement.regularDart i b)).re =
      if b then -1 / 2 else 1 / 2 := by
    unfold regularDart PolygonalDrawing.germ drawing
    simp [Edge.route, tentRoute_germ_re, Edge.ends]
  have im : (arrangement.drawing.germ (arrangement.regularDart i b)).im = 0 := by
    unfold regularDart PolygonalDrawing.germ drawing
    simp [Edge.route, tentRoute_germ_im, Edge.slope]
  unfold PolygonalDrawing.direction
  cases b
  · have dir := Complex.arg_eq_zero_iff.mpr ⟨show 0 ≤ _ by rw [re]; norm_num, im⟩
    simp [dir]
  · have dir := Complex.arg_eq_pi_iff.mpr ⟨show _ < 0 by rw [re]; norm_num, im⟩
    simp [dir]

private theorem germ_nonneg_after (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    (cut : Nat) (outsideBound : ∀ {a b}, arrangement.outside.chord a b → b.val ≤ cut)
    (d : Dart arrangement.graph) (position : cut < d.vertex) :
    0 ≤ (arrangement.drawing.germ d).im := by
  obtain ⟨i, b⟩ := d
  change 0 ≤ ((arrangement.edgeAt i).route.germ b).im
  have width := sub_pos.mpr ((arrangement.edgeAt i).real_order hn)
  rw [Edge.route, tentRoute_germ_im]
  refine div_nonneg (mul_nonneg ?_ width.le) (by norm_num)
  rw [arrangement.dart_vertex] at position
  rcases e : arrangement.edgeAt i with j | (_ | ⟨⟨above, lo, hi⟩, chord⟩)
  · exact le_rfl
  · exact Nat.cast_nonneg _
  rw [e] at position width
  cases above
  · have bound := outsideBound chord
    have order : lo.val < hi.val := arrangement.outside.ordered chord
    have loBound := order.le.trans bound
    cases b <;> simp only [Edge.ends, Bool.false_eq_true, ↓reduceIte] at position
    · exact (position.not_ge loBound).elim
    · exact (position.not_ge bound).elim
  · exact width.le

/-- After the last lower-page chord, the lower face continues from one
regular perimeter edge to the next. -/
theorem drawing_faceNext_on_exterior (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    {cut : Nat} (outsideBound : ∀ {a b}, arrangement.outside.chord a b → b.val ≤ cut)
    {i j : Fin (n - 1)} (next : i.val + 1 = j.val) (after : cut < j.val) :
    (arrangement.drawingRotation hn).faceNext (arrangement.regularDart i false) =
      arrangement.regularDart j false := by
  let r := arrangement.drawingRotation hn
  let a := arrangement.regularDart j false
  let c := arrangement.regularDart i true
  have atA : a.vertex = j.val := by simp [a, regularDart_vertex]
  have atC : c.vertex = j.val := by simpa [c, regularDart_vertex] using next
  have same := atA.trans atC.symm
  have different : a ≠ c := fun eq => Bool.false_ne_true (congrArg Prod.snd eq)
  have rotate : r.rotate a = c := by
    apply (r.rotate_eq_iff_no_intermediate a c same different).mpr
    intro b atB notA notC interval
    have realized := (arrangement.drawing_isEmbedding hn).realizes_rotation
    have between := (realized.clockwise a b c atB.symm (atB.trans same) notA.symm notC different).mpr interval
    have argA : arrangement.drawing.direction a = 0 := arrangement.regularDart_direction j false
    have argC : arrangement.drawing.direction c = (Real.pi : Real.Angle) := arrangement.regularDart_direction i true
    rw [argA, argC] at between
    have im : 0 ≤ (arrangement.drawing.germ b).im :=
      arrangement.germ_nonneg_after hn cut outsideBound b ((atB.trans atA).symm ▸ after)
    rcases lt_or_eq_of_le im with positive | zero
    · exact ((sbtw_zero_arg_pi_iff (arrangement.drawing.germ b)).mpr positive).not_sbtw between
    · have sameDir : arrangement.drawing.direction b = 0 ∨
          arrangement.drawing.direction b = (Real.pi : Real.Angle) := by
        unfold PolygonalDrawing.direction
        by_cases re : 0 ≤ (arrangement.drawing.germ b).re
        · exact Or.inl (by rw [Complex.arg_eq_zero_iff.mpr ⟨re, zero.symm⟩, Real.Angle.coe_zero])
        · exact Or.inr (by rw [Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge re, zero.symm⟩])
      rcases sameDir with equal | equal <;> rw [equal] at between
      · exact sbtw_irrefl_right between
      · exact sbtw_irrefl_left between
  change r.rotate.symm c = a
  rw [← rotate, Equiv.symm_apply_apply]

/-- The entire perimeter after the last lower-page chord is incident
to the same lower face. -/
theorem drawing_same_face_on_exterior (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    {cut : Nat} (outsideBound : ∀ {a b}, arrangement.outside.chord a b → b.val ≤ cut)
    {i j : Fin (n - 1)} (after : cut ≤ i.val) (ordered : i ≤ j) :
    let r := arrangement.drawingRotation hn
    (Quotient.mk _ (arrangement.regularDart i false) : r.Face) =
      Quotient.mk _ (arrangement.regularDart j false) := by
  let r := arrangement.drawingRotation hn
  let face (k : Fin (n - 1)) : r.Face := Quotient.mk _ (arrangement.regularDart k false)
  have walk (m : Nat) (k : Fin (n - 1)) (eq : k.val = m) (bound : i ≤ k) : face i = face k := by
    induction m using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      by_cases same : i = k
      · rw [same]
      have earlier : i.val < k.val := show i < k from lt_of_le_of_ne bound same
      let prev : Fin (n - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      have next : prev.val + 1 = k.val := by change k.val - 1 + 1 = k.val; omega
      have le : i ≤ prev := by change i.val ≤ k.val - 1; omega
      have smaller : prev.val < m := by change k.val - 1 < m; omega
      have step := arrangement.drawing_faceNext_on_exterior hn outsideBound next (after.trans_lt earlier)
      have faceStep : face k = face prev := by
        change (Quotient.mk _ (arrangement.regularDart k false) : r.Face) =
          Quotient.mk _ (arrangement.regularDart prev false)
        rw [← step]
        exact r.face_eq_next _
      exact (ih prev.val smaller prev rfl le).trans faceStep.symm
  exact walk j.val j rfl ordered

/-- Each listed chord adds one face to the two faces of the perimeter
cycle, even when two chords use the same endpoints on opposite pages. -/
theorem planar_face_count (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    (rotation : RotationSystem arrangement.graph) (planar : rotation.NumericalGenusZero) :
    Nat.card rotation.Face = Fintype.card arrangement.Chord + 2 := by
  let d : Dart arrangement.graph := (arrangement.edgeAt.symm (.inr none), false)
  have euler := (rotation.numericalGenusZero_iff_connected_euler
    (arrangement.graph_endpoints_declared hn) (arrangement.graph_connected hn) d).mp planar
  have vertices : arrangement.graph.vertices.toFinset.card = n := by
    change (List.range n).toFinset.card = n
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have edges : arrangement.graph.edges.length = (n - 1) + (Fintype.card arrangement.Chord + 1) := by
    rw [graph, List.length_ofFn]
    change Fintype.card (Fin (n - 1) ⊕ Option arrangement.Chord) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
  rw [vertices, edges] at euler
  omega

private def pageSign (above : Bool) : ℝ := if above then 1 else -1

variable {arrangement : BoundaryArrangement n}

private def Edge.pageSlope (e : arrangement.Edge) (above : Bool) : ℝ :=
  max 0 (pageSign above * e.slope)

private def Edge.pageHeight (e : arrangement.Edge) (above : Bool) (x : ℝ) : ℝ :=
  e.pageSlope above * max 0 (min (x - e.ends.1) (e.ends.2 - x))

private theorem Edge.pageHeight_nonneg (e : arrangement.Edge) (above : Bool) (x : ℝ) :
    0 ≤ e.pageHeight above x :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

private theorem Edge.pageHeight_pos_iff (e : arrangement.Edge) (above : Bool) (x : ℝ) :
    0 < e.pageHeight above x ↔ 0 < e.pageSlope above ∧ x ∈ Set.Ioo (e.ends.1 : ℝ) e.ends.2 := by
  rw [pageHeight, mul_pos_iff]
  have slope : 0 ≤ e.pageSlope above := le_max_left _ _
  simp only [not_lt_of_ge slope,
    false_and, or_false, lt_max_iff, lt_irrefl, false_or, lt_min_iff, sub_pos, Set.mem_Ioo]

private theorem Edge.continuous_pageHeight (e : arrangement.Edge) (above : Bool) :
    Continuous (e.pageHeight above) := by
  have left : Continuous (fun x : ℝ => x - (e.ends.1 : ℝ)) := continuous_id.sub continuous_const
  have right : Continuous (fun x : ℝ => (e.ends.2 : ℝ) - x) := continuous_const.sub continuous_id
  have clipped : Continuous (fun x : ℝ => max 0 (min (x - (e.ends.1 : ℝ)) ((e.ends.2 : ℝ) - x))) :=
    continuous_const.max (left.min right)
  exact continuous_const.mul clipped

private theorem Edge.pageSlope_width (hn : 2 ≤ n) (e : arrangement.Edge) (above : Bool)
    (positive : 0 < e.pageSlope above) :
    e = .inr none ∧ e.pageSlope above = n ∨
    e.pageSlope above = (e.ends.2 : ℝ) - e.ends.1 := by
  rcases e with i | (_ | ⟨⟨side, a, b⟩, chord⟩)
  · simp [pageSlope, slope] at positive
  · have nPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    cases above
    · simp [pageSlope, pageSign, slope, nPos.le] at positive
    · exact Or.inl ⟨rfl, by simp [pageSlope, pageSign, slope, nPos.le]⟩
  · have width : (0 : ℝ) < (b.val : ℝ) - a.val := sub_pos.mpr (by
      exact_mod_cast (show a.val < b.val from (arrangement.page side).ordered chord))
    have ordered : ¬ b < a := (arrangement.page side).ordered chord |>.le.not_gt
    right
    cases above <;> cases side <;>
      simp [pageSlope, pageSign, slope, ends, width.le, ordered] at positive ⊢

private theorem Edge.pageHeight_lt_of_strictly_nested (hn : 2 ≤ n) {e f : arrangement.Edge}
    (above : Bool) (left : f.ends.1 < e.ends.1) (right : e.ends.2 < f.ends.2)
    {x : ℝ} (hE : 0 < e.pageHeight above x) (hF : 0 < f.pageHeight above x) :
    e.pageHeight above x < f.pageHeight above x := by
  obtain ⟨slopeE, inE⟩ := (e.pageHeight_pos_iff above x).mp hE
  obtain ⟨slopeF, inF⟩ := (f.pageHeight_pos_iff above x).mp hF
  have lo : (f.ends.1 : ℝ) < e.ends.1 := by exact_mod_cast left
  have hi : (e.ends.2 : ℝ) < f.ends.2 := by exact_mod_cast right
  have slope : e.pageSlope above < f.pageSlope above := by
    rcases e.pageSlope_width hn above slopeE with ⟨rfl, _⟩ | eqE
    · simp [ends] at left
    rcases f.pageSlope_width hn above slopeF with ⟨rfl, eqF⟩ | eqF
    · have upper : (↑(n - 1) : ℝ) < n := by exact_mod_cast (show n - 1 < n by omega)
      rw [eqE, eqF]
      change (e.ends.2 : ℝ) < (↑(n - 1) : ℝ) at hi
      linarith [Nat.cast_nonneg (α := ℝ) e.ends.1]
    · rw [eqE, eqF]
      linarith
  simpa only [pageHeight, max_eq_right (Edge.positive_factor inE).le,
    max_eq_right (Edge.positive_factor inF).le] using
    Edge.nested_height_lt lo.le hi.le inE slope slopeF.le

private theorem Edge.pageHeight_lt_of_endpoint_heights (hn : 2 ≤ n) {e f : arrangement.Edge}
    (above : Bool) {a b x : ℝ} (inSpan : x ∈ Set.Icc a b)
    (zeroA : e.pageHeight above a = 0) (zeroB : e.pageHeight above b = 0)
    (posA : 0 < f.pageHeight above a) (posB : 0 < f.pageHeight above b) :
    e.pageHeight above x < f.pageHeight above x := by
  obtain ⟨slopeF, inF₁⟩ := (f.pageHeight_pos_iff above a).mp posA
  have inF₂ := ((f.pageHeight_pos_iff above b).mp posB).2
  have posX := (f.pageHeight_pos_iff above x).mpr
    ⟨slopeF, inF₁.1.trans_le inSpan.1, inSpan.2.trans_lt inF₂.2⟩
  by_cases positive : 0 < e.pageHeight above x
  · obtain ⟨slopeE, inE⟩ := (e.pageHeight_pos_iff above x).mp positive
    have start : a ≤ (e.ends.1 : ℝ) := by
      by_contra! lt
      have : 0 < e.pageHeight above a :=
        (e.pageHeight_pos_iff above a).mpr ⟨slopeE, lt, inSpan.1.trans_lt inE.2⟩
      linarith
    have finish : (e.ends.2 : ℝ) ≤ b := by
      by_contra! lt
      have : 0 < e.pageHeight above b :=
        (e.pageHeight_pos_iff above b).mpr ⟨slopeE, inE.1.trans_le inSpan.2, lt⟩
      linarith
    exact Edge.pageHeight_lt_of_strictly_nested hn above
      (by exact_mod_cast inF₁.1.trans_le start) (by exact_mod_cast finish.trans_lt inF₂.2) positive posX
  · exact (le_of_not_gt positive).trans_lt posX

private def pagePoint (above : Bool) (x y : ℝ) : ℂ := ⟨x, pageSign above * y⟩

private theorem continuous_pagePoint {α : Type*} [TopologicalSpace α] (above : Bool)
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => pagePoint above (f t) (g t)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk (continuous_const.mul hg))

private theorem pagePoint_outside (hn : 2 ≤ n) {above : Bool} {x y : ℝ} (positive : 0 < y)
    (clear : ∀ e : arrangement.Edge, e.pageHeight above x ≠ y) :
    pagePoint above x y ∉ arrangement.drawing.support := by
  intro hit
  have signed : pageSign above * (pagePoint above x y).im = y := by cases above <;> simp [pagePoint, pageSign]
  rcases hit with vertex | edge
  · obtain ⟨v, _, eq⟩ := vertex
    change Edge.axisPoint v = _ at eq
    rw [← eq] at signed
    simp [Edge.axisPoint] at signed
    exact positive.ne' signed.symm
  · obtain ⟨i, hit⟩ := Set.mem_iUnion.mp edge
    let e := arrangement.edgeAt i
    change pagePoint above x y ∈ e.route.support at hit
    obtain ⟨j, t, ht, eq⟩ := (e.route.mem_support_iff _).mp hit
    have re : (e.route.eval j t).re = x := congrArg Complex.re eq
    have within := e.re_mem hn j ht
    rw [re] at within
    have factor : 0 ≤ min (x - (e.ends.1 : ℝ)) ((e.ends.2 : ℝ) - x) :=
      le_min (sub_nonneg.mpr within.1) (sub_nonneg.mpr within.2)
    have height := e.height_eq_eval_im hn j ht
    rw [eq] at height
    change (pagePoint above x y).im = e.height x at height
    apply clear e
    rw [Edge.pageHeight, max_eq_right factor, Edge.pageSlope, max_mul_of_nonneg _ _ factor,
      zero_mul, mul_assoc]
    change max 0 (pageSign above * e.height x) = y
    rw [← height, signed, max_eq_right positive.le]

private theorem exists_page_height_bounds (hn : 2 ≤ n) (above : Bool) {a b : ℝ}
    (same : ∀ e : arrangement.Edge, 0 < e.pageHeight above a ↔ 0 < e.pageHeight above b) :
    ∃ lo hi : ℝ → ℝ, Continuous lo ∧ Continuous hi ∧ lo a = 0 ∧ lo b = 0 ∧
      ∀ x ∈ Set.Icc a b, 0 ≤ lo x ∧ lo x < hi x ∧
        ∀ e : arrangement.Edge, e.pageHeight above x ≤ lo x ∨ hi x ≤ e.pageHeight above x := by
  classical
  let candidates : Finset (Option arrangement.Edge) := Finset.univ
  have someCandidate : candidates.Nonempty := ⟨none, Finset.mem_univ _⟩
  let lower (e : Option arrangement.Edge) (x : ℝ) : ℝ :=
    match e with
    | none => 0
    | some e => if 0 < e.pageHeight above a then 0 else e.pageHeight above x
  let lo (x : ℝ) := candidates.sup' someCandidate (fun e => lower e x)
  let upper (e : Option arrangement.Edge) (x : ℝ) : ℝ :=
    match e with
    | none => lo x + 1
    | some e => if 0 < e.pageHeight above a then e.pageHeight above x else lo x + 1
  let hi (x : ℝ) := candidates.inf' someCandidate (fun e => upper e x)
  have loContinuous : Continuous lo := by
    apply Continuous.finset_sup'_apply
    intro e _
    rcases e with _ | e
    · exact continuous_const
    · change Continuous (fun x => if 0 < e.pageHeight above a then 0 else e.pageHeight above x)
      split
      · exact continuous_const
      · exact e.continuous_pageHeight above
  have hiContinuous : Continuous hi := by
    apply Continuous.finset_inf'_apply
    intro e _
    rcases e with _ | e
    · exact loContinuous.add continuous_const
    · change Continuous (fun x => if 0 < e.pageHeight above a then e.pageHeight above x else lo x + 1)
      split
      · exact e.continuous_pageHeight above
      · exact loContinuous.add continuous_const
  have nonneg (x : ℝ) : 0 ≤ lo x := Finset.le_sup' (f := fun e => lower e x) (Finset.mem_univ none)
  have zeroAt {x : ℝ} (point : ∀ e : arrangement.Edge, 0 < e.pageHeight above x → 0 < e.pageHeight above a) :
      lo x = 0 := by
    apply le_antisymm _ (nonneg x)
    apply Finset.sup'_le
    intro e _
    rcases e with _ | e
    · exact le_rfl
    · by_cases positive : 0 < e.pageHeight above a
      · simp [lower, positive]
      · simpa [lower, positive] using (le_of_not_gt (fun gt => positive (point e gt)) :
          e.pageHeight above x ≤ 0)
  refine ⟨lo, hi, loContinuous, hiContinuous, zeroAt (fun _ => id), zeroAt (fun e => (same e).mpr), ?_⟩
  intro x span
  refine ⟨nonneg x, ?_, ?_⟩
  · apply (Finset.lt_inf'_iff someCandidate).mpr
    intro e _
    rcases e with _ | f
    · change lo x < lo x + 1
      linarith
    · by_cases posA : 0 < f.pageHeight above a
      · change lo x < (if 0 < f.pageHeight above a then f.pageHeight above x else lo x + 1)
        rw [ite_eq_left posA]
        apply (Finset.sup'_lt_iff someCandidate).mpr
        intro e _
        have posB := (same f).mp posA
        have positive : 0 < f.pageHeight above x := by
          have ha := (f.pageHeight_pos_iff above a).mp posA
          have hb := (f.pageHeight_pos_iff above b).mp posB
          exact (f.pageHeight_pos_iff above x).mpr ⟨ha.1, ha.2.1.trans_le span.1, span.2.trans_lt hb.2.2⟩
        rcases e with _ | e
        · exact positive
        · by_cases cover : 0 < e.pageHeight above a
          · simpa [lower, cover] using positive
          · have zeroA := le_antisymm (le_of_not_gt cover) (e.pageHeight_nonneg above a)
            have zeroB := le_antisymm (le_of_not_gt (fun hit => cover ((same e).mpr hit)))
              (e.pageHeight_nonneg above b)
            simpa [lower, cover] using Edge.pageHeight_lt_of_endpoint_heights hn above span zeroA zeroB posA posB
      · change lo x < (if 0 < f.pageHeight above a then f.pageHeight above x else lo x + 1)
        rw [ite_eq_right posA]
        linarith
  · intro e
    by_cases cover : 0 < e.pageHeight above a
    · right
      have le : hi x ≤ upper (some e) x := Finset.inf'_le (fun a => upper a x) (Finset.mem_univ (some e))
      simpa [upper, cover] using le
    · left
      have le : lower (some e) x ≤ lo x := Finset.le_sup' (fun a => lower a x) (Finset.mem_univ (some e))
      simpa [lower, cover] using le

private theorem exists_page_component (hn : 2 ≤ n) (above : Bool) {a b : ℝ} (ordered : a ≤ b)
    (same : ∀ e : arrangement.Edge, 0 < e.pageHeight above a ↔ 0 < e.pageHeight above b) :
    ∃ (component : Set ℂ) (height : ℝ → ℝ), ∀ x, x = a ∨ x = b → 0 < height x ∧
      ∀ y ∈ Set.Ioo 0 (height x), pagePoint above x y ∉ arrangement.drawing.support ∧
        connectedComponentIn arrangement.drawing.supportᶜ (pagePoint above x y) = component := by
  obtain ⟨lo, hi, loContinuous, hiContinuous, zeroA, zeroB, bounds⟩ :=
    exists_page_height_bounds hn above same
  let middle (x : ℝ) := (lo x + hi x) / 2
  let path (x : ℝ) := pagePoint above x (middle x)
  have avoid {x y : ℝ} (span : x ∈ Set.Icc a b) (aboveLo : lo x < y) (belowHi : y < hi x) :
      pagePoint above x y ∉ arrangement.drawing.support := by
    obtain ⟨nonneg, _, separated⟩ := bounds x span
    apply pagePoint_outside hn (nonneg.trans_lt aboveLo)
    exact fun e => (separated e).elim (fun lower => (lower.trans_lt aboveLo).ne)
      (fun upper => (belowHi.trans_le upper).ne')
  have pathContinuous : Continuous path :=
    continuous_pagePoint above continuous_id ((loContinuous.add hiContinuous).div_const 2)
  have middleBounds {x : ℝ} (span : x ∈ Set.Icc a b) : lo x < middle x ∧ middle x < hi x := by
    have less := (bounds x span).2.1
    unfold middle
    constructor <;> linarith
  have pathOutside : path '' Set.Icc a b ⊆ arrangement.drawing.supportᶜ := by
    rintro _ ⟨x, span, rfl⟩
    exact avoid span (middleBounds span).1 (middleBounds span).2
  let component := connectedComponentIn arrangement.drawing.supportᶜ (path a)
  have pathComponent {x : ℝ} (span : x ∈ Set.Icc a b) :
      connectedComponentIn arrangement.drawing.supportᶜ (path x) = component :=
    (connectedComponentIn_eq ((isPreconnected_Icc.image path pathContinuous.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem path ⟨le_rfl, ordered⟩) pathOutside (Set.mem_image_of_mem path span))).symm
  refine ⟨component, hi, ?_⟩
  intro x endpoint
  have span : x ∈ Set.Icc a b := endpoint.elim
    (fun eq => eq.symm ▸ ⟨le_rfl, ordered⟩) (fun eq => eq.symm ▸ ⟨ordered, le_rfl⟩)
  have zero : lo x = 0 := endpoint.elim (fun eq => eq ▸ zeroA) (fun eq => eq ▸ zeroB)
  have yBounds : middle x ∈ Set.Ioo (0 : ℝ) (hi x) :=
    ⟨zero ▸ (middleBounds span).1, (middleBounds span).2⟩
  have verticalOutside : pagePoint above x '' Set.Ioo 0 (hi x) ⊆ arrangement.drawing.supportᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact avoid span (zero.symm ▸ hy.1) hy.2
  have verticalContinuous : Continuous (pagePoint above x) :=
    continuous_pagePoint above continuous_const continuous_id
  refine ⟨yBounds.1.trans yBounds.2, fun y hy => ⟨verticalOutside (Set.mem_image_of_mem _ hy), ?_⟩⟩
  have joined := (isPreconnected_Ioo.image _ verticalContinuous.continuousOn).subset_connectedComponentIn
    (Set.mem_image_of_mem _ yBounds) verticalOutside (Set.mem_image_of_mem _ hy)
  exact (connectedComponentIn_eq joined).symm.trans (pathComponent span)

private def slotPoint (i : Fin (n - 1)) : ℝ := i.val + 1 / 4

private theorem slotPoint_mem_interval (i : Fin (n - 1)) (lo hi : Nat) :
    slotPoint i ∈ Set.Ioo (lo : ℝ) hi ↔ lo ≤ i.val ∧ i.val < hi := by
  constructor
  · intro span
    constructor
    · by_contra! before
      have cast : (↑(i.val + 1) : ℝ) ≤ lo := by exact_mod_cast before
      push_cast at cast
      unfold slotPoint at span
      linarith [span.1]
    · by_contra! after
      have cast : (hi : ℝ) ≤ i.val := by exact_mod_cast after
      unfold slotPoint at span
      linarith [span.2]
  · rintro ⟨before, after⟩
    have loCast : (lo : ℝ) ≤ i.val := by exact_mod_cast before
    have hiCast : (↑(i.val + 1) : ℝ) ≤ hi := by exact_mod_cast after
    push_cast at hiCast
    unfold slotPoint
    exact ⟨by linarith, by linarith⟩

private theorem page_heights_agree {above : Bool} {i j : Fin (n - 1)}
    (same : ∀ {a b : Fin n}, (arrangement.page above).chord a b →
      (a.val ≤ i.val ∧ i.val < b.val ↔ a.val ≤ j.val ∧ j.val < b.val)) :
    ∀ e : arrangement.Edge, 0 < e.pageHeight above (slotPoint i) ↔ 0 < e.pageHeight above (slotPoint j) := by
  intro e
  rw [e.pageHeight_pos_iff, e.pageHeight_pos_iff, slotPoint_mem_interval, slotPoint_mem_interval]
  rcases e with k | (_ | ⟨⟨side, a, b⟩, chord⟩)
  · simp [Edge.pageSlope, Edge.slope]
  · simp [Edge.ends, i.isLt, j.isLt]
  · by_cases eq : side = above
    · subst side
      exact and_congr_right (fun _ => same chord)
    · have width : (0 : ℝ) < (b.val : ℝ) - a.val := sub_pos.mpr (by
        exact_mod_cast (show a.val < b.val from (arrangement.page side).ordered chord))
      have swapped : ¬ b < a := (arrangement.page side).ordered chord |>.le.not_gt
      cases side <;> cases above <;> simp [Edge.pageSlope, pageSign, Edge.slope, swapped] at eq ⊢

private theorem regular_page_component (i : Fin (n - 1)) (above : Bool) {component face : Set ℂ}
    {height : ℝ} (positive : 0 < height)
    (access : ∀ y ∈ Set.Ioo 0 height, pagePoint above (slotPoint i) y ∉ arrangement.drawing.support ∧
      connectedComponentIn arrangement.drawing.supportᶜ (pagePoint above (slotPoint i) y) = component)
    (incident : arrangement.drawing.IsSegmentSideComponent
      ⟨(arrangement.regularDart i above).1, 0⟩ (pageSign above) face) : component = face := by
  let D := arrangement.drawing
  let k : D.SegmentIndex := ⟨(arrangement.regularDart i above).1, 0⟩
  have route : D.route k.edge = tentRoute i.val (↑(i.val + 1) : ℝ) 0 := by
    change (arrangement.edgeAt (arrangement.edgeAt.symm (.inl i))).route = _
    rw [Equiv.apply_symm_apply]
    rfl
  have start : D.segmentStart k = ((i.val : ℝ) : ℂ) := by
    change (D.route k.edge).point 0 = _
    rw [route]
    rfl
  have finish : D.segmentFinish k = (((i.val : ℝ) + 1 / 2 : ℝ) : ℂ) := by
    change (D.route k.edge).point 1 = _
    rw [route]
    apply Complex.ext
    · change ((i.val : ℝ) + ↑(i.val + 1)) / 2 = i.val + 1 / 2
      push_cast
      ring
    · change 0 * _ / 2 = 0
      ring
  have center : (D.route k.edge).eval k.segment (1 / 2) = pagePoint above (slotPoint i) 0 := by
    change AffineMap.lineMap (D.segmentStart k) (D.segmentFinish k) (1 / 2 : ℝ) = _
    rw [start, finish]
    apply Complex.ext
    · simp [AffineMap.lineMap_apply_module, Complex.real_smul, pagePoint, slotPoint]
      ring
    · simp [AffineMap.lineMap_apply_module, Complex.real_smul, pagePoint]
  obtain ⟨radius, radiusPos, meet⟩ := incident.2 (1 / 2) (by constructor <;> norm_num)
  let y := min radius height / 2
  have yPos : 0 < y := div_pos (lt_min radiusPos positive) (by norm_num)
  have yLt : y < height := (half_lt_self (lt_min radiusPos positive)).trans_le (min_le_right _ _)
  have nearby : pagePoint above (slotPoint i) y ∈ Metric.ball ((D.route k.edge).eval k.segment (1 / 2)) radius := by
    rw [center, Metric.mem_ball, Complex.dist_of_re_eq (show (pagePoint above (slotPoint i) y).re =
      (pagePoint above (slotPoint i) 0).re from rfl)]
    have absSign : |pageSign above| = 1 := by cases above <;> norm_num [pageSign]
    simpa [pagePoint, Real.dist_eq, abs_mul, absSign, abs_of_pos yPos] using
      (half_lt_self (lt_min radiusPos positive)).trans_le (min_le_left radius height)
  have selected : 0 < D.segmentSide k (pagePoint above (slotPoint i) y) * pageSign above := by
    have delta : D.segmentFinish k - D.segmentStart k = ((1 / 2 : ℝ) : ℂ) := by
      rw [finish, start, ← Complex.ofReal_sub]
      congr 1
      ring
    rw [PolygonalDrawing.segmentSide, delta, Complex.div_ofReal_im, Complex.sub_im, start, Complex.ofReal_im]
    change 0 < (pageSign above * y - 0) / (1 / 2 : ℝ) * pageSign above
    cases above <;> simp [pageSign] <;> linarith
  obtain ⟨outside, touches⟩ := access y ⟨yPos, yLt⟩
  exact touches.symm.trans (meet _ ⟨nearby, outside⟩ selected)

/-- Two perimeter darts on the same page share a face if the page
chords spanning one slot are exactly the chords spanning the other. -/
theorem regularDarts_same_face_of_chords (arrangement : BoundaryArrangement n) (hn : 2 ≤ n)
    {above : Bool} {i j : Fin (n - 1)}
    (same : ∀ {a b : Fin n}, (arrangement.page above).chord a b →
      (a.val ≤ i.val ∧ i.val < b.val ↔ a.val ≤ j.val ∧ j.val < b.val)) :
    (arrangement.drawingRotation hn).faceNext.SameCycle
      (arrangement.regularDart i above) (arrangement.regularDart j above) := by
  let a := arrangement.regularDart i above
  let b := arrangement.regularDart j above
  obtain ⟨comp, side, sameFace⟩ := (arrangement.drawing_isEmbedding hn).exists_dart_components_sameFace_iff
    (arrangement.drawing_isEmbedding hn).realizes_rotation (arrangement.graph_endpoints_declared hn)
  have connected := arrangement.graph_connected hn a.vertex
    (RotationSystem.vertex_mem (arrangement.graph_endpoints_declared hn) a) b.vertex
    (RotationSystem.vertex_mem (arrangement.graph_endpoints_declared hn) b)
  apply (sameFace a b connected).mp
  have order {u v : Fin (n - 1)} (le : u ≤ v) : slotPoint u ≤ slotPoint v := by
    have val : (u.val : ℝ) ≤ v.val := by exact_mod_cast (show u.val ≤ v.val from le)
    unfold slotPoint
    linarith
  have agree := page_heights_agree same
  have fromComponent {u v : Fin (n - 1)} (le : u ≤ v)
      (pairs : ∀ e : arrangement.Edge, 0 < e.pageHeight above (slotPoint u) ↔ 0 < e.pageHeight above (slotPoint v)) :
      comp (arrangement.regularDart u above) = comp (arrangement.regularDart v above) := by
    obtain ⟨region, height, access⟩ := exists_page_component hn above (order le) pairs
    obtain ⟨positiveU, rightsU⟩ := access _ (Or.inl rfl)
    obtain ⟨positiveV, rightsV⟩ := access _ (Or.inr rfl)
    exact (regular_page_component u above positiveU rightsU (side _ 0)).symm.trans
      (regular_page_component v above positiveV rightsV (side _ 0))
  rcases le_total i j with ij | ji
  · exact fromComponent ij agree
  · exact (fromComponent ji (fun e => (agree e).symm)).symm

end BoundaryArrangement

end
end MapFolding.GluingCandidate.AcceptedGap
