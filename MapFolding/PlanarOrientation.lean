import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentEuler
import Mathlib.Data.Fintype.EquivFin

/-! In a rotation system, each corner contributes to an orientation
change around either its vertex or its face. Euler's formula then
forces monochromatic vertices or coherently directed faces. -/

namespace MapFolding.PlanarOrientation

open Equiv Cslib.Complexity Graph Graph.RotationCertificate

section Fibers

variable {α β : Type*}

/-- All elements of a fiber carry the same sign. -/
def Monochromatic (fiber : α → β) (sign : α → Bool) (b : β) : Prop :=
  ∃ c, ∀ x, fiber x = b → sign x = c

private theorem not_monochromatic_iff (fiber : α → β) (sign : α → Bool) (b : β) :
    ¬ Monochromatic fiber sign b ↔ ∀ c : Bool, ∃ x, fiber x = b ∧ sign x = c := by
  classical
  constructor
  · intro nonmono side
    by_contra! missing
    exact nonmono ⟨!side, fun x hx => by
      have different := missing x hx
      cases side <;> cases h : sign x <;> simp_all⟩
  · rintro both ⟨side, all⟩
    obtain ⟨x, hx, color⟩ := both (!side)
    have eq := (all x hx).symm.trans color
    cases side <;> contradiction

/-- An orientation switch at the step from a point to its successor
in a cyclic order. -/
abbrev Switch (rotate : Perm α) (sign : α → Bool) :=
  {x : α // sign x ≠ sign (rotate x)}

private theorem switch_before_color {p : Perm α} {sign : α → Bool} {x : α} {color : Bool}
    (first : sign x = color) (length : Nat) (last : sign ((p ^ length) x) = !color) :
    ∃ i : Nat, sign ((p ^ i) x) = color ∧ sign (p ((p ^ i) x)) = !color := by
  induction length with
  | zero =>
    have eq : color = !color := first.symm.trans (by simpa using last)
    cases color <;> contradiction
  | succ n ih =>
    by_cases atPrevious : sign ((p ^ n) x) = color
    · refine ⟨n, atPrevious, ?_⟩
      simpa only [pow_succ', Equiv.Perm.mul_apply] using last
    · apply ih
      cases color <;> cases h : sign ((p ^ n) x) <;> simp_all

private theorem exists_switch_of_nonmonochromatic [Finite α] {p : Perm α} {fiber : α → β}
    {sign : α → Bool} (cycles : ∀ x y, p.SameCycle x y ↔ fiber x = fiber y)
    {b : β} (nonmono : ¬ Monochromatic fiber sign b) (color : Bool) :
    ∃ x : Switch p sign, fiber x.val = b ∧ sign x.val = color := by
  obtain ⟨start, hs, first⟩ := (not_monochromatic_iff fiber sign b).mp nonmono color
  obtain ⟨finish, hf, last⟩ := (not_monochromatic_iff fiber sign b).mp nonmono (!color)
  obtain ⟨n, walk⟩ := ((cycles _ _).mpr (hs.trans hf.symm)).exists_nat_pow_eq
  obtain ⟨i, before, after⟩ := switch_before_color first n (by rw [walk, last])
  let x := (p ^ i) start
  have different : sign x ≠ sign (p x) := by
    change sign ((p ^ i) start) ≠ _
    rw [before, after]
    cases color <;> decide
  have inFiber := (cycles x start).mp (Perm.SameCycle.rfl.pow_left (n := i))
  exact ⟨⟨x, different⟩, inFiber.trans hs, before⟩

/-- A fiber containing both signs contributes at least two switches,
one of each direction. -/
theorem two_mul_nonmonochromatic_le_switches [Finite α] [Finite β] (p : Perm α)
    (fiber : α → β) (sign : α → Bool) (cycles : ∀ x y, p.SameCycle x y ↔ fiber x = fiber y) :
    2 * Nat.card {b // ¬ Monochromatic fiber sign b} ≤ Nat.card (Switch p sign) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let witness (b : {b // ¬ Monochromatic fiber sign b}) (color : Bool) :=
    exists_switch_of_nonmonochromatic cycles b.property color
  let pick : {b // ¬ Monochromatic fiber sign b} × Bool → Switch p sign :=
    fun z => (witness z.1 z.2).choose
  have fiber_eq (z) : fiber (pick z).val = z.1.val := (witness z.1 z.2).choose_spec.1
  have sign_eq (z) : sign (pick z).val = z.2 := (witness z.1 z.2).choose_spec.2
  have injective : Function.Injective pick := by
    intro u v same
    exact Prod.ext (Subtype.ext ((fiber_eq u).symm.trans (same ▸ fiber_eq v)))
      ((sign_eq u).symm.trans (same ▸ sign_eq v))
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_comm] using
    Fintype.card_le_of_injective pick injective

private theorem card_fiber_partition [Finite β] (p : β → Prop) :
    Nat.card {b // p b} + Nat.card {b // ¬ p b} = Nat.card β := by
  classical
  simpa only [Nat.card_sum] using Nat.card_congr (Equiv.sumCompl p)

end Fibers

section Rotation

variable {G : Graph} (r : RotationSystem G) (sign : Dart G → Bool)

abbrev Vertex (G : Graph) := {v // v ∈ G.vertices}

def vertexOf (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : Dart G) : Vertex G :=
  ⟨d.vertex, RotationSystem.vertex_mem declared d⟩

def faceOf (d : Dart G) : r.Face := Quotient.mk _ d

/-- A face is coherent when its boundary walk follows the orientation
throughout, in one of the two traversal directions. -/
abbrev CoherentFace (f : r.Face) : Prop := Monochromatic (faceOf r) sign f

theorem switches_at_vertices_and_faces (opposite : ∀ d, sign d.reverse = !(sign d)) :
    Nat.card (Switch r.rotate sign) + Nat.card (Switch r.faceNext sign) = 2 * G.edges.length := by
  classical
  let corner := r.rotate.trans (Dart.reversal G)
  have faceStep (d : Dart G) : r.faceNext (corner d) = d := by
    change r.rotate.symm ((r.rotate d).reverse.reverse) = d
    rw [Dart.reverse_reverse, Equiv.symm_apply_apply]
  have signs (d : Dart G) : sign (corner d) = !(sign (r.rotate d)) := opposite (r.rotate d)
  have matched (d : Dart G) : ¬(sign d ≠ sign (r.rotate d)) ↔
      sign (corner d) ≠ sign (r.faceNext (corner d)) := by
    rw [faceStep, signs]
    cases sign d <;> cases sign (r.rotate d) <;> decide
  have equal : Nat.card {d : Dart G // ¬(sign d ≠ sign (r.rotate d))} = Nat.card (Switch r.faceNext sign) :=
    Nat.card_congr (corner.subtypeEquiv matched)
  rw [← equal, card_fiber_partition]
  rw [Nat.card_eq_fintype_card, Dart.card]

/-- For a connected genus-zero rotation, the counts of monochromatic
vertices and coherently directed faces sum to at least two. -/
theorem two_le_monochromatic_vertices_add_coherent_faces
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (connected : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, SameComponent G u v)
    (planar : r.NumericalGenusZero) (d : Dart G) (opposite : ∀ a, sign a.reverse = !(sign a)) :
    2 ≤ Nat.card {v : Vertex G // Monochromatic (vertexOf declared) sign v} +
      Nat.card {f : r.Face // CoherentFace r sign f} := by
  classical
  have vertexCycles (x y : Dart G) : r.rotate.SameCycle x y ↔ vertexOf declared x = vertexOf declared y :=
    (r.sameCycle_iff x y).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have faceCycles (x y : Dart G) : r.faceNext.SameCycle x y ↔ faceOf r x = faceOf r y :=
    ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  have atVertices := two_mul_nonmonochromatic_le_switches r.rotate (vertexOf declared) sign vertexCycles
  have atFaces := two_mul_nonmonochromatic_le_switches r.faceNext (faceOf r) sign faceCycles
  change 2 * Nat.card {f : r.Face // ¬ CoherentFace r sign f} ≤ Nat.card (Switch r.faceNext sign) at atFaces
  have switchCount := switches_at_vertices_and_faces r sign opposite
  have euler := (r.numericalGenusZero_iff_connected_euler declared connected d).mp planar
  have vertexCount : Nat.card (Vertex G) = G.vertices.toFinset.card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have vPartition := card_fiber_partition (Monochromatic (vertexOf declared) sign)
  have fPartition := card_fiber_partition (CoherentFace r sign)
  rw [vertexCount] at vPartition
  omega

theorem exists_two_coherent_faces
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (connected : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, SameComponent G u v)
    (planar : r.NumericalGenusZero) (d : Dart G) (opposite : ∀ a, sign a.reverse = !(sign a))
    (mixed : ∀ v : Vertex G, ¬ Monochromatic (vertexOf declared) sign v) :
    ∃ f g : r.Face, CoherentFace r sign f ∧ CoherentFace r sign g ∧ f ≠ g := by
  classical
  have none : Nat.card {v : Vertex G // Monochromatic (vertexOf declared) sign v} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun u => mixed u.val u.property⟩)
  have lower := two_le_monochromatic_vertices_add_coherent_faces r sign declared connected planar d opposite
  rw [none, zero_add] at lower
  let _ := Fintype.ofFinite {f : r.Face // CoherentFace r sign f}
  have enough : 1 < Fintype.card {f : r.Face // CoherentFace r sign f} := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨f, g, different⟩ := Fintype.one_lt_card_iff.mp enough
  exact ⟨f.val, g.val, f.property, g.property, fun eq => different (Subtype.ext eq)⟩

/-- The coherent-face conclusion applies to each nonempty component
whose vertices all have both signs. -/
theorem exists_two_coherent_faces_of_mixed_vertices
    (declared : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (planar : r.NumericalGenusZero) (d : Dart G) (opposite : ∀ a, sign a.reverse = !(sign a))
    (mixed : ∀ v : Vertex G, ¬ Monochromatic (vertexOf declared) sign v) :
    ∃ f g : r.Face, CoherentFace r sign f ∧ CoherentFace r sign g ∧ f ≠ g := by
  classical
  let root := d.vertex
  let K := G.componentGraph root
  let s := r.component root declared
  let e := G.componentDartEquiv root declared
  let lift (a : Dart K) := (e a).val
  have injective : Function.Injective lift := fun _ _ eq => e.injective (Subtype.ext eq)
  have declaredK := G.componentGraph_endpoints_declared root declared
  have connected (u : Nat) (hu : u ∈ K.vertices) (v : Nat) (hv : v ∈ K.vertices) : SameComponent K u v :=
    ⟨hu, hv, G.componentGraph_preconnected root declared ⟨u, hu⟩ ⟨v, hv⟩⟩
  have mixedK (v : Vertex K) : ¬ Monochromatic (vertexOf declaredK) (fun a => sign (lift a)) v := by
    have member : SameComponent G root v.val :=
      (Finset.mem_filter.mp ((G.mem_componentGraph_vertices root v.val).mp v.property)).2
    apply (not_monochromatic_iff _ _ _).mpr
    intro c
    obtain ⟨a, hv, signA⟩ := (not_monochromatic_iff _ _ _).mp (mixed ⟨v.val, member.2.1⟩) c
    have value : a.vertex = v.val := congrArg Subtype.val hv
    let q := e.symm ⟨a, value.symm ▸ member⟩
    have original : lift q = a := congrArg Subtype.val (e.apply_symm_apply _)
    have vertex := G.vertex_componentDartEquiv root declared q
    change (lift q).vertex = q.vertex at vertex
    rw [original] at vertex
    exact ⟨q, Subtype.ext (vertex.symm.trans value), (congrArg sign original).trans signA⟩
  have step (a : Dart K) : lift (s.faceNext a) = r.faceNext (lift a) := r.componentDartEquiv_faceNext root declared a
  have walk (a : Dart K) (n : Nat) : lift ((s.faceNext ^ n) a) = (r.faceNext ^ n) (lift a) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Perm.mul_apply, step, ih]
  have faceEq (a b : Dart K) : faceOf s a = faceOf s b ↔ faceOf r (lift a) = faceOf r (lift b) := by
    constructor
    · intro same
      obtain ⟨n, eq⟩ := (Quotient.exact same : s.faceNext.SameCycle a b).exists_nat_pow_eq
      exact Quotient.sound ⟨(n : ℤ), by rw [zpow_natCast, ← walk, eq]⟩
    · intro same
      obtain ⟨n, eq⟩ := (Quotient.exact same : r.faceNext.SameCycle (lift a) (lift b)).exists_nat_pow_eq
      exact Quotient.sound ⟨(n : ℤ), by rw [zpow_natCast]; exact injective ((walk a n).trans eq)⟩
  let rootDart := e.symm ⟨d, SameComponent.refl (RotationSystem.vertex_mem declared d)⟩
  obtain ⟨f, g, first, last, distinct⟩ := exists_two_coherent_faces s (fun a => sign (lift a)) declaredK
    connected (r.numericalGenusZero_component declared planar root) rootDart
    (fun a => (congrArg sign (G.componentDartEquiv_reverse root declared a)).trans (opposite (lift a))) mixedK
  obtain ⟨a, rfl⟩ := Quotient.exists_rep f
  obtain ⟨b, rfl⟩ := Quotient.exists_rep g
  have extend (a : Dart K) (coherent : CoherentFace s (fun a => sign (lift a)) (faceOf s a)) :
      CoherentFace r sign (faceOf r (lift a)) := by
    obtain ⟨c, follows⟩ := coherent
    refine ⟨c, fun w same => ?_⟩
    have inComp := (e a).property.trans (r.sameComponent_of_sameFace declared (Quotient.exact same.symm))
    let w' := e.symm ⟨w, inComp⟩
    have original : lift w' = w := congrArg Subtype.val (e.apply_symm_apply _)
    have localFace : faceOf s w' = faceOf s a := (faceEq _ _).mpr (by rwa [original])
    exact (congrArg sign original).symm.trans (follows w' localFace)
  exact ⟨_, _, extend a first, extend b last, fun eq => distinct ((faceEq a b).mpr eq)⟩

end Rotation
end MapFolding.PlanarOrientation
