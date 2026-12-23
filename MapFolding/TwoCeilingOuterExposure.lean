import MapFolding.TwoCeilingShortcuts

/-! Shortcut compatibility exposes the common walls if the exterior
private gaps lie inside the upper ceiling. -/

namespace MapFolding.RayDiagram.TurnShortcutWords

open ComponentAssembly GluingCandidate TunnelInsertion StackAssembly

variable {w short : List Junction} (words : TurnShortcutWords w short)

private theorem avoid_wall_of_nonalternation {x y a b : Nat}
    (outside : (a < x ∧ a < y) ∨ (x < a ∧ y < a))
    (clear : ¬ Alternates x y a b) : ¬ TunnelWallOrder.BetweenWalls x y b := by
  unfold Alternates TunnelWallOrder.BetweenWalls at *
  by_cases xy : x ≤ y <;> by_cases ab : a ≤ b <;>
    simp only [Nat.min_def, Nat.max_def, xy, ab, ↓reduceIte] at clear <;> omega

/-- When the shortcut links clear the retained exterior links and the
upper common tunnel surrounds the exterior private gaps, both common
tunnels are exposed on the shortcut page. -/
theorem exposes_ports_of_inside_outer {first : Bool} (long : 1 < words.excursion.length)
    (out : PartialWallOrder first w.get words.exteriorColumns)
    (clear : words.ClearsPortLinks out) {outer : Gap w}
    (common : outer = words.leftPort ∨ outer = words.rightPort)
    (inside : ∀ p ∈ words.exteriorColumns, p ≠ words.leftPort → p ≠ words.rightPort →
      InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord outer)) :
    ∀ p : Wall w.length, p.2 = words.leftPort ∨ p.2 = words.rightPort →
      out.Exposed (words.leftPort.val % 2) p := by
  have ordered (p : Gap w) (b : Bool) (mem : p ∈ words.exteriorColumns)
      (pl : p ≠ words.leftPort) (pr : p ≠ words.rightPort) :
      out.coord (false, outer) < out.coord (b, p) ∧ out.coord (b, p) < out.coord (true, outer) := by
    have nested := inside p mem pl pr
    have span := out.ordered p mem
    change out.coord (false, outer) < out.coord (false, p) ∧
      out.coord (true, p) < out.coord (true, outer) at nested
    cases b
    · exact ⟨nested.1, span.trans nested.2⟩
    · exact ⟨nested.1.trans span, nested.2⟩
  rintro ⟨portTag, p⟩ which j retained page tag
  have outside := words.retainedCut_outside long retained
  have odd := words.oddLength
  change j.val % 2 = words.before.length % 2 at page
  have jl : j.castSucc ≠ words.leftPort := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val = words.before.length at val
    change j.val < words.before.length ∨ words.before.length + words.excursion.length ≤ j.val at outside
    omega
  have jr : j.castSucc ≠ words.rightPort := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val = words.before.length + words.excursion.length at val
    omega
  have kl : j.succ ≠ words.leftPort := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val + 1 = words.before.length at val
    omega
  have kr : j.succ ≠ words.rightPort := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val + 1 = words.before.length + words.excursion.length at val
    change j.val < words.before.length ∨ words.before.length + words.excursion.length ≤ j.val at outside
    omega
  let edge := link w.get j tag
  have left := ordered j.castSucc tag retained.1 jl jr
  have right := ordered j.succ (tag ^^ (w.get j).switchWalls) retained.2 kl kr
  have outerWall : (out.coord (portTag, outer) < out.coord edge.1 ∧
        out.coord (portTag, outer) < out.coord edge.2) ∨
      (out.coord edge.1 < out.coord (portTag, outer) ∧
        out.coord edge.2 < out.coord (portTag, outer)) := by
    cases portTag
    · exact Or.inl ⟨left.1, right.1⟩
    · exact Or.inr ⟨left.2, right.2⟩
  change ¬ TunnelWallOrder.BetweenWalls (out.coord edge.1) (out.coord edge.2) (out.coord (portTag, p))
  by_cases same : p = outer
  · rw [same]
    unfold TunnelWallOrder.BetweenWalls
    rcases outerWall with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have clean := clear j retained page tag portTag
    change ¬ Alternates (out.coord edge.1) (out.coord edge.2)
      (out.coord (portTag, words.leftPort)) (out.coord (portTag, words.rightPort)) at clean
    rcases common with rfl | rfl <;> rcases which with rfl | rfl
    · exact (same rfl).elim
    · exact avoid_wall_of_nonalternation outerWall clean
    · apply avoid_wall_of_nonalternation outerWall
      simpa only [Alternates, Nat.min_comm (out.coord (portTag, words.leftPort)) _,
        Nat.max_comm (out.coord (portTag, words.leftPort)) _] using clean
    · exact (same rfl).elim

end MapFolding.RayDiagram.TurnShortcutWords
