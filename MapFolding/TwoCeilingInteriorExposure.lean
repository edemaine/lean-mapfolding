import MapFolding.TwoCeilingShortcuts

/-! Interior enclosure can expose the common walls without adding caps. -/

namespace MapFolding.RayDiagram.TurnShortcutWords

open ComponentAssembly GluingCandidate TunnelInsertion StackAssembly

variable {w short : List Junction} (words : TurnShortcutWords w short)

/-- The page opposite the port links has only private incident columns.
If the lower common tunnel encloses these columns, the two common
tunnels are exposed on this page. -/
theorem exposes_interior_ports_of_inside_lower {first : Bool}
    (out : PartialWallOrder first w.get words.interiorInterval.columns) {inner outer : Gap w}
    (pair : (inner = words.leftPort ∧ outer = words.rightPort) ∨
      (inner = words.rightPort ∧ outer = words.leftPort))
    (nest : InsideTunnel (coordinateInterval out.coord inner) (coordinateInterval out.coord outer))
    (inside : ∀ p ∈ words.interiorInterval.columns, p ≠ words.leftPort → p ≠ words.rightPort →
      InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord inner)) :
    ∀ p : Wall w.length, p.2 = words.leftPort ∨ p.2 = words.rightPort →
      out.Exposed ((words.leftPort.val + 1) % 2) p := by
  have ordered (p : Gap w) (b : Bool) (mem : p ∈ words.interiorInterval.columns)
      (pl : p ≠ words.leftPort) (pr : p ≠ words.rightPort) :
      out.coord (false, inner) < out.coord (b, p) ∧ out.coord (b, p) < out.coord (true, inner) := by
    have nested := inside p mem pl pr
    have span := out.ordered p mem
    change out.coord (false, inner) < out.coord (false, p) ∧
      out.coord (true, p) < out.coord (true, inner) at nested
    cases b
    · exact ⟨nested.1, span.trans nested.2⟩
    · exact ⟨nested.1.trans span, nested.2⟩
  rintro ⟨portTag, p⟩ which j retained page tag
  have before := words.mem_interiorColumns.mp retained.1
  have after := words.mem_interiorColumns.mp retained.2
  have odd := words.oddLength
  change j.val % 2 = (words.before.length + 1) % 2 at page
  change words.before.length ≤ j.val ∧ j.val ≤ words.before.length + words.excursion.length at before
  change words.before.length ≤ j.val + 1 ∧ j.val + 1 ≤ words.before.length + words.excursion.length at after
  have jl : j.castSucc ≠ words.leftPort := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val = words.before.length at val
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
    omega
  let edge := link w.get j tag
  have left := ordered j.castSucc tag retained.1 jl jr
  have right := ordered j.succ (tag ^^ (w.get j).switchWalls) retained.2 kl kr
  have common : p = inner ∨ p = outer := by
    rcases pair with ⟨eqI, eqO⟩ | ⟨eqI, eqO⟩ <;> rw [eqI, eqO] <;> tauto
  change ¬ TunnelWallOrder.BetweenWalls (out.coord edge.1) (out.coord edge.2) (out.coord (portTag, p))
  change out.coord (false, outer) < out.coord (false, inner) ∧
    out.coord (true, inner) < out.coord (true, outer) at nest
  dsimp only [edge, link]
  rcases common with rfl | rfl <;> cases portTag <;> unfold TunnelWallOrder.BetweenWalls <;> omega

end MapFolding.RayDiagram.TurnShortcutWords
