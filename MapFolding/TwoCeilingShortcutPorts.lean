import MapFolding.TwoCeilingShortcutWords

/-! The shortcut link gives noncrossing port links on the original
exterior. -/

namespace MapFolding.RayDiagram.TurnShortcutWords

open GluingCandidate ComponentAssembly TunnelInsertion StackAssembly

variable {original short : List Junction} (shape : TurnShortcutWords original short)

/-- The two original columns at the ends of the removed excursion. -/
def leftPort : Gap original :=
  ⟨shape.before.length, by have size := congrArg List.length shape.originalRead
                           simp only [List.length_append] at size; omega⟩

def rightPort : Gap original :=
  ⟨shape.before.length + shape.excursion.length, by
    have size := congrArg List.length shape.originalRead
    simp only [List.length_append] at size
    omega⟩

/-- The retained exterior links do not alternate with the links that
join the corresponding walls of the two ports on the shortcut page. -/
def ClearsPortLinks {first : Bool} (out : PartialWallOrder first original.get shape.exteriorColumns) : Prop :=
  ∀ j : Fin original.length, RetainedCut shape.exteriorColumns j →
    j.val % 2 = shape.before.length % 2 → ∀ a b : Bool,
      ¬ linkCrosses out.coord (link original.get j a) ((b, shape.leftPort), (b, shape.rightPort))

theorem exteriorOrder_clearsPortLinks {first : Bool} (long : 1 < shape.excursion.length)
    (layout : TunnelWallOrder first short.get) : shape.ClearsPortLinks (shape.exteriorOrder long layout) := by
  have shortSize := congrArg List.length shape.shortRead
  simp only [List.length_append, List.length_cons] at shortSize
  let seam : Fin short.length := ⟨shape.before.length, by omega⟩
  have left : shape.exteriorColumn shape.leftPort = seam.castSucc := Fin.ext (by
    simp [exteriorColumn, leftPort, seam])
  have right : shape.exteriorColumn shape.rightPort = seam.succ := Fin.ext (by
    change (if shape.before.length + shape.excursion.length ≤ shape.before.length then
      shape.before.length + shape.excursion.length else
        shape.before.length + shape.excursion.length - shape.shift) = shape.before.length + 1
    unfold shift
    split <;> omega)
  have seamLetter : short.get seam = shape.turn := by
    have read := congrArg (fun word : List Junction => word[shape.before.length]?) shape.shortRead
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at read
    have eq := read
    rw [List.getElem?_eq_getElem seam.isLt] at eq
    exact Option.some.inj eq
  intro j kept page a b
  have outside := shape.retainedCut_outside long kept
  obtain ⟨k, jLeft, jRight, label, matchPage⟩ := shape.exteriorCut j outside
  have distinct : k ≠ seam := by
    intro eq
    have atLeft : j.castSucc = shape.leftPort := shape.exteriorColumn_injective
      (shape.mem_exteriorColumns.mp kept.1) (Or.inl le_rfl) (jLeft.trans ((congrArg Fin.castSucc eq).trans left.symm))
    have atRight : j.succ = shape.rightPort := shape.exteriorColumn_injective
      (shape.mem_exteriorColumns.mp kept.2) (Or.inr le_rfl) (jRight.trans ((congrArg Fin.succ eq).trans right.symm))
    have i := congrArg Fin.val atLeft
    have f := congrArg Fin.val atRight
    change j.val = shape.before.length at i
    change j.val + 1 = shape.before.length + shape.excursion.length at f
    omega
  have noncross := layout.links k seam distinct (matchPage.symm.trans page) a b
  simpa only [linkCrosses, link, exteriorOrder_coord, left, right, jLeft, jRight,
    label, seamLetter, shape.turnOnly, Bool.xor_false] using noncross

end MapFolding.RayDiagram.TurnShortcutWords
