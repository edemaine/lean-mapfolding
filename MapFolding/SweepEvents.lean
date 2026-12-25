import MapFolding.SweepLevels
import MapFolding.SweepReservations

/-! The changes of the height-ordered list at one abscissa of an indexed
drawing. Slab `t` lies just to the left of coordinate `t`, so slab zero
is empty even if the leftmost event occurs at zero. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction}

structure Scene (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop where
  order : WordDrawingOrder x h
  inj : Function.Injective h
  stations : ∀ {p q}, IsStation w p → x p = x q → p = q
  geo : GeometryValid (drawWord x h)
  balances : ∀ g, GapCovered x h g → indexedVisibleBalance x h g = 0

def Active (x : WordPoint w → Nat) (t : Nat) (g : Column w) : Prop :=
  x (gapLeft w g) < t ∧ t ≤ x (gapRight w g)

structure Slab (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (t : Nat) (L : List (Column w)) : Prop where
  mem : ∀ g, g ∈ L ↔ Active x t g
  sorted : L.Pairwise (fun a b => altitude h b < altitude h a)

def AtColumn (x : WordPoint w → Nat) (t : Nat) (i : Fin w.length) : Prop :=
  x (markerPoint i) = t

/-- The outer gap is listed first. -/
def TurnPair (i : Fin w.length) (a b : Column w) : Prop :=
  (w.get i = .east ∧ a = i.castSucc ∧ b = i.succ) ∨
  (w.get i = .west ∧ a = i.succ ∧ b = i.castSucc)

structure RayBatch (x : WordPoint w → Nat) (t : Nat)
    (r : Ray) (J : List (Fin w.length)) : Prop where
  nonempty : J ≠ []
  nodup : J.Nodup
  mem : ∀ i, i ∈ J ↔ AtColumn x t i
  label : ∀ i ∈ J, toRay (w.get i) = some r

inductive Event (x : WordPoint w → Nat) (t : Nat) :
    List (Column w) → List (Column w) → Prop where
  | idle {L} (none : ∀ i, ¬ AtColumn x t i) : Event x t L L
  | start {P S a} (none : ∀ i, ¬ AtColumn x t i) :
      Event x t (P ++ S) (P ++ (a :: S))
  | stop {P S a} (none : ∀ i, ¬ AtColumn x t i) :
      Event x t (P ++ (a :: S)) (P ++ S)
  | birth {P S i a b} (one : ∀ j, AtColumn x t j ↔ j = i) (pair : TurnPair i a b) :
      Event x t (P ++ S) (P ++ (a :: b :: S))
  | death {P S i a b} (one : ∀ j, AtColumn x t j ↔ j = i) (pair : TurnPair i a b) :
      Event x t (P ++ (a :: b :: S)) (P ++ S)
  | rays {P r J} (batch : RayBatch x t r J) :
      Event x t (P ++ J.map (leftTunnelColumn w)) (P ++ J.map (rightTunnelColumn w))

variable {x : WordPoint w → Nat} {h : RunIndex w → Nat} {t : Nat}
    {a b : Column w} {L : List (Column w)}

theorem active_succ : Active x (t+1) a ↔ Live x t a := by
  unfold Active Live
  omega

theorem Slab.nodup (sl : Slab x h t L) : L.Nodup :=
  sl.sorted.imp (by rintro a b lt rfl; exact lt_irrefl _ lt)

theorem RayBatch.ray {J : List (Fin w.length)} {r : Ray} (B : RayBatch x t r J)
    {j} (hj : j ∈ J) : (w.get j).switchWalls = true := by
  have e := B.label j hj
  cases eq : w.get j <;> rw [eq] at e <;> first | rfl | contradiction

end MapFolding.RayDiagram.Sweep
