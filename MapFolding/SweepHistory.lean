import MapFolding.SweepCredit
import MapFolding.SweepDraw
import MapFolding.SweepSlabs

/-! At a cut, remember the walls of every gap already started and the
links at every earlier junction. Only the active gaps must retain their
access to the outgoing pages. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction}

def nodes (F : Column w → Frame) (k : Column w → Int) (L : List (Column w)) :
    List (Frame × Int) := L.map (fun a => (F a, k a))

structure History (x : WordPoint w → Nat) (h : RunIndex w → Nat) (t : Nat) (B : Pages)
    (F : Column w → Frame) : Prop where
  seam : ∀ ⦃g⦄, x (gapLeft w g) < t → B.seam (F g).lo (F g).hi
  inj : ∀ ⦃a b⦄, x (gapLeft w a) < t → x (gapLeft w b) < t →
    ∀ d e, (F a).tip d = (F b).tip e → a = b ∧ d = e
  step : ∀ ⦃i⦄, x (markerPoint i) < t → Recorded B F i
  nesting : ∀ ⦃a b⦄, x (gapLeft w a) < t → x (gapLeft w b) < t →
    altitude h a < altitude h b → GapOverlap x a b → Inset (F a) (F b)

def Built (x : WordPoint w → Nat) (h : RunIndex w → Nat) (t : Nat)
    (L : List (Column w)) : Prop :=
  ∃ B F f n, History x h t B F ∧ Ready B f ∧ Chain B f n (nodes F (counter x h t) L)

variable {x : WordPoint w → Nat} {h : RunIndex w → Nat} {t : Nat}
    {F G : Column w → Frame} {k : Column w → Int} {L P S : List (Column w)}
    {B C : Pages} {f : Frame} {n : Int}

@[simp] theorem nodes_nil (F : Column w → Frame) (k : Column w → Int) :
    nodes F k [] = [] := rfl

@[simp] theorem nodes_cons (F : Column w → Frame) (k : Column w → Int) (a : Column w) (L) :
    nodes F k (a :: L) = (F a, k a) :: nodes F k L := rfl

@[simp] theorem nodes_append (F : Column w → Frame) (k : Column w → Int) (P S) :
    nodes F k (P ++ S) = nodes F k P ++ nodes F k S := List.map_append

theorem nodes_congr {m : Column w → Int}
    (eq : ∀ g ∈ L, G g = F g) (same : ∀ g ∈ L, m g = k g) :
    nodes G m L = nodes F k L :=
  List.map_congr_left fun g hg => Prod.ext (eq g hg) (same g hg)

end MapFolding.RayDiagram.Sweep.Book
