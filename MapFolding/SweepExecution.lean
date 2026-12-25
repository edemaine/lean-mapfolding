import MapFolding.SweepAdd
import MapFolding.SweepBatch
import MapFolding.SweepCopyChain
import MapFolding.SweepPrefix
import MapFolding.SweepRayEvent
import MapFolding.SweepRayHistory
import MapFolding.SweepRead
import MapFolding.SweepRemove
import MapFolding.SweepStationEvent
import MapFolding.WordIntervalOrders

/-! Sweep an indexed drawing once, using one event per abscissa. Each
step preserves all walls and links drawn so far. The fresh positions,
virtual frames and counters are only witnesses for the proof. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayMatching

namespace Book

variable {B : Pages} {f : Frame} {n : Int} {A : List Frame}

/-- Draw one batch of rays, with the preceding gap or the permanent
frame as parent. All gaps in the moved suffix have counter zero. -/
theorem Chain.shift (r : Ray) (nonempty : A ≠ []) (seam : ∀ a ∈ A, B.seam a.lo a.hi)
    (h : Ready B f) (ch : Chain B f n (plain A)) :
    ∃ (C : Pages) (M : Frame → Frame), Within B C f ∧
      (∀ a ∈ A, Fresh B C (M a) ∧ Shifted C r a (M a)) ∧
      Chain C f (n + r.turn) (plain (A.map M)) := by
  cases A with
  | nil => exact (nonempty rfl).elim
  | cons a L =>
    rw [plain_cons] at ch
    cases ch with
    | @cons _ _ z _ _ _ credit kid ready tail =>
      have old : Chain B z 0 (plain (a :: L)) := .cons .nil kid ready tail
      have mv := moving_of_chain old seam
      obtain ⟨l, u, land⟩ := credit.landing h kid.inner r
      obtain ⟨m⟩ := land.slot.mirror a
      obtain ⟨C, add, draw⟩ := m.draw mv land
      obtain ⟨w, g, paid, pg, fit⟩ := land.finish add
      exact ⟨C, m.copy, w, draw,
        m.restore mv old land.slot add (fun b hb => (draw b hb).1) paid pg fit⟩

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {t : Nat} {P L R : List (Column w)} {J : List (Fin w.length)} {r : Ray}

theorem Built.rays (D : Scene x h) (l : Slab x h t (P ++ J.map (leftTunnelColumn w)))
    (m : Slab x h (t+1) (P ++ J.map (rightTunnelColumn w)))
    (prev : Built x h t (P ++ J.map (leftTunnelColumn w))) (batch : RayBatch x t r J) :
    Built x h (t+1) (P ++ J.map (rightTunnelColumn w)) := by
  obtain ⟨B, F, f, n, hist, root, ch⟩ := prev
  obtain ⟨eq, seam⟩ := ray_before D l batch hist
  rw [eq] at ch
  have ne : (J.map (leftTunnelColumn w)).map F ≠ [] := by simpa using batch.nonempty
  obtain ⟨C, M, k, ext, move, live⟩ := ch.lift_ray root (List.nodup_append.mp l.nodup).1
    (fun {g i} => Chain.shift (f := g) (n := i) r ne seam)
  exact ray_after D l m batch hist ext.toGrows (ext.ready root) move live

theorem Built.advance (D : Scene x h) (l : Slab x h t L) (m : Slab x h (t+1) R)
    (prev : Built x h t L) : Built x h (t+1) R := by
  have event : Event x t L R := by
    by_cases hit : ∃ i, AtColumn x t i ∧ (w.get i).switchWalls = true
    · exact ray_event D l m hit
    · exact station_event D l m hit
  cases event with
  | idle none => exact prev.idle D l m none
  | start none => exact prev.start D l m none
  | stop none => exact prev.stop D l m none
  | birth one pair => exact prev.birth D l m one pair
  | death one pair => exact prev.death D l m one pair
  | rays batch => exact prev.rays D l m batch

end Book

open Book

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- No slab has to be chosen in advance. An existing prefix works with
the next height-sorted list supplied by the drawing. -/
theorem Scene.sweep (D : Scene x h) (t : Nat) : ∃ L, Slab x h t L ∧ Built x h t L := by
  induction t with
  | zero => exact ⟨[], Slab.zero x h, Built.zero x h⟩
  | succ t ih =>
    obtain ⟨L, l, prev⟩ := ih
    obtain ⟨R, m⟩ := D.slab (t+1)
    exact ⟨R, m, prev.advance D l m⟩

/-- Record the drawing's nesting, including pairs that are no longer
active when the sweep reaches the rightmost point. -/
theorem Scene.complete (D : Scene x h) :
    ∃ (B : Pages) (F : Column w → Frame), Complete B F ∧
      ∀ a b, altitude h a < altitude h b → GapOverlap x a b → Inset (F a) (F b) := by
  let t := Finset.univ.sup x + 1
  have past (p : WordPoint w) : x p < t :=
    Nat.lt_succ_of_le (Finset.le_sup (f := x) (Finset.mem_univ p))
  obtain ⟨_, _, B, F, _, _, hist, _, _⟩ := D.sweep t
  exact ⟨B, F, hist.complete past,
    fun a b => hist.nesting (past (gapLeft w a)) (past (gapLeft w b))⟩

/-- The stack can be chosen to realize the containment required by every
overlap of the supplied drawing. Turning the stack over preserves it. -/
theorem Scene.compatible (D : Scene x h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨_, F, c, nesting⟩ := D.complete
  have respect : RespectsTunnelNesting c.wallOrder x h :=
    fun a b low ov => c.inside (nesting a b low ov)
  by_cases eq : first = (F 0).page
  · subst first
    exact ⟨c.wallOrder, respect⟩
  · have flip : first = !(F 0).page := by
      revert eq
      cases first <;> cases (F 0).page <;> decide
    rw [flip]
    exact ⟨c.wallOrder.flip, fun a b low ov =>
      (c.wallOrder.inside_flip_iff a b).mpr (respect a b low ov)⟩

theorem Scene.folded (D : Scene x h) : FlatFoldable (Assignment.fromJunctions false w.get) := by
  obtain ⟨_, _, c, _⟩ := D.complete
  exact c.folded

end MapFolding.RayDiagram.Sweep
