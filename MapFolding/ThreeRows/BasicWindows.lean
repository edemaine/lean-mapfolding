-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_gate2 : Impossible (stampTest 2) := by
  intro r h
  order_certificate h using "Certificates/gate2.ord"

theorem no_gate3 : Impossible (stampTest 3) := by
  intro r h
  order_certificate h using "Certificates/gate3.ord"

theorem no_unique : Impossible uniqueTest := by
  intro r h
  order_certificate h using "Certificates/unique.ord"

theorem no_joint00 : Impossible (jointTest 0 0) := by
  intro r h
  order_certificate h using "Certificates/joint00.ord"

theorem no_joint01 : Impossible (jointTest 0 1) := by
  intro r h
  order_certificate h using "Certificates/joint01.ord"

theorem no_joint11 : Impossible (jointTest 1 1) := by
  intro r h
  order_certificate h using "Certificates/joint11.ord"

theorem no_left : Impossible (endTest false) := by
  intro r h
  order_certificate h using "Certificates/left.ord"

theorem no_right : Impossible (endTest true) := by
  intro r h
  order_certificate h using "Certificates/right.ord"

theorem no_next : Impossible nextTest := by
  intro r h
  order_certificate h using "Certificates/next.ord"

theorem no_prev : Impossible prevTest := by
  intro r h
  order_certificate h using "Certificates/prev.ord"

theorem no_comparison : Impossible comparisonTest := by
  intro r h
  order_certificate h using "Certificates/comparison.ord"

end ThreeRows
