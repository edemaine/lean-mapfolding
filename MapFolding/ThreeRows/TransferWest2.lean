-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_westZX : Impossible (westTest Z X) := by
  intro r h
  order_certificate h using "Certificates/westZX.ord"

theorem no_westZY : Impossible (westTest Z Y) := by
  intro r h
  order_certificate h using "Certificates/westZY.ord"

theorem no_westZZ : Impossible (westTest Z Z) := by
  intro r h
  order_certificate h using "Certificates/westZZ.ord"

end ThreeRows
