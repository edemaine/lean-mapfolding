-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_eastZX : Impossible (eastTest Z X) := by
  intro r h
  order_certificate h using "Certificates/eastZX.ord"

theorem no_eastZY : Impossible (eastTest Z Y) := by
  intro r h
  order_certificate h using "Certificates/eastZY.ord"

theorem no_eastZZ : Impossible (eastTest Z Z) := by
  intro r h
  order_certificate h using "Certificates/eastZZ.ord"

end ThreeRows
