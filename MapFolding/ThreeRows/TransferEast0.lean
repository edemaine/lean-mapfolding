-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_eastXX : Impossible (eastTest X X) := by
  intro r h
  order_certificate h using "Certificates/eastXX.ord"

theorem no_eastXY : Impossible (eastTest X Y) := by
  intro r h
  order_certificate h using "Certificates/eastXY.ord"

theorem no_eastXZ : Impossible (eastTest X Z) := by
  intro r h
  order_certificate h using "Certificates/eastXZ.ord"

end ThreeRows
