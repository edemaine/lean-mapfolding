-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_westXX : Impossible (westTest X X) := by
  intro r h
  order_certificate h using "Certificates/westXX.ord"

theorem no_westXY : Impossible (westTest X Y) := by
  intro r h
  order_certificate h using "Certificates/westXY.ord"

theorem no_westXZ : Impossible (westTest X Z) := by
  intro r h
  order_certificate h using "Certificates/westXZ.ord"

end ThreeRows
