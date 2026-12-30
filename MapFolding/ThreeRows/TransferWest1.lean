-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_westYX : Impossible (westTest Y X) := by
  intro r h
  order_certificate h using "Certificates/westYX.ord"

theorem no_westYY : Impossible (westTest Y Y) := by
  intro r h
  order_certificate h using "Certificates/westYY.ord"

theorem no_westYZ : Impossible (westTest Y Z) := by
  intro r h
  order_certificate h using "Certificates/westYZ.ord"

end ThreeRows
