-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.GridWindows
import MapFolding.ThreeRows.OrderTactic

set_option autoImplicit true

namespace ThreeRows
open Block

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

theorem no_eastYX : Impossible (eastTest Y X) := by
  intro r h
  order_certificate h using "Certificates/eastYX.ord"

theorem no_eastYY : Impossible (eastTest Y Y) := by
  intro r h
  order_certificate h using "Certificates/eastYY.ord"

theorem no_eastYZ : Impossible (eastTest Y Z) := by
  intro r h
  order_certificate h using "Certificates/eastYZ.ord"

end ThreeRows
