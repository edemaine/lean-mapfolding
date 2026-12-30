import MapFolding.Common.Input
import CslibFrontier.Computability.Complexity.Reduction

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM

/-- The width is unary, so the grid dimensions are polynomial even on
malformed instances. The height is a fixed parameter of the language. -/
def encInput : Input ↪ List Bool := encProd encUnary (encList encBool)

end MapFolding.Common
