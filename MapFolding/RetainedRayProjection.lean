import MapFolding.ValleyProjection

/-! Transport ray projections through order-preserving changes of ambient word. -/

namespace MapFolding.JunctionInterval

/-- Retaining the host and projected gaps preserves a ray projection
when the relative folded pages of their cuts also agree. -/
def RayProjection.transport
    {n m hostLength projectedLength : Nat}
    {outer : JunctionInterval n hostLength} {middle : JunctionInterval n projectedLength}
    {outer' : JunctionInterval m hostLength} {middle' : JunctionInterval m projectedLength}
    {first first' : Bool} {word : Fin n → Junction} {word' : Fin m → Junction}
    {layout : TunnelWallOrder first word} {layout' : TunnelWallOrder first' word'}
    (route : outer.RayProjection middle layout)
    (col : Fin (m+1) → Fin (n+1))
    (ranks : ∀ a b, layout'.wallRank a < layout'.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2))
    (outerGaps : ∀ p, col (outer'.gap p) = outer.gap p)
    (middleGaps : ∀ p, col (middle'.gap p) = middle.gap p)
    (page : ∀ i j, (outer.junction i).val%2 = (middle.junction j).val%2 →
      (outer'.junction i).val%2 = (middle'.junction j).val%2) :
    outer'.RayProjection middle' layout' where
  host := route.host
  contains p := by
    obtain ⟨lo,hi⟩ := route.contains p
    exact ⟨(ranks (false,outer'.gap (route.host p)) (false,middle'.gap p)).mpr
        (by simpa only [outerGaps,middleGaps,wallInterval,Fin.lt_def] using lo),
      (ranks (true,middle'.gap p) (true,outer'.gap (route.host p))).mpr
        (by simpa only [outerGaps,middleGaps,wallInterval,Fin.lt_def] using hi)⟩
  follows j := (route.follows j).imp id fun ⟨i,aligned,slots⟩ => ⟨i,page i j aligned,slots⟩

end MapFolding.JunctionInterval
