import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Samples

/-! Steps 4–6. The same dot product table read by rows and by columns. The normals in both tests are divided by 1+φ = φ². In the first pentagon, at pole (0,1,φ), the cycle is 4,0,1,2,3 in the numbering of w. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Large

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Golden Tables Samples

def dataI : Data 12 20 :=
  ⟨ptsI,ptsD,(1,1),
   ![[(0,5,1,4,1),(1,0,5,1,6),(5,1,0,6,4)],
     [(0,2,1,2,0),(1,0,2,0,7),(2,1,0,7,2)],
     [(0,3,2,3,1),(2,0,3,1,8),(3,2,0,8,3)],
     [(0,4,3,4,2),(3,0,4,2,9),(4,3,0,9,4)],
     [(0,5,4,0,3),(4,0,5,3,5),(5,4,0,5,0)],
     [(4,8,5,17,4),(5,4,8,4,18),(8,5,4,18,17)],
     [(1,9,5,19,0),(5,1,9,0,18),(9,5,1,18,19)],
     [(1,10,2,19,1),(2,1,10,1,15),(10,2,1,15,19)],
     [(2,11,3,15,2),(3,2,11,2,16),(11,3,2,16,15)],
     [(3,7,4,16,3),(4,3,7,3,17),(7,4,3,17,16)],
     [(6,11,7,14,11),(7,6,11,11,16),(11,7,6,16,14)],
     [(6,8,7,12,10),(7,6,8,10,17),(8,7,6,17,12)],
     [(6,9,8,13,11),(8,6,9,11,18),(9,8,6,18,13)],
     [(6,10,9,14,12),(9,6,10,12,19),(10,9,6,19,14)],
     [(6,11,10,10,13),(10,6,11,13,15),(11,10,6,15,10)],
     [(2,11,10,8,7),(10,2,11,7,14),(11,10,2,14,8)],
     [(3,11,7,8,9),(7,3,11,9,10),(11,7,3,10,8)],
     [(4,8,7,5,9),(7,4,8,9,11),(8,7,4,11,5)],
     [(5,9,8,6,5),(8,5,9,5,12),(9,8,5,12,6)],
     [(1,10,9,7,6),(9,1,10,6,13),(10,9,1,13,7)]]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checkedI : Verified dataI 3 5 (4,0) (4,0) := by
  constructor <;> decide +kernel

def dataD : Data 20 12 :=
  ⟨ptsD,ptsI,(1,1),
   ![[(4,3,0,4,5),(0,4,1,5,1),(1,0,2,1,2),(2,1,3,2,3),(3,2,4,3,4)],
     [(0,6,1,5,0),(1,0,7,0,2),(7,1,19,2,10),(19,7,6,10,9),(6,19,0,9,5)],
     [(1,7,2,1,0),(2,1,8,0,3),(8,2,15,3,11),(15,8,7,11,10),(7,15,1,10,1)],
     [(2,8,3,2,0),(3,2,9,0,4),(9,3,16,4,7),(16,9,8,7,11),(8,16,2,11,2)],
     [(3,9,4,3,0),(4,3,5,0,5),(5,4,17,5,8),(17,5,9,8,7),(9,17,3,7,3)],
     [(0,6,4,1,0),(4,0,5,0,4),(5,4,18,4,8),(18,5,6,8,9),(6,18,0,9,1)],
     [(10,14,11,11,7),(11,10,12,7,8),(12,11,13,8,9),(13,12,14,9,10),(14,13,10,10,11)],
     [(9,17,16,4,3),(16,9,10,3,11),(10,16,11,11,6),(11,10,17,6,8),(17,11,9,8,4)],
     [(5,18,17,5,4),(17,5,11,4,7),(11,17,12,7,6),(12,11,18,6,9),(18,12,5,9,5)],
     [(6,19,18,1,5),(18,6,12,5,8),(12,18,13,8,6),(13,12,19,6,10),(19,13,6,10,1)],
     [(7,19,15,1,2),(15,7,14,2,11),(14,15,13,11,6),(13,14,19,6,9),(19,13,7,9,1)],
     [(8,16,15,3,2),(15,8,14,2,10),(14,15,10,10,6),(10,14,16,6,7),(16,10,8,7,3)]]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checkedD : Verified dataD 5 3 (8,-4) (4,0) := by
  constructor <;> decide +kernel

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Large
