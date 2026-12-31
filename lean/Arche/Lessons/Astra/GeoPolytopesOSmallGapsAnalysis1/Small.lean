import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Samples

/-! Step 3. T, O, C. The normals for O are C, and conversely. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Small

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Golden Tables Samples

def dataT : Data 4 4 :=
  ⟨ptsT,ptsNT,(1,0),
   ![[(1,3,2,2,3),(2,1,3,3,1),(3,2,1,1,2)],
     [(0,3,2,2,3),(2,0,3,3,0),(3,2,0,0,2)],
     [(0,3,1,1,3),(1,0,3,3,0),(3,1,0,0,1)],
     [(0,2,1,1,2),(1,0,2,2,0),(2,1,0,0,1)]]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checkedT : Verified dataT 3 3 (8,0) (8,0) := by
  constructor <;> decide +kernel

def dataO : Data 6 8 :=
  ⟨ptsO,ptsC,(1,0),
   ![[(0,2,1,6,7),(1,0,2,7,5),(2,1,0,5,6)],
     [(0,5,4,7,6),(4,0,5,6,4),(5,4,0,4,7)],
     [(1,5,3,7,5),(3,1,5,5,4),(5,3,1,4,7)],
     [(2,4,3,6,5),(3,2,4,5,4),(4,3,2,4,6)],
     [(3,5,4,2,3),(4,3,5,3,1),(5,4,3,1,2)],
     [(1,3,2,2,0),(2,1,3,0,3),(3,2,1,3,2)],
     [(0,4,2,1,0),(2,0,4,0,3),(4,2,0,3,1)],
     [(0,5,1,1,0),(1,0,5,0,2),(5,1,0,2,1)]]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checkedO : Verified dataO 3 4 (2,0) (2,0) := by
  constructor <;> decide +kernel

def dataC : Data 8 6 :=
  ⟨ptsC,ptsO,(1,0),
   ![[(0,7,6,1,2),(6,0,1,2,4),(1,6,7,4,5),(7,1,0,5,1)],
     [(0,7,5,0,2),(5,0,2,2,3),(2,5,7,3,5),(7,2,0,5,0)],
     [(0,6,5,0,1),(5,0,3,1,3),(3,5,6,3,4),(6,3,0,4,0)],
     [(2,5,4,1,5),(4,2,3,5,4),(3,4,5,4,2),(5,3,2,2,1)],
     [(1,6,4,0,5),(4,1,3,5,3),(3,4,6,3,2),(6,3,1,2,0)],
     [(1,7,4,0,4),(4,1,2,4,3),(2,4,7,3,1),(7,2,1,1,0)]]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem checkedC : Verified dataC 4 3 (4,0) (8,0) := by
  constructor <;> decide +kernel

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Small
