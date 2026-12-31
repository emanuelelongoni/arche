import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tables

/-! The five point sets, with a second copy of the tetrahedron negated to give its supporting normals. The ordering of I and D is exactly the antipodal completion of u and w in the rotation group models. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Samples

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Golden Tables

def ptsT : Fin 4 → Triple :=
  ![((1,0),(1,0),(1,0)),
    ((1,0),(-1,0),(-1,0)),
    ((-1,0),(1,0),(-1,0)),
    ((-1,0),(-1,0),(1,0))]

def ptsNT : Fin 4 → Triple :=
  ![((-1,0),(-1,0),(-1,0)),
    ((-1,0),(1,0),(1,0)),
    ((1,0),(-1,0),(1,0)),
    ((1,0),(1,0),(-1,0))]

def ptsO : Fin 6 → Triple :=
  ![((1,0),(0,0),(0,0)),
    ((0,0),(1,0),(0,0)),
    ((0,0),(0,0),(1,0)),
    ((-1,0),(0,0),(0,0)),
    ((0,0),(-1,0),(0,0)),
    ((0,0),(0,0),(-1,0))]

def ptsC : Fin 8 → Triple :=
  ![((1,0),(1,0),(1,0)),
    ((1,0),(-1,0),(-1,0)),
    ((-1,0),(1,0),(-1,0)),
    ((-1,0),(-1,0),(1,0)),
    ((-1,0),(-1,0),(-1,0)),
    ((-1,0),(1,0),(1,0)),
    ((1,0),(-1,0),(1,0)),
    ((1,0),(1,0),(-1,0))]

def ptsI : Fin 12 → Triple :=
  ![((0,0),(1,0),(0,1)),
    ((1,0),(0,1),(0,0)),
    ((-1,0),(0,1),(0,0)),
    ((0,-1),(0,0),(1,0)),
    ((0,0),(-1,0),(0,1)),
    ((0,1),(0,0),(1,0)),
    ((0,0),(-1,0),(0,-1)),
    ((-1,0),(0,-1),(0,0)),
    ((1,0),(0,-1),(0,0)),
    ((0,1),(0,0),(-1,0)),
    ((0,0),(1,0),(0,-1)),
    ((0,-1),(0,0),(-1,0))]

def ptsD : Fin 20 → Triple :=
  ![((1,0),(1,0),(1,0)),
    ((0,0),(0,1),(-1,1)),
    ((-1,0),(1,0),(1,0)),
    ((1,-1),(0,0),(0,1)),
    ((-1,1),(0,0),(0,1)),
    ((1,0),(-1,0),(1,0)),
    ((0,1),(-1,1),(0,0)),
    ((0,0),(0,1),(1,-1)),
    ((0,-1),(-1,1),(0,0)),
    ((-1,0),(-1,0),(1,0)),
    ((-1,0),(-1,0),(-1,0)),
    ((0,0),(0,-1),(1,-1)),
    ((1,0),(-1,0),(-1,0)),
    ((-1,1),(0,0),(0,-1)),
    ((1,-1),(0,0),(0,-1)),
    ((-1,0),(1,0),(-1,0)),
    ((0,-1),(1,-1),(0,0)),
    ((0,0),(0,-1),(-1,1)),
    ((0,1),(1,-1),(0,0)),
    ((1,0),(1,0),(-1,0))]

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Samples
