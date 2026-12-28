import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Shared
open Arche.Lessons.VectorFields.Surfaces
open Complex Set
noncomputable section

open Classical
variable {ι : Type*} (M : Surface ι)

abbrev Face (ι : Type*) := (ι × Fin 3) × Bool

def mid (s : ι × Fin 3) := (M.fst s + M.lst s) / 2
def center (i : ι) := (M.corner i 0 + M.corner i 1 + M.corner i 2) / 3
def pts (i : Face ι) : Fin 3 → ℂ :=
  if i.2 then ![mid M i.1, M.lst i.1, center M i.1.1]
  else ![M.fst i.1, mid M i.1, center M i.1.1]

def pair (a : Face ι × Fin 3) : Face ι × Fin 3 :=
  if a.2 = 0 then ((M.pair a.1.1, if M.Flip a.1.1 then !a.1.2 else a.1.2),0)
  else if a.2 = 1 then
    (if a.1.2 then (((a.1.1.1,a.1.1.2+1),false),2) else ((a.1.1,true),2))
  else
    (if a.1.2 then ((a.1.1,false),1) else (((a.1.1.1,a.1.1.2+2),true),1))

def glue (a : Face ι × Fin 3) := if a.2 = 0 then M.glue a.1.1 else id

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Shared
