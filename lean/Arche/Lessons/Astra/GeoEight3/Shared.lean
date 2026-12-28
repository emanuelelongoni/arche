import Arche.Lessons.ModularForms.E8
import Arche.Lessons.Packing.Density

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoEight3.Shared
noncomputable section

open Arche.Lessons.Packing.Density

def L : Set (Space 8) := (fun x : Space 8 => Real.sqrt 2 • x) '' {x | Arche.Lessons.ModularForms.E8.E x}

end
end Arche.Lessons.Astra.GeoEight3.Shared
