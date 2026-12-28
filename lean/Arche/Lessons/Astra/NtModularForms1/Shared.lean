import Arche.Lessons.ModularForms.FourSquares
import Arche.Lessons.ModularForms.Structure
import Arche.Lessons.ModularForms.Generators

open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries Filter Topology
open scoped Real MatrixGroups
namespace Arche.Lessons.Astra.NtModularForms1.Shared
open Arche.Lessons.ModularForms
open HalfPlane (HP)
noncomputable section

def V (z : ℂ) := FourSquaresEisenstein.E z
def W (z : ℂ) := V (z+1)
def U (z : ℂ) := V z - W z

lemma V_eq (z : ℂ) : V z = U z + W z := by simp [U]

lemma holV : DifferentiableOn ℂ V HP := FourSquaresQuotient.E_holo
lemma holW : DifferentiableOn ℂ W HP :=
  holV.comp (differentiableOn_id.add_const (1 : ℂ)) (by
    intro z hz
    change 0 < (z+1).im
    simpa using (show 0 < z.im from hz))
lemma holU : DifferentiableOn ℂ U HP := holV.sub holW

end
end Arche.Lessons.Astra.NtModularForms1.Shared
