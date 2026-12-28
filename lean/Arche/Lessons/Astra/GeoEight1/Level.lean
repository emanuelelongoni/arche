import Arche.Lessons.ModularForms.FourSquaresQuotient
import Arche.Lessons.ModularForms.Structure
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Arche.Lessons.Astra.GeoEight1.Paths

noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Level
open Arche.Lessons.ModularForms.FourSquaresTheta
open ModularForm EisensteinSeries
def V (z : ℂ) := θ z ^ 4
def W (z : ℂ) := V (z+1)
def U (z : ℂ) := V z - W z
def e2 (z : ℂ) := E2 (UpperHalfPlane.ofComplex z)
def e4 (z : ℂ) := E₄ (UpperHalfPlane.ofComplex z)
def e6 (z : ℂ) := E₆ (UpperHalfPlane.ofComplex z)
def delta (z : ℂ) := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def A (z : ℂ) := e2 z * e4 z - e6 z
def phi (z : ℂ) := (A z)^2 / delta z
def psi (z : ℂ) := 128 * ((U z + V z)/W z^2 + (U z-W z)/V z^2)
end Arche.Lessons.Astra.GeoEight1.Level
