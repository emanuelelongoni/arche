import Arche.Lessons.Astra.FldFormulas2.Rational
import Arche.Lessons.Astra.FldFormulas2.Stages

/-! Khovanskii's obstruction in one parameter. The monodromy is the actual
permutation group obtained by following the distinct roots along loops. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Solvable

open Set Metric Filter Topology
open scoped unitInterval
open Polynomial Motion Rational Shared FldFormulas2.Language
open Arche.Lessons.MissingAlgebra.Parameters

/-- Specialize every coefficient of a monic polynomial. Index zero in the
vector is the coefficient of degree n−1. -/
def specialize (F : RF[X]) (t : ℂ) := gen (coefficients F t)

abbrev monodromy (F : RF[X]) (b : regular F) := groupAt (family F) b

/-- The formula need only give one root on one disc. The conclusion holds
at every regular base point, including points outside the disc. -/
theorem solvable (F : (RatFunc ℂ)[X]) (hi : Irreducible F) (hm : F.Monic)
    (centre : ℂ) (r : ℝ) (hr : 0 < r)
    (_poles : ∀ t ∈ ball centre r, NoPole F t)
    (f : Fn) (ℓ : ℕ) (p : Formula (ball centre r) f ℓ)
    (h : ∀ t ∈ ball centre r, (specialize F t).IsRoot (f t)) :
    (regular F).Nonempty ∧ ∀ b : regular F,
      Group.IsSolvable (monodromy F b) ∧ Subgroup.derivedSeries (monodromy F b) ℓ = ⊥ := by
  obtain ⟨small, op, ne, trans⟩ := geometry hm hi
  refine ⟨ne, fun b => ?_⟩
  have trivial := Stages.bound (family F) (v := coefficients F) op small.countable
    (fun i _ hz => coeff_analytic hz.1 i) (fun _ => rfl)
    isOpen_ball (convex_ball _ _) ⟨centre, mem_ball_self hr⟩ p h b (trans b)
  exact ⟨⟨ℓ, trivial⟩, trivial⟩

end Arche.Lessons.Astra.FldFormulas2.Solvable
