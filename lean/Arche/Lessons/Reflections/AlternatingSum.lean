import Mathlib
import Arche.Lessons.Reflections.SimpleRoots
import Arche.Lessons.Reflections.Length

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.AlternatingSum
open Length (n reduced)
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

variable [FiniteDimensional ℝ E]
open Submodule

def D (g : G) := LinearMap.det (R.A g).toLinearMap

omit [FiniteDimensional ℝ E] in
lemma mult (g h : G) : D R (g*h) = D R g * D R h := by
  unfold D
  rw [map_mul]
  exact map_mul (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ) (R.A g).toLinearMap (R.A h).toLinearMap

lemma determinant (x : E) (hx : x ∈ R.P) : D R (R.refl x) = -1 := by
  have ne : x ≠ 0 := by
    intro e
    simpa [e] using R.unit _ hx
  have eq : (R.A (R.refl x)).toLinearMap =
      (ℝ ∙ x)ᗮ.reflection.toLinearEquiv.toLinearMap := by
    ext y
    change R.A (R.refl x) y = (ℝ ∙ x)ᗮ.reflection y
    rw [R.formula _ hx, reflection_orthogonal_apply, reflection_singleton_apply, R.unit _ hx]
    norm_num
    module
  unfold D
  rw [eq,det_reflection,orthogonal_orthogonal,finrank_span_singleton ne,pow_one]

lemma parity (g : G) : D R g = (-1 : ℝ) ^ n R g := by
  obtain ⟨l,rfl,h⟩ := reduced R g
  rw [← h]
  clear h
  induction l with
  | nil => simp [D]
  | cons i l ih =>
    rw [R.cons,mult,ih,Roots.s,determinant R _ (R.mem i),List.length_cons,pow_succ']

/-- x.grp.reflections.alternating-sum.solution — parity and cancellation. -/
theorem alternatingSum (h : R.P.Nonempty) :
    (∑ g : G, (-1 : ℝ) ^ n R g) = 0 ∧
    ∀ g, Even (n R g) ↔ D R g = 1 := by
  have criterion (g : G) : Even (n R g) ↔ D R g = 1 := by
    rw [parity,neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)]
  obtain ⟨x,hx⟩ := h
  have changeSign (g : G) : D R (R.refl x * g) = -D R g := by
    rw [mult,determinant R _ hx,neg_one_mul]
  have e := Equiv.sum_comp (Equiv.mulLeft (R.refl x)) (D R)
  change ∑ g, D R (R.refl x * g) = ∑ g, D R g at e
  simp_rw [changeSign,Finset.sum_neg_distrib] at e
  refine ⟨?_,criterion⟩
  simp_rw [← parity R]
  linarith
end Arche.Lessons.Reflections.AlternatingSum
