import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared

/-! Count monomials and prove that homogeneous polynomials are determined on the real unit sphere. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Spaces

open MvPolynomial Module
open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared (E S)

set_option maxHeartbeats 600000


abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev H (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n

instance (n : ℕ) : Module.Finite ℂ (H n) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

lemma count (n : ℕ) : finrank ℂ (H n) = (3 + n - 1).choose n := by
  let s := (Finset.univ : Finset (Fin 3)).finsuppAntidiag n
  have he : {d : Fin 3 →₀ ℕ | d.degree = n} = (s : Set (Fin 3 →₀ ℕ)) := by
    ext d
    change d.degree = n ↔ d ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n
    rw [Finset.mem_finsuppAntidiag']
    simp [Finsupp.degree_apply, Finsupp.sum]
  unfold H
  rw [homogeneousSubmodule_eq_finsupp_supported, he,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) (s : Set (Fin 3 →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp, Module.finrank_self, mul_one]
  simp [s, Finset.card_finsuppAntidiag_nat_eq_choose]

def coords (x : E) (i : Fin 3) := (x i : ℂ)
def view : Poly →ₗ[ℂ] S → ℂ where
  toFun p x := eval (coords x.val) p
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp [MvPolynomial.smul_eq_C_mul]

lemma on_ray {n : ℕ} {p : Poly} (h : p.IsHomogeneous n) (r : ℝ) (x : S) :
    eval (coords (r • x.val)) p = (r:ℂ) ^ n * view p x := by
  rw [show coords (r • x.val) = (r:ℂ) • coords x.val by funext i; simp [coords]]
  exact h.eval_smul _ _

lemma homogeneous_zero {n : ℕ} {p : Poly} (h : p.IsHomogeneous n) (hz : ∀ x, view p x = 0) :
    p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro w hw
  have hx (i : Fin 3) : ∃ t : ℝ, (t:ℂ) = w i := hw i (Set.mem_univ _)
  choose u hu using hx
  let y : E := WithLp.toLp 2 u
  have hw' : w = coords y := funext fun i => (hu i).symm
  obtain ⟨r,x,he⟩ : ∃ (r : ℝ) (x : S), y = r • x.val := by
    by_cases h0 : y = 0
    · exact ⟨0, Shared.north, by simp [h0]⟩
    have hn := (norm_pos_iff.mpr h0).ne'
    refine ⟨‖y‖, ⟨‖y‖⁻¹ • y, ?_⟩, ?_⟩
    · simp [norm_smul, hn]
    · simp [smul_smul, hn]
  rw [hw', he, on_ray h, hz, mul_zero, map_zero]

def restrictH (n : ℕ) : H n →ₗ[ℂ] S → ℂ := view.comp (H n).subtype

lemma injective (n : ℕ) : Function.Injective (restrictH n) := by
  intro p q hpq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply homogeneous_zero (n := n) ((H n).sub_mem p.property q.property)
  intro x
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  exact congrFun hpq x

def rr : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

lemma rr_h : rr.IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)

lemma rr_one (x : S) : eval (coords x.val) rr = 1 := by
  have he : ‖x.val‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at he
  simp only [rr, map_add, map_pow, eval_X, coords]
  exact_mod_cast he

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Spaces
