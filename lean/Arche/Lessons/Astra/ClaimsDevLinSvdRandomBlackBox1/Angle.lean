import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Angle

open Real Matrix
noncomputable section

def den (s t : ℝ) := cos t ^ 2 + s * sin t ^ 2

lemma den_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < den s t := by
  unfold den
  by_cases h : sin t = 0
  · nlinarith [sin_sq_add_cos_sq t]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hs (sq_pos_of_ne_zero h))

def crossTerm (s t : ℝ) := (s-1) * cos t * sin t

-- The angle correction is regular even at cos t = 0.
def primitive (s t : ℝ) := s * (t + arctan (crossTerm s t / den s t))

lemma derivative {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (primitive s) (s^2 / den (s^2) t) t := by
  have hd := den_pos hs t
  have hp := den_pos (sq_pos_of_pos hs) t
  have h1 : HasDerivAt (den s) (2 * crossTerm s t) t := by
    convert ((hasDerivAt_cos t).pow 2).add (((hasDerivAt_sin t).pow 2).const_mul s) using 1 <;> try rfl
    unfold crossTerm
    ring
  have h2 : HasDerivAt (crossTerm s) ((s-1)*(cos t ^ 2 - sin t ^ 2)) t := by
    convert ((hasDerivAt_cos t).const_mul (s-1)).mul (hasDerivAt_sin t) using 1 <;> try rfl
    ring
  have eq : den s t ^ 2 + crossTerm s t ^ 2 = den (s^2) t := by
    calc
      _ = (sin t ^ 2 + cos t ^ 2) * den (s^2) t := by unfold den crossTerm; ring
      _ = _ := by rw [sin_sq_add_cos_sq, one_mul]
  have num : den s t ^ 2 - crossTerm s t ^ 2 +
      (s-1)*(cos t ^ 2 - sin t ^ 2)*den s t = s := by
    calc
      _ = s * (sin t ^ 2 + cos t ^ 2)^2 := by unfold den crossTerm; ring
      _ = _ := by rw [sin_sq_add_cos_sq]; ring
  convert ((hasDerivAt_id' t).add (h2.div h1 hd.ne').arctan).const_mul s using 1 <;> try rfl
  rw [Pi.div_apply, div_pow, show 1 + crossTerm s t ^ 2 / den s t ^ 2 = den (s^2) t / den s t ^ 2 by
    rw [← eq, add_div, div_self (by positivity)]]
  field_simp
  linear_combination eq - num

lemma mean {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..2*π, s^2 / den (s^2) t) / (2*π) = s := by
  have hc : Continuous (fun t => s^2 / den (s^2) t) :=
    (continuous_const (y := s^2)).div (f := fun _ : ℝ => s^2) (g := fun t => den (s^2) t) (by unfold den; fun_prop) (fun t => (den_pos (sq_pos_of_pos hs) t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivative hs t) (hc.intervalIntegrable _ _)]
  simp [primitive, crossTerm, Real.sin_two_pi, Real.pi_ne_zero]

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev V := Fin 2 → ℝ

def A (s : ℝ) : M := !![1, 0; 0, s]
def x (t : ℝ) : V := ![cos t, sin t]
def y (s t : ℝ) : V := A s *ᵥ x t
def P (s t : ℝ) : M := Matrix.of fun i j => y s t i * y s t j / den (s^2) t
def error (s t : ℝ) := ∑ i, ∑ j, ((A s - P s t * A s) i j)^2

lemma norm_sq (s t : ℝ) : y s t ⬝ᵥ y s t = den (s^2) t := by
  simp [y, A, x, dotProduct, mulVec, Fin.sum_univ_two, den]
  ring

lemma project {s : ℝ} (hs : 0 < s) (t : ℝ) :
    y s t ≠ 0 ∧ ∀ v : V, P s t *ᵥ v ∈ Submodule.span ℝ {y s t} ∧
      (v - P s t *ᵥ v) ⬝ᵥ y s t = 0 := by
  have h := den_pos (sq_pos_of_pos hs) t
  constructor
  · intro hy
    rw [← norm_sq, hy, zero_dotProduct] at h
    exact lt_irrefl _ h
  intro v
  have eq : P s t *ᵥ v = (v ⬝ᵥ y s t / den (s^2) t) • y s t := by
    funext i
    simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [eq]
  refine ⟨Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
  rw [sub_dotProduct, smul_dotProduct, norm_sq, smul_eq_mul, div_mul_cancel₀ _ h.ne', sub_self]

lemma squared {s : ℝ} (hs : 0 < s) (t : ℝ) :
    error s t = s^2 / den (s^2) t := by
  have h := den_pos (sq_pos_of_pos hs) t
  simp only [error, Matrix.sub_apply, Matrix.mul_apply]
  simp [P, y, A, x, mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  unfold den
  linear_combination s^2 * (cos t ^ 2 + s^2 * sin t ^ 2) * sin_sq_add_cos_sq t
