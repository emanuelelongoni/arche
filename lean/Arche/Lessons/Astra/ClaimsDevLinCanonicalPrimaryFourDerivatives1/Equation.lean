import Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Shift

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Equation
open Real Polynomial

def family (n : ℕ) (l : ℝ) : degreeLT ℝ n →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := exp (l*x) * p.val.eval x
  map_add' p q := by ext x; simp [mul_add]
  map_smul' c p := by ext x; simp; ring

lemma dimension (n : ℕ) (l : ℝ) :
    Module.finrank ℝ (LinearMap.range (family n l)) = n := by
  have inj : Function.Injective (family n l) := by
    intro p q eq
    apply Subtype.ext
    apply Polynomial.funext
    intro x
    exact mul_left_cancel₀ (exp_ne_zero (l*x)) (congrFun eq x)
  rw [LinearMap.finrank_range_of_inj inj, (degreeLTEquiv ℝ n).finrank_eq]
  simp

def IVP (y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
  (∀ x, deriv (deriv y) x = 2 * deriv y x - y x) ∧ y 0 = 0 ∧ deriv y 0 = 1

lemma formula (a b x : ℝ) : HasDerivAt (fun t => exp t * (a + b*t))
    (exp x * (a+b + b*x)) x := by
  exact ((Real.hasDerivAt_exp x).mul
    (((hasDerivAt_id' x).const_mul b).const_add a)).congr_deriv (by ring)

lemma example_mem : IVP (fun x => x * exp x) := by
  have e : (fun x => x * exp x) = fun t => exp t * (0 + 1*t) := by ext; ring
  have d (a b : ℝ) : deriv (fun t => exp t * (a + b*t)) =
      fun x => exp x * (a+b + b*x) := funext fun x => (formula a b x).deriv
  rw [e, IVP, d, d]
  exact ⟨fun x => (formula _ _ x).differentiableAt, fun x => (formula _ _ x).differentiableAt,
    fun x => by ring, by simp, by simp⟩

lemma determined (y : ℝ → ℝ) (iv : IVP y)
    (poly : ∃ p : ℝ[X], p ∈ degreeLT ℝ 2 ∧ ∀ x, y x = exp (1*x) * p.eval x) :
    y = fun x => x * exp x := by
  obtain ⟨p,hp,h⟩ := poly
  let c := degreeLTEquiv ℝ 2 ⟨p,hp⟩
  have e : y = fun t => exp t * (c 0 + c 1*t) := by
    ext x
    rw [h, eval_eq_sum_degreeLTEquiv hp, Fin.sum_univ_two]
    simp [c]
  obtain ⟨_,_,_,h0,h1⟩ := iv
  rw [e] at h0 h1 ⊢
  simp at h0
  rw [(formula _ _ _).deriv] at h1
  simp [h0] at h1
  ext x
  rw [h0,h1]
  ring

open Shift

lemma special (y : ℝ → ℝ) : IVP y ↔ y = fun x => x * exp x := by
  refine ⟨fun h => determined y h ((solutions 2 1 y).mp ?_), by rintro rfl; exact example_mem⟩
  obtain ⟨hy,hd,he,_,_⟩ := h
  constructor
  · intro j hj
    interval_cases j
    · exact hy
    · exact hd
  · have s : shift 1 y = deriv y - y := by ext; simp [shift]
    change shift 1 (shift 1 y) = 0
    rw [s]
    ext x
    simp only [shift, deriv_sub (hd x) (hy x), Pi.sub_apply, Pi.zero_apply, he]
    ring

theorem certificate (n : ℕ) (l : ℝ) :
    (∀ y : ℝ → ℝ, diffN n y ∧ (shift l)^[n] y = 0 ↔
      ∃ p : ℝ[X], p.degree < n ∧ ∀ x, y x = exp (l*x) * p.eval x) ∧
    (∃ S : Submodule ℝ (ℝ → ℝ), (∀ y, y ∈ S ↔ diffN n y ∧ (shift l)^[n] y = 0) ∧
      Module.finrank ℝ S = n) ∧
    (∀ y, IVP y ↔ y = fun x => x * exp x) := by
  refine ⟨fun y => by simpa only [mem_degreeLT] using solutions n l y,
    ⟨LinearMap.range (family n l), ?_, dimension n l⟩, special⟩
  intro y
  rw [solutions]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property,fun _ => rfl⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨⟨p,hp⟩, (funext e).symm⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Equation
