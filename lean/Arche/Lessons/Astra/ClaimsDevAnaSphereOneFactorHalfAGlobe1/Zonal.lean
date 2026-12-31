import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rodrigues

/-! The angular equation for Legendre polynomials about every center. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Zonal

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open MvPolynomial
open Arche.Lessons.Approximation.Legendre (P)


def dot (a : S) : Poly :=
  C (a.val 0 : ℂ) * X 0 + C (a.val 1 : ℂ) * X 1 + C (a.val 2 : ℂ) * X 2

def sub (a : S) : Polynomial ℝ →+* Poly :=
  Polynomial.eval₂RingHom (C.comp Complex.ofRealHom) (dot a)

@[simp] lemma sub_X (a : S) : sub a Polynomial.X = dot a := by
  simp [sub]

@[simp] lemma sub_C (a : S) (r : ℝ) : sub a (Polynomial.C r) = C (r:ℂ) := by
  simp [sub]

lemma dot_value (a x : S) : ev x.val (dot a) = (height a x : ℂ) := by
  simp [dot, height, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma sub_value (a x : S) (q : Polynomial ℝ) :
    ev x.val (sub a q) = ((q.eval (height a x) : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n r => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [dot_value]

lemma Lmul (i j : Fin 3) (p q : Poly) :
    L i j (p*q) = L i j p * q + p * L i j q := by
  unfold L
  rw [pderiv_mul, pderiv_mul]
  ring

lemma chain (i j : Fin 3) (a : S) (q : Polynomial ℝ) :
    L i j (sub a q) = sub a (Polynomial.derivative q) * L i j (dot a) := by
  induction q using Polynomial.induction_on with
  | C r => simp [L]
  | add p q hp hq =>
    rw [map_add, show ∀ u v, L i j (u + v) = L i j u + L i j v from
      fun u v => by unfold L; rw [map_add,map_add]; ring, hp, hq, map_add, map_add, add_mul]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Lmul, ih, sub_X]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul, sub_X]
    ring

lemma second (i j : Fin 3) (a : S) (q : Polynomial ℝ) :
    L i j (L i j (sub a q)) =
      sub a (Polynomial.derivative (Polynomial.derivative q)) * (L i j (dot a)) ^ 2 +
      sub a (Polynomial.derivative q) * L i j (L i j (dot a)) := by
  rw [chain, Lmul, chain]
  ring

lemma dot_angular (a : S) : angular (dot a) = -2 * dot a := by
  simp only [angular, L, dot, map_add, map_sub, pderiv_mul,
    pderiv_X, pderiv_C, Pi.single_apply, map_zero]
  norm_num
  ring

lemma unit_sq (a : S) :
    (a.val 0 : ℂ) ^ 2 + (a.val 1 : ℂ) ^ 2 + (a.val 2 : ℂ) ^ 2 = 1 := by
  have h : ‖a.val‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
  exact_mod_cast h

lemma norm_L (a x : S) :
    (ev x.val (L 0 1 (dot a))) ^ 2 + (ev x.val (L 0 2 (dot a))) ^ 2 +
      (ev x.val (L 1 2 (dot a))) ^ 2 = 1 - (ev x.val (dot a)) ^ 2 := by
  have h := congrArg₂ (· * ·) (unit_sq a) (unit_sq x)
  simp only [L, dot, map_add, pderiv_C_mul, pderiv_X, Pi.single_apply,
    map_sub, map_mul, ev_C, ev_X]
  norm_num
  linear_combination h

lemma angular_sub (a x : S) (q : Polynomial ℝ) :
    ev x.val (angular (sub a q)) = ev x.val (sub a (Rodrigues.D q)) := by
  have hd := congrArg (ev x.val) (dot_angular a)
  simp only [angular, map_add, map_mul, map_neg, map_ofNat] at hd
  simp only [angular, second, Rodrigues.D, map_add, map_mul, map_pow, map_sub, map_one,
    map_ofNat, sub_X]
  linear_combination ev x.val (sub a (Polynomial.derivative (Polynomial.derivative q))) *
    norm_L a x + ev x.val (sub a (Polynomial.derivative q)) * hd

theorem eigen (l : ℕ) (a : S) : Eigen l (zonal l a) := by
  refine ⟨sub a (P l), funext (fun x => (sub_value a x _).symm), fun x => ?_⟩
  change ev x.val (angular (sub a (P l))) = _
  rw [angular_sub, Rodrigues.equation]
  simp only [map_neg, map_mul, map_add, map_one, map_natCast, sub_value, zonal]

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Zonal
