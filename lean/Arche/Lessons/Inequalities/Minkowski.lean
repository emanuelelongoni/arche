import Mathlib
import Arche.Lessons.Inequalities.Holder
import Arche.Lessons.Inequalities.Convex

namespace Arche.Lessons.Inequalities.Minkowski
open Finset Real Arche.Lessons.Inequalities.Holder

variable {n : ℕ} {a b : Fin n → ℝ} {p : ℝ}

/-- ana.ineq.minkowski.proof-by-holder -/
theorem byHolder (hp : 1 ≤ p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    size p (fun i => a i+b i) ≤ size p a + size p b := by
  rcases hp.eq_or_lt with rfl|h
  · simp [size, sum_add_distrib]
  have P : 0 < p := by linarith
  have D := sub_pos.mpr h
  let c := fun i => a i+b i
  have hc (i) : 0 ≤ c i := add_nonneg (ha i) (hb i)
  let q := p/(p-1)
  have Q : 1 < q := (one_lt_div D).mpr (by linarith)
  have conj : 1/p + 1/q = 1 := by unfold q; field_simp; ring
  have eq : (p-1)*q = p := mul_div_cancel₀ _ D.ne'
  let d := fun i => c i ^ (p-1)
  have hd (i) : 0 ≤ d i := rpow_nonneg (hc i) _
  have normD : size q d = size p c ^ (p-1) := by
    unfold size d
    simp_rw [← rpow_mul (hc _) (p-1) q, eq]
    rw [← rpow_mul (sum_nonneg fun i _ => rpow_nonneg (hc i) p)]
    congr 1
    unfold q
    field_simp
  have A := holder h Q conj ha hd
  have B := holder h Q conj hb hd
  have split : size p c ^ p = ∑ i, a i*d i + ∑ i, b i*d i := by
    rw [size_pow hc P, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul]
    change c i ^ p = c i * c i ^ (p-1)
    calc
      _ = c i ^ ((1 : ℝ)+(p-1)) := by ring_nf
      _ = _ := by rw [rpow_add_of_nonneg (hc i) zero_le_one D.le, rpow_one]
  have bound := add_le_add A B
  rw [← split, ← add_mul, normD] at bound
  rcases (size_nn hc p).eq_or_lt with z|s
  · change size p c ≤ _
    rw [← z]
    exact add_nonneg (size_nn ha p) (size_nn hb p)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos s (p-1))
  have ident : size p c ^ p = size p c * size p c ^ (p-1) := by
    conv => lhs; arg 2; rw [show p = 1+(p-1) by ring]
    rw [rpow_add s, rpow_one]
  rwa [ident] at bound

/-- ana.ineq.minkowski.proof-by-a-convex-ball -/
theorem byBall (hp : 1 ≤ p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    size p (fun i => a i+b i) ≤ size p a + size p b := by
  have P : 0 < p := by linarith
  rcases (size_nn ha p).eq_or_lt with z|A
  · rw [← z]; simp [vanish ha P z.symm]
  rcases (size_nn hb p).eq_or_lt with z|B
  · rw [← z]; simp [vanish hb P z.symm]
  have ball (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
      (U : ∑ i, u i ^ p = 1) (V : ∑ i, v i ^ p = 1)
      (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ∑ i, (t*u i+(1-t)*v i)^p ≤ 1 := by
    have e := sum_le_sum (s := univ) fun i _ => Convex.power hp (hu i) (hv i) ht ht'
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, U, V] at e
    linarith
  let t := size p a / (size p a + size p b)
  have S := add_pos A B
  have e := ball _ _ (fun i => div_nonneg (ha i) A.le) (fun i => div_nonneg (hb i) B.le)
    (unitSum ha P A) (unitSum hb P B) t (div_nonneg A.le S.le)
    ((div_le_one S).mpr (by linarith))
  have mix (i) : t*(a i/size p a)+(1-t)*(b i/size p b) =
      (a i+b i)/(size p a+size p b) := by
    unfold t
    field_simp
    ring
  have hc (i) := add_nonneg (ha i) (hb i)
  simp_rw [mix, div_rpow (hc _) S.le] at e
  rw [← sum_div, div_le_one (rpow_pos_of_pos S p)] at e
  have root := rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (hc i) p) e
    (by positivity : 0 ≤ 1/p)
  rw [one_div, rpow_rpow_inv S.le P.ne'] at root
  simpa only [size, one_div] using root

end Arche.Lessons.Inequalities.Minkowski
