import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtProgressions2.Factor
noncomputable section

open Filter Finset
open scoped Topology
set_option maxHeartbeats 500000

def v (p : Nat.Primes) : ℝ := ZMod.χ₄ (p:ℕ)
def f (p : Nat.Primes) := (1-v p/(p:ℝ))⁻¹
def a (p : Nat.Primes) := Real.log (f p)

lemma val_le (p : Nat.Primes) : |v p| ≤ 1 := by
  simp only [v,ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

lemma p2 (p : Nat.Primes) : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le

lemma pos (p : Nat.Primes) : 0 < f p := by
  have hp := p2 p
  have h := (abs_le.mp (val_le p)).2
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith)))

lemma one (p : Nat.Primes) (h : (p:ℕ)%4 = 1) :
    f p = (p:ℝ)/(p-1:ℝ) ∧ 1/(p:ℝ) ≤ a p := by
  have hp := p2 p
  have he : v p = 1 := by simp [v,ZMod.χ₄_nat_one_mod_four h]
  constructor
  · rw [f,he]; field_simp
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (pos p))
    rw [f,he,inv_inv]
    linarith

lemma three (p : Nat.Primes) (h : (p:ℕ)%4 = 3) :
    f p = (p:ℝ)/(p+1:ℝ) ∧ 3/4 ≤ f p ∧ 1/(p:ℝ) ≤ 2*(-a p) := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ (p:ℕ) by omega)
  have he : v p = -1 := by simp [v,ZMod.χ₄_nat_three_mod_four h]
  have eq : f p = (p:ℝ)/(p+1:ℝ) := by rw [f,he]; field_simp; ring
  refine ⟨eq,?_,?_⟩
  · rw [eq]; field_simp; linarith
  · have l := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr (pos p))
    rw [Real.log_inv, inv_inv] at l
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    rw [eq]
    field_simp
    linarith

lemma small : Tendsto a cofinite (𝓝 0) := by
  have t : Tendsto (fun p : Nat.Primes => (p:ℕ)) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  have u : Tendsto (fun p : Nat.Primes => v p/(p:ℝ)) cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun p => ?_) ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp t))
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0 ≤ (p:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right (val_le p) (by positivity)
  have q := ((u.const_sub 1).inv₀ (by norm_num)).log (by norm_num)
  unfold a f
  simpa [Function.comp_def] using q

theorem right {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖-Complex.log (1 - χ p * (p:ℂ)^(-s))‖) ∧
    ∀ e : ℕ ≃ Nat.Primes,
      Tendsto (fun n => ∏ i ∈ range n, (1 - χ (e i) * (e i:ℂ)^(-s))⁻¹)
        atTop (𝓝 (χ.LFunction s)) := by
  refine ⟨(χ.summable_neg_log_one_sub_mul_prime_cpow hs).norm,fun e => ?_⟩
  rw [χ.LFunction_eq_LSeries hs]
  exact (e.hasProd_iff.mpr (χ.LSeries_eulerProduct_hasProd hs)).tendsto_prod_nat


end
end Arche.Lessons.Astra.NtProgressions2.Factor
