import Arche.Lessons.ComplexAnalysis.Analytic
import Arche.Lessons.Next.CxPlane.RootsOfUnity


namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Mean

open Arche.Lessons.Next.CxPlane.RootsOfUnity
open Arche.Lessons.ComplexAnalysis.Analytic
open Metric Finset
noncomputable section

def avg (n : ℕ) (f : ℂ → ℂ) := (∑ w ∈ Ω n, f w) / (n:ℂ)

lemma monomial {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ w ∈ Ω n, w^k = if n ∣ k then (n:ℂ) else 0 := by
  have e (w : ℂ) (hw : w ∈ Ω n) : w^k = w^(k % n) := by
    calc
      _ = w^(k % n + n*(k/n)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,(mem_Ω hn w).mp hw,one_pow,mul_one]
  rw [sum_congr rfl e]
  split_ifs with h
  · simp [Nat.mod_eq_zero_of_dvd h,card_Ω hn]
  · have h₀ : 0 < k % n := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
    have h₁ := Nat.mod_lt k hn
    simpa only [zpow_natCast] using sum_zpow hn (m := (k % n : ℕ)) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₀) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₁)

lemma extract {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ w ∈ Ω n, HasSum (fun k => a k * w^k) (f w)) :
    HasSum (fun j => a ((j+1)*n)) (avg n f - a 0) := by
  have step : HasSum (fun k => if n ∣ k then a k else 0) (avg n f) := by
    refine ((hasSum_sum (s := Ω n) h).div_const (n:ℂ)).congr_fun ?_
    intro k
    rw [← mul_sum,monomial hn]
    split_ifs <;> simp [hn.ne']
  have inj : Function.Injective (fun j : ℕ => j*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hn e
  have sub : HasSum (fun j => a (j*n)) (avg n f) := by
    have e := (inj.hasSum_iff (f := fun k => if n ∣ k then a k else 0) (by
      intro k hk
      exact ite_eq_right fun ⟨j,hj⟩ => hk ⟨j,(Nat.mul_comm _ _).trans hj.symm⟩)).mpr step
    simpa [Function.comp_def] using e
  simpa using (hasSum_nat_add_iff' 1).mpr sub


lemma tailBound {n : ℕ} (hn : 0 < n) {r M : ℝ} (hr : 1 < r) :
    HasSum (fun j : ℕ => M/r^((j+1)*n)) (M/(r^n-1)) := by
  have hp := one_lt_pow₀ hr hn.ne'
  have h := (hasSum_geometric_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hp.le)) (inv_lt_one_of_one_lt₀ hp)).mul_left (M/r^n)
  have e : M/r^n * (1-(r^n)⁻¹)⁻¹ = M/(r^n-1) := by
    have := sub_pos.mpr hp
    have : 0 < r := zero_lt_one.trans hr
    rw [show 1-(r^n)⁻¹ = (r^n-1)/r^n by field_simp]
    field_simp
  rw [e] at h
  refine h.congr_fun fun j => ?_
  rw [Nat.mul_comm (j+1),pow_mul,pow_succ,inv_pow]
  ring

lemma threshold : IsLeast {n : ℕ | 0 < n ∧ 1/((2:ℝ)^n-1) < 1/10^6} 20 := by
  refine ⟨by norm_num,?_⟩
  rintro n ⟨hn,lt⟩
  by_contra! h
  have h1 := one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hn.ne'
  have e := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show n ≤ 19 by omega)
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at lt
  linarith

theorem certificate {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) {n : ℕ} (hn : 0 < n) :
    HasSum (fun j : ℕ => taylor f 0 ((j+1)*n)) (avg n f - f 0) ∧
    (∀ r M : ℝ, 1 < r → r < R → (∀ w ∈ sphere (0:ℂ) r, ‖f w‖ ≤ M) →
      ‖avg n f - f 0‖ ≤ M/(r^n-1)) ∧
    IsLeast {k : ℕ | 0 < k ∧ 1/((2:ℝ)^k-1) < 1/10^6} 20 := by
  have sums (w : ℂ) (hw : w ∈ Ω n) : HasSum (fun k => taylor f 0 k * w^k) (f w) := by
    have e := Complex.norm_eq_one_of_pow_eq_one ((mem_Ω hn w).mp hw) hn.ne'
    have h : w ∈ ball (0:ℂ) R := by simpa [mem_ball,e] using hR
    simpa using wholeDisc isOpen_ball hf (Set.Subset.refl _) w h
  have hx := extract hn sums
  rw [show taylor f 0 0 = f 0 by simp [taylor]] at hx
  refine ⟨hx,?_,threshold⟩
  intro r M hr hrR hM
  apply hx.norm_le_of_bounded (tailBound (M := M) hn hr)
  intro j
  have rp := zero_lt_one.trans hr
  rw [← independent isOpen_ball hf rp (closedBall_subset_ball hrR)]
  exact coefficientBound rp hM _

end

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Mean
