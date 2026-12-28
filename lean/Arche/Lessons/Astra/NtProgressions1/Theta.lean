import Arche.Lessons.Astra.NtProgressions1.Line
import Mathlib

namespace Arche.Lessons.Astra.NtProgressions1.Theta
noncomputable section
open ArithmeticFunction DirichletCharacter Finset Filter Topology
open scoped LSeries.notation

variable {q : ℕ}

def weight (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0

/-- The higher prime powers left over in the logarithmic derivative. -/
def higher (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

lemma higher_pos (n : ℕ) : 0 ≤ higher n := by
  unfold higher
  split
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma higher_sum (n : ℕ) : ∑ i ∈ Icc 0 n, higher i =
    Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.Prime
  · simp [higher,hi,vonMangoldt_apply_prime hi]
  · simp [higher,hi]

/-- Absolute convergence on the open half-plane follows by grouping the
positive majorant up to x: the higher powers have total weight O(√x). -/
lemma summable (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2 < s.re) :
    LSeriesSummable (↗χ * ↗higher) s := by
  apply DirichletCharacter.LSeriesSummable_mul
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ higher_pos (by norm_num) hs
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards with n
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i _ => higher_pos i),
    Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.sqrt_eq_rpow]
  refine le_trans ?_ (hC n)
  rw [← higher_sum]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc zero_le_one le_rfl)
    (fun i _ _ => higher_pos i)

def R (χ : DirichletCharacter ℂ q) := LSeries (↗χ * ↗higher)

lemma remainder (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (R χ) s := by
  apply LSeries_analyticOnNhd
  have le : LSeries.abscissaOfAbsConv (↗χ * ↗higher) ≤ ((1/2:ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy => summable χ hy
  exact le.trans_lt (EReal.coe_lt_coe hs)

def twist (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  ↗χ * ↗vonMangoldt - ↗χ * ↗higher

variable [NeZero q]

lemma orth (a : ZMod q) (ha : IsUnit a) :
    ↗(weight a) = (q.totient : ℂ)⁻¹ •
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ • twist χ := by
  funext n
  simp only [Pi.smul_apply,Finset.sum_apply,twist,Pi.sub_apply,Pi.mul_apply,smul_eq_mul]
  by_cases hp : n.Prime
  · simp only [higher,hp,ite_true,Complex.ofReal_zero,mul_zero,sub_zero,← mul_assoc,
      ← sum_mul,sum_char_inv_mul_char_eq ℂ ha,vonMangoldt_apply_prime hp]
    have hn : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    by_cases h : (n : ZMod q) = a
    · simp [weight,h,hp,hn]
    · simp [weight,h,hp,Ne.symm h]
  · simp [higher,weight,hp]

/-- Step 1: the character mean with the higher prime powers removed. -/
theorem mean (a : ZMod q) (ha : IsUnit a) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(weight a) s =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * (-deriv (LFunction χ) s / LFunction χ s - R χ s) := by
  have half : 1/2 < s.re := by linarith
  have cv (χ : DirichletCharacter ℂ q) : LSeriesSummable (twist χ) s :=
    (LSeriesSummable_twist_vonMangoldt χ hs).sub (summable χ half)
  rw [orth a ha,LSeries_smul,LSeries_sum (fun χ _ => (cv χ).smul (χ a⁻¹))]
  congr 1
  apply sum_congr rfl
  intro χ _
  rw [LSeries_smul,twist,LSeries_sub (LSeriesSummable_twist_vonMangoldt χ hs)
    (summable χ half),LSeries_twist_vonMangoldt_eq χ hs,
    deriv_LFunction_eq_deriv_LSeries χ hs,LFunction_eq_LSeries χ hs]
  rfl

open scoped Classical

/-- Cancel the single simple pole before differentiating logarithmically. -/
def regular (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

lemma regular_entire (χ : DirichletCharacter ℂ q) : Differentiable ℂ (regular χ) := by
  unfold regular
  split
  · exact differentiable_LFunctionTrivChar₁ q
  · exact differentiable_LFunction ‹χ ≠ 1›

lemma regular_ne (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    regular χ s ≠ 0 := by
  have nz (h : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
    rcases hs.eq_or_lt with e|e
    · exact Line.reOne χ e.symm h
    · rw [LFunction_eq_LSeries χ e]
      exact LSeries_ne_zero_of_one_lt_re χ e
  by_cases principal : χ = 1
  · subst χ
    rw [regular,ite_eq_left rfl]
    by_cases h : s = 1
    · subst s; exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [LFunctionTrivChar₁,Function.update_of_ne h]
      exact mul_ne_zero (sub_ne_zero.mpr h) (nz (Or.inr h))
  · rw [regular,ite_eq_right principal]
    exact nz (Or.inl principal)

def extension (a : ZMod q) (s : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
    χ a⁻¹ * (-deriv (regular χ) s / regular χ s - R χ s)

lemma extendsAt (a : ZMod q) {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (extension a) s := by
  unfold extension
  refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun χ _ => ?_)
  have reg := (regular_entire χ).analyticAt s
  exact analyticAt_const.fun_mul (((reg.deriv.fun_neg).fun_div reg (regular_ne χ hs)).fun_sub
    (remainder χ (by linarith)))

lemma correction (a : ZMod q) (ha : IsUnit a) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    χ a⁻¹ * (-deriv (regular χ) s / regular χ s - R χ s) =
      χ a⁻¹ * (-deriv (LFunction χ) s / LFunction χ s - R χ s) -
        (if χ = 1 then 1/(s-1) else 0) := by
  by_cases h : χ = 1
  · subst χ
    have ne : s ≠ 1 := by intro e; simp [e] at hs
    have nz : LFunctionTrivChar q s ≠ 0 := by
      rw [LFunctionTrivChar,LFunction_eq_LSeries _ hs]
      exact LSeries_ne_zero_of_one_lt_re _ hs
    have hi : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
    rw [regular,ite_eq_left rfl,ite_eq_left rfl,MulChar.one_apply hi,
      deriv_LFunctionTrivChar₁_apply_of_ne_one q ne,LFunctionTrivChar₁,Function.update_of_ne ne]
    unfold LFunctionTrivChar at *
    field_simp [sub_ne_zero.mpr ne]
    ring
  · simp [regular,h]

lemma extension_eq (a : ZMod q) (ha : IsUnit a) {s : ℂ} (hs : 1 < s.re) :
    extension a s = LSeries ↗(weight a) s - ↑(1 / (q.totient : ℝ)) / (s-1) := by
  rw [mean a ha hs,extension]
  simp_rw [correction a ha _ hs]
  rw [sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  push_cast
  ring

/-- Step 2: one open neighborhood of the entire closed half-plane. -/
theorem continuation (a : ZMod q) (ha : IsUnit a) :
    ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧
      DifferentiableOn ℂ (extension a) U ∧
      ∀ s : ℂ, 1 < s.re →
        extension a s = LSeries ↗(weight a) s - ↑(1 / (q.totient : ℝ)) / (s-1) :=
  ⟨_,isOpen_analyticAt ℂ (extension a), fun _ hs => extendsAt a hs,
    fun _ hs => (show AnalyticAt ℂ (extension a) _ from hs).differentiableAt.differentiableWithinAt,
    fun _ hs => extension_eq a ha hs⟩

omit [NeZero q] in
lemma weight_nonneg (a : ZMod q) (n : ℕ) : 0 ≤ weight a n := by
  unfold weight
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

omit [NeZero q] in
lemma weight_bound (a : ZMod q) (n : ℕ) :
    ∑ i ∈ range n, weight a i ≤ Real.log 4 * n := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
  rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 0 n) ?_
    (fun i _ _ => weight_nonneg a i)) ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hi).le⟩
  apply sum_le_sum
  intro i _
  by_cases hi : i.Prime
  · have pos := Real.log_nonneg (show (1:ℝ) ≤ i by exact_mod_cast hi.one_le)
    simp only [weight,hi,true_and,ite_true]
    split <;> first | exact le_rfl | exact pos
  · simp [weight,hi]

/-- Step 3: apply Wiener–Ikehara to just the primes of the chosen class. -/
theorem theta (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun x : ℝ =>
      (∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), Real.log p) / x)
      atTop (𝓝 (1 / (q.totient : ℝ))) := by
  obtain ⟨U,_,covers,diff,eq⟩ := continuation a ha
  have h : IsWienerIkehara (weight a) (Real.log 4) (1 / (q.totient : ℝ)) (extension a) :=
    ⟨weight_nonneg a,weight_bound a,diff.continuousOn.mono covers,fun _ hs => eq _ hs⟩
  apply (WienerIkehara.tendsto_sum_div h).congr
  intro x
  rw [Nat.range_eq_Icc_zero_sub_one _ (by omega),Nat.add_sub_cancel,sum_filter]
  rfl

end
end Arche.Lessons.Astra.NtProgressions1.Theta
