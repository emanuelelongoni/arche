import Arche.Lessons.Thue.Shared
import Arche.Lessons.Thue.Wronskian
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Some early derivative of the auxiliary polynomial is not zero at two rational numbers. -/

namespace Arche.Lessons.Thue.Nonvanishing

open Polynomial

/-- A zero of `f` is irrational. -/
theorem irrational {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f) (r : ℚ) : α ≠ r := by
  rintro rfl
  have hr : (f.map (Int.castRingHom ℚ)).IsRoot r := by
    have := h.root
    rw [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
    have e : aeval ((r : ℚ) : ℝ) f = ((aeval r f : ℚ) : ℝ) :=
      aeval_algebraMap_apply (A := ℚ) ℝ r f
    rw [e] at this
    exact_mod_cast this
  have hd := degree_eq_one_of_irreducible_of_root h.irreducible_map hr
  have := h.two_le
  rw [h.monic.degree_map, degree_eq_natDegree h.monic.ne_zero] at hd
  have : f.natDegree = 1 := by exact_mod_cast hd
  omega

/-- An irreducible polynomial has only simple zeros. So a rational polynomial with a zero of
order `n` at `α` is divisible by the `n`-th power of the minimal polynomial. -/
theorem pow_dvd {α : ℝ} {F G : ℚ[X]} (hF : Irreducible F) (hα : aeval α F = 0) (hG : G ≠ 0)
    {n : ℕ} (hn : (X - C α) ^ n ∣ G.map (algebraMap ℚ ℝ)) : F ^ n ∣ G := by
  obtain ⟨e, H, hH, rfl⟩ := WfDvdMonoid.max_power_factor hG hF
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hG
  have hc : aeval α H ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := (hF.coprime_iff_not_dvd).2 hH
    have := congrArg (aeval α) huv
    simp [hα, h0] at this
  have hF0 : F.map (algebraMap ℚ ℝ) ≠ 0 := by simpa using hF.ne_zero
  have hH0' : H.map (algebraMap ℚ ℝ) ≠ 0 := by simpa using hH0
  have h1 : rootMultiplicity α (F.map (algebraMap ℚ ℝ)) ≤ 1 :=
    rootMultiplicity_le_one_of_separable (hF.separable.map) α
  have h2 : rootMultiplicity α (H.map (algebraMap ℚ ℝ)) = 0 := by
    apply rootMultiplicity_eq_zero
    rwa [IsRoot.def, eval_map, ← aeval_def]
  have h3 := (le_rootMultiplicity_iff (by simpa using hG)).2 hn
  rw [Polynomial.map_mul, Polynomial.map_pow, rootMultiplicity_mul
    (mul_ne_zero (pow_ne_zero _ hF0) hH0'), h2, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots] at h3
  have : n ≤ e := by nlinarith
  exact (pow_dvd_pow F this).mul_right _

/-- The polynomial `P(X, α) = A + α B`. -/
noncomputable def atPoint (α : ℝ) (A B : ℚ[X]) : ℝ[X] :=
  A.map (algebraMap ℚ ℝ) + C α * B.map (algebraMap ℚ ℝ)

/-- `P(X, α)` has a zero of order at least `k` at `α`. -/
theorem order_atPoint {α : ℝ} {A B : ℚ[X]} {k : ℕ} (hz : ∀ j < k, value A B j α α = 0) :
    (X - C α) ^ k ∣ atPoint α A B := by
  have h : X ^ k ∣ taylor α (atPoint α A B) := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [taylor_coeff, atPoint, map_add, ← smul_eq_C_mul, map_smul, hasseDeriv_map,
      hasseDeriv_map, eval_add, eval_smul, eval_map, eval_map, ← aeval_def, ← aeval_def]
    exact hz j hj
  obtain ⟨q, hq⟩ := h
  refine ⟨taylor (-α) q, taylor_injective α ?_⟩
  rw [hq, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor]
  simp

/-- Step 1. The two parts are independent. -/
theorem independent {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f) {δ : ℝ} (hδ : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℚ[X]} (hP : A ≠ 0 ∨ B ≠ 0)
    (hA : (A.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hB : (B.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hz : ∀ j < k, value A B j α α = 0) : LinearIndependent ℚ ![A, B] := by
  by_contra hdep
  obtain ⟨G, u, w, hG, hAG, hBG, huw, hdeg⟩ : ∃ (G : ℚ[X]) (u w : ℚ), G ≠ 0 ∧ A = C u * G ∧
      B = C w * G ∧ (u ≠ 0 ∨ w ≠ 0) ∧ (G.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2 := by
    by_cases hA0 : A = 0
    · exact ⟨B, 0, 1, by tauto, by simp [hA0], by simp, by simp, hB⟩
    · rw [LinearIndependent.pair_iff' hA0] at hdep
      push Not at hdep
      obtain ⟨a, ha⟩ := hdep
      exact ⟨A, 1, a, hA0, by simp, by rw [← ha, smul_eq_C_mul], by simp, hA⟩
  have hne : (u : ℝ) + α * w ≠ 0 := by
    intro h0
    by_cases hw : w = 0
    · subst hw
      have : (u : ℝ) = 0 := by simpa using h0
      have : u = 0 := by exact_mod_cast this
      tauto
    · apply irrational h (-u / w)
      have : (w : ℝ) ≠ 0 := by exact_mod_cast hw
      push_cast
      field_simp
      linarith
  have hL : atPoint α A B = C ((u : ℝ) + α * w) * G.map (algebraMap ℚ ℝ) := by
    rw [atPoint, hAG, hBG]
    simp only [Polynomial.map_mul, map_C, C_add, C_mul, eq_ratCast]
    ring
  have hd : (X - C α) ^ k ∣ G.map (algebraMap ℚ ℝ) := by
    have := order_atPoint hz
    rwa [hL, IsUnit.dvd_mul_left (isUnit_C.2 hne.isUnit)] at this
  have hroot : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by
    have := h.root
    rwa [← algebraMap_int_eq, aeval_map_algebraMap]
  have hf := natDegree_le_of_dvd (pow_dvd h.irreducible_map hroot hG hd) hG
  rw [natDegree_pow, h.monic.natDegree_map] at hf
  have hf' : (k : ℝ) * f.natDegree ≤ G.natDegree := by exact_mod_cast hf
  have h2 : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast h.two_le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (f.natDegree : ℝ) * k := by positivity
  nlinarith

/-- Step 2. The order of the Wronskian at a rational number is at most `δ d k + d`. -/
theorem order_wronskian {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f) {δ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) {A B : ℚ[X]}
    (hA : (A.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hB : (B.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hz : ∀ j < k, value A B j α α = 0) (hW : wronskian A B ≠ 0) (r : ℚ) :
    (rootMultiplicity r (wronskian A B) : ℝ) ≤ δ * f.natDegree * k + f.natDegree := by
  set ℓ := rootMultiplicity r (wronskian A B)
  have hL := order_atPoint hz
  have hWL : (wronskian A B).map (algebraMap ℚ ℝ) =
      atPoint α A B * derivative (B.map (algebraMap ℚ ℝ)) -
        derivative (atPoint α A B) * B.map (algebraMap ℚ ℝ) := by
    simp only [wronskian, atPoint, Polynomial.map_sub, Polynomial.map_mul, derivative_map,
      derivative_add, derivative_mul, derivative_C]
    ring
  have hd : (X - C α) ^ (k - 1) ∣ (wronskian A B).map (algebraMap ℚ ℝ) := by
    rw [hWL]
    exact dvd_sub (((pow_dvd_pow _ (Nat.sub_le k 1)).trans hL).mul_right _)
      ((pow_sub_one_dvd_derivative_of_pow_dvd hL).mul_right _)
  have hroot : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by
    have := h.root
    rwa [← algebraMap_int_eq, aeval_map_algebraMap]
  have h1 := pow_dvd h.irreducible_map hroot hW hd
  have hcop : IsCoprime (X - C r) (f.map (Int.castRingHom ℚ)) := by
    rw [(irreducible_X_sub_C r).coprime_iff_not_dvd, dvd_iff_isRoot]
    intro hr
    have hd := degree_eq_one_of_irreducible_of_root h.irreducible_map hr
    have := h.two_le
    rw [h.monic.degree_map, degree_eq_natDegree h.monic.ne_zero] at hd
    have : f.natDegree = 1 := by exact_mod_cast hd
    omega
  have h2 := (hcop.pow (m := ℓ) (n := k - 1)).mul_dvd (pow_rootMultiplicity_dvd _ r) h1
  have h3 := natDegree_le_of_dvd h2 hW
  rw [((monic_X_sub_C r).pow ℓ).natDegree_mul ((h.monic.map _).pow _), natDegree_pow,
    natDegree_pow, natDegree_X_sub_C, h.monic.natDegree_map] at h3
  have h4 := natDegree_wronskian_lt_add hW
  have h5 : ((ℓ * 1 + (k - 1 : ℕ) * f.natDegree : ℕ) : ℝ) ≤ A.natDegree + B.natDegree := by
    exact_mod_cast (h3.trans h4.le)
  push_cast [Nat.cast_sub hk] at h5
  nlinarith

/-- The derivatives of the Wronskian are sums of integral multiples of the polynomials
`A⁽ⁱ⁾ B⁽ⁱ'⁾ - A⁽ⁱ'⁾ B⁽ⁱ⁾` with `i + i' = n + 1`. -/
theorem derivative_wronskian (A B : ℚ[X]) (n : ℕ) :
    derivative^[n] (wronskian A B) ∈ AddSubgroup.closure
      {p | ∃ i i' : ℕ, i + i' = n + 1 ∧ p = derivative^[i] A * derivative^[i'] B -
        derivative^[i'] A * derivative^[i] B} := by
  induction n with
  | zero => exact AddSubgroup.subset_closure ⟨0, 1, rfl, by simp [wronskian]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize derivative^[n] (wronskian A B) = q at ih
    induction ih using AddSubgroup.closure_induction with
    | mem p hp =>
      obtain ⟨i, i', hi, rfl⟩ := hp
      have : derivative (derivative^[i] A * derivative^[i'] B -
          derivative^[i'] A * derivative^[i] B) =
          (derivative^[i + 1] A * derivative^[i'] B - derivative^[i'] A * derivative^[i + 1] B) +
          (derivative^[i] A * derivative^[i' + 1] B -
            derivative^[i' + 1] A * derivative^[i] B) := by
        simp only [derivative_sub, derivative_mul, Function.iterate_succ_apply']
        ring
      rw [this]
      exact add_mem (AddSubgroup.subset_closure ⟨i + 1, i', by omega, rfl⟩)
        (AddSubgroup.subset_closure ⟨i, i' + 1, by omega, rfl⟩)
    | zero => simp
    | add p q _ _ hp hq => rw [derivative_add]; exact add_mem hp hq
    | neg p _ hp => rw [derivative_neg]; exact neg_mem hp

/-- Step 3. If the order of the Wronskian at `r₁` is `ℓ`, some `P_j` with `j ≤ ℓ + 1` is not zero
at `(r₁, r₂)`. -/
theorem exists_le_order {A B : ℚ[X]} (hW : wronskian A B ≠ 0) (r₁ r₂ : ℚ) :
    ∃ j ≤ rootMultiplicity r₁ (wronskian A B) + 1, value A B j r₁ r₂ ≠ 0 := by
  by_contra! hcon
  apply lt_irrefl (rootMultiplicity r₁ (wronskian A B))
  rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative hW]
  intro n hn
  have hv (i : ℕ) (hi : i ≤ n + 1) :
      eval r₁ (derivative^[i] A) = -(r₂ * eval r₁ (derivative^[i] B)) := by
    have := factorial_mul_value A B i r₁ r₂
    rw [hcon i (by omega), mul_zero, coe_aeval_eq_eval] at this
    linarith
  have hmem := derivative_wronskian A B n
  rw [IsRoot.def]
  generalize derivative^[n] (wronskian A B) = q at hmem
  induction hmem using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨i, i', hi, rfl⟩ := hp
    rw [eval_sub, eval_mul, eval_mul, hv i (by omega), hv i' (by omega)]
    ring
  | zero => simp
  | add p q _ _ hp hq => rw [eval_add, hp, hq, add_zero]
  | neg p _ hp => rw [eval_neg, hp, neg_zero]

/-- nt.thue.nonvanishing.proof. If `P = A + Y B` is not zero, has rational coefficients and degrees
at most `(1 + δ) d k / 2` in `X`, and `P_j(α, α) = 0` for `j < k`, then for all rational numbers
`r₁, r₂` there is `j ≤ δ d k + d + 1` with `P_j(r₁, r₂) ≠ 0`. -/
theorem nonvanishing {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f) {δ : ℝ} (_hδ0 : 0 < δ) (hδ : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℚ[X]} (hP : A ≠ 0 ∨ B ≠ 0)
    (hA : (A.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hB : (B.natDegree : ℝ) ≤ (1 + δ) * f.natDegree * k / 2)
    (hz : ∀ j < k, value A B j α α = 0) (r₁ r₂ : ℚ) :
    ∃ j : ℕ, (j : ℝ) ≤ δ * f.natDegree * k + f.natDegree + 1 ∧ value A B j r₁ r₂ ≠ 0 := by
  have hW : wronskian A B ≠ 0 := by
    have := (Wronskian.linearIndependent_iff_wronskian_ne_zero _).1
      (independent h hδ hk hP hA hB hz)
    rwa [Wronskian.wronskian_two] at this
  obtain ⟨j, hj, hne⟩ := exists_le_order hW r₁ r₂
  refine ⟨j, ?_, hne⟩
  have h1 := order_wronskian h hk hA hB hz hW r₁
  have h2 : (j : ℝ) ≤ rootMultiplicity r₁ (wronskian A B) + 1 := by exact_mod_cast hj
  linarith

end Arche.Lessons.Thue.Nonvanishing
