import Arche.Lessons.FiniteEquations.GaussSums

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.JacobiSums
open Shared

variable {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}
variable {ι : Type*} [Fintype ι] {χ : ι → MulChar F ℂ}

local notation "q" => Fintype.card F

omit [Fintype F] in
lemma psiSum (ψ : AddChar F ℂ) (t : ι → F) : ψ (∑ i, t i) = ∏ i, ψ (t i) :=
  map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (t i)) univ

/-- Step 1, first equation: multiply out and order by the sum of the variables. -/
lemma multiplyOut (ψ : AddChar F ℂ) (χ : ι → MulChar F ℂ) :
    ∏ i, g ψ (χ i) = ∑ b, J b χ * ψ b := by
  simp only [g]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← sum_fiberwise univ fun t : ι → F => ∑ i, t i]
  refine sum_congr rfl fun b _ => ?_
  rw [J, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, ← psiSum, (mem_filter.mp ht).2]

/-- Step 1, second equation: replace `tᵢ` by `b tᵢ`. -/
lemma scale (χ : ι → MulChar F ℂ) {b : F} (hb : b ≠ 0) :
    J b χ = val (∏ i, χ i) b * J 1 χ := by
  symm
  rw [J, J, mul_sum]
  refine sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulLeft₀ b hb) (fun t => ?_) fun t _ => ?_
  · have : ∑ i, b * t i = b ↔ ∑ i, t i = 1 := by rw [← mul_sum]; exact mul_eq_left₀ hb
    simpa using this.symm
  · change _ = ∏ i, val (χ i) (b * t i)
    simp only [val_mul, prod_mul_distrib, val_prod _ _ hb]

/-- Step 1, third equation. -/
lemma total [Nonempty ι] (hχ : ∀ i, χ i ≠ 1) : ∑ b, J b χ = 0 := by
  have h : ∏ i, ∑ t, val (χ i) t = ∑ b, J b χ := by
    rw [prod_univ_sum, Fintype.piFinset_univ, ← sum_fiberwise univ fun t : ι → F => ∑ i, t i]
    rfl
  rw [← h]
  exact prod_eq_zero (mem_univ (Classical.arbitrary ι)) (sum_val (hχ _))

/-- Step 2, the product of the characters is not constant. -/
lemma nontrivialProduct [Nonempty ι] (ψ : AddChar F ℂ) (hχ : ∀ i, χ i ≠ 1) (h : ∏ i, χ i ≠ 1) :
    J 0 χ = 0 ∧ ∏ i, g ψ (χ i) = J 1 χ * g ψ (∏ i, χ i) := by
  have rest : ∑ b ∈ univ.erase (0 : F), val (∏ i, χ i) b = 0 := by
    have := sum_val h
    rwa [← add_sum_erase _ _ (mem_univ (0 : F)), val_zero h, zero_add] at this
  have J0 : J 0 χ = 0 := by
    have t := total hχ
    rwa [← add_sum_erase _ _ (mem_univ (0 : F)),
      sum_congr rfl fun b hb => scale χ (ne_of_mem_erase hb), ← sum_mul, rest, zero_mul,
      add_zero] at t
  refine ⟨J0, ?_⟩
  rw [multiplyOut, g, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · rw [hb, J0, val_zero h]; ring
  · rw [scale χ hb]; ring

/-- Step 2, the product of the characters is constant. -/
lemma trivialProduct [Nonempty ι] (hψ : ψ ≠ 1) (hχ : ∀ i, χ i ≠ 1) (h : ∏ i, χ i = 1) :
    J 0 χ = -((q : ℂ) - 1) * J 1 χ ∧ ∏ i, g ψ (χ i) = -q * J 1 χ := by
  have same (b : F) (hb : b ≠ 0) : J b χ = J 1 χ := by rw [scale χ hb, h, val_eps, one_mul]
  have count : ((univ.erase (0 : F)).card : ℂ) = q - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have J0 : J 0 χ = -((q : ℂ) - 1) * J 1 χ := by
    have t := total hχ
    rw [← add_sum_erase _ _ (mem_univ (0 : F)),
      sum_congr rfl fun b hb => same b (ne_of_mem_erase hb), sum_const, nsmul_eq_mul, count] at t
    linear_combination t
  have rest : ∑ b ∈ univ.erase (0 : F), ψ b = -1 := by
    have := AddChar.sum_eq_zero_of_ne_one hψ
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), AddChar.map_zero_eq_one] at this
    linear_combination this
  refine ⟨J0, ?_⟩
  rw [multiplyOut, ← add_sum_erase _ _ (mem_univ (0 : F)),
    sum_congr rfl fun b hb => congrArg (· * ψ b) (same b (ne_of_mem_erase hb)), ← mul_sum, rest, J0,
    AddChar.map_zero_eq_one]
  ring

lemma q_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The absolute value of the product of the Gauss sums is `q^{k/2}`. -/
lemma size (hψ : ψ ≠ 1) (hχ : ∀ i, χ i ≠ 1) :
    ‖∏ i, g ψ (χ i)‖ = (q : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
  rw [norm_prod, prod_congr rfl fun i _ => GaussSums.size hψ (hχ i), prod_const, card_univ,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

lemma q_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos

/-- Both parts for every additive character that is not constant. -/
theorem general [Nonempty ι] (hψ : ψ ≠ 1) (hχ : ∀ i, χ i ≠ 1) :
    (∏ i, χ i ≠ 1 →
      (∀ b, J b χ = val (∏ i, χ i) b * ((∏ i, g ψ (χ i)) / g ψ (∏ i, χ i))) ∧ J 0 χ = 0 ∧
      ∀ b, b ≠ 0 → ‖J b χ‖ = (q : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2)) ∧
    (∏ i, χ i = 1 →
      J 0 χ = ((q : ℂ) - 1) / q * ∏ i, g ψ (χ i) ∧
      (∀ b, b ≠ 0 → J b χ = -(1 / q) * ∏ i, g ψ (χ i)) ∧
      ∀ b, b ≠ 0 → ‖J b χ‖ = (q : ℝ) ^ (((Fintype.card ι : ℝ) - 2) / 2)) := by
  constructor
  · intro h
    obtain ⟨J0, e⟩ := nontrivialProduct ψ hχ h
    have gn := GaussSums.g_ne_zero hψ h
    have formula (b : F) : J b χ = val (∏ i, χ i) b * ((∏ i, g ψ (χ i)) / g ψ (∏ i, χ i)) := by
      by_cases hb : b = 0
      · rw [hb, J0, val_zero h, zero_mul]
      · rw [scale χ hb, e, mul_div_cancel_right₀ _ gn]
    refine ⟨formula, J0, fun b hb => ?_⟩
    rw [formula, norm_mul, norm_val _ hb, one_mul, norm_div, size hψ hχ, GaussSums.size hψ h,
      Real.sqrt_eq_rpow, ← Real.rpow_sub q_pos]
    congr 1; ring
  · intro h
    obtain ⟨J0, e⟩ := trivialProduct hψ hχ h
    have formula (b : F) (hb : b ≠ 0) : J b χ = -(1 / q) * ∏ i, g ψ (χ i) := by
      rw [scale χ hb, h, val_eps, one_mul, e]
      field_simp [q_ne (F := F)]
    refine ⟨?_, formula, fun b hb => ?_⟩
    · rw [J0, e]
      field_simp [q_ne (F := F)]
    · rw [formula b hb, norm_mul, size hψ hχ, norm_neg, norm_div, norm_one, Complex.norm_natCast,
        one_div, ← Real.rpow_neg_one, ← Real.rpow_add q_pos]
      congr 1; ring

/-- nt.finite-equations.jacobi-sums.proof. The Gauss sums belong to `ψ(x) = e^{2πi Tr(x)/p}`. -/
theorem jacobiSums (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    {k : ℕ} (hk : 2 ≤ k) (χ : Fin k → MulChar F ℂ) (hχ : ∀ i, χ i ≠ 1) :
    (∏ i, χ i ≠ 1 →
      (∀ b, J b χ = val (∏ i, χ i) b *
        ((∏ i, g (psi F p) (χ i)) / g (psi F p) (∏ i, χ i))) ∧ J 0 χ = 0 ∧
      ∀ b, b ≠ 0 → ‖J b χ‖ = (Fintype.card F : ℝ) ^ (((k : ℝ) - 1) / 2)) ∧
    (∏ i, χ i = 1 →
      J 0 χ = ((Fintype.card F : ℂ) - 1) / Fintype.card F * ∏ i, g (psi F p) (χ i) ∧
      (∀ b, b ≠ 0 → J b χ = -(1 / Fintype.card F) * ∏ i, g (psi F p) (χ i)) ∧
      ∀ b, b ≠ 0 → ‖J b χ‖ = (Fintype.card F : ℝ) ^ (((k : ℝ) - 2) / 2)) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using general (psi_ne_one F p) hχ

end Arche.Lessons.FiniteEquations.JacobiSums
