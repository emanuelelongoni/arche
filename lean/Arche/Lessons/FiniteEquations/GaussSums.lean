import Arche.Lessons.FiniteEquations.Shared

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.GaussSums
open Shared

variable {F : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}

local notation "q" => Fintype.card F

/-- The idea: the sum of `ψ(ax)` over all `a` is `q` for `x = 0` and `0` otherwise. -/
lemma idea (hψ : ψ ≠ 1) (x : F) : ∑ a, ψ (a * x) = if x = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift x (AddChar.IsPrimitive.of_ne_one hψ)
  split_ifs with hx
  · simp [hx]
  · simpa [hx] using h

/-- Step 1. Replace `t` by `a⁻¹t`. -/
lemma multiples (ψ : AddChar F ℂ) (χ : MulChar F ℂ) {a : F} (ha : a ≠ 0) :
    ∑ t, val χ t * ψ (a * t) = conj (val χ a) * g ψ χ := by
  rw [g, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun t => ?_
  change _ = _ * (val χ (a * t) * ψ (a * t))
  rw [← val_inv χ ha, ← mul_assoc, ← val_mul, inv_mul_cancel_left₀ ha]

/-- Step 2, the constant character. -/
lemma constant (hψ : ψ ≠ 1) : g ψ 1 = 0 := by
  simpa [g] using AddChar.sum_eq_zero_of_ne_one hψ

lemma conj_psi (ψ : AddChar F ℂ) (x : F) : conj (ψ x) = ψ (-x) := (ψ.map_neg_eq_conj x).symm

/-- Step 2, the two ways to compute `∑ |S(a)|²`, where `S(a) = ∑ χ(t) ψ(at)`. -/
lemma twoWays (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ((q : ℂ) - 1) * (g ψ χ * conj (g ψ χ)) = q * (q - 1) := by
  let S : F → ℂ := fun a => ∑ t, val χ t * ψ (a * t)
  have S0 : S 0 = 0 := by simpa [S] using sum_val hχ
  have Sa (a : F) (ha : a ≠ 0) : S a * conj (S a) = g ψ χ * conj (g ψ χ) := by
    have n : conj (val χ a) * val χ a = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_val χ ha]; simp
    simp only [S, multiples ψ χ ha, map_mul, Complex.conj_conj]
    linear_combination g ψ χ * conj (g ψ χ) * n
  have units : (∑ a ∈ univ.erase (0 : F), (1 : ℂ)) = q - 1 := by
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have first : ∑ a, S a * conj (S a) = ((q : ℂ) - 1) * (g ψ χ * conj (g ψ χ)) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F)), S0, zero_mul, zero_add,
      sum_congr rfl fun a ha => (Sa a (ne_of_mem_erase ha)).trans (one_mul _).symm, ← sum_mul, units]
  have second : ∑ a, S a * conj (S a) =
      ∑ t, ∑ u, val χ t * conj (val χ u) * ∑ a, ψ (a * (t - u)) := by
    have e (a : F) : S a * conj (S a) =
        ∑ t, ∑ u, val χ t * conj (val χ u) * ψ (a * (t - u)) := by
      simp only [S, map_sum, map_mul, conj_psi, sum_mul_sum]
      refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp only [e, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_comm
  rw [← first, second]
  simp only [idea hψ, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [← sum_mul, mul_comm, ← add_sum_erase _ _ (mem_univ (0 : F)), val_zero hχ, zero_mul, zero_add]
  congr 1
  rw [← units]
  refine sum_congr rfl fun a ha => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_val χ (ne_of_mem_erase ha)]; simp

lemma mul_conj_g (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) : g ψ χ * conj (g ψ χ) = q := by
  have h : ((q : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fintype.one_lt_card.ne')
  exact mul_left_cancel₀ h ((twoWays hψ hχ).trans (mul_comm _ _))

/-- Step 2, the absolute value. -/
lemma size (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) : ‖g ψ χ‖ = √(q : ℝ) := by
  have h := mul_conj_g hψ hχ
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [show (q : ℝ) = ‖g ψ χ‖ ^ 2 by exact_mod_cast h.symm, Real.sqrt_sq (norm_nonneg _)]

/-- Step 2, the conjugate of a Gauss sum. -/
lemma conj_g (ψ : AddChar F ℂ) (χ : MulChar F ℂ) : conj (g ψ χ) = val χ (-1) * g ψ χ⁻¹ := by
  have h := multiples ψ χ⁻¹ (neg_ne_zero.mpr one_ne_zero : (-1 : F) ≠ 0)
  rw [conj_val, inv_inv] at h
  rw [← h, g, map_sum]
  exact sum_congr rfl fun t _ => by rw [map_mul, conj_val, conj_psi, neg_one_mul]

omit [Fintype F] in
lemma val_neg_one_sq (χ : MulChar F ℂ) : val χ (-1) * val χ (-1) = 1 := by
  rw [← val_mul, neg_mul_neg, one_mul, val_one]

lemma product (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    g ψ χ * g ψ χ⁻¹ = val χ (-1) * q := by
  rw [← mul_conj_g hψ hχ, conj_g]
  linear_combination -(g ψ χ * g ψ χ⁻¹) * val_neg_one_sq χ

lemma g_ne_zero (hψ : ψ ≠ 1) {χ : MulChar F ℂ} (hχ : χ ≠ 1) : g ψ χ ≠ 0 := by
  intro h
  have := mul_conj_g hψ hχ
  rw [h, zero_mul] at this
  exact Fintype.card_ne_zero (by exact_mod_cast this.symm : q = 0)

/-- Both parts for every additive character that is not constant. -/
theorem general (hψ : ψ ≠ 1) :
    (∀ (χ : MulChar F ℂ) (a : F), a ≠ 0 →
      ∑ t, val χ t * ψ (a * t) = conj (val χ a) * g ψ χ) ∧
    g ψ 1 = 0 ∧
    ∀ χ : MulChar F ℂ, χ ≠ 1 → ‖g ψ χ‖ = √(q : ℝ) ∧ g ψ χ * g ψ χ⁻¹ = val χ (-1) * q :=
  ⟨fun χ _ ha => multiples ψ χ ha, constant hψ, fun _ hχ => ⟨size hψ hχ, product hψ hχ⟩⟩

/-- nt.finite-equations.gauss-sums.proof. The additive character is `ψ(x) = e^{2πi Tr(x)/p}`,
with `Tr(x) = x + x^p + ⋯ + x^{p^{r-1}}`. The inverse of `χ` is its conjugate `χ̄`. -/
theorem gaussSums (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] :
    ((∀ x : F, psi F p x =
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / p)) ∧
      (∀ x : F, algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x) =
        ∑ i ∈ range (Module.finrank (ZMod p) F), x ^ p ^ i) ∧
      (∀ x y : F, psi F p (x + y) = psi F p x * psi F p y) ∧ ∃ x : F, psi F p x ≠ 1) ∧
    (∀ (χ : MulChar F ℂ) (t : F), conj (val χ t) = val χ⁻¹ t) ∧
    (∀ (χ : MulChar F ℂ) (a : F), a ≠ 0 →
      ∑ t, val χ t * psi F p (a * t) = conj (val χ a) * g (psi F p) χ) ∧
    g (psi F p) (1 : MulChar F ℂ) = 0 ∧
    ∀ χ : MulChar F ℂ, χ ≠ 1 → ‖g (psi F p) χ‖ = √(Fintype.card F : ℝ) ∧
      g (psi F p) χ * g (psi F p) χ⁻¹ = val χ (-1) * Fintype.card F :=
  ⟨⟨psi_apply F p, trace_formula F p, AddChar.map_add_eq_mul _,
    (AddChar.ne_one_iff).mp (psi_ne_one F p)⟩, conj_val, general (psi_ne_one F p)⟩

end Arche.Lessons.FiniteEquations.GaussSums
