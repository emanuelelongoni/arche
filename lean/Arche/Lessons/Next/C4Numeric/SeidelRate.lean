import Arche.Lessons.Next.C4Numeric.Rounds

/-!
`x.lin.numeric.seidel-rate`: both methods for the matrix with rows `(1, a)` and `(a, 1)`.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.SeidelRate

open Arche.Lessons.Next.C4Numeric.Rounds

/-- The matrix of the problem. -/
def A (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; a, 1]

variable {a : ℝ} {b p : Fin 2 → ℝ}

lemma rows (hp : A a *ᵥ p = b) : p 0 + a * p 1 = b 0 ∧ a * p 0 + p 1 = b 1 := by
  rw [← hp]
  simp [A, mulVec, dotProduct, Fin.sum_univ_two]

lemma diag_ne (a : ℝ) (i : Fin 2) : A a i i ≠ 0 := by fin_cases i <;> simp [A]

/-- Step 1, Jacobi: the error `(d, e)` becomes `(-ae, -ad)`. -/
lemma jacobi_error (hp : A a *ᵥ p = b) {x x' : Fin 2 → ℝ} (h : IsJacobi (A a) b x x') :
    x' - p = ![-a * (x - p) 1, -a * (x - p) 0] := by
  obtain ⟨r0, r1⟩ := rows hp
  have e0 : univ.erase (0 : Fin 2) = {1} := by decide
  have e1 : univ.erase (1 : Fin 2) = {0} := by decide
  have h0 := h 0
  have h1 := h 1
  simp [A, e0, e1] at h0 h1
  ext i
  fin_cases i <;> simp
  · linear_combination h0 - r0
  · linear_combination h1 - r1

/-- Step 1, Gauss and Seidel: the error `(d, e)` becomes `(-ae, a²e)`. -/
lemma seidel_error (hp : A a *ᵥ p = b) {x x' : Fin 2 → ℝ} (h : IsSeidel (A a) b x x') :
    x' - p = ![-a * (x - p) 1, a ^ 2 * (x - p) 1] := by
  obtain ⟨r0, r1⟩ := rows hp
  have e0 : univ.filter (· < (0 : Fin 2)) = ∅ := by decide
  have e1 : univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have e2 : univ.filter (· < (1 : Fin 2)) = {0} := by decide
  have e3 : univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  have h0 := h 0
  have h1 := h 1
  rw [e0, e1] at h0
  rw [e2, e3] at h1
  simp [A] at h0 h1
  ext i
  fin_cases i <;> simp
  · linear_combination h0 - r0
  · linear_combination h1 - a * h0 - r1 + a * r0

lemma norm_two (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
    (max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1))
  fin_cases i <;> simp

lemma exists_jacobi (a : ℝ) (b v : Fin 2 → ℝ) :
    ∃ x : ℕ → Fin 2 → ℝ, (∀ k, IsJacobi (A a) b (x k) (x (k + 1))) ∧ x 0 = v := by
  obtain ⟨x, hx, h0⟩ := Iteration.exists_rep (jacobiG (A a)) ((jacobiM (A a))⁻¹ *ᵥ b) v
  exact ⟨x, fun k => (isJacobi_iff (diag_ne a) _ _ _).mpr (hx k), h0⟩

lemma exists_seidel (a : ℝ) (b v : Fin 2 → ℝ) :
    ∃ x : ℕ → Fin 2 → ℝ, (∀ k, IsSeidel (A a) b (x k) (x (k + 1))) ∧ x 0 = v := by
  obtain ⟨x, hx, h0⟩ := Iteration.exists_rep (seidelG (A a)) ((seidelM (A a))⁻¹ *ᵥ b) v
  exact ⟨x, fun k => (isSeidel_iff (diag_ne a) _ _ _).mpr (hx k), h0⟩

/-- After `k` rounds of Jacobi's method the largest entry of the error is `|a|^k m`. -/
lemma jacobi_norm (hp : A a *ᵥ p = b) {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, IsJacobi (A a) b (x k) (x (k + 1))) (k : ℕ) :
    ‖x k - p‖ = |a| ^ k * ‖x 0 - p‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [jacobi_error hp (hx k), pow_succ', mul_assoc, ← ih, norm_two, norm_two (x k - p),
      mul_max_of_nonneg _ _ (abs_nonneg a), max_comm]
    simp [abs_mul]

/-- After `k ≥ 1` rounds of the other method the error is `(-a^{2k-1} e, a^{2k} e)`. -/
lemma seidel_iterate (hp : A a *ᵥ p = b) {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, IsSeidel (A a) b (x k) (x (k + 1))) (k : ℕ) :
    x (k + 1) - p = ![-a ^ (2 * k + 1) * (x 0 - p) 1, a ^ (2 * k + 2) * (x 0 - p) 1] := by
  induction k with
  | zero => rw [seidel_error hp (hx 0)]; simp
  | succ k ih =>
    rw [seidel_error hp (hx (k + 1)), ih]
    ext i
    fin_cases i <;> simp <;> ring

lemma seidel_norm (hp : A a *ᵥ p = b) (ha : |a| ≤ 1) {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, IsSeidel (A a) b (x k) (x (k + 1))) (k : ℕ) :
    ‖x (k + 1) - p‖ = |a| ^ (2 * k + 1) * |(x 0 - p) 1| := by
  rw [seidel_iterate hp hx, norm_two]
  simp only [cons_val_zero, cons_val_one, abs_mul, abs_neg, abs_pow]
  refine max_eq_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact pow_le_pow_of_le_one (abs_nonneg a) ha (by omega)

/-- Powers of `t ≠ 1` that converge belong to `|t| < 1`. -/
lemma small_of_pow {t l : ℝ} (ht : t ≠ 1) (h : Tendsto (fun k : ℕ => t ^ k) atTop (𝓝 l)) :
    |t| < 1 := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr h
  have h2 := h.const_mul t
  simp only [← pow_succ'] at h2
  have e := tendsto_nhds_unique h1 h2
  have : l = 0 := by
    have : (1 - t) * l = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht.symm)
  subst this
  exact tendsto_pow_atTop_nhds_zero_iff.mp h

lemma jacobi_converges (hp : A a *ᵥ p = b) (ha : |a| < 1) {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, IsJacobi (A a) b (x k) (x (k + 1))) : Tendsto x atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).mul_const ‖x 0 - p‖
  rw [zero_mul] at this
  exact this.congr fun k => (jacobi_norm hp hx k).symm

lemma seidel_converges (hp : A a *ᵥ p = b) (ha : |a| < 1) {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, IsSeidel (A a) b (x k) (x (k + 1))) : Tendsto x atTop (𝓝 p) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  simp only [seidel_norm hp ha.le hx]
  have odd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  simpa [Function.comp_def] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).comp odd).mul_const |(x 0 - p) 1|

/-- Jacobi's method from the error `(1, 1)`. -/
lemma jacobi_necessary (hp : A a *ᵥ p = b) (ha : a ^ 2 ≠ 1)
    (h : ∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsJacobi (A a) b (x k) (x (k + 1))) →
      ∃ L, Tendsto x atTop (𝓝 L)) : |a| < 1 := by
  obtain ⟨x, hx, h0⟩ := exists_jacobi a b (p + ![1, 1])
  obtain ⟨L, hL⟩ := h x hx
  have e (k : ℕ) : x k - p = ![(-a) ^ k, (-a) ^ k] := by
    induction k with
    | zero => rw [h0, add_sub_cancel_left]; simp
    | succ k ih =>
      rw [jacobi_error hp (hx k), ih]
      simp [pow_succ']
  have := (tendsto_pi_nhds.mp (hL.sub_const p)) 0
  simp only [e, cons_val_zero] at this
  rw [← abs_neg]
  exact small_of_pow (fun h => ha (by rw [← neg_sq, h, one_pow])) this

/-- The other method from the error `(0, 1)`. -/
lemma seidel_necessary (hp : A a *ᵥ p = b) (ha : a ^ 2 ≠ 1)
    (h : ∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsSeidel (A a) b (x k) (x (k + 1))) →
      ∃ L, Tendsto x atTop (𝓝 L)) : |a| < 1 := by
  obtain ⟨x, hx, h0⟩ := exists_seidel a b (p + ![0, 1])
  obtain ⟨L, hL⟩ := h x hx
  have e (k : ℕ) : (x k - p) 1 = (a ^ 2) ^ k := by
    cases k with
    | zero => rw [h0, add_sub_cancel_left]; simp
    | succ k =>
      rw [seidel_iterate hp hx, h0, add_sub_cancel_left, ← pow_mul]
      simp [mul_add]
  have := (tendsto_pi_nhds.mp (hL.sub_const p)) 1
  simp only [e] at this
  have := small_of_pow ha this
  rw [abs_pow] at this
  exact (pow_lt_one_iff_of_nonneg (abs_nonneg a) two_ne_zero).mp this

set_option exponentiation.threshold 1000 in
/-- Step 3: for `a = 0.99` the powers pass a thousandth between `687` and `688`. -/
lemma pow_iff (k : ℕ) : (0.99 : ℝ) ^ k ≤ 1 / 1000 ↔ 688 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have : (0.99 : ℝ) ^ 687 ≤ 0.99 ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (1 / 1000 : ℝ) < 0.99 ^ 687 := by norm_num
    linarith
  · intro hk
    have : (0.99 : ℝ) ^ k ≤ 0.99 ^ 688 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have : (0.99 : ℝ) ^ 688 < 1 / 1000 := by norm_num
    linarith

lemma jacobi_rounds (hp : A 0.99 *ᵥ p = b) (k : ℕ) :
    (∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsJacobi (A 0.99) b (x k) (x (k + 1))) →
      ‖x k - p‖ ≤ 1 / 1000 * ‖x 0 - p‖) ↔ 688 ≤ k := by
  have pa : |(0.99 : ℝ)| = 0.99 := abs_of_pos (by norm_num)
  rw [← pow_iff]
  constructor
  · intro h
    obtain ⟨x, hx, h0⟩ := exists_jacobi 0.99 b (p + ![1, 1])
    have := h x hx
    have one : ‖x 0 - p‖ = 1 := by rw [h0, add_sub_cancel_left, norm_two]; simp
    rwa [jacobi_norm hp hx, one, pa, mul_one, mul_one] at this
  · intro h x hx
    rw [jacobi_norm hp hx, pa]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma seidel_rounds (hp : A 0.99 *ᵥ p = b) (k : ℕ) :
    (∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsSeidel (A 0.99) b (x k) (x (k + 1))) →
      ‖x k - p‖ ≤ 1 / 1000 * ‖x 0 - p‖) ↔ 345 ≤ k := by
  have pa : |(0.99 : ℝ)| = 0.99 := abs_of_pos (by norm_num)
  constructor
  · intro h
    obtain ⟨x, hx, h0⟩ := exists_seidel 0.99 b (p + ![1, 1])
    have := h x hx
    have one : ‖x 0 - p‖ = 1 := by rw [h0, add_sub_cancel_left, norm_two]; simp
    cases k with
    | zero => rw [one] at this; norm_num at this
    | succ k =>
      rw [seidel_norm hp (by rw [pa]; norm_num) hx, one, pa, h0,
        add_sub_cancel_left, show |(![1, 1] : Fin 2 → ℝ) 1| = 1 by simp, mul_one, mul_one] at this
      have := (pow_iff _).mp this
      omega
  · intro hk x hx
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [seidel_norm hp (by rw [pa]; norm_num) hx, pa]
    have h1 := (pow_iff (2 * k + 1)).mpr (by omega)
    have h2 : |(x 0 - p) 1| ≤ ‖x 0 - p‖ := norm_le_pi_norm (x 0 - p) 1
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)

/-- x.lin.numeric.seidel-rate.solution: parts (a), (b), (c). The norm is the largest absolute
value of an entry. -/
theorem seidelRate :
    -- (a)
    (∀ (a : ℝ) (b p : Fin 2 → ℝ), a ^ 2 ≠ 1 → A a *ᵥ p = b → ∀ x x' : Fin 2 → ℝ,
      (IsJacobi (A a) b x x' → x' - p = ![-a * (x - p) 1, -a * (x - p) 0]) ∧
      (IsSeidel (A a) b x x' → x' - p = ![-a * (x - p) 1, a ^ 2 * (x - p) 1])) ∧
    -- (b)
    (∀ (a : ℝ) (b p : Fin 2 → ℝ), a ^ 2 ≠ 1 → A a *ᵥ p = b →
      ((∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsJacobi (A a) b (x k) (x (k + 1))) →
        ∃ L, Tendsto x atTop (𝓝 L)) ↔ |a| < 1) ∧
      ((∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsSeidel (A a) b (x k) (x (k + 1))) →
        ∃ L, Tendsto x atTop (𝓝 L)) ↔ |a| < 1) ∧
      (|a| < 1 → ∀ x : ℕ → Fin 2 → ℝ,
        ((∀ k, IsJacobi (A a) b (x k) (x (k + 1))) → Tendsto x atTop (𝓝 p)) ∧
        ((∀ k, IsSeidel (A a) b (x k) (x (k + 1))) → Tendsto x atTop (𝓝 p)))) ∧
    -- (c)
    (∀ (b p : Fin 2 → ℝ), A 0.99 *ᵥ p = b → ∀ k : ℕ,
      ((∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsJacobi (A 0.99) b (x k) (x (k + 1))) →
        ‖x k - p‖ ≤ 1 / 1000 * ‖x 0 - p‖) ↔ 688 ≤ k) ∧
      ((∀ x : ℕ → Fin 2 → ℝ, (∀ k, IsSeidel (A 0.99) b (x k) (x (k + 1))) →
        ‖x k - p‖ ≤ 1 / 1000 * ‖x 0 - p‖) ↔ 345 ≤ k)) :=
  ⟨fun _ _ _ _ hp _ _ => ⟨jacobi_error hp, seidel_error hp⟩,
   fun _ _ p ha hp =>
    ⟨⟨jacobi_necessary hp ha, fun h _ hx => ⟨p, jacobi_converges hp h hx⟩⟩,
     ⟨seidel_necessary hp ha, fun h _ hx => ⟨p, seidel_converges hp h hx⟩⟩,
     fun h _ => ⟨jacobi_converges hp h, seidel_converges hp h⟩⟩,
   fun _ _ hp k => ⟨jacobi_rounds hp k, seidel_rounds hp k⟩⟩

end Arche.Lessons.Next.C4Numeric.SeidelRate
