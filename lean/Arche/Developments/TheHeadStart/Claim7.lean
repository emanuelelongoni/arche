import Arche.Lessons.Series.Product

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim7

open Filter Finset Topology
open Arche.Lessons.Series.Product (coeff product term divergent)

/-!
Certificate for the claim `m7` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "Two sums multiplied".

`coeff a b n` is `a 0 * b n + a 1 * b (n-1) + ... + a n * b 0`, and `term n` is
`(-1)^n * (1 / √(n+1))`. Both come from the certificate of `ana.series.cauchy-product`. The numbers
are real or complex.
-/

variable {K : Type*} [RCLike K]

/-- The triangle, sorted by the `a i`. -/
lemma triangle (a b : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (n+1), coeff a b i = ∑ i ∈ range (n+1), a i * ∑ j ∈ range (n-i+1), b j := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [sum_range_succ, ih, coeff, sum_range_succ _ (n+1), ← add_assoc, ← sum_add_distrib,
      sum_range_succ _ (n+1)]
    congr 1
    · refine sum_congr rfl (fun k hk => ?_)
      have le := mem_range.mp hk
      rw [show n+1-k = n-k+1 by omega, sum_range_succ b (n-k+1), mul_add]
    · simp

/-- All products in the `n`-th diagonal have the sign `(-1)^n`, and each has at least the size
`2/(n+2)`. -/
lemma lower (n : ℕ) : 2 * ((n:ℝ)+1) / (n+2) ≤ |coeff term term n| := by
  have eq : coeff term term n = (-1 : ℝ)^n *
      ∑ k ∈ range (n+1), 1 / √(((k:ℝ)+1) * ((n:ℝ)-k+1)) := by
    rw [coeff, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold term Arche.Lessons.Series.Product.weight
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le le, Nat.cast_sub le,
      Real.sqrt_mul (by positivity)]
    ring
  rw [eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine le_trans ?_ (le_abs_self _)
  calc _ = ∑ _k ∈ range (n+1), (2:ℝ)/(n+2) := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ _ := by
        refine sum_le_sum (fun k hk => ?_)
        have le : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
        have p : 0 < ((k:ℝ)+1) * ((n:ℝ)-k+1) :=
          mul_pos (by positivity) (by linarith)
        -- the root is at most half of the sum `n + 2` of the factors
        have root : √(((k:ℝ)+1) * ((n:ℝ)-k+1)) ≤ ((n:ℝ)+2)/2 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [sq_nonneg (((k:ℝ)+1) - ((n:ℝ)-k+1))]
        calc (2:ℝ)/(n+2) = 1 / (((n:ℝ)+2)/2) := by field_simp
          _ ≤ _ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr p) root

/-- The claim `m7`. -/
theorem certificate :
    -- the triangle, sorted by the `a i`; `B_m = b 0 + ... + b m`
    (∀ (a b : ℕ → K) (n : ℕ),
      ∑ i ∈ range (n+1), coeff a b i = ∑ i ∈ range (n+1), a i * ∑ j ∈ range (n-i+1), b j) ∧
    -- if the sum of the `|a n|` is finite, `a` has the value `A` and `b` has the value `B`, it
    -- tends to `A B`
    (∀ (a b : ℕ → K) (A B : K), Summable (fun n => ‖a n‖) →
      Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A) →
      Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 B) →
      Tendsto (fun n => ∑ i ∈ range (n+1), a i * ∑ j ∈ range (n-i+1), b j) atTop (𝓝 (A*B)) ∧
      Tendsto (fun n => ∑ i ∈ range n, coeff a b i) atTop (𝓝 (A*B))) ∧
    -- the powers of `q`: every diagonal has the value `(n+1) q^n`, and the new sum
    (∀ q : K, ‖q‖ < 1 → (∀ n, coeff (fun k => q^k) (fun k => q^k) n = ((n:K)+1) * q^n) ∧
      Tendsto (fun n => ∑ i ∈ range n, ((i:K)+1) * q^i) atTop (𝓝 (1 / (1-q)^2))) ∧
    -- the example `1 - 1/√2 + 1/√3 - ...`, which has a value
    (∀ n, term n = (-1)^n / √((n:ℝ)+1)) ∧
    (∃ s, Tendsto (fun n => ∑ i ∈ range n, term i) atTop (𝓝 s)) ∧
    -- its diagonals are not small
    (∀ n : ℕ, 2 * ((n:ℝ)+1) / (n+2) ≤ |coeff term term n| ∧ 1 ≤ 2 * ((n:ℝ)+1) / (n+2)) ∧
    -- so they have no sum
    ¬ ∃ s, Tendsto (fun n => ∑ i ∈ range n, coeff term term i) atTop (𝓝 s) := by
  have main (a b : ℕ → K) (A B : K) (h : Summable (fun n => ‖a n‖))
      (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A))
      (hb : Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 B)) :
      Tendsto (fun n => ∑ i ∈ range n, coeff a b i) atTop (𝓝 (A*B)) :=
    product a b A B _ ha h.hasSum.tendsto_sum_nat hb
  refine ⟨triangle, fun a b A B h ha hb => ⟨?_, main a b A B h ha hb⟩, fun q hq => ?_,
    fun n => ?_, divergent.1, fun n => ⟨lower n, ?_⟩, divergent.2.2⟩
  · exact ((main a b A B h ha hb).comp (tendsto_add_atTop_nat 1)).congr (fun n => triangle a b n)
  · have diag (n : ℕ) : coeff (fun k => q^k) (fun k => q^k) n = ((n:K)+1) * q^n := by
      rw [coeff, sum_congr rfl (g := fun _ => q^n) (fun k hk => by
        have := mem_range.mp hk
        rw [← pow_add]; congr 1; omega)]
      simp
    refine ⟨diag, ?_⟩
    have geo := (hasSum_geometric_of_norm_lt_one hq).tendsto_sum_nat
    have h := main _ _ _ _ (by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq) geo geo
    rw [show 1 / (1-q)^2 = (1-q)⁻¹ * (1-q)⁻¹ by rw [one_div, sq, mul_inv]]
    exact h.congr (fun n => sum_congr rfl (fun i _ => diag i))
  · unfold term Arche.Lessons.Series.Product.weight
    rw [mul_one_div]
  · rw [le_div_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Arche.Developments.TheHeadStart.Claim7
