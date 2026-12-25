import Arche.Lessons.Series.Rearrangement

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim10

open Filter Finset Topology
open Arche.Lessons.Series.Rearrangement (alt perm)

/-!
Certificate for the claim `m10` of `dev.ana.series.rearrangement.the-head-start`, stated in the
problem "Everybody may move a little".

Index zero is the first term: the place `n` of the text is the index `n - 1` here, so a term moves
by the same number of places in both ways of counting. `alt i = (-1)^i * (1/(i+1))`, and `perm` is
the order `1, 1/3, -1/2, 1/5, 1/7, -1/4, ...`; both come from the certificate of
`ana.series.false-rearrangement`.
-/

/-- If no term moves by more than `d` places, the value stays the same. -/
lemma little (a : ℕ → ℝ) (A : ℝ) (h : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A))
    (σ : Equiv.Perm ℕ) (d : ℕ) (hσ : ∀ n, σ n ≤ n + d ∧ n ≤ σ n + d) :
    Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 A) := by
  have zero : Tendsto a atTop (𝓝 0) := by
    have := (h.comp (tendsto_add_atTop_nat 1)).sub h
    rw [sub_self] at this
    exact this.congr (fun n => by simp [sum_range_succ])
  have diff : Tendsto (fun n => ∑ i ∈ range n, a (σ i) - ∑ i ∈ range n, a i) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have p : 0 < ε / (2*d+1) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp zero _ p
    refine ⟨N + d, fun n hn => ?_⟩
    -- the terms among the first `n` of the new order
    set s := (range n).image σ with hs
    -- at most `d` of them are new, and at most `d` of the old ones are missing
    have new : s \ range n ⊆ Ico n (n+d) := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
      have := mem_range.mp hj
      have := (hσ j).1
      rw [mem_range] at h2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have missing : range n \ s ⊆ Ico (n-d) n := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hi
      have h1 := mem_range.mp h1
      refine mem_Ico.mpr ⟨?_, h1⟩
      by_contra c
      have := (hσ (σ.symm i)).2
      rw [σ.apply_symm_apply] at this
      exact h2 (mem_image.mpr ⟨σ.symm i, mem_range.mpr (by omega), σ.apply_symm_apply i⟩)
    have small (t u : Finset ℕ) (htu : t ⊆ u) (hu : u.card ≤ d) (hl : ∀ i ∈ u, N ≤ i) :
        |∑ i ∈ t, a i| ≤ d * (ε / (2*d+1)) := by
      calc _ ≤ ∑ i ∈ t, |a i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ t, ε / (2*d+1) := sum_le_sum (fun i hi => by
            simpa [Real.dist_eq] using (hN i (hl i (htu hi))).le)
        _ = t.card * (ε / (2*d+1)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (card_le_card htu).trans hu) p.le
    have b1 := small _ _ new (by simp) (fun i hi => by have := (mem_Ico.mp hi).1; omega)
    have b2 := small _ _ missing (by rw [Nat.card_Ico]; omega)
      (fun i hi => by have := (mem_Ico.mp hi).1; omega)
    rw [Real.dist_eq, sub_zero, ← sum_image (f := a) (s := range n) (g := σ) σ.injective.injOn,
      ← hs, ← sum_sdiff_sub_sum_sdiff]
    calc _ ≤ |∑ i ∈ s \ range n, a i| + |∑ i ∈ range n \ s, a i| := abs_sub _ _
      _ ≤ 2 * d * (ε / (2*d+1)) := by linarith
      _ < (2 * d + 1) * (ε / (2*d+1)) := by nlinarith
      _ = ε := by field_simp
  simpa using diff.add h

/-! ### The blocks -/

/-- The place `i + 1` lies in the block of the places `2^k, ..., 2^(k+1) - 1`, where `k` is the
logarithm to the base 2, rounded down. Turning the block round sends it to `3 * 2^k - (i+2)`. -/
def turnFun (i : ℕ) : ℕ := 3 * 2 ^ Nat.log 2 (i+1) - 3 - i

lemma turnFun_eq {k j : ℕ} (hj : j < 2^k) : turnFun (2^k - 1 + j) = 2^(k+1) - 2 - j := by
  have p : 0 < 2^k := by positivity
  have e : 2^k - 1 + j + 1 = 2^k + j := by omega
  have l : Nat.log 2 (2^k + j) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [turnFun, e, l, pow_succ]
  omega

lemma split (i : ℕ) : ∃ k j, j < 2^k ∧ i = 2^k - 1 + j := by
  have h1 := Nat.pow_log_le_self 2 (show i+1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (i+1)
  rw [Nat.succ_eq_add_one, pow_succ] at h2
  exact ⟨Nat.log 2 (i+1), i + 1 - 2 ^ Nat.log 2 (i+1), by omega, by omega⟩

lemma turnFun_twice (i : ℕ) : turnFun (turnFun i) = i := by
  obtain ⟨k, j, hj, rfl⟩ := split i
  rw [turnFun_eq hj, show 2^(k+1) - 2 - j = 2^k - 1 + (2^k - 1 - j) by rw [pow_succ]; omega,
    turnFun_eq (by omega), pow_succ]
  omega

/-- The order in which every block is turned round. -/
def turn : Equiv.Perm ℕ := ⟨turnFun, turnFun, turnFun_twice, turnFun_twice⟩

lemma turn_sums (a : ℕ → ℝ) (k : ℕ) : ∑ i ∈ range (2^k - 1), a (turn i) = ∑ i ∈ range (2^k - 1), a i ∧
    ∀ j ≤ 2^k, ∑ i ∈ range (2^k - 1 + j), a (turn i) = ∑ i ∈ range (2^k - 1), a i +
      (∑ i ∈ range (2^(k+1) - 1), a i - ∑ i ∈ range (2^(k+1) - 1 - j), a i) := by
  have inside (k : ℕ) (h : ∑ i ∈ range (2^k - 1), a (turn i) = ∑ i ∈ range (2^k - 1), a i) :
      ∀ j ≤ 2^k, ∑ i ∈ range (2^k - 1 + j), a (turn i) = ∑ i ∈ range (2^k - 1), a i +
        (∑ i ∈ range (2^(k+1) - 1), a i - ∑ i ∈ range (2^(k+1) - 1 - j), a i) := by
    intro j hj
    induction j with
    | zero => simp [h]
    | succ j ih =>
      have t : turn (2^k - 1 + j) = 2^(k+1) - 2 - j := turnFun_eq (by omega)
      have e : 2^(k+1) - 1 - j = (2^(k+1) - 1 - (j+1)) + 1 := by rw [pow_succ]; omega
      rw [← add_assoc, sum_range_succ, ih (by omega), t, e, sum_range_succ,
        show 2^(k+1) - 1 - (j+1) = 2^(k+1) - 2 - j by omega]
      ring
  have start : ∑ i ∈ range (2^k - 1), a (turn i) = ∑ i ∈ range (2^k - 1), a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := inside k ih (2^k) le_rfl
      rw [show 2^k - 1 + 2^k = 2^(k+1) - 1 by rw [pow_succ]; omega,
        show 2^(k+1) - 1 - 2^k = 2^k - 1 by rw [pow_succ]; omega] at h
      rw [h]; ring
  exact ⟨start, inside k start⟩

/-- Turning the blocks round keeps the value of every sum, whatever its signs are. -/
lemma turn_value (a : ℕ → ℝ) (A : ℝ) (h : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A)) :
    Tendsto (fun n => ∑ i ∈ range n, a (turn i)) atTop (𝓝 A) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε/3) (by positivity)
  refine ⟨2^N, fun n hn => ?_⟩
  obtain ⟨k, j, hj, rfl⟩ := split n
  have big : N ≤ 2^k - 1 := by
    have : N < k + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp
      (by rw [pow_succ]; omega)
    have := Nat.lt_two_pow_self (n := k)
    omega
  have h1 := abs_lt.mp (hN (2^k - 1) big)
  have h2 := abs_lt.mp (hN (2^(k+1) - 1) (by rw [pow_succ]; omega))
  have h3 := abs_lt.mp (hN (2^(k+1) - 1 - j) (by rw [pow_succ]; omega))
  rw [(turn_sums a k).2 j hj.le, Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The claim `m10`. -/
theorem certificate :
    -- nobody moves by more than 100 places
    (∀ (a : ℕ → ℝ) (A : ℝ), Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A) →
      ∀ σ : Equiv.Perm ℕ, (∀ n, |(σ n : ℤ) - n| ≤ 100) →
        Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 A)) ∧
    -- the order of claim 2: two positive terms, then a negative one, each kind in its order
    (∀ k, perm (3*k) = 4*k ∧ perm (3*k+1) = 4*k+2 ∧ perm (3*k+2) = 2*k+1) ∧
    -- `-1/(2n)` has the place `2n` in the old order and the place `3n` in the new one, and only it
    (∀ n : ℕ, 1 ≤ n → alt (2*n-1) = -(1/(2*n)) ∧ ∀ i, perm i = 2*n-1 ↔ i = 3*n-1) ∧
    -- `turn` reverses each block of the places from `2^k` to `2^(k+1) - 1`: the place `2^k + j`
    -- gets the term number `2^(k+1) - 1 - j`
    (∀ k j, j < 2^k → turn (2^k + j - 1) + 1 = 2^(k+1) - 1 - j) ∧
    -- and `1 - 1/2 + 1/3 - ...` has a value and keeps it
    (∃ S, Tendsto (fun n => ∑ i ∈ range n, alt i) atTop (𝓝 S) ∧
      Tendsto (fun n => ∑ i ∈ range n, alt (turn i)) atTop (𝓝 S)) ∧
    -- as does every other sum that has a value
    ∀ (a : ℕ → ℝ) (A : ℝ), Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 A) →
      Tendsto (fun n => ∑ i ∈ range n, a (turn i)) atTop (𝓝 A) := by
  have order (k : ℕ) : perm (3*k) = 4*k ∧ perm (3*k+1) = 4*k+2 ∧ perm (3*k+2) = 2*k+1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [perm, Equiv.coe_fn_mk] <;> split_ifs <;> omega
  refine ⟨fun a A h σ hσ => little a A h σ 100 (fun n => ?_), order, fun n hn => ⟨?_, fun i => ?_⟩,
    fun k j hj => ?_, ?_, turn_value⟩
  · have := abs_le.mp (hσ n)
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 2*(m+1)-1 = 2*m+1 by omega, alt, (odd_two_mul_add_one m).neg_one_pow]
    push_cast; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show 2*(m+1)-1 = 2*m+1 by omega, show 3*(m+1)-1 = 3*m+2 by omega, ← (order m).2.2]
    exact perm.injective.eq_iff
  · have p : 0 < 2^k := by positivity
    have t : turn (2^k - 1 + j) = 2^(k+1) - 2 - j := turnFun_eq hj
    rw [show 2^k + j - 1 = 2^k - 1 + j by omega, t, pow_succ]
    omega
  · obtain ⟨S, hS, -⟩ := Arche.Lessons.Series.Rearrangement.changed
    exact ⟨S, hS, turn_value alt S hS⟩

end Arche.Developments.TheHeadStart.Claim10
