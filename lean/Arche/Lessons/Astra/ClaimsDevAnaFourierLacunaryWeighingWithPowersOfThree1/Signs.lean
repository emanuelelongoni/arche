import Arche.Lessons.FourierPointwise.Lacunary

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Signs
open Arche.Lessons.FourierPointwise Shared Finset
noncomputable section

def Signed (a : ℕ → ℂ) := ∀ n, a n = 1 ∨ a n = -1

def block (N : ℕ) (a : ℕ → ℂ) (x : ℝ) := ∑ n ∈ range N, a n * wave n x

private def append (N : ℕ) (a b : ℕ → ℂ) (n : ℕ) :=
  if n < N then a n else b (n - N)

private lemma joined (N : ℕ) {a b : ℕ → ℂ} (ha : Signed a) (hb : Signed b) :
    Signed (append N a b) := by
  intro n
  unfold append
  split
  · exact ha _
  · exact hb _

private lemma split_block (N : ℕ) (a b : ℕ → ℂ) (x : ℝ) :
    block (N+N) (append N a b) x = block N a x + wave N x * block N b x := by
  unfold block
  rw [sum_range_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [append, mem_range.mp hi]
  · apply sum_congr rfl
    intro i _
    simp only [append, Nat.not_lt.mpr (Nat.le_add_right N i), ite_false,
      Nat.add_sub_cancel_left, Nat.cast_add, ← wave_mul]
    ring

/-- Rudin–Shapiro recursion. At each doubling, the two polynomials have
a constant sum of squared magnitudes by the parallelogram law. -/
private lemma pair (k : ℕ) :
    ∃ a b, Signed a ∧ Signed b ∧ ∀ x,
      ‖block (2^k) a x‖^2 + ‖block (2^k) b x‖^2 = 2 * (2:ℝ)^k := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, ?_⟩
    simp [block, one_add_one_eq_two]
  | succ k ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    have hneg : Signed (-b) := by
      intro i
      rcases hb i with hi|hi <;> simp [hi]
    refine ⟨_, _, joined (2^k) ha hb, joined (2^k) ha hneg, ?_⟩
    intro x
    have he : block (2^k) (-b) x = -block (2^k) b x := by simp [block, sum_neg_distrib]
    rw [pow_succ 2 k, Nat.mul_two, split_block, split_block, he, mul_neg, ← sub_eq_add_neg,
      parallelogram_law_with_norm ℝ, norm_mul, wave_norm, one_mul, h, pow_succ]
    ring

theorem same_shares :
    (∀ k : ℕ, ∃ a, Signed a ∧ ∀ x, ‖block (2^k) a x‖ ≤ Real.sqrt (2 * 2^k)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ a, Signed a → ∃ x : ℝ,
      IsGreatest (Set.range (fun y => ‖∑ j ∈ range m, a j * wave (3^j) y‖))
        ‖∑ j ∈ range m, a j * wave (3^j) x‖ ∧
      (m:ℝ)/2 ≤ ‖∑ j ∈ range m, a j * wave (3^j) x‖) := by
  constructor
  · intro k
    obtain ⟨a,b,ha,_,h⟩ := pair k
    refine ⟨a,ha,fun x => Real.le_sqrt_of_sq_le ?_⟩
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (h x)
  · intro m _ a ha
    let f := fun x : ℝ => ‖∑ j ∈ range m, a j * wave (3^j) x‖
    have hc : Continuous f := by unfold f; fun_prop
    have hp : Function.Periodic f 1 := by
      intro x
      unfold f
      simp only [wave_per _ x]
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
      (show (0:ℝ) ≤ 1 by norm_num)) hc.continuousOn
    have hmax (y) : f y ≤ f x := by
      obtain ⟨z,hz,hy⟩ := hp.exists_mem_Ico₀ zero_lt_one y
      rw [hy]
      exact hx (Set.Ico_subset_Icc_self hz)
    refine ⟨x, ⟨⟨x,rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨y,rfl⟩
      exact hmax y
    · have hb := Lacunary.polynomial (q := 3) (lam := fun j => 3^j) (r := 1)
        (by norm_num) (fun j => one_le_pow₀ (by norm_num))
        (by intro j; push_cast; rw [pow_succ'])
        le_rfl (by norm_num) (by norm_num) m a hmax
      have hn (i) : ‖a i‖ = 1 := by rcases ha i with h|h <;> simp [h]
      simp only [hn, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_one] at hb
      change (m:ℝ)/2 ≤ f x
      linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree1.Signs
