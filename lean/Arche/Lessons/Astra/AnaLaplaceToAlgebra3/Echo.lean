import Mathlib

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Echo
open Finset Filter
noncomputable section

def undo (c : ℝ) (d : ℕ) (v : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range (n / d + 1), (-c)^j * v (n - j*d)

def room (c : ℝ) (d : ℕ) (u : ℕ → ℝ) (n : ℕ) :=
  u n + c * (if d ≤ n then u (n-d) else 0)

lemma inverse {d : ℕ} (hd : 0 < d) (c : ℝ) (u : ℕ → ℝ) :
    undo c d (room c d u) = u := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : d ≤ n
    · have sub : (n - d) / d + 1 = n / d := by
        conv => rhs; rw [← Nat.sub_add_cancel hn, Nat.add_div_right _ hd]
      have hprev := ih (n-d) (by omega)
      unfold undo at hprev ⊢
      rw [sub] at hprev
      rw [sum_range_succ', pow_zero, zero_mul, Nat.sub_zero, one_mul]
      have tail :
          (∑ i ∈ range (n / d), (-c)^(i+1) * room c d u (n - (i+1)*d)) =
            -c * u (n-d) := by
        conv => rhs; rw [← hprev, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_succ', add_mul, one_mul, add_comm (i*d) d, ← Nat.sub_sub, mul_assoc]
      rw [tail, room, ite_eq_left hn]
      ring
    · rw [undo, Nat.div_eq_of_lt (by omega), sum_range_one, pow_zero, zero_mul,
        Nat.sub_zero, one_mul, room, ite_eq_right hn, mul_zero, add_zero]
def noise (d : ℕ) (ε : ℝ) (n : ℕ) :=
  if d ∣ n then (-1:ℝ)^(n/d) * ε else 0

lemma noise_bound {d : ℕ} {ε : ℝ} (he : 0 < ε) (n : ℕ) : |noise d ε n| ≤ ε := by
  unfold noise
  split <;> simp [abs_mul, abs_pow, abs_of_pos he, he.le]

lemma noise_exact {d : ℕ} (hd : 0 < d) (c ε : ℝ) (m : ℕ) :
    undo c d (noise d ε) (m*d) = (-1:ℝ)^m * ε * ∑ j ∈ range (m+1), c^j := by
  rw [undo, Nat.mul_div_cancel _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← Nat.sub_mul, noise, ite_eq_left (dvd_mul_left d (m-j)), Nat.mul_div_cancel _ hd,
    ← neg_one_mul c, mul_pow]
  have h : (-1:ℝ)^j * (-1:ℝ)^(m-j) = (-1:ℝ)^m := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  linear_combination ε * c^j * h

variable {c ε : ℝ} {d : ℕ}

lemma upper (hc : 0 < c) (h : c < 1) (he : 0 < ε)
    {e : ℕ → ℝ} (he' : ∀ n, |e n| ≤ ε) (n : ℕ) :
    |undo c d e n| < ε/(1-c) := by
  unfold undo
  calc
    _ ≤ ∑ j ∈ range (n / d + 1), |(-c)^j * e (n - j*d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n / d + 1), c^j * ε := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_pow,abs_neg,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (he' _) (by positivity)
    _ < _ := by
      rw [← sum_mul, lt_div_iff₀ (by linarith : 0 < 1-c), mul_right_comm, geom_sum_mul_neg]
      exact mul_lt_of_lt_one_left he (sub_lt_self _ (by positivity))

lemma sharp (hd : 0 < d) (hc : 0 < c) (he : 0 < ε) (m : ℕ) :
    |undo c d (noise d ε) (m*d)| = ε * ∑ j ∈ range (m+1), c^j := by
  rw [noise_exact hd, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos he, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]

lemma large (hd : 0 < d) (hc : 1 ≤ c) (he : 0 < ε) (m : ℕ) :
    ε * (m+1:ℝ) ≤ |undo c d (noise d ε) (m*d)| := by
  rw [sharp hd (by linarith) he]
  apply mul_le_mul_of_nonneg_left _ he.le
  simpa using sum_le_sum (s := range (m+1)) (f := fun _ => (1:ℝ))
    (g := fun j => c^j) (fun j _ => one_le_pow₀ hc)

open scoped Topology

def err (c : ℝ) (d : ℕ) (u e : ℕ → ℝ) (n : ℕ) := undo c d (room c d u + e) n - u n

lemma err_eq (hd : 0 < d) (c : ℝ) (u e : ℕ → ℝ) (n : ℕ) :
    err c d u e n = undo c d e n := by
  have eq : undo c d (room c d u + e) n = undo c d (room c d u) n + undo c d e n := by
    simp [undo, mul_add, sum_add_distrib]
  rw [err, eq, inverse hd]
  ring

theorem certificate (hd : 0 < d) (hc : 0 < c) (u : ℕ → ℝ) :
    undo c d (room c d u) = u ∧
    ∀ ε : ℝ, 0 < ε →
    ((∀ e : ℕ → ℝ, (∀ n, |e n| ≤ ε) → ∃ B : ℝ, ∀ n, |err c d u e n| ≤ B) ↔ c < 1) ∧
    (∀ n, |noise d ε n| ≤ ε) ∧
    (c < 1 →
      (∀ e : ℕ → ℝ, (∀ n, |e n| ≤ ε) → ∀ n, |err c d u e n| < ε/(1-c)) ∧
      Tendsto (fun m : ℕ => |err c d u (noise d ε) (m*d)|) atTop (𝓝 (ε/(1-c)))) ∧
    (1 ≤ c → ∀ m : ℕ, ε * (m+1:ℝ) ≤ |err c d u (noise d ε) (m*d)|) := by
  refine ⟨inverse hd _ _, fun ε he => ?_⟩
  simp only [err_eq hd]
  refine ⟨⟨?_, fun h _ h' => ⟨_, fun n => (upper hc h he h' n).le⟩⟩,
    noise_bound he, fun h => ⟨fun _ h' n => upper hc h he h' n, ?_⟩, fun h => large hd h he⟩
  · intro H
    by_contra! h
    obtain ⟨B,hB⟩ := H _ (noise_bound he)
    obtain ⟨m,hm⟩ := exists_nat_gt (B/ε)
    have lt := (div_lt_iff₀ he).mp hm
    nlinarith [(large hd h he m).trans (hB _)]
  · simp only [sharp hd hc he, div_eq_mul_inv]
    exact tendsto_const_nhds.mul
      ((hasSum_geometric_of_lt_one hc.le h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Echo
