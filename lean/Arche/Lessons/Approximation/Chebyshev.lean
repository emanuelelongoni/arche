import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Chebyshev

open Real Polynomial.Chebyshev

lemma trig (n : ℕ) (u : ℝ) : (T ℝ n).eval (cos u) = cos (n*u) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h k =>
    push_cast at k ⊢
    rw [T_add_two, eval_sub, eval_mul, eval_mul, eval_X, k, h]
    have a := Real.cos_add (((n : ℝ)+1)*u) u
    have b := Real.cos_sub (((n : ℝ)+1)*u) u
    rw [show ((n : ℝ)+1)*u+u = (n+2)*u by ring] at a
    rw [show ((n : ℝ)+1)*u-u = n*u by ring] at b
    norm_num
    linarith

lemma top (n : ℕ) : (T ℝ n).degree = (n : WithBot ℕ) ∧
    (T ℝ n).leadingCoeff = 2^(n-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h k =>
    push_cast at k ⊢
    rw [T_add_two]
    have deg : (2 * X * T ℝ ((n:ℤ)+1)).degree = (n:WithBot ℕ)+2 := by
      rw [mul_assoc, ← C_ofNat, degree_C_mul two_ne_zero, mul_comm, degree_mul_X, k.1]
      ring
    have lt : (T ℝ n).degree < (2 * X * T ℝ ((n:ℤ)+1)).degree := by
      rw [h.1, deg]
      exact_mod_cast (show n < n+2 by omega)
    rw [degree_sub_eq_left_of_degree_lt lt, deg, leadingCoeff_sub_of_degree_lt lt,
      leadingCoeff_mul, k.2, leadingCoeff_mul, leadingCoeff_X, ← C_ofNat, leadingCoeff_C]
    simp [pow_succ, mul_comm]

lemma nd (n : ℕ) : (T ℝ n).natDegree = n := natDegree_eq_of_degree_eq_some (top n).1

/-- ana.approx.chebyshev.proof, step 1. -/
theorem characterize (n : ℕ) :
    (∃! p : ℝ[X], ∀ u : ℝ, p.eval (cos u) = cos (n*u)) ∧
    (0 < n → (T ℝ n).natDegree = n ∧ (T ℝ n).leadingCoeff = 2^(n-1)) := by
  refine ⟨⟨T ℝ n, trig n, ?_⟩, fun _ => ?_⟩
  · intro p hp
    apply eq_of_infinite_eval_eq
    refine (Set.Icc_infinite (show (-1:ℝ) < 1 by norm_num)).mono ?_
    intro x hx
    change p.eval x = _
    rw [← Real.cos_arccos hx.1 hx.2, hp, trig]
  · exact ⟨nd n, (top n).2⟩

lemma signDen {n : ℕ} (x : ℕ → ℝ) (hx : StrictAntiOn x (↑(Finset.range (n+1)) : Set ℕ))
    (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
    0 < (-1:ℝ)^k * ∏ j ∈ (Finset.range (n+1)).erase k, (x k - x j) := by
  let s := (Finset.range (n+1)).erase k
  have split : s.filter (· < k) = Finset.range k := by
    ext j
    simp [s, Finset.mem_range] at hk ⊢
    omega
  have eq : (-1:ℝ)^k = ∏ j ∈ s, if j < k then (-1:ℝ) else 1 := by
    rw [← Finset.prod_filter, split]; simp
  rw [eq, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
  split_ifs with h
  · simpa using sub_pos.mpr (hx mem hk h)
  · simpa using sub_pos.mpr (hx hk mem (lt_of_le_of_ne (le_of_not_gt h) ne.symm))

/-- ana.approx.chebyshev.proof, step 2. A monic polynomial is either the
scaled T or strictly exceeds its bound somewhere on the interval. -/
theorem extremal (n : ℕ) (hn : 0 < n) (p : ℝ[X]) (hp : p.Monic) (dp : p.natDegree = n) :
    let A := ((2:ℝ)^(n-1))⁻¹
    let q := C A * T ℝ n
    IsGreatest ((fun t => |q.eval t|) '' Icc (-1:ℝ) 1) A ∧
    (p = q ∨ ∃ t ∈ Icc (-1:ℝ) 1, A < |p.eval t|) := by
  intro A q
  have pos : 0 < A := by unfold A; positivity
  have nq : q.natDegree = n := by
    unfold q
    rw [natDegree_C_mul pos.ne', nd]
  have mq : q.leadingCoeff = 1 := by
    rw [show q = C A * T ℝ n from rfl, leadingCoeff_mul, leadingCoeff_C, (top n).2]
    simp [A]
  let s := Finset.range (n+1)
  let x := fun k : ℕ => cos (k*π/n)
  have ant : StrictAntiOn x (↑s : Set ℕ) := by
    intro i hi j hj hij
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply Real.strictAntiOn_cos
    · exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
        (by rw [mul_comm π]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij.le.trans hj') pi_pos.le)⟩
    · exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
        (by rw [mul_comm π]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj') pi_pos.le)⟩
    · gcongr
  have alt (k : ℕ) : q.eval (x k) = A * (-1)^k := by
    simp only [q, x, eval_mul, eval_C, trig]
    rw [show (n:ℝ)*(k*π/n) = k*π by field_simp, Real.cos_nat_mul_pi]
  constructor
  · constructor
    · exact ⟨x 0, ⟨neg_one_le_cos _, cos_le_one _⟩, by simp [alt, abs_of_pos pos]⟩
    · rintro _ ⟨t, ht, rfl⟩
      change |q.eval t| ≤ A
      rw [← cos_arccos ht.1 ht.2, show q = C A * T ℝ n from rfl, eval_mul, eval_C,
        trig, abs_mul, abs_of_pos pos]
      exact mul_le_of_le_one_right pos.le (abs_cos_le_one _)
  apply or_iff_not_imp_right.mpr
  intro small
  push Not at small
  let D := fun k => ∏ j ∈ s.erase k, (x k - x j)
  have formula (r : ℝ[X]) (dr : r.natDegree = n) (mr : r.leadingCoeff = 1) :
      ∑ k ∈ s, r.eval (x k) / D k = 1 := by
    refine (Lagrange.leadingCoeff_eq_sum ant.injOn (P := r) ?_).symm.trans mr
    rw [degree_eq_natDegree (by intro h; simp [h] at mr), dr]
    simp [s]
  have cmp (k) (hk : k ∈ s) : p.eval (x k) / D k ≤ q.eval (x k) / D k := by
    have bound := abs_le.mp (small (x k) ⟨neg_one_le_cos _, cos_le_one _⟩)
    have sign : 0 < (-1:ℝ)^k * D k := signDen x ant k hk
    rw [alt]
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] at sign ⊢
    · simp at sign ⊢; exact div_le_div_of_nonneg_right bound.2 sign.le
    · simp at sign ⊢; exact div_le_div_of_nonpos_of_le sign.le bound.1
  have same := (Finset.sum_eq_sum_iff_of_le cmp).mp
    ((formula p dp hp).trans (formula q nq mq).symm)
  apply eq_of_degrees_lt_of_eval_index_eq s ant.injOn
  · exact degree_le_natDegree.trans_lt (by rw [dp]; exact_mod_cast (show n < s.card by simp [s]))
  · exact degree_le_natDegree.trans_lt (by rw [nq]; exact_mod_cast (show n < s.card by simp [s]))
  intro k hk
  exact (div_left_inj₀ (right_ne_zero_of_mul (signDen x ant k hk).ne')).mp (same k hk)

/-- ana.approx.chebyshev.proof. Characterization and sharp maximum bound. -/
theorem certificate (n : ℕ) :
    (∃! p : ℝ[X], ∀ u : ℝ, p.eval (cos u) = cos (n*u)) ∧
    (0 < n → (T ℝ n).natDegree = n ∧ (T ℝ n).leadingCoeff = 2^(n-1) ∧
      ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      ∃ M, IsGreatest ((fun t => |p.eval t|) '' Icc (-1:ℝ) 1) M ∧
        ((2:ℝ)^(n-1))⁻¹ ≤ M ∧ (M = ((2:ℝ)^(n-1))⁻¹ ↔
          p = C (((2:ℝ)^(n-1))⁻¹) * T ℝ n)) := by
  refine ⟨(characterize n).1, fun hn => ⟨nd n, (top n).2, ?_⟩⟩
  intro p hp dp
  obtain ⟨best, eq | ⟨t, ht, lt⟩⟩ := extremal n hn p hp dp
  · subst p
    exact ⟨_, best, le_rfl, by simp⟩
  · obtain ⟨u, hu, maxu⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)) p.continuous.abs.continuousOn
    have big := lt.trans_le (maxu ht)
    refine ⟨_, ⟨⟨u, hu, rfl⟩, ?_⟩, big.le, ⟨fun h => (big.ne' h).elim, ?_⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact maxu hv
    · intro he
      subst p
      exact (lt.not_ge (best.2 ⟨t, ht, rfl⟩)).elim

end Arche.Lessons.Approximation.Chebyshev
