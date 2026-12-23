import Arche.Lessons.Approximation.Chebyshev

open Polynomial Set

namespace Arche.Lessons.ClassicalNumbers.ChebyshevPoints

/-- The defining property of the polynomials `T_N`, for `N ≥ 1`. By
`ana.approx.chebyshev` there is exactly one such polynomial for each `N`. -/
def Cheb (T : ℕ → ℝ[X]) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ, (T N).eval (Real.cos u) = Real.cos (N * u)

/-- Mathlib's Chebyshev polynomials have the property. -/
lemma cheb_mathlib : Cheb fun N => Polynomial.Chebyshev.T ℝ N :=
  fun N _ u => Approximation.Chebyshev.trig N u

/-- The polynomial with the property is unique, so it has the degree `N`. -/
lemma degree {T : ℕ → ℝ[X]} (hT : Cheb T) {N : ℕ} (hN : 1 ≤ N) : (T N).natDegree = N := by
  obtain ⟨uniq, deg⟩ := Approximation.Chebyshev.characterize N
  rw [uniq.unique (hT N hN) (Approximation.Chebyshev.trig N)]
  exact (deg hN).1

/-- nt.second-proofs.chebyshev-points.proof, step 1. -/
theorem composition {T : ℕ → ℝ[X]} (hT : Cheb T) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (x : ℝ) :
    (T M).eval ((T N).eval x) = (T (M * N)).eval x := by
  have same : (T M).comp (T N) = T (M * N) := by
    apply eq_of_infinite_eval_eq
    refine (Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy => ?_
    change ((T M).comp (T N)).eval y = (T (M * N)).eval y
    rw [← Real.cos_arccos hy.1 hy.2, eval_comp, hT N hN, hT M hM,
      hT (M * N) (Nat.mul_pos hM hN)]
    push_cast
    ring_nf
  rw [← same, eval_comp]

/-- The division points `x_k = cos (kπ/N)`. -/
noncomputable def pt (N k : ℕ) : ℝ := Real.cos (k * Real.pi / N)

lemma angle_mem {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    (k * Real.pi / N : ℝ) ∈ Icc 0 Real.pi := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hN', mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_right hk' Real.pi_pos.le

lemma pt_lt {N j k : ℕ} (hN : 1 ≤ N) (hjk : j < k) (hk : k ≤ N) : pt N k < pt N j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Real.strictAntiOn_cos (angle_mem hN (hjk.le.trans hk)) (angle_mem hN hk) ?_
  have : (j : ℝ) < k := by exact_mod_cast hjk
  have := Real.pi_pos
  gcongr

lemma pt_le {N j k : ℕ} (hN : 1 ≤ N) (hjk : j ≤ k) (hk : k ≤ N) : pt N k ≤ pt N j := by
  rcases hjk.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (pt_lt hN h hk).le

lemma pt_zero (N : ℕ) : pt N 0 = 1 := by simp [pt]

lemma pt_last {N : ℕ} (hN : 1 ≤ N) : pt N N = -1 := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [pt, mul_div_cancel_left₀ _ this, Real.cos_pi]

lemma value {T : ℕ → ℝ[X]} (hT : Cheb T) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (T N).eval (pt N k) = (-1) ^ k := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [pt, hT N hN, mul_div_cancel₀ _ this, Real.cos_nat_mul_pi]

/-- nt.second-proofs.chebyshev-points.proof, step 2. Every strip contains a fixed point. -/
theorem in_strip {T : ℕ → ℝ[X]} (hT : Cheb T) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k < N) :
    ∃ y ∈ Icc (pt N (k + 1)) (pt N k), (T N).eval y = y := by
  have le : pt N (k + 1) ≤ pt N k := pt_le hN k.le_succ hk
  have cont : ContinuousOn (fun x => (T N).eval x - x) (Icc (pt N (k + 1)) (pt N k)) :=
    ((T N).continuous.sub continuous_id).continuousOn
  have a := value hT hN k
  have b := value hT hN (k + 1)
  have ha1 : pt N k ≤ 1 := Real.cos_le_one _
  have ha2 : -1 ≤ pt N k := Real.neg_one_le_cos _
  have hb1 : pt N (k + 1) ≤ 1 := Real.cos_le_one _
  have hb2 : -1 ≤ pt N (k + 1) := Real.neg_one_le_cos _
  have zero : (0 : ℝ) ∈ (fun x => (T N).eval x - x) '' Icc (pt N (k + 1)) (pt N k) := by
    rcases Nat.even_or_odd k with e | o
    · rw [e.neg_one_pow] at a
      rw [e.add_one.neg_one_pow] at b
      exact intermediate_value_Icc le cont ⟨by linarith, by linarith⟩
    · rw [o.neg_one_pow] at a
      rw [o.add_one.neg_one_pow] at b
      exact intermediate_value_Icc' le cont ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, e⟩ := zero
  exact ⟨y, hy, sub_eq_zero.mp e⟩

/-- An inner division point is not fixed. -/
lemma pt_not_fixed {T : ℕ → ℝ[X]} (hT : Cheb T) {N k : ℕ} (h0 : 0 < k) (hk : k < N) :
    (T N).eval (pt N k) ≠ pt N k := by
  have hN : 1 ≤ N := by omega
  have hi := pt_lt hN h0 hk.le
  have lo := pt_lt hN hk le_rfl
  rw [pt_zero] at hi
  rw [pt_last hN] at lo
  rw [value hT hN]
  rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e]
  · exact hi.ne'
  · exact lo.ne

/-- nt.second-proofs.chebyshev-points.proof, step 3. Fixed points in different strips differ. -/
theorem different {T : ℕ → ℝ[X]} (hT : Cheb T) {N : ℕ} {y : ℕ → ℝ}
    (hy : ∀ k < N, y k ∈ Icc (pt N (k + 1)) (pt N k) ∧ (T N).eval (y k) = y k) :
    InjOn y (Finset.range N) := by
  have key : ∀ j k, j < k → k < N → y j ≠ y k := by
    intro j k hjk hk e
    have hN : 1 ≤ N := by omega
    obtain ⟨⟨lo, -⟩, -⟩ := hy j (hjk.trans hk)
    obtain ⟨⟨-, hi⟩, fix⟩ := hy k hk
    -- The only common point of the two strips is the division point `x_k`.
    have common : y k = pt N k :=
      le_antisymm hi ((pt_le hN hjk hk.le).trans (e ▸ lo))
    rw [common] at fix
    exact pt_not_fixed hT (by omega) hk fix
  intro j hj k hk e
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  rcases lt_trichotomy j k with h | h | h
  · exact (key j k h hk' e).elim
  · exact h
  · exact (key k j h hj' e.symm).elim

/-- nt.second-proofs.chebyshev-points.proof, step 4. -/
theorem fixed_points {T : ℕ → ℝ[X]} (hT : Cheb T) {N : ℕ} (hN : 2 ≤ N) :
    {x : ℝ | (T N).eval x = x}.ncard = N ∧ {x : ℝ | (T N).eval x = x} ⊆ Icc (-1) 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  choose! y mem fix using fun k (hk : k < N) => in_strip hT hN1 hk
  have inj := different hT fun k hk => ⟨mem k hk, fix k hk⟩
  have deg : (T N - X).natDegree = N := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, degree hT hN1]
    rw [degree hT hN1, natDegree_X]
    omega
  have ne : T N - X ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at deg
    omega
  have sub : (Finset.range N).image y ⊆ (T N - X).roots.toFinset := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    simp [ne, fix k (Finset.mem_range.mp hk)]
  have card : ((Finset.range N).image y).card = N := by
    rw [Finset.card_image_of_injOn inj, Finset.card_range]
  have all : (Finset.range N).image y = (T N - X).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [card]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg.le)
  have set_eq : {x : ℝ | (T N).eval x = x} = ((Finset.range N).image y : Finset ℝ) := by
    ext x
    rw [all]
    simp [ne, sub_eq_zero]
  rw [set_eq, ncard_coe_finset, card]
  refine ⟨rfl, ?_⟩
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lo, hi⟩ := mem k (Finset.mem_range.mp hk)
  exact ⟨(Real.neg_one_le_cos _).trans lo, hi.trans (Real.cos_le_one _)⟩

/-- nt.second-proofs.chebyshev-points.proof. For the polynomials with
`T_N(cos φ) = cos Nφ`: (a) composition multiplies the indices; (b) for `N ≥ 2`
there are exactly `N` real fixed points, and all lie in `[-1,1]`. -/
theorem chebyshevPoints (T : ℕ → ℝ[X])
    (hT : ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ, (T N).eval (Real.cos u) = Real.cos (N * u)) :
    (∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ x : ℝ, (T M).eval ((T N).eval x) = (T (M * N)).eval x) ∧
    (∀ N : ℕ, 2 ≤ N → {x : ℝ | (T N).eval x = x}.ncard = N ∧
      ∀ x : ℝ, (T N).eval x = x → x ∈ Icc (-1) 1) :=
  ⟨fun _ _ hM hN x => composition hT hM hN x, fun _ hN => fixed_points hT hN⟩

/-- The polynomial `T_a` as a map of the real line. -/
noncomputable def map (a : ℕ) (x : ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ a).eval x

lemma map_cos {a : ℕ} (u : ℝ) : map a (Real.cos u) = Real.cos (a * u) :=
  Approximation.Chebyshev.trig a u

/-- By part (a), the iterates are again Chebyshev polynomials. -/
lemma iterate {a : ℕ} (ha : 1 ≤ a) (m : ℕ) (hm : 1 ≤ m) : (map a)^[m] = map (a ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact (chebyshevPoints _ cheb_mathlib).1 a (a ^ m) ha (Nat.pow_pos ha) x

/-- By part (b), the iterate `f^m` of `f = T_a` has exactly `a^m` fixed points. -/
lemma count {a : ℕ} (ha : 2 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    {x : ℝ | (map a)^[m] x = x}.ncard = a ^ m := by
  rw [iterate (by omega) m hm]
  exact ((chebyshevPoints _ cheb_mathlib).2 (a ^ m)
    (ha.trans (Nat.le_self_pow (by omega) a))).1

lemma finite {a : ℕ} (ha : 2 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    {x : ℝ | (map a)^[m] x = x}.Finite := by
  apply Set.finite_of_ncard_pos
  rw [count ha hm]
  positivity

end Arche.Lessons.ClassicalNumbers.ChebyshevPoints
