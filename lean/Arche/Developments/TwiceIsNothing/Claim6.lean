import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim6

open Module.End Filter Topology

/-!
Certificate for the claim `m6` of `dev.lin.invariant.diagonal.twice-is-nothing`: the problem
"Whispering in a circle". The places `1, ..., m` of the page are the elements `0, ..., m - 1` of
`Fin m`, where `i + 1` and `i - 1` are calculated modulo `m`: they are the two neighbours of `i`.
-/

/-- One stroke of the clock: each entry is replaced by the mean of its two neighbours. -/
noncomputable def step (K : Type*) [Field K] (m : ℕ) [NeZero m] : Module.End K (Fin m → K) where
  toFun v i := (v (i - 1) + v (i + 1)) / 2
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem step_apply {K : Type*} [Field K] {m : ℕ} [NeZero m] (v : Fin m → K) (i : Fin m) :
    step K m v i = (v (i - 1) + v (i + 1)) / 2 := rfl

/-- The step for five places, written out. -/
theorem step_five {K : Type*} [Field K] (v : Fin 5 → K) :
    step K 5 v = ![(v 4 + v 1) / 2, (v 0 + v 2) / 2, (v 1 + v 3) / 2, (v 2 + v 4) / 2,
      (v 3 + v 0) / 2] := by
  funext i
  fin_cases i <;> rfl

/-- The step for six places, written out. -/
theorem step_six {K : Type*} [Field K] (v : Fin 6 → K) :
    step K 6 v = ![(v 5 + v 1) / 2, (v 0 + v 2) / 2, (v 1 + v 3) / 2, (v 2 + v 4) / 2,
      (v 3 + v 5) / 2, (v 4 + v 0) / 2] := by
  funext i
  fin_cases i <;> rfl

/-- The five numbers `cos (2 π k / 5)`. -/
theorem cosines : Real.cos (2 * Real.pi * 0 / 5) = 1 ∧
    Real.cos (2 * Real.pi * 1 / 5) = (√5 - 1) / 4 ∧
    Real.cos (2 * Real.pi * 2 / 5) = -(1 + √5) / 4 ∧
    Real.cos (2 * Real.pi * 3 / 5) = -(1 + √5) / 4 ∧
    Real.cos (2 * Real.pi * 4 / 5) = (√5 - 1) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : Real.cos (2 * Real.pi * 1 / 5) = (√5 - 1) / 4 := by
    rw [show 2 * Real.pi * 1 / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    linear_combination h5 / 8
  have h2 : Real.cos (2 * Real.pi * 2 / 5) = -(1 + √5) / 4 := by
    rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]
    ring
  refine ⟨by simp, h1, h2, ?_, ?_⟩
  · rw [← h2, ← Real.cos_two_pi_sub]
    congr 1
    ring
  · rw [← h1, ← Real.cos_two_pi_sub]
    congr 1
    ring

/-- The eigenvalues for five places are the roots of `(t - 1)(4 t ^ 2 + 2 t - 1)`. -/
theorem eigenvalue_iff (c : ℂ) :
    HasEigenvalue (step ℂ 5) c ↔ (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h := hv.apply_eq_smul
    rw [step_five] at h
    have h0 : (v 4 + v 1) / 2 = c * v 0 := congrFun h 0
    have h1 : (v 0 + v 2) / 2 = c * v 1 := congrFun h 1
    have h2 : (v 1 + v 3) / 2 = c * v 2 := congrFun h 2
    have h3 : (v 2 + v 4) / 2 = c * v 3 := congrFun h 3
    have h4 : (v 3 + v 0) / 2 = c * v 4 := congrFun h 4
    by_contra hc
    refine hv.2 (funext fun i => (mul_eq_zero.1 (?_ : _ * v i = 0)).resolve_left hc)
    have hs : (c - 1) * (v 0 + v 1 + v 2 + v 3 + v 4) = 0 := by
      linear_combination -h0 - h1 - h2 - h3 - h4
    fin_cases i
    · change _ * v 0 = 0
      linear_combination hs + (c - 1) * (-(4 * c + 2) * h0 - 2 * h1 - 2 * h4)
    · change _ * v 1 = 0
      linear_combination hs + (c - 1) * (-(4 * c + 2) * h1 - 2 * h2 - 2 * h0)
    · change _ * v 2 = 0
      linear_combination hs + (c - 1) * (-(4 * c + 2) * h2 - 2 * h3 - 2 * h1)
    · change _ * v 3 = 0
      linear_combination hs + (c - 1) * (-(4 * c + 2) * h3 - 2 * h4 - 2 * h2)
    · change _ * v 4 = 0
      linear_combination hs + (c - 1) * (-(4 * c + 2) * h4 - 2 * h0 - 2 * h3)
  · intro hc
    refine hasEigenvalue_of_hasEigenvector
      (x := ![1, c, 2 * c ^ 2 - 1, 2 * c ^ 2 - 1, c]) ⟨mem_eigenspace_iff.2 ?_, fun h => ?_⟩
    · rw [step_five]
      funext i
      fin_cases i
      · change (c + c) / 2 = c * 1
        ring
      · change (1 + (2 * c ^ 2 - 1)) / 2 = c * c
        ring
      · change (c + (2 * c ^ 2 - 1)) / 2 = c * (2 * c ^ 2 - 1)
        linear_combination -hc / 2
      · change ((2 * c ^ 2 - 1) + c) / 2 = c * (2 * c ^ 2 - 1)
        linear_combination -hc / 2
      · change ((2 * c ^ 2 - 1) + 1) / 2 = c * c
        ring
    · exact one_ne_zero (congrFun h 0)

/-- A sequence in which each term is at most half the last one plus a quarter of the one before
tends to `0`. -/
theorem tendsto_zero {x : ℕ → ℝ} (h : ∀ n, |x (n + 2)| ≤ |x (n + 1)| / 2 + |x n| / 4) :
    Tendsto x atTop (𝓝 0) := by
  have key : ∀ n, |x n| ≤ (|x 0| + 2 * |x 1|) * (9 / 10) ^ n ∧
      |x (n + 1)| ≤ (|x 0| + 2 * |x 1|) * (9 / 10) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h0 := abs_nonneg (x 0)
      have h1 := abs_nonneg (x 1)
      constructor
      · norm_num
      · norm_num
        linarith
    | succ n ih =>
      refine ⟨ih.2, (h n).trans ?_⟩
      have hp : 0 ≤ (|x 0| + 2 * |x 1|) * (9 / 10) ^ n := by positivity
      have h1 := ih.1
      have h2 := ih.2
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      linarith
  refine squeeze_zero_norm (fun n => (key n).1) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (|x 0| + 2 * |x 1|)

/-- One more stroke, applied last. -/
theorem pow_succ_apply {m : ℕ} [NeZero m] (n : ℕ) (v : Fin m → ℝ) :
    (step ℝ m ^ (n + 1)) v = step ℝ m ((step ℝ m ^ n) v) := by
  rw [pow_succ', mul_apply_eq_comp]

/-- For five places the lists tend to the constant list with the mean. -/
theorem five_tendsto (v : Fin 5 → ℝ) :
    Tendsto (fun n => (step ℝ 5 ^ n) v) atTop (𝓝 fun _ => (∑ i, v i) / 5) := by
  have hsum : ∀ n, ∑ i, (step ℝ 5 ^ n) v i = ∑ i, v i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, pow_succ_apply, step_five]
      simp only [Fin.sum_univ_five]
      change (_ + _) / 2 + (_ + _) / 2 + (_ + _) / 2 + (_ + _) / 2 + (_ + _) / 2 = _
      ring
  have two : ∀ (u : Fin 5 → ℝ) (i : Fin 5),
      step ℝ 5 (step ℝ 5 u) i = -step ℝ 5 u i / 2 + u i / 4 + (∑ j, u j) / 4 := by
    intro u i
    rw [Fin.sum_univ_five, step_five, step_five]
    fin_cases i <;> simp <;> ring
  refine tendsto_pi_nhds.2 fun i => tendsto_sub_nhds_zero_iff.1 (tendsto_zero fun n => ?_)
  have h := two ((step ℝ 5 ^ n) v) i
  rw [← pow_succ_apply, ← pow_succ_apply, hsum] at h
  rw [h, show ∀ p q s : ℝ, -p / 2 + q / 4 + s / 4 - s / 5 = -((p - s / 5) / 2) + (q - s / 5) / 4 by
    intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_div, abs_div, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- For six places the lists converge exactly if the two sums are equal. -/
theorem six_iff (v : Fin 6 → ℝ) :
    (∃ l, Tendsto (fun n => (step ℝ 6 ^ n) v) atTop (𝓝 l)) ↔
      v 0 + v 2 + v 4 = v 1 + v 3 + v 5 := by
  have halt : ∀ u : Fin 6 → ℝ, step ℝ 6 u 0 + step ℝ 6 u 2 + step ℝ 6 u 4 = u 1 + u 3 + u 5 ∧
      step ℝ 6 u 1 + step ℝ 6 u 3 + step ℝ 6 u 5 = u 0 + u 2 + u 4 := by
    intro u
    rw [step_six]
    constructor
    · change (u 5 + u 1) / 2 + (u 1 + u 3) / 2 + (u 3 + u 5) / 2 = _
      ring
    · change (u 0 + u 2) / 2 + (u 2 + u 4) / 2 + (u 4 + u 0) / 2 = _
      ring
  constructor
  · rintro ⟨l, hl⟩
    have hl' := (tendsto_add_atTop_iff_nat 1).2 hl
    have e := tendsto_pi_nhds.1 hl
    have e' := tendsto_pi_nhds.1 hl'
    -- the sum over one group after a stroke is the sum over the other group before it
    have h1 : l 0 + l 2 + l 4 = l 1 + l 3 + l 5 := by
      refine tendsto_nhds_unique (((e' 0).add (e' 2)).add (e' 4)) ?_
      refine (((e 1).add (e 3)).add (e 5)).congr fun n => ?_
      rw [pow_succ_apply]
      exact ((halt _).1).symm
    -- the difference of the two sums only changes its sign
    have h2 : ∀ n, |((step ℝ 6 ^ n) v 0 + (step ℝ 6 ^ n) v 2 + (step ℝ 6 ^ n) v 4) -
        ((step ℝ 6 ^ n) v 1 + (step ℝ 6 ^ n) v 3 + (step ℝ 6 ^ n) v 5)| =
        |(v 0 + v 2 + v 4) - (v 1 + v 3 + v 5)| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, pow_succ_apply, (halt _).1, (halt _).2, abs_sub_comm]
    have h3 := ((((e 0).add (e 2)).add (e 4)).sub (((e 1).add (e 3)).add (e 5))).abs
    have h4 := tendsto_nhds_unique (h3.congr h2) tendsto_const_nhds
    rw [h1, sub_self, abs_zero] at h4
    exact sub_eq_zero.1 (abs_eq_zero.1 h4.symm)
  · intro hv
    have hpar : ∀ n, (step ℝ 6 ^ n) v 0 + (step ℝ 6 ^ n) v 2 + (step ℝ 6 ^ n) v 4 =
          v 0 + v 2 + v 4 ∧
        (step ℝ 6 ^ n) v 1 + (step ℝ 6 ^ n) v 3 + (step ℝ 6 ^ n) v 5 = v 0 + v 2 + v 4 := by
      intro n
      induction n with
      | zero => exact ⟨by simp, by simpa using hv.symm⟩
      | succ n ih =>
        rw [pow_succ_apply, (halt _).1, (halt _).2]
        exact ⟨ih.2, ih.1⟩
    have two : ∀ (u : Fin 6 → ℝ) (s : ℝ), u 0 + u 2 + u 4 = s → u 1 + u 3 + u 5 = s →
        ∀ i, step ℝ 6 (step ℝ 6 u) i = u i / 4 + s / 4 := by
      intro u s h0 h1 i
      rw [step_six, step_six]
      fin_cases i <;> simp <;> linarith
    refine ⟨fun _ => (v 0 + v 2 + v 4) / 3, tendsto_pi_nhds.2 fun i =>
      tendsto_sub_nhds_zero_iff.1 (tendsto_zero fun n => ?_)⟩
    have h := two ((step ℝ 6 ^ n) v) _ (hpar n).1 (hpar n).2 i
    rw [← pow_succ_apply, ← pow_succ_apply] at h
    rw [h, show ∀ q s : ℝ, q / 4 + s / 4 - s / 3 = (q - s / 3) / 4 by intros; ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := abs_nonneg ((step ℝ 6 ^ (n + 1)) v i - (v 0 + v 2 + v 4) / 3)
    linarith

/-- The claim `m6`. -/
theorem certificate :
    -- the step, for every number of places
    (∀ (K : Type*) [Field K] (m : ℕ) [NeZero m] (v : Fin m → K) (i : Fin m),
      step K m v i = (v (i - 1) + v (i + 1)) / 2) ∧
    -- five places
    (∀ c : ℂ, HasEigenvalue (step ℂ 5) c ↔
      ∃ k : Fin 5, c = (Real.cos (2 * Real.pi * (k : ℕ) / 5) : ℂ)) ∧
    (∀ v : Fin 5 → ℝ,
      Tendsto (fun n => (step ℝ 5 ^ n) v) atTop (𝓝 fun _ => (∑ i, v i) / 5)) ∧
    -- six places
    step ℝ 6 ![1, -1, 1, -1, 1, -1] = (-1 : ℝ) • ![1, -1, 1, -1, 1, -1] ∧
    (∀ v : Fin 6 → ℝ, (∃ l, Tendsto (fun n => (step ℝ 6 ^ n) v) atTop (𝓝 l)) ↔
      v 0 + v 2 + v 4 = v 1 + v 3 + v 5) := by
  refine ⟨fun K _ m _ v i => rfl, fun c => ?_, five_tendsto, ?_, six_iff⟩
  · obtain ⟨c0, c1, c2, c3, c4⟩ := cosines
    have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    rw [eigenvalue_iff]
    constructor
    · intro h
      have h' : (c - 1) * ((c - ((√5 : ℝ) - 1) / 4) * (c - -(1 + (√5 : ℝ)) / 4)) = 0 := by
        linear_combination h / 4 - (c - 1) * h5 / 16
      rcases mul_eq_zero.1 h' with h | h
      · refine ⟨0, ?_⟩
        rw [sub_eq_zero.1 h]
        simp
      · rcases mul_eq_zero.1 h with h | h
        · refine ⟨1, ?_⟩
          rw [sub_eq_zero.1 h, show (((1 : Fin 5) : ℕ) : ℝ) = 1 by norm_num, c1]
          push_cast
          ring
        · refine ⟨2, ?_⟩
          rw [sub_eq_zero.1 h, show (((2 : Fin 5) : ℕ) : ℝ) = 2 by norm_num, c2]
          push_cast
          ring
    · rintro ⟨k, rfl⟩
      have hk : Real.cos (2 * Real.pi * (k : ℕ) / 5) = 1 ∨
          Real.cos (2 * Real.pi * (k : ℕ) / 5) = (√5 - 1) / 4 ∨
          Real.cos (2 * Real.pi * (k : ℕ) / 5) = -(1 + √5) / 4 := by
        fin_cases k
        · left; simp
        · right; left; simpa using c1
        · right; right; simpa using c2
        · right; right; simpa using c3
        · right; left; simpa using c4
      rcases hk with hk | hk | hk <;> rw [hk] <;> push_cast
      · ring
      · linear_combination (((√5 : ℝ) : ℂ) - 5) / 16 * h5
      · linear_combination (-((√5 : ℝ) : ℂ) - 5) / 16 * h5
  · rw [step_six]
    funext i
    fin_cases i <;> norm_num

end Arche.Developments.TwiceIsNothing.Claim6
