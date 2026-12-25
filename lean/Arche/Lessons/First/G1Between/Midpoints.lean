import Arche.Lessons.First.G1Between.Hull
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

/-!
Certificate for `x.geo.between.midpoints.solution`. The space `ℝⁿ` is `Fin n → ℝ`, with its usual
topology, and segments and convex sets are those of the file `Hull`.
-/

namespace Arche.Lessons.First.G1Between.Midpoints

open Hull Filter Topology

/-- `M` contains with any two of its points also their midpoint `P + 1/2 (Q - P)`. -/
def HasMidpoints {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (M : Set X) : Prop :=
  ∀ P ∈ M, ∀ Q ∈ M, midpoint ℝ P Q ∈ M

/-! ### Part (a) -/

theorem midpoint_real (p q : ℝ) : midpoint ℝ p q = (p + q) / 2 := by
  rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
  ring

/-- Step 1, first sentence: if `p` and `q` are rational, so is `(p + q) / 2`. -/
theorem rat_hasMidpoints : HasMidpoints (Set.range ((↑) : ℚ → ℝ)) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact ⟨(p + q) / 2, by rw [midpoint_real]; push_cast; rfl⟩

/-- Step 1, second sentence: `√2` lies between 1 and 2 and is not rational. -/
theorem rat_not_convex : ¬ IsConvex ℝ (Set.range ((↑) : ℚ → ℝ)) := by
  intro h
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  refine irrational_sqrt_two (h 1 ⟨1, by simp⟩ 2 ⟨2, by simp⟩
    ⟨√2 - 1, ⟨by linarith, by linarith⟩, ?_⟩)
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  ring

/-! ### Part (b) -/

section
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The midpoint of `R_t` and `R_u` is `R_{(t + u)/2}`, where `R_t = (1 - t) P + t Q`. -/
theorem midpoint_params (P Q : X) (t u : ℝ) :
    midpoint ℝ (AffineMap.lineMap P Q t : X) (AffineMap.lineMap P Q u) =
      AffineMap.lineMap P Q ((t + u) / 2) := by
  rw [← AffineMap.map_midpoint, midpoint_real]

/-- Step 2, by induction on `k`: `R_t ∈ M` for `t = j / 2^k` with `0 ≤ j ≤ 2^k`. -/
theorem dyadic_mem {M : Set X} (hM : HasMidpoints M) {P Q : X} (hP : P ∈ M) (hQ : Q ∈ M) (k : ℕ) :
    ∀ j : ℕ, j ≤ 2 ^ k → (AffineMap.lineMap P Q ((j : ℝ) / 2 ^ k) : X) ∈ M := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by rw [pow_zero] at hj; omega
    · simpa using hP
    · simpa using hQ
  | succ k ih =>
    intro j hj
    rw [pow_succ] at hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · -- `j = 2 i` is even: the parameter occurs already for `k`
      have h : ((2 * i : ℕ) : ℝ) / 2 ^ (k + 1) = (i : ℝ) / 2 ^ k := by
        push_cast
        field_simp
        ring
      rw [h]
      exact ih i (by omega)
    · -- `j = 2 i + 1` is odd: the midpoint of the points for `i` and `i + 1`
      have h : ((2 * i + 1 : ℕ) : ℝ) / 2 ^ (k + 1) =
          ((i : ℝ) / 2 ^ k + ((i + 1 : ℕ) : ℝ) / 2 ^ k) / 2 := by
        push_cast
        field_simp
        ring
      rw [h, ← midpoint_params]
      exact hM _ (ih i (by omega)) _ (ih (i + 1) (by omega))

end

/-- The numbers `j_k / 2^k` of Step 3 converge to `t`, because `t - 1/2^k < j_k / 2^k ≤ t`. -/
theorem tendsto_dyadic {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => (⌊t * 2 ^ k⌋₊ : ℝ) / 2 ^ k) atTop (𝓝 t) := by
  have hlow : Tendsto (fun k : ℕ => t - (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_) fun k => ?_
  · have h2 : (0 : ℝ) < 2 ^ k := by positivity
    change t - (1 / 2 : ℝ) ^ k ≤ _
    rw [le_div_iff₀ h2, sub_mul, ← mul_pow]
    norm_num
    exact (Nat.lt_floor_add_one _).le
  · have h2 : (0 : ℝ) < 2 ^ k := by positivity
    exact (div_le_iff₀ h2).2 (Nat.floor_le (by positivity))

/-- Step 3: a closed set that contains midpoints is convex. The largest integer `j_k` with
`j_k / 2^k ≤ t` is the integral part of `t 2^k`. -/
theorem convex_of_closed {n : ℕ} {M : Set (Fin n → ℝ)} (hM : HasMidpoints M) (hc : IsClosed M) :
    IsConvex ℝ M := by
  rintro P hP Q hQ _ ⟨t, ⟨h0, h1⟩, rfl⟩
  have hlim : Tendsto (fun k : ℕ =>
      (AffineMap.lineMap P Q ((⌊t * 2 ^ k⌋₊ : ℝ) / 2 ^ k) : Fin n → ℝ)) atTop
      (𝓝 (AffineMap.lineMap P Q t)) :=
    (AffineMap.lineMap_continuous.tendsto t).comp (tendsto_dyadic h0)
  refine hc.mem_of_tendsto hlim (Eventually.of_forall fun k => dyadic_mem hM hP hQ k _ ?_)
  -- `j_k ≤ 2^k`, since `t ≤ 1`
  refine Nat.floor_le_of_le ?_
  push_cast
  exact mul_le_of_le_one_left (by positivity) h1

/-- The set of part (a) as a subset of `ℝ¹`, written as `Fin 1 → ℝ`. -/
theorem counterexample : ∃ M : Set (Fin 1 → ℝ), HasMidpoints M ∧ ¬ IsConvex ℝ M := by
  refine ⟨{x | x 0 ∈ Set.range ((↑) : ℚ → ℝ)}, fun P hP Q hQ => ?_, fun h => rat_not_convex ?_⟩
  · have h1 : midpoint ℝ P Q 0 = midpoint ℝ (P 0) (Q 0) := by
      simp [midpoint_eq_smul_add]
    change midpoint ℝ P Q 0 ∈ Set.range ((↑) : ℚ → ℝ)
    rw [h1]
    exact rat_hasMidpoints _ hP _ hQ
  · rintro p hp q hq _ ⟨t, ht, rfl⟩
    have h2 := h (fun _ => p) hp (fun _ => q) hq ⟨t, ht, rfl⟩
    simpa [AffineMap.lineMap_apply] using h2

/-- Certifies `x.geo.between.midpoints.solution`. (a) `ℚ ⊆ ℝ` contains midpoints and is not convex,
so the answer to the question for sets in `ℝⁿ` is no. (b) For closed sets the answer is yes. -/
theorem certificate :
    ((HasMidpoints (Set.range ((↑) : ℚ → ℝ)) ∧ ¬ IsConvex ℝ (Set.range ((↑) : ℚ → ℝ))) ∧
      ¬ ∀ (n : ℕ) (M : Set (Fin n → ℝ)), HasMidpoints M → IsConvex ℝ M) ∧
    ∀ (n : ℕ) (M : Set (Fin n → ℝ)), HasMidpoints M → IsClosed M → IsConvex ℝ M := by
  refine ⟨⟨⟨rat_hasMidpoints, rat_not_convex⟩, fun h => ?_⟩, fun _ _ => convex_of_closed⟩
  obtain ⟨M, h1, h2⟩ := counterexample
  exact h2 (h 1 M h1)

end Arche.Lessons.First.G1Between.Midpoints
