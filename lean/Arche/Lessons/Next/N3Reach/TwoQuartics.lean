import Arche.Lessons.Next.N3Reach.QuarticTest
import Arche.Lessons.Next.N3Reach.SharedB
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# One sign makes the difference

Certifies `x.fld.reach.two-quartics.solution`.
-/

namespace Arche.Lessons.Next.N3Reach.TwoQuartics

open Polynomial IntermediateField Module Arche.Straightedge GaloisCriterion

noncomputable section

/-! ### Step 1 -/

/-- The cubic of the quartic test for `x⁴ - 4x - 1` is `Y³ + 4Y - 16`, with the root 2. -/
theorem first_constructible {x : ℝ} (hx : x ^ 4 - 4 * x - 1 = 0) : Marked (.point x 0) := by
  refine (QuarticTest.quartic_test 0 0 (-4) (-1)).1 ⟨2, ?_⟩ x ?_
  · norm_num
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num
    linarith

/-- `Y³ - 4Y - 16` has no rational root: it is negative for `Y ≤ 2`, and positive at 4, 8, 16. -/
theorem no_root (y : ℚ) : y ^ 3 - 4 * y - 16 ≠ 0 := by
  intro h
  obtain ⟨n, -, hd, hn⟩ := SharedB.cubic_root (a := 0) (b := -4) (c := -16) (y := y)
    (by push_cast; linarith)
  have hd : n ∣ 16 := (dvd_neg).mp hd
  have big : 2 < n := by
    by_contra! h2
    -- `n³ - 4n = n(n-2)(n+2)` is less than 16
    rcases le_or_gt n (-1) with h1 | h1
    · nlinarith [mul_nonneg (show 0 ≤ -1 - n by linarith) (sq_nonneg (n - 1)), sq_nonneg (n + 1)]
    · interval_cases n <;> norm_num at hn
  have cases : n = 4 ∨ n = 8 ∨ n = 16 := by
    have := Int.le_of_dvd (by norm_num) hd
    clear hn
    interval_cases n <;> revert hd <;> decide
  rcases cases with rfl | rfl | rfl <;> norm_num at hn

theorem second_not_constructible {x : ℝ} (hx : x ^ 4 - 4 * x + 1 = 0) : ¬ Marked (.point x 0) := by
  refine (QuarticTest.quartic_test 0 0 (-4) 1).2 ?_ x ?_ ?_
  · rintro ⟨y, hy⟩
    refine no_root y ?_
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
    linarith
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num
    linarith
  · -- a rational solution would be 1 or -1
    rintro ⟨y, rfl⟩
    have h : y ^ 4 - 4 * y + 1 = 0 := by exact_mod_cast hx
    obtain ⟨n, -, hd, hn⟩ := SharedB.quartic_root (a := 0) (b := 0) (c := -4) (d := 1) (y := y)
      (by push_cast; linarith)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with rfl | rfl <;> norm_num at hn

/-- The second equation has two real solutions, as the problem says. -/
theorem second_two : ∃ u v : ℝ, u ≠ v ∧ ∀ x : ℝ, x ^ 4 - 4 * x + 1 = 0 ↔ x = u ∨ x = v := by
  let h : ℝ → ℝ := fun x => x ^ 4 - 4 * x + 1
  have hc : Continuous h := by unfold h; fun_prop
  obtain ⟨u, ⟨u0, u1⟩, hu⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (h 1) (h 0) by constructor <;> norm_num [h])
  obtain ⟨v, ⟨v1, -⟩, hv⟩ := intermediate_value_Ioo one_le_two hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (h 1) (h 2) by constructor <;> norm_num [h])
  have hu : u ^ 4 - 4 * u + 1 = 0 := hu
  have hv : v ^ 4 - 4 * v + 1 = 0 := hv
  refine ⟨u, v, by linarith, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra! hn
    have q (y : ℝ) (hy : y ^ 4 - 4 * y + 1 = 0) (ne : y ≠ u) :
        y ^ 3 + y ^ 2 * u + y * u ^ 2 + u ^ 3 = 4 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination hy - hu
    have k : (x - v) * ((x + v) ^ 2 + (x + u) ^ 2 + (v + u) ^ 2) = 0 := by
      linear_combination 2 * q x hx hn.1 - 2 * q v hv (by linarith)
    have : 0 < (v + u) ^ 2 := by positivity
    exact (mul_ne_zero (sub_ne_zero.mpr hn.2) (by positivity)) k
  · rintro (rfl | rfl) <;> assumption

/-! ### Step 2 -/

theorem sq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two

theorem one_lt_sqrt2 : 1 < √2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

/-- `x⁴ - 4x - 1 = (x² - √2 x + 1 - √2)(x² + √2 x + 1 + √2)`. -/
theorem factorisation (x : ℝ) : x ^ 4 - 4 * x - 1 =
    (x ^ 2 - √2 * x + 1 - √2) * (x ^ 2 + √2 * x + 1 + √2) := by
  linear_combination (x ^ 2 + 2 * x + 1) * sq2

/-- Step 2: the second factor has a negative discriminant, and the first one gives the two solutions. -/
theorem first_solutions (x : ℝ) : x ^ 4 - 4 * x - 1 = 0 ↔
    x = (√2 + √(4 * √2 - 2)) / 2 ∨ x = (√2 - √(4 * √2 - 2)) / 2 := by
  have h2 := sq2
  have h1 := one_lt_sqrt2
  have hs := Real.sq_sqrt (show 0 ≤ 4 * √2 - 2 by linarith)
  have pos : x ^ 2 + √2 * x + 1 + √2 ≠ 0 := by
    -- four times the factor is a square minus the discriminant
    have hd : √2 ^ 2 - 4 * (1 + √2) = -2 - 4 * √2 := by linear_combination h2
    have e : 4 * (x ^ 2 + √2 * x + 1 + √2) = (2 * x + √2) ^ 2 - (-2 - 4 * √2) := by
      rw [← hd]; ring
    intro h
    rw [h] at e
    linarith [sq_nonneg (2 * x + √2)]
  rw [factorisation, mul_eq_zero, or_iff_left pos]
  have e : 4 * (x ^ 2 - √2 * x + 1 - √2) =
      (2 * x - √2 - √(4 * √2 - 2)) * (2 * x - √2 + √(4 * √2 - 2)) := by
    linear_combination hs - h2
  constructor
  · intro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · have : 4 * (((√2 + √(4 * √2 - 2)) / 2) ^ 2 - √2 * ((√2 + √(4 * √2 - 2)) / 2) + 1 - √2) = 0 := by
        rw [e]; ring
      linarith
    · have : 4 * (((√2 - √(4 * √2 - 2)) / 2) ^ 2 - √2 * ((√2 - √(4 * √2 - 2)) / 2) + 1 - √2) = 0 := by
        rw [e]; ring
      linarith

/-! ### Step 3 -/

/-- The number `z = √(1 + √2)`. -/
def z : ℝ := √(1 + √2)

theorem z_sq : z ^ 2 = 1 + √2 := Real.sq_sqrt (by positivity)

theorem z_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)

theorem z_root : z ^ 4 - 2 * z ^ 2 - 1 = 0 := by
  have : (z ^ 2 - 1) ^ 2 = 2 := by rw [z_sq, add_sub_cancel_left, sq2]
  linear_combination this

/-- The elements of `ℚ(√2)` are the numbers `u + v√2`. -/
theorem elements {x : ℝ} (hx : x ∈ ℚ⟮√2⟯) : ∃ u v : ℚ, x = u + v * √2 := by
  have alg : IsAlgebraic ℚ √2 := ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero two_pos 2, by simp⟩
  replace hx : x ∈ Algebra.adjoin ℚ {√2} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic alg]; exact hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨u, v, rfl⟩ := h1
    obtain ⟨u', v', rfl⟩ := h2
    exact ⟨u + u', v + v', by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨u, v, rfl⟩ := h1
    obtain ⟨u', v', rfl⟩ := h2
    exact ⟨u * u' + 2 * (v * v'), u * v' + v * u', by
      push_cast; linear_combination (v * v' : ℝ) * sq2⟩

/-- `1 + √2` is not a square in `ℚ(√2)`, because `1 - √2` is negative. -/
theorem fresh : z ∉ ℚ⟮√2⟯ := by
  intro h
  obtain ⟨u, v, e⟩ := elements h
  have h1 : (u ^ 2 + 2 * v ^ 2 - 1 : ℝ) = (1 - 2 * u * v) * √2 := by
    have := z_sq
    rw [e] at this
    linear_combination this - (v : ℝ) ^ 2 * sq2
  have h2 : 1 - 2 * u * v = 0 := by
    by_contra ne
    have ne' : (1 - 2 * u * v : ℝ) ≠ 0 := by exact_mod_cast ne
    exact irrational_sqrt_two ⟨(u ^ 2 + 2 * v ^ 2 - 1) / (1 - 2 * u * v), by
      push_cast; rw [div_eq_iff ne', h1, mul_comm]⟩
  have h2 : (1 - 2 * u * v : ℝ) = 0 := by exact_mod_cast h2
  have h3 : ((u : ℝ) - v * √2) ^ 2 = 1 - √2 := by
    rw [h2, zero_mul] at h1
    linear_combination h1 + √2 * h2 + (v : ℝ) ^ 2 * sq2
  linarith [sq_nonneg ((u : ℝ) - v * √2), one_lt_sqrt2]

/-- `ℚ(z)` has degree 4. -/
theorem degree_z : finrank ℚ ℚ⟮z⟯ = 4 := by
  have le : ℚ⟮√2⟯ ≤ ℚ⟮z⟯ := by
    rw [adjoin_simple_le_iff, show √2 = z ^ 2 - 1 by rw [z_sq]; ring]
    exact sub_mem (pow_mem (mem_adjoin_simple_self ℚ z) 2) (one_mem _)
  have e : (ℚ⟮√2⟯⟮z⟯).restrictScalars ℚ = ℚ⟮z⟯ := by
    rw [restrictScalars_adjoin_eq_sup, sup_eq_right.mpr le]
  have h2 : finrank ℚ⟮√2⟯ ℚ⟮√2⟯⟮z⟯ = 2 := by
    refine quadratic ?_ fresh
    rw [z_sq]
    exact add_mem (one_mem _) (mem_adjoin_simple_self ℚ _)
  rw [← e]
  change finrank ℚ ℚ⟮√2⟯⟮z⟯ = 4
  rw [← finrank_mul_finrank ℚ ℚ⟮√2⟯ ℚ⟮√2⟯⟮z⟯, h2, squareOrder.2.2]

/-- `X⁴ - 2X² - 1` is the minimal polynomial. -/
theorem minpoly_z : minpoly ℚ z = X ^ 4 - 2 * X ^ 2 - 1 := by
  have mon : (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]).Monic := by monicity!
  have root : aeval z (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]) = 0 := by
    simpa only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat] using z_root
  have hi : IsIntegral ℚ z := ⟨_, mon, root⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) mon (minpoly.dvd ℚ z root) ?_).symm
  rw [← adjoin.finrank hi, degree_z]
  compute_degree!

/-- The four roots are `±z` and `±i/z`. -/
theorem roots (w : ℂ) : w ∈ (minpoly ℚ z).rootSet ℂ ↔
    w = z ∨ w = -z ∨ w = Complex.I / z ∨ w = -(Complex.I / z) := by
  have hz : (z : ℂ) ≠ 0 := by exact_mod_cast z_pos.ne'
  have hr : (z : ℂ) ^ 4 - 2 * z ^ 2 - 1 = 0 := by exact_mod_cast z_root
  have ne : minpoly ℚ z ≠ 0 := by
    rw [minpoly_z]; exact Monic.ne_zero (by monicity!)
  rw [mem_rootSet, and_iff_right ne, minpoly_z]
  have e : aeval w (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]) =
      (w - z) * (w + z) * ((w - Complex.I / z) * (w + Complex.I / z)) := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    field_simp
    linear_combination w ^ 2 * hr + (w ^ 2 - z ^ 2) * Complex.I_sq
  rw [e]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- The field `N` of all roots is `ℚ(z, i)`. -/
theorem field_N : adjoin ℚ ((minpoly ℚ z).rootSet ℂ) = adjoin ℚ {(z : ℂ), Complex.I} := by
  have hz : (z : ℂ) ≠ 0 := by exact_mod_cast z_pos.ne'
  apply le_antisymm <;> rw [adjoin_le_iff]
  · have h1 : (z : ℂ) ∈ adjoin ℚ {(z : ℂ), Complex.I} := subset_adjoin ℚ _ (by simp)
    have h2 : Complex.I ∈ adjoin ℚ {(z : ℂ), Complex.I} := subset_adjoin ℚ _ (by simp)
    intro w hw
    rcases (roots w).mp hw with rfl | rfl | rfl | rfl
    exacts [h1, neg_mem h1, div_mem h2 h1, neg_mem (div_mem h2 h1)]
  · have h1 : (z : ℂ) ∈ adjoin ℚ ((minpoly ℚ z).rootSet ℂ) :=
      subset_adjoin ℚ _ ((roots _).mpr (.inl rfl))
    have h2 : Complex.I / z ∈ adjoin ℚ ((minpoly ℚ z).rootSet ℂ) :=
      subset_adjoin ℚ _ ((roots _).mpr (.inr (.inr (.inl rfl))))
    rintro w (rfl | rfl)
    · exact h1
    · rw [← div_mul_cancel₀ Complex.I hz]
      exact mul_mem h2 h1

/-- The field `ℚ(z)` inside `ℂ` is real. -/
theorem real {w : ℂ} (hw : w ∈ ℚ⟮(z : ℂ)⟯) : w.im = 0 := by
  obtain ⟨x, rfl⟩ := (adjoin_simple_le_iff.mpr ⟨z, rfl⟩ : ℚ⟮(z : ℂ)⟯ ≤ toC.fieldRange) hw
  exact Complex.ofReal_im x

theorem map_z : ℚ⟮z⟯.map toC = ℚ⟮(z : ℂ)⟯ := by rw [adjoin_map, Set.image_singleton]; rfl

/-- `i` has degree 2 over the real field `ℚ(z)`, so `N` has degree 8. -/
theorem degree_N : finrank ℚ (adjoin ℚ {(z : ℂ), Complex.I}) = 8 := by
  let F := ℚ⟮(z : ℂ)⟯
  have h4 : finrank ℚ F = 4 := by
    rw [← degree_z, (ℚ⟮z⟯.equivMap toC).toLinearEquiv.finrank_eq, map_z]
  have hI : Complex.I ∉ F := fun h => by simpa using real h
  have mon : (X ^ 2 + 1 : F[X]).Monic := by monicity!
  have root : aeval Complex.I (X ^ 2 + 1 : F[X]) = 0 := by simp
  have hi : IsIntegral F Complex.I := ⟨_, mon, root⟩
  have h2 : finrank F F⟮Complex.I⟯ = 2 := by
    rw [adjoin.finrank hi]
    apply le_antisymm
    · refine (natDegree_le_of_dvd (minpoly.dvd F _ root) mon.ne_zero).trans ?_
      compute_degree
    · refine (minpoly.two_le_natDegree_iff hi).mpr ?_
      rintro ⟨y, hy⟩
      exact hI (hy ▸ y.2)
  have e : (F⟮Complex.I⟯).restrictScalars ℚ = adjoin ℚ {(z : ℂ), Complex.I} := by
    rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union]
  rw [← e]
  change finrank ℚ F⟮Complex.I⟯ = 8
  rw [← finrank_mul_finrank ℚ F F⟮Complex.I⟯, h2, h4]

/-- `ℚ(z)` does not contain the root `i/z`, so it is not Galois over `ℚ`. -/
theorem not_galois : ¬ IsGalois ℚ ℚ⟮z⟯ := by
  intro h
  have : IsGalois ℚ ℚ⟮(z : ℂ)⟯ := by
    rw [← map_z]; exact IsGalois.of_algEquiv (ℚ⟮z⟯.equivMap toC)
  have h1 := rootField_le z ℚ⟮(z : ℂ)⟯ (mem_adjoin_simple_self ℚ _)
    (subset_adjoin ℚ _ ((roots _).mpr (.inr (.inr (.inl rfl)))))
  have h2 := real h1
  rw [Complex.div_ofReal_im, Complex.I_im] at h2
  exact (one_div_pos.mpr z_pos).ne' h2

/-- `x.fld.reach.two-quartics.solution`. (a) The equation `x⁴ - 4x - 1 = 0` has exactly the two real
solutions `(√2 ± √(4√2 - 2))/2`, and both can be constructed. The equation `x⁴ - 4x + 1 = 0` has exactly
two real solutions, and neither can be constructed. (b) For `z = √(1 + √2)` the minimal polynomial is
`X⁴ - 2X² - 1`, the field `N` of all its roots is `ℚ(z, i)`, of degree 8, and `ℚ(z)`, of degree 4, is
not Galois over `ℚ`. -/
theorem two_quartics :
    ((∀ x : ℝ, x ^ 4 - 4 * x - 1 = 0 ↔
        x = (√2 + √(4 * √2 - 2)) / 2 ∨ x = (√2 - √(4 * √2 - 2)) / 2) ∧
      (√2 + √(4 * √2 - 2)) / 2 ≠ (√2 - √(4 * √2 - 2)) / 2 ∧
      (∀ x : ℝ, x ^ 4 - 4 * x - 1 = 0 → Marked (.point x 0)) ∧
      (∃ u v : ℝ, u ≠ v ∧ ∀ x : ℝ, x ^ 4 - 4 * x + 1 = 0 ↔ x = u ∨ x = v) ∧
      ∀ x : ℝ, x ^ 4 - 4 * x + 1 = 0 → ¬ Marked (.point x 0)) ∧
    (let z : ℝ := √(1 + √2);
      minpoly ℚ z = X ^ 4 - 2 * X ^ 2 - 1 ∧
      adjoin ℚ ((minpoly ℚ z).rootSet ℂ) = adjoin ℚ {(z : ℂ), Complex.I} ∧
      finrank ℚ (adjoin ℚ ((minpoly ℚ z).rootSet ℂ)) = 8 ∧
      finrank ℚ ℚ⟮z⟯ = 4 ∧ ¬ IsGalois ℚ ℚ⟮z⟯) := by
  refine ⟨⟨first_solutions, ?_, fun _ => first_constructible, second_two,
    fun _ => second_not_constructible⟩, minpoly_z, field_N, ?_, degree_z, not_galois⟩
  · have : 0 < √(4 * √2 - 2) := Real.sqrt_pos.mpr (by linarith [one_lt_sqrt2])
    intro h
    linarith
  · exact field_N ▸ degree_N

end

end Arche.Lessons.Next.N3Reach.TwoQuartics
