import Arche.Lessons.Next.N3Layers.Shared

/-!
# Two cube roots of 2 add up to the third, with a sign

Certifies `fld.layers.false-sum.witness`.
-/

namespace Arche.Lessons.Next.N3Layers.FalseSum

open Polynomial IntermediateField Module Shared

/-- `β = ωα`. -/
noncomputable def β : ℂ := ω * α

/-- `ℚ(α, β) = ℚ(α, ω)`. -/
theorem same_field : ℚ⟮α, β⟯ = ℚ⟮α, ω⟯ := by
  apply le_antisymm <;> rw [adjoin_le_iff]
  · have ha : α ∈ ℚ⟮α, ω⟯ := subset_adjoin _ _ (by simp)
    have hw : ω ∈ ℚ⟮α, ω⟯ := subset_adjoin _ _ (by simp)
    rintro x (rfl | rfl)
    exacts [ha, mul_mem hw ha]
  · have ha : α ∈ ℚ⟮α, β⟯ := subset_adjoin _ _ (by simp)
    have hb : β ∈ ℚ⟮α, β⟯ := subset_adjoin _ _ (by simp)
    rintro x (rfl | rfl)
    · exact ha
    · have := div_mem hb ha
      rwa [β, mul_div_cancel_right₀ _ α_ne] at this

/-- `1 + ω + ω² = 0` gives `α + β = -ω²α`. -/
theorem sum : α + β = -(ω ^ 2 * α) := by
  rw [β]; linear_combination α * ω_eq

/-- A root of `X³ + 2`. -/
theorem sum_cube : (α + β) ^ 3 = -2 := by
  have h6 : ω ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, ω_cube, one_pow]
  rw [sum]
  linear_combination (-α ^ 3) * h6 - α_cube

/-- It has degree 3. -/
theorem sum_degree : minpoly ℚ (α + β) = X ^ 3 + C 2 ∧ finrank ℚ ℚ⟮α + β⟯ = 3 := by
  obtain ⟨hi, hd⟩ := cubic_degree (x := -(α + β)) (by linear_combination -sum_cube)
  have hd : finrank ℚ ℚ⟮α + β⟯ = 3 := by
    have e : ℚ⟮α + β⟯ = ℚ⟮-(α + β)⟯ := by
      apply le_antisymm <;> rw [adjoin_simple_le_iff]
      · exact neg_mem_iff.mp (mem_adjoin_simple_self ℚ _)
      · exact neg_mem (mem_adjoin_simple_self ℚ _)
    rw [e, hd]
  have hi : IsIntegral ℚ (α + β) := by simpa using hi.neg
  refine ⟨?_, hd⟩
  rw [adjoin.finrank hi] at hd
  have monic : (X ^ 3 + C 2 : ℚ[X]).Monic := monic_X_pow_add_C 2 three_ne_zero
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) monic
    (minpoly.dvd ℚ _ ?_) ?_).symm
  · simp [sum_cube]
  · rw [hd, natDegree_X_pow_add_C]

/-! ### The difference -/

/-- `X⁶ + 108` is irreducible, as in `fld.adjoin.eg-six-and-three`: with `s = 2ω + 1`, `s² = -3`, the
number `a = αs` is a root, and `ℚ(a)` contains `s` and `α`. -/
theorem sextic : Irreducible (X ^ 6 + C 108 : ℚ[X]) := by
  let s : ℂ := 2 * ω + 1
  have hs : s ^ 2 = -3 := by simp only [s]; linear_combination 4 * ω_eq
  let a : ℂ := α * s
  have a3 : a ^ 3 = -6 * s := by
    simp only [a]; linear_combination s ^ 3 * α_cube + 2 * s * hs
  have a4 : a ^ 4 = 18 * α := by
    simp only [a]
    linear_combination α * s ^ 4 * α_cube + 2 * α * (s ^ 2 - 3) * hs
  have a6 : a ^ 6 = -108 := by linear_combination (a ^ 3 - 6 * s) * a3 + 36 * hs
  have ma : a ∈ ℚ⟮a⟯ := mem_adjoin_simple_self ℚ a
  have num (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : ℂ) ∈ ℚ⟮a⟯ := ofNat_mem _ k
  have ms : s ∈ ℚ⟮a⟯ := by
    have : s = a ^ 3 / (-6) := by rw [a3]; ring
    rw [this]
    exact div_mem (pow_mem ma 3) (neg_mem (num 6))
  have mα : α ∈ ℚ⟮a⟯ := by
    have : α = a ^ 4 / 18 := by rw [a4]; ring
    rw [this]
    exact div_mem (pow_mem ma 4) (num 18)
  have mω : ω ∈ ℚ⟮a⟯ := by
    have : ω = (s - 1) / 2 := by simp only [s]; ring
    rw [this]
    exact div_mem (sub_mem ms (one_mem _)) (num 2)
  have le : ℚ⟮α, ω⟯ ≤ ℚ⟮a⟯ := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    exacts [mα, mω]
  have monic : (X ^ 6 + C 108 : ℚ[X]).Monic := monic_X_pow_add_C 108 (by norm_num)
  have root : aeval a (X ^ 6 + C 108 : ℚ[X]) = 0 := by simp [a6]
  have hi : IsIntegral ℚ a := ⟨_, monic, by rwa [← aeval_def]⟩
  have := adjoin.finiteDimensional hi
  have six : 6 ≤ (minpoly ℚ a).natDegree := by
    rw [← adjoin.finrank hi, ← degree_six.2]
    exact finrank_le_of_le_right le
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) monic (minpoly.dvd ℚ _ root)
    (by rwa [natDegree_X_pow_add_C])]
  exact minpoly.irreducible hi

theorem powers : α - β = (1 - ω) * α ∧ (1 - ω) ^ 2 = -3 * ω ∧ (1 - ω) ^ 6 = -27 ∧
    (α - β) ^ 6 = -108 := by
  have h1 : α - β = (1 - ω) * α := by rw [β]; ring
  have h2 : (1 - ω) ^ 2 = -3 * ω := by linear_combination ω_eq
  have h6 : (1 - ω) ^ 6 = -27 := by
    rw [show 6 = 2 * 3 from rfl, pow_mul, h2]
    linear_combination -27 * ω_cube
  refine ⟨h1, h2, h6, ?_⟩
  rw [h1, mul_pow, h6]
  linear_combination -27 * (α ^ 3 + 2) * α_cube

/-- So `α - β` has degree 6, and it generates the field. -/
theorem difference : minpoly ℚ (α - β) = X ^ 6 + C 108 ∧ finrank ℚ ℚ⟮α - β⟯ = 6 ∧
    ℚ⟮α - β⟯ = ℚ⟮α, β⟯ := by
  have monic : (X ^ 6 + C 108 : ℚ[X]).Monic := monic_X_pow_add_C 108 (by norm_num)
  have root : aeval (α - β) (X ^ 6 + C 108 : ℚ[X]) = 0 := by simp [powers.2.2.2]
  have hm := (minpoly.eq_of_irreducible_of_monic sextic root monic).symm
  have hi : IsIntegral ℚ (α - β) := ⟨_, monic, by rwa [← aeval_def]⟩
  have hd : finrank ℚ ℚ⟮α - β⟯ = 6 := by rw [adjoin.finrank hi, hm, natDegree_X_pow_add_C]
  refine ⟨hm, hd, ?_⟩
  have le : ℚ⟮α - β⟯ ≤ ℚ⟮α, ω⟯ := by
    rw [← same_field, adjoin_simple_le_iff]
    exact sub_mem (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))
  rw [same_field]
  exact eq_of_le_of_finrank_eq le (hd.trans degree_six.2.symm)

/-- `fld.layers.false-sum.witness`. Here `α = ∛2`, `ω = e^{2πi/3}` and `β = ωα`. The sum does not
generate `ℚ(α, β)`, so the claim is false; the difference generates it. -/
theorem witness :
    (α = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ∧ ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      β = ω * α ∧ ℚ⟮α, β⟯ = ℚ⟮α, ω⟯ ∧ finrank ℚ ℚ⟮α, β⟯ = 6) ∧
    (1 + ω + ω ^ 2 = 0 ∧ α + β = -(ω ^ 2 * α) ∧ (α + β) ^ 3 + 2 = 0 ∧
      minpoly ℚ (α + β) = X ^ 3 + C 2 ∧ finrank ℚ ℚ⟮α + β⟯ = 3 ∧ ℚ⟮α, β⟯ ≠ ℚ⟮α + β⟯) ∧
    ¬ (∀ x y : ℂ, IsAlgebraic ℚ x → IsAlgebraic ℚ y → ℚ⟮x, y⟯ = ℚ⟮x + y⟯) ∧
    α - β = (1 - ω) * α ∧ (1 - ω) ^ 2 = -3 * ω ∧ (1 - ω) ^ 6 = -27 ∧ (α - β) ^ 6 = -108 ∧
    Irreducible (X ^ 6 + C 108 : ℚ[X]) ∧ finrank ℚ ℚ⟮α - β⟯ = 6 ∧ ℚ⟮α - β⟯ = ℚ⟮α, β⟯ := by
  have six : finrank ℚ ℚ⟮α, β⟯ = 6 := by rw [same_field, degree_six.2]
  have ne : ℚ⟮α, β⟯ ≠ ℚ⟮α + β⟯ := by
    intro h
    have := sum_degree.2
    rw [← h, six] at this
    omega
  have iα := (cubic_degree α_cube).1
  refine ⟨⟨α_def, ω_def, rfl, same_field, six⟩,
    ⟨by linear_combination ω_eq, sum, by linear_combination sum_cube, sum_degree.1, sum_degree.2,
      ne⟩,
    fun h => ne (h α β iα.isAlgebraic (ω_integral.mul iα).isAlgebraic),
    powers.1, powers.2.1, powers.2.2.1, powers.2.2.2, sextic, difference.2.1, difference.2.2⟩

end Arche.Lessons.Next.N3Layers.FalseSum
