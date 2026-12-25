import Arche.Lessons.First.W8Whole.CubicFields

/-! An integral basis and the discriminant of the field of the cube root of ten. -/

namespace Arche.Lessons.First.W8Whole.CubeRootTen

open Finset TraceForm IntegralBasis Index CubicFields

variable {K : Type*} [Field K] [NumberField K] {θ : K}

/-- Step 1: the matrix of the multiplication by `a + bθ + cθ²` in the basis `1, θ, θ²`, and its
determinant, the norm. -/
theorem step1 (h : θ ^ 3 = 10) (B : Module.Basis (Fin 3) ℚ K) (hB : ∀ i, B i = θ ^ (i : ℕ))
    (a b c : ℚ) :
    Algebra.leftMulMatrix B ((a : K) + b * θ + c * θ ^ 2) =
      !![a, 10 * c, 10 * b; b, a, 10 * c; c, b, a] ∧
    Algebra.norm ℚ ((a : K) + b * θ + c * θ ^ 2) =
      a ^ 3 + 10 * b ^ 3 + 100 * c ^ 3 - 30 * a * b * c := by
  have hM : Algebra.leftMulMatrix B ((a : K) + b * θ + c * θ ^ 2) =
      !![a, 10 * c, 10 * b; b, a, 10 * c; c, b, a] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have : ((a : K) + b * θ + c * θ ^ 2) * B j =
        ∑ i, (!![a, 10 * c, 10 * b; b, a, 10 * c; c, b, a] : Matrix _ _ ℚ) i j • B i := by
      fin_cases j <;> simp [Fin.sum_univ_three, hB, Algebra.smul_def]
      · linear_combination (c : K) * h
      · linear_combination (b + c * θ : K) * h
    rw [this, B.repr_sum_self]
  refine ⟨hM, ?_⟩
  rw [Algebra.norm_eq_matrix_det B, hM, Matrix.det_fin_three]
  simp
  ring

/-- The powers of `θ` as a basis in the sense of Mathlib. -/
theorem exists_basis (hb : IsBasis (powers θ)) :
    ∃ B : Module.Basis (Fin 3) ℚ K, ∀ i, B i = θ ^ (i : ℕ) :=
  ⟨.mk hb.1 hb.2.ge, fun i => by simp [powers]⟩

/-- If `(a + bθ + cθ²)/p` is an algebraic integer, its norm is an integer, so `p³` divides
`a³ + 10b³ + 100c³ - 30abc`. -/
theorem cube_dvd (h : θ ^ 3 = 10) (hb : IsBasis (powers θ)) (hn : Module.finrank ℚ K = 3)
    {α : K} (hα : IsIntegral ℤ α) {p : ℕ} {y : Fin 3 → ℤ}
    (hy : (p : ℤ) • α = ∑ i, y i • powers θ i) :
    (p : ℤ) ^ 3 ∣ y 0 ^ 3 + 10 * y 1 ^ 3 + 100 * y 2 ^ 3 - 30 * y 0 * y 1 * y 2 := by
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have hN : (N : ℚ) = Algebra.norm ℚ α := hN
  obtain ⟨B, hB⟩ := exists_basis hb
  have h1 := (step1 h B hB (y 0) (y 1) (y 2)).2
  have h2 : ((y 0 : ℚ) : K) + (y 1 : ℚ) * θ + (y 2 : ℚ) * θ ^ 2 =
      algebraMap ℚ K p * α := by
    simp [Fin.sum_univ_three, powers] at hy
    simp [hy]
  rw [h2, map_mul, Algebra.norm_algebraMap, hn, ← hN] at h1
  exact ⟨N, by exact_mod_cast h1.symm⟩

/-- If `p` divides the index, Cauchy's theorem gives a whole number `(a + bθ + cθ²)/p` with integers
`a, b, c` not all divisible by `p`; the integers may be changed modulo `p`. -/
theorem exists_numerator (hi : ∀ i, IsIntegral ℤ (powers θ i)) (hf : missing θ ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpf : p ∣ missing θ) :
    ∃ x : Fin 3 → ℤ, (¬ ∀ i, (p : ℤ) ∣ x i) ∧ ∀ y : Fin 3 → ℤ, (∀ i, (p : ℤ) ∣ y i - x i) →
      ∃ α : K, IsIntegral ℤ α ∧ (p : ℤ) • α = ∑ i, y i • powers θ i := by
  obtain ⟨x, hx⟩ := exists_missing hi hf hp hpf
  refine ⟨x, fun h => ?_, fun y hy => ?_⟩
  · obtain ⟨α, -, out, hy⟩ := hx (fun _ => 0) fun i => by simpa using h i
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : α = 0 := by simpa [hp0, hp.ne_zero] using hy
    exact out (this ▸ zero_mem _)
  · obtain ⟨α, hα, -, h⟩ := hx y hy
    exact ⟨α, hα, h⟩

/-- Step 2: the prime `2` does not divide the index. -/
theorem step2 (h : θ ^ 3 = 10) (hb : IsBasis (powers θ)) (hn : Module.finrank ℚ K = 3)
    (hi : ∀ i, IsIntegral ℤ (powers θ i)) (hf : missing θ ≠ 0) : ¬ 2 ∣ missing θ := by
  intro h2
  obtain ⟨x, no, hx⟩ := exists_numerator hi hf Nat.prime_two h2
  -- the coefficients are brought to `0` or `1`
  obtain ⟨α, hα, hy⟩ := hx (fun i => x i % 2) fun i => by dsimp; omega
  have d := cube_dvd h hb hn hα hy
  have no : ¬ (x 0 % 2 = 0 ∧ x 1 % 2 = 0 ∧ x 2 % 2 = 0) := fun ⟨h0, h1, h2⟩ => no fun i => by
    fin_cases i <;> simp <;> omega
  -- the number is even only if `a = 0`
  have a0 : x 0 % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one (x 0) with a | a
    · exact a
    · exfalso
      simp only [a] at d
      have : (2 : ℤ) ∣ 1 ^ 3 + 10 * (x 1 % 2) ^ 3 + 100 * (x 2 % 2) ^ 3
        - 30 * 1 * (x 1 % 2) * (x 2 % 2) := (by norm_num : (2 : ℤ) ∣ ((2 : ℕ) : ℤ) ^ 3).trans d
      rcases Int.emod_two_eq_zero_or_one (x 1) with b | b <;>
        rcases Int.emod_two_eq_zero_or_one (x 2) with c | c <;>
        rw [b, c] at this <;> revert this <;> decide
  -- then it is `10`, `100` or `110`
  have : x 1 % 2 = 1 ∧ x 2 % 2 = 0 ∨ x 1 % 2 = 0 ∧ x 2 % 2 = 1 ∨ x 1 % 2 = 1 ∧ x 2 % 2 = 1 := by
    omega
  rcases this with ⟨b, c⟩ | ⟨b, c⟩ | ⟨b, c⟩ <;> simp only [a0, b, c] at d <;> norm_num at d

/-- Step 3: the prime `5` does not divide the index. -/
theorem step3 (h : θ ^ 3 = 10) (hb : IsBasis (powers θ)) (hn : Module.finrank ℚ K = 3)
    (hi : ∀ i, IsIntegral ℤ (powers θ i)) (hf : missing θ ≠ 0) : ¬ 5 ∣ missing θ := by
  intro h5
  obtain ⟨x, no, hx⟩ := exists_numerator hi hf Nat.prime_five h5
  obtain ⟨α, hα, hy⟩ := hx x fun i => by simp
  have d := cube_dvd h hb hn hα hy
  have p5 : Prime (5 : ℤ) := by norm_num
  push_cast at d no
  -- `5` divides `a³`
  have ha : (5 : ℤ) ∣ x 0 := by
    refine p5.dvd_of_dvd_pow (n := 3) ?_
    obtain ⟨k, hk⟩ := d
    exact ⟨25 * k - 2 * x 1 ^ 3 - 20 * x 2 ^ 3 + 6 * x 0 * x 1 * x 2, by linear_combination hk⟩
  obtain ⟨a, ha'⟩ := ha
  -- `25` divides `10 b³`
  have hb' : (5 : ℤ) ∣ x 1 := by
    refine p5.dvd_of_dvd_pow (n := 3) ?_
    obtain ⟨k, hk⟩ := d
    rw [ha'] at hk
    have : (25 : ℤ) ∣ 10 * x 1 ^ 3 :=
      ⟨5 * k - 5 * a ^ 3 - 4 * x 2 ^ 3 + 6 * a * x 1 * x 2, by linear_combination hk⟩
    omega
  obtain ⟨b, hb'⟩ := hb'
  -- `125` divides `100 c³`
  have hc : (5 : ℤ) ∣ x 2 := by
    refine p5.dvd_of_dvd_pow (n := 3) ?_
    obtain ⟨k, hk⟩ := d
    rw [ha', hb'] at hk
    have : (125 : ℤ) ∣ 100 * x 2 ^ 3 :=
      ⟨k - a ^ 3 - 10 * b ^ 3 + 6 * a * b * x 2, by linear_combination hk⟩
    omega
  refine no fun i => ?_
  fin_cases i
  · exact ⟨a, ha'⟩
  · exact ⟨b, hb'⟩
  · exact hc

/-- The list `1, θ, ω` with `ω = (1 + θ + θ²)/3`. -/
def list (θ : K) : Fin 3 → K := ![1, θ, (1 + θ + θ ^ 2) / 3]

/-- The list `1, θ, ω` is a basis of the field. -/
theorem list_basis (hn : Module.finrank ℚ K = 3) (hb : IsBasis (powers θ)) :
    IsBasis (list θ) := by
  refine (isBasis_iff hn _).mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
  have three : (3 : K) ≠ 0 := three_ne_zero
  have := Fintype.linearIndependent_iff.mp hb.1
    ![g 0 + g 2 / 3, g 1 + g 2 / 3, g 2 / 3] (by
      simp [Fin.sum_univ_three, powers, list, Algebra.smul_def] at hg ⊢
      linear_combination hg)
  have h0 := this 0
  have h1 := this 1
  have h2 := this 2
  simp at h0 h1 h2
  intro i
  fin_cases i
  · simpa [h2] using h0
  · simpa [h2] using h1
  · exact h2

/-- Step 4: the index is `3`, the group `M'` of the combinations of `1, θ, ω` is the ring of the
whole numbers, and the discriminant is `-300`. -/
theorem step4 (hn : Module.finrank ℚ K = 3) (hb : IsBasis (powers θ))
    (hi : ∀ i, IsIntegral ℤ (powers θ i)) (hω : IsIntegral ℤ ((1 + θ + θ ^ 2) / 3))
    (hd : disc (powers θ) = -2700) (f30 : missing θ ∣ 30) (f3 : 3 ∣ missing θ)
    (no2 : ¬ 2 ∣ missing θ) (no5 : ¬ 5 ∣ missing θ) :
    missing θ = 3 ∧ (combos (powers θ)).relIndex (combos (list θ)) = 3 ∧
      IsIntegralBasis (list θ) ∧ fieldDisc K = -300 := by
  have three : (3 : K) ≠ 0 := three_ne_zero
  have f : missing θ = 3 := by
    have := Nat.le_of_dvd (by norm_num) f30
    generalize missing θ = f at *
    interval_cases f <;> omega
  -- `M'` contains `M`, because `θ² = 3ω - 1 - θ`
  have le : combos (powers θ) ≤ combos (list θ) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨![x 0 - x 2, x 1 - x 2, 3 * x 2], ?_⟩
    change ∑ i, _ • list θ i = ∑ i, x i • powers θ i
    simp [Fin.sum_univ_three, powers, list]
    field_simp
    ring
  have le' : combos (list θ) ≤ wholes K := combos_le fun i => by
    fin_cases i
    · exact isIntegral_one
    · simpa [powers, list] using hi 1
    · exact hω
  -- `ω` is not in `M`
  have out : (1 + θ + θ ^ 2) / 3 ∉ combos (powers θ) := by
    rintro ⟨x, hx⟩
    have hx : ∑ i, x i • powers θ i = (1 + θ + θ ^ 2) / 3 := hx
    have : (fun i => 3 * x i) = fun _ => 1 := by
      refine coordinates_unique hb.1 ?_
      simp only [mul_smul, ← smul_sum, hx, one_smul]
      simp [Fin.sum_univ_three, powers]
      field_simp
    have := congrFun this 0
    omega
  -- so the index of `M` in `M'` is a divisor of `3` greater than `1`
  have mul : (combos (powers θ)).relIndex (combos (list θ)) *
      (combos (list θ)).relIndex (wholes K) = 3 := by
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _ le le']; exact f
  have ne : (combos (powers θ)).relIndex (combos (list θ)) ≠ 1 := fun h1 =>
    out (AddSubgroup.relIndex_eq_one.mp h1 ⟨![0, 0, 1], by
      simp [combine, Fin.sum_univ_three, list]⟩)
  have h3 : (combos (powers θ)).relIndex (combos (list θ)) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (Dvd.intro _ mul)).resolve_left ne
  have h1 : (combos (list θ)).relIndex (wholes K) = 1 := by rw [h3] at mul; omega
  refine ⟨f, h3, isIntegralBasis_of_eq (list_basis hn hb)
    (le_antisymm le' (AddSubgroup.relIndex_eq_one.mp h1)), ?_⟩
  -- the theorem on the index
  have hfd := (index hn hb hi).2.2.1
  rw [hd, show (combos (powers θ)).relIndex (wholes K) = 3 from f] at hfd
  have : (fieldDisc K : ℚ) = -300 := by push_cast at hfd; linarith
  exact_mod_cast this

/-- `x.nt.whole.cube-root-ten.solution`: for a cube root `θ` of ten and `K = ℚ(θ)` the list
`1, θ, (1 + θ + θ²)/3` is an integral basis, and the discriminant is `-300`. Before this the steps:
the matrix and the norm, and the index of the combinations of `1, θ, θ²`, which is not divisible by
`2` or `5` and is `3`. -/
theorem cube_root_ten {K : Type*} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 = 10) :
    (∃ B : Module.Basis (Fin 3) ℚ K, (∀ i, B i = θ ^ (i : ℕ)) ∧ ∀ a b c : ℚ,
      Algebra.leftMulMatrix B ((a : K) + b * θ + c * θ ^ 2) =
        !![a, 10 * c, 10 * b; b, a, 10 * c; c, b, a] ∧
      Algebra.norm ℚ ((a : K) + b * θ + c * θ ^ 2) =
        a ^ 3 + 10 * b ^ 3 + 100 * c ^ 3 - 30 * a * b * c) ∧
    (¬ 2 ∣ missing θ ∧ ¬ 5 ∣ missing θ ∧ missing θ = 3) ∧
    IsIntegralBasis ![1, θ, (1 + θ + θ ^ 2) / 3] ∧
    disc ![1, θ, (1 + θ + θ ^ 2) / 3] = -300 ∧ fieldDisc K = -300 := by
  -- what is cited from `nt.whole.eg-cubic-fields`
  obtain ⟨hb, hd, -, f30, ⟨hω, -⟩, f3, -⟩ := (cubic_fields hθ).2 h
  have hn : Module.finrank ℚ K = 3 := by
    obtain ⟨B, -⟩ := exists_basis hb
    simpa using Module.finrank_eq_card_basis B
  have hi : ∀ i, IsIntegral ℤ (powers θ i) := fun i =>
    IsIntegral.pow (.of_pow three_pos (by
      rw [h]; simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := 10))) _
  have hf : missing θ ≠ 0 := (index hn hb hi).2.1
  have no2 := step2 h hb hn hi hf
  have no5 := step3 h hb hn hi hf
  obtain ⟨f, -, basis, hD⟩ := step4 hn hb hi hω (by rw [hd]; norm_num) f30 f3 no2 no5
  obtain ⟨B, hB⟩ := exists_basis hb
  refine ⟨⟨B, hB, step1 h B hB⟩, ⟨no2, no5, f⟩, basis, ?_, hD⟩
  exact (disc_eq_fieldDisc hn basis).trans (by rw [hD]; norm_num)

/-- The field of the problem, inside the real numbers, is such a field. -/
theorem real_field : ∃ θ : ℝ, θ ^ 3 = 10 ∧ ∃ _ : NumberField (IntermediateField.adjoin ℚ {θ}),
    ∃ t : IntermediateField.adjoin ℚ {θ}, (t : ℝ) = θ ∧ t ^ 3 = 10 ∧
      IntermediateField.adjoin ℚ {t} = ⊤ := by
  have h : ((10 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨_, h, ?_⟩
  generalize (10 : ℝ) ^ ((1 : ℝ) / 3) = θ at h
  have hi : IsIntegral ℚ θ := .of_pow three_pos (by
    rw [h]; simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 10))
  let L := IntermediateField.adjoin ℚ {θ}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hi
  let t : L := IntermediateField.AdjoinSimple.gen ℚ θ
  have ht : (t : ℝ) = θ := IntermediateField.AdjoinSimple.coe_gen ℚ θ
  refine ⟨⟨⟩, t, ht, Subtype.ext (show (t : ℝ) ^ 3 = 10 by rw [ht, h]), ?_⟩
  apply IntermediateField.map_injective L.val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  change IntermediateField.adjoin ℚ {(t : ℝ)} = L
  rw [ht]

end Arche.Lessons.First.W8Whole.CubeRootTen
