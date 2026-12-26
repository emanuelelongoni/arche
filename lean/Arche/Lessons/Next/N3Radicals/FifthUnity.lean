import Arche.Lessons.Next.N3Radicals.SharedA

/-!
# Fifth roots of 1 from a fourth root

Certifies `x.fld.radical.fifth-unity.solution`. The fields are subfields of `ℂ`. The problem allows the
use of the automorphism `σ` with `σ(ζ) = ζ²`; its existence is proved here too.
-/

namespace Arche.Lessons.Next.N3Radicals.FifthUnity

open Polynomial IntermediateField Module SharedA
open Complex (I I_sq)

noncomputable section

/-- `ζ = e^(2πi/5)`. -/
def ζ : ℂ := Complex.exp (2 * Real.pi * I / 5)

/-- The base `K = ℚ(i)`. -/
abbrev K : IntermediateField ℚ ℂ := ℚ⟮I⟯

/-- `u = ζ + iζ² - ζ⁴ - iζ³`. -/
def u : ℂ := ζ + I * ζ ^ 2 - ζ ^ 4 - I * ζ ^ 3

theorem prim : IsPrimitiveRoot ζ 5 := by
  have := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  simpa only [Nat.cast_ofNat, ζ] using this

theorem z5 : ζ ^ 5 = 1 := prim.pow_eq_one

theorem zsum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (prim.ne_one (by norm_num))
  apply mul_left_cancel₀ ne
  linear_combination z5

/-! ### The automorphism that the problem gives -/

/-- `x⁴ + x³ + x² + x + 1`. -/
def quartic : K[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem quartic_monic : quartic.Monic := by unfold quartic; monicity!

theorem quartic_degree : quartic.natDegree = 4 := by unfold quartic; compute_degree!

theorem quartic_root {y : ℂ} (h : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0) : aeval y quartic = 0 := by
  simpa [quartic] using h

/-- `L` has at most the degree 4 over `K`. -/
theorem degree_le : finrank K K⟮ζ⟯ ≤ 4 :=
  (finrank_le quartic_monic (quartic_root zsum)).trans quartic_degree.le

/-- `i` and `ζ` give a primitive root of unity of order 20, so the degree is 4. -/
theorem four_le : 4 ≤ finrank K K⟮ζ⟯ := by
  let ξ : ℂ := Complex.exp (2 * Real.pi * I / 20)
  have hξ : IsPrimitiveRoot ξ 20 := by
    have := Complex.isPrimitiveRoot_exp 20 (by norm_num)
    simpa only [Nat.cast_ofNat] using this
  have e5 : ξ ^ 5 = I := by
    refine (Complex.exp_natCast_mul 5 _).symm.trans (Eq.trans ?_ Complex.exp_pi_div_two_mul_I)
    congr 1; push_cast; ring
  have e4 : ξ ^ 4 = ζ := by
    rw [ζ, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have e : ξ = I * ζ⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (prim.ne_zero (by norm_num)), ← e4, ← e5]; ring
  have mI : I ∈ K⟮ζ⟯ := K⟮ζ⟯.algebraMap_mem (AdjoinSimple.gen ℚ I)
  have mem : ξ ∈ K⟮ζ⟯ := by rw [e]; exact mul_mem mI (inv_mem (mem_adjoin_simple_self K ζ))
  have dvd := dvd_degrees K ℚ⟮ξ⟯ ζ (adjoin_simple_le_iff.mpr mem)
  have t : Nat.totient 20 = 8 := by decide
  rw [finrank_root hξ (by norm_num), t] at dvd
  have mon : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have rI : aeval I (X ^ 2 + 1 : ℚ[X]) = 0 := by simp
  have d2 : finrank ℚ K ≤ 2 := (finrank_le mon rI).trans (by compute_degree!)
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional ⟨_, mon, rI⟩
  have : FiniteDimensional K K⟮ζ⟯ :=
    adjoin.finiteDimensional ⟨_, quartic_monic, quartic_root zsum⟩
  have := Nat.le_of_dvd (Nat.mul_pos finrank_pos finrank_pos) dvd
  have := Nat.mul_le_mul_right (finrank K K⟮ζ⟯) d2
  omega

theorem automorphism :
    ∃ σ : K⟮ζ⟯ ≃ₐ[K] K⟮ζ⟯, (σ (AdjoinSimple.gen K ζ) : ℂ) = ζ ^ 2 := by
  refine exists_aut ⟨_, quartic_monic, quartic_root zsum⟩
    (pow_mem (mem_adjoin_simple_self K ζ) 2) ?_
  rw [SharedA.minpoly_eq quartic_monic (quartic_root zsum) (quartic_degree.le.trans four_le)]
  exact quartic_root (by linear_combination zsum + (ζ ^ 3 + ζ) * z5)

/-! ### The solution -/

theorem u_mem : u ∈ K⟮ζ⟯ := by
  have m := mem_adjoin_simple_self K ζ
  have mI : I ∈ K⟮ζ⟯ := K⟮ζ⟯.algebraMap_mem (AdjoinSimple.gen ℚ I)
  exact sub_mem (sub_mem (add_mem m (mul_mem mI (pow_mem m 2))) (pow_mem m 4))
    (mul_mem mI (pow_mem m 3))

/-- Step 1. Put `ζ²` for `ζ`. -/
theorem step1 (σ : K⟮ζ⟯ ≃ₐ[K] K⟮ζ⟯) (h : (σ (AdjoinSimple.gen K ζ) : ℂ) = ζ ^ 2) :
    (σ ⟨u, u_mem⟩ : ℂ) = -I * u := by
  let g := AdjoinSimple.gen K ζ
  let i : K⟮ζ⟯ := algebraMap K K⟮ζ⟯ (AdjoinSimple.gen ℚ I)
  have hi : σ i = i := σ.commutes _
  have hg : σ g = g ^ 2 := Subtype.ext h
  have e : (⟨u, u_mem⟩ : K⟮ζ⟯) = g + i * g ^ 2 - g ^ 4 - i * g ^ 3 := Subtype.ext rfl
  have s : σ ⟨u, u_mem⟩ = g ^ 2 + i * (g ^ 2) ^ 2 - (g ^ 2) ^ 4 - i * (g ^ 2) ^ 3 := by
    rw [e]; simp only [map_sub, map_add, map_mul, map_pow, hi, hg]
  rw [s]
  change ζ ^ 2 + I * (ζ ^ 2) ^ 2 - (ζ ^ 2) ^ 4 - I * (ζ ^ 2) ^ 3 = -I * u
  have reduce : ζ ^ 2 + I * (ζ ^ 2) ^ 2 - (ζ ^ 2) ^ 4 - I * (ζ ^ 2) ^ 3
      = ζ ^ 2 + I * ζ ^ 4 - ζ ^ 3 - I * ζ := by
    linear_combination (-ζ ^ 3 - I * ζ) * z5
  rw [reduce, u]
  linear_combination (ζ ^ 2 - ζ ^ 3) * I_sq

/-- `a = ζ - ζ⁴`. -/
def a : ℂ := ζ - ζ ^ 4

/-- `b = ζ² - ζ³`. -/
def b : ℂ := ζ ^ 2 - ζ ^ 3

/-- `g = ζ + ζ⁴ - ζ² - ζ³`. -/
def g : ℂ := ζ + ζ ^ 4 - ζ ^ 2 - ζ ^ 3

theorem u_ab : u = a + I * b := by unfold u a b; ring

theorem a_sq : a ^ 2 = ζ ^ 2 + ζ ^ 3 - 2 := by
  unfold a; linear_combination (ζ ^ 3 - 2) * z5

theorem b_sq : b ^ 2 = ζ + ζ ^ 4 - 2 := by
  unfold b; linear_combination (ζ - 2) * z5

theorem ab : a * b = -g := by
  unfold a b g; linear_combination (ζ ^ 2 - ζ) * z5

theorem g_sq : g ^ 2 = 5 := by
  have s : (ζ + ζ ^ 4) + (ζ ^ 2 + ζ ^ 3) = -1 := by linear_combination zsum
  have p : (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3) = -1 := by
    linear_combination zsum + (ζ + ζ ^ 2) * z5
  have : g ^ 2 = ((ζ + ζ ^ 4) + (ζ ^ 2 + ζ ^ 3)) ^ 2
      - 4 * ((ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3)) := by unfold g; ring
  rw [this, s, p]; norm_num

/-- Step 2. -/
theorem step2 : u ^ 4 = -15 + 20 * I := by
  have d : a ^ 2 - b ^ 2 = -g := by rw [a_sq, b_sq, g]; ring
  have s : u ^ 2 = -(1 + 2 * I) * g := by
    rw [u_ab]; linear_combination d + 2 * I * ab + b ^ 2 * I_sq
  have : u ^ 4 = (1 + 2 * I) ^ 2 * g ^ 2 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, s]; ring
  rw [this, g_sq]; linear_combination 20 * I_sq

theorem u_ne : u ≠ 0 := fun h => by
  have := congrArg Complex.re step2
  rw [h] at this; norm_num at this

/-- Step 3. The images of `u` under the powers of `σ` are four different roots of the minimal
polynomial of `u`. -/
theorem step3 : K⟮u⟯ = K⟮ζ⟯ := by
  obtain ⟨σ, hσ⟩ := automorphism
  have h1 := step1 σ hσ
  have fin : FiniteDimensional K K⟮ζ⟯ :=
    adjoin.finiteDimensional ⟨_, quartic_monic, quartic_root zsum⟩
  let υ : K⟮ζ⟯ := ⟨u, u_mem⟩
  let i : K⟮ζ⟯ := algebraMap K K⟮ζ⟯ (AdjoinSimple.gen ℚ I)
  have hi : i ^ 2 = -1 := Subtype.ext I_sq
  have hυ : σ υ = -i * υ := Subtype.ext h1
  have pow (k : ℕ) : (σ ^ k) υ = (-i) ^ k * υ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ci : σ (-i) = -i := by rw [map_neg]; exact congrArg _ (σ.commutes _)
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, ci, hυ]; ring
  have υ0 : υ ≠ 0 := fun h => u_ne (congrArg Subtype.val h)
  have pi : IsPrimitiveRoot (-i) 4 := by
    have n1 : (-1 : K⟮ζ⟯) ≠ 1 := by norm_num
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by linear_combination (i ^ 2 - 1) * hi) ?_
    intro l h0 h4 h
    interval_cases l
    · exact n1 (by linear_combination -hi - (i - 1) * h)
    · exact n1 (by linear_combination h - hi)
    · exact n1 (by linear_combination (i + 1) * (h + i * hi) - hi)
  have int : IsIntegral K υ := IsIntegral.of_finite K υ
  let s : Finset K⟮ζ⟯ := Finset.univ.image fun k : Fin 4 => (σ ^ (k : ℕ)) υ
  have card : s.card = 4 := by
    rw [Finset.card_image_of_injective _, Finset.card_fin]
    intro c d h
    simp only [pow] at h
    exact Fin.ext (pi.pow_inj c.2 d.2 (mul_right_cancel₀ υ0 h))
  have le : 4 ≤ (minpoly K υ).natDegree := by
    rw [← card, ← natDegree_map (algebraMap K K⟮ζ⟯)]
    refine card_le_degree_of_subset_roots fun y hy => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    refine (mem_aroots).mpr ⟨minpoly.ne_zero int, ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have deg : 4 ≤ finrank K K⟮u⟯ := by
    have e : minpoly K υ = minpoly K u := IntermediateField.minpoly_eq υ
    have int' : IsIntegral K u := int.map K⟮ζ⟯.val
    rwa [adjoin.finrank int', ← e]
  exact eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr u_mem) (degree_le.trans deg)

/-- `g = 2 cos 72° - 2 cos 144° > 0`, so `g = √5`. -/
theorem g_sqrt : g = (√5 : ℝ) := by
  let r : ℝ := 2 * Real.cos (2 * Real.pi / 5) - 2 * Real.cos (4 * Real.pi / 5)
  have two (t : ℝ) : ((2 * Real.cos t : ℝ) : ℂ) = Complex.exp (t * I) + Complex.exp (-(t * I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have inv {y z : ℂ} (h : y * z = 1) : y⁻¹ = z := inv_eq_of_mul_eq_one_right h
  have e1 : Complex.exp ((2 * Real.pi / 5 : ℝ) * I) = ζ := by
    rw [ζ]; congr 1; push_cast; ring
  have e2 : Complex.exp ((4 * Real.pi / 5 : ℝ) * I) = ζ ^ 2 := by
    rw [ζ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hr : g = (r : ℂ) := by
    rw [Complex.ofReal_sub, two, two, Complex.exp_neg, Complex.exp_neg, e1, e2,
      inv (z := ζ ^ 4) (by linear_combination z5), inv (z := ζ ^ 3) (by linear_combination z5), g]
    ring
  have pos : 0 < r := by
    have h1 : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.cos (4 * Real.pi / 5) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simp only [r]; linarith
  have sq : r ^ 2 = 5 := by
    have := g_sq
    rw [hr] at this
    exact_mod_cast this
  rw [hr, ← sq, Real.sqrt_sq pos.le]

/-- Step 4. -/
theorem step4 : ζ = 1 / 4 * (-1 + (√5 : ℝ) + u - 5 / u) := by
  let u' := a - I * b
  have prod : u * u' = -5 := by
    have : u * u' = a ^ 2 + b ^ 2 := by
      simp only [u', u_ab]; linear_combination -b ^ 2 * I_sq
    rw [this, a_sq, b_sq]; linear_combination zsum
  have hu' : u' = -(5 / u) := by
    rw [← neg_div, eq_div_iff u_ne, mul_comm, prod]
  have sum : -1 + g + u + u' = 4 * ζ := by
    simp only [u', u_ab, g, a, b]; linear_combination -zsum
  rw [← g_sqrt]
  linear_combination -1 / 4 * sum + 1 / 4 * hu'

end

/-- `x.fld.radical.fifth-unity.solution`. The first part is the automorphism that the problem gives. -/
theorem main :
    (∃ σ : K⟮ζ⟯ ≃ₐ[K] K⟮ζ⟯, (σ (AdjoinSimple.gen K ζ) : ℂ) = ζ ^ 2) ∧
    -- (a)
    (∀ σ : K⟮ζ⟯ ≃ₐ[K] K⟮ζ⟯, (σ (AdjoinSimple.gen K ζ) : ℂ) = ζ ^ 2 →
      ∃ υ : K⟮ζ⟯, (υ : ℂ) = u ∧ (σ υ : ℂ) = -I * u) ∧
    -- (b)
    (u ^ 4 = -15 + 20 * I ∧ K⟮ζ⟯ = K⟮u⟯) ∧
    -- (c)
    ζ = 1 / 4 * (-1 + (√5 : ℝ) + u - 5 / u) :=
  ⟨automorphism, fun σ h => ⟨⟨u, u_mem⟩, rfl, step1 σ h⟩, ⟨step2, step3.symm⟩, step4⟩

end Arche.Lessons.Next.N3Radicals.FifthUnity
