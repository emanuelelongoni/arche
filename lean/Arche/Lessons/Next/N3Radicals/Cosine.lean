import Arche.Lessons.Galois.Cubics
import Arche.Lessons.Next.N3Radicals.SharedA

/-!
# A cyclic extension of degree 3 that is made by a cube root only if there are cube roots of 1

Certifies `fld.radical.eg-cosine`. All fields are subfields of `ℂ`; the angle of 40° is `2π/9`.
-/

namespace Arche.Lessons.Next.N3Radicals.Cosine

open Polynomial IntermediateField Module SharedA
open Arche.Lessons.Galois (Cubics.poly Cubics.degree3 Cubics.firstIrr Cubics.angles)
open Complex (I)

noncomputable section

/-- `x = 2 cos 40°`. -/
def x : ℂ := ((2 * Real.cos (2 * Real.pi / 9) : ℝ) : ℂ)

/-- `η = cos 40° + i sin 40°`. -/
def η : ℂ := (Real.cos (2 * Real.pi / 9) : ℝ) + (Real.sin (2 * Real.pi / 9) : ℝ) * I

/-- The polynomial `y³ - 3y + 1`. -/
def f : ℚ[X] := Cubics.poly (-3) 1

theorem f_eq : f = X ^ 3 - C 3 * X + 1 := by
  simp only [f, Cubics.poly, map_neg, map_one]; ring

theorem f_monic : f.Monic := by rw [f_eq]; monicity!

theorem f_root (y : ℂ) : aeval y f = 0 ↔ y ^ 3 - 3 * y + 1 = 0 := by
  rw [f_eq]; simp

theorem x_eq : x ^ 3 - 3 * x + 1 = 0 := by
  have := Cubics.angles.2 (2 * Real.pi / 9) (by simp)
  unfold x
  exact_mod_cast congrArg (Complex.ofReal) this

theorem x_minpoly : minpoly ℚ x = f :=
  (minpoly.eq_of_irreducible_of_monic Cubics.firstIrr ((f_root x).mpr x_eq) f_monic).symm

theorem x_integral : IsIntegral ℚ x := ⟨f, f_monic, (f_root x).mpr x_eq⟩

theorem x_degree : finrank ℚ ℚ⟮x⟯ = 3 := by
  rw [adjoin.finrank x_integral, x_minpoly]; exact Cubics.degree3 _ _

/-- The other two roots are `x² - 2` and `2 - x - x²`, so `L` is the splitting field. -/
theorem L_splitting : IsSplittingField ℚ ℚ⟮x⟯ f := by
  have e : IntermediateField.adjoin ℚ (f.rootSet ℂ) = ℚ⟮x⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro y hy
      have hy := (f_root y).mp (mem_rootSet.mp hy).2
      have mx := mem_adjoin_simple_self ℚ x
      have two : (2 : ℂ) ∈ ℚ⟮x⟯ := ofNat_mem _ 2
      have : (y - x) * ((y - (x ^ 2 - 2)) * (y - (2 - x - x ^ 2))) = 0 := by
        linear_combination hy + (-(x + 1) * y + x ^ 2 + x - 1) * x_eq
      rcases mul_eq_zero.mp this with h | h
      · rw [sub_eq_zero.mp h]; exact mx
      rcases mul_eq_zero.mp h with h | h <;> rw [sub_eq_zero.mp h]
      · exact sub_mem (pow_mem mx 2) two
      · exact sub_mem (sub_mem two mx) (pow_mem mx 2)
    · rw [adjoin_simple_le_iff]
      exact subset_adjoin _ _ (mem_rootSet.mpr ⟨f_monic.ne_zero, (f_root x).mpr x_eq⟩)
  rw [← e]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem L_galois : IsGalois ℚ ℚ⟮x⟯ :=
  have := L_splitting
  IsGalois.of_separable_splitting_field (p := f) Cubics.firstIrr.separable

/-- All elements of `L` are real. -/
theorem L_real {z : ℂ} (hz : z ∈ ℚ⟮x⟯) : z.im = 0 := by
  have : ℚ⟮x⟯ ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, rfl⟩
  obtain ⟨r, rfl⟩ := this hz
  exact Complex.ofReal_im r

/-! ### Not a cube root -/

theorem no_cube_root (a : ℂ) (ha : ℚ⟮a⟯ = ℚ⟮x⟯) (c : ℚ) : a ^ 3 ≠ c := by
  intro hc
  have deg : (X ^ 3 - C c : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C _
  -- `y³ - c` is the minimal polynomial of `a`.
  have min : minpoly ℚ a = X ^ 3 - C c := by
    refine SharedA.minpoly_eq (monic_X_pow_sub_C _ (by norm_num)) (by simp [hc]) ?_
    rw [ha, x_degree, deg]
  have ma : a ∈ ℚ⟮x⟯ := ha ▸ mem_adjoin_simple_self ℚ a
  -- All its roots lie in `L`.
  have := L_galois
  have spl : ((minpoly ℚ a).map (algebraMap ℚ ℚ⟮x⟯)).Splits := by
    have := (Normal.splits (F := ℚ) (K := ℚ⟮x⟯) inferInstance) ⟨a, ma⟩
    rwa [IntermediateField.minpoly_eq] at this
  have mem : ω * a ∈ ℚ⟮x⟯ := by
    refine (splits_iff_mem (IsAlgClosed.splits _)).mp spl _ (mem_rootSet.mpr ⟨?_, ?_⟩)
    · rw [min]; exact (monic_X_pow_sub_C _ (by norm_num)).ne_zero
    · rw [min]; simp [mul_pow, omega_cube, hc]
  -- But `ωa` is not real.
  have h1 := L_real ma
  have h2 := L_real mem
  rw [Complex.mul_im, h1, mul_zero, zero_add, omega_im] at h2
  have a0 : a = 0 := by
    apply Complex.ext _ h1
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  have : finrank ℚ ℚ⟮a⟯ = 1 := by rw [a0, adjoin_zero, IntermediateField.finrank_bot]
  rw [ha, x_degree] at this
  norm_num at this

/-! ### A cube root after all -/

/-- The base `K = ℚ(ω)`. -/
abbrev K : IntermediateField ℚ ℂ := ℚ⟮ω⟯

/-- `ω` as an element of `K`. -/
def ωK : K := AdjoinSimple.gen ℚ ω

theorem eta_exp : η = Complex.exp ((2 * Real.pi / 9 : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, η]

theorem eta_cube : η ^ 3 = ω := by
  rw [eta_exp, ← Complex.exp_natCast_mul]
  have e : ((3 : ℕ) : ℂ) * ((2 * Real.pi / 9 : ℝ) * I) = (Real.pi - Real.pi / 3 : ℝ) * I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, ω]
  push_cast; ring

theorem eta_ne : η ≠ 0 := by rw [eta_exp]; exact Complex.exp_ne_zero _

theorem x_eta : x = η + η⁻¹ := by
  rw [eta_exp, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, x]
  push_cast; ring

theorem mon : (X ^ 3 - C ωK : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)

theorem eta_root : aeval η (X ^ 3 - C ωK : K[X]) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, eta_cube]
  exact sub_self ω

theorem eta_degree_le : finrank K K⟮η⟯ ≤ 3 :=
  (finrank_le mon eta_root).trans (natDegree_X_pow_sub_C _).le

/-- `ℚ(x)` has the degree 3 and `K` the degree 2, so 3 divides the degree of `K(x)` over `K`. -/
theorem three_dvd : 3 ∣ finrank K K⟮x⟯ := by
  have d2 : finrank ℚ K = 2 := finrank_root omega_prim (by norm_num)
  have dvd := dvd_degrees K ℚ⟮x⟯ x (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K x))
  rw [x_degree, d2] at dvd
  exact (Nat.Coprime.dvd_mul_left (by norm_num)).mp dvd

theorem x_mem : x ∈ K⟮η⟯ := by
  have m := mem_adjoin_simple_self K η
  rw [x_eta]; exact add_mem m (inv_mem m)

theorem same : finrank K K⟮x⟯ = 3 ∧ K⟮x⟯ = K⟮η⟯ := by
  have : FiniteDimensional K K⟮η⟯ := adjoin.finiteDimensional ⟨_, mon, eta_root⟩
  have le : K⟮x⟯ ≤ K⟮η⟯ := adjoin_simple_le_iff.mpr x_mem
  have h1 : finrank K K⟮x⟯ ≤ finrank K K⟮η⟯ := finrank_le_of_le_right le
  have pos : 0 < finrank K K⟮x⟯ :=
    have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional x_integral.tower_top
    finrank_pos
  have h3 := Nat.le_of_dvd pos three_dvd
  have h2 := eta_degree_le
  exact ⟨by omega, eq_of_le_of_finrank_le le (by omega)⟩

/-! ### How one finds it -/

theorem automorphism : ∃ σ : K⟮η⟯ ≃ₐ[K] K⟮η⟯, (σ (AdjoinSimple.gen K η) : ℂ) = ω * η := by
  have m := mem_adjoin_simple_self K η
  have mω : ω ∈ K⟮η⟯ := K⟮η⟯.algebraMap_mem ωK
  refine exists_aut ⟨_, mon, eta_root⟩ (mul_mem mω m) ?_
  rw [SharedA.minpoly_eq mon eta_root (by rw [← same.2, same.1]; exact (natDegree_X_pow_sub_C _).le)]
  rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, omega_cube, one_mul, eta_cube]
  exact sub_self ω

theorem images (σ : K⟮η⟯ ≃ₐ[K] K⟮η⟯) (h : (σ (AdjoinSimple.gen K η) : ℂ) = ω * η) (ξ : K⟮η⟯)
    (hξ : (ξ : ℂ) = x) :
    (σ ξ : ℂ) = ω * η + ω ^ 2 * η⁻¹ ∧ (σ (σ ξ) : ℂ) = ω ^ 2 * η + ω * η⁻¹ := by
  let g := AdjoinSimple.gen K η
  let w : K⟮η⟯ := algebraMap K K⟮η⟯ ωK
  have hw : (w : ℂ) = ω := rfl
  have hσw : σ w = w := σ.commutes ωK
  have hσg : σ g = w * g := Subtype.ext h
  have e : ξ = g + g⁻¹ := Subtype.ext (by rw [hξ, x_eta]; rfl)
  have w3 := omega_cube
  have iw : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination w3)
  have h1 : σ ξ = w * g + (w * g)⁻¹ := by rw [e, map_add, map_inv₀, hσg]
  have h2 : σ (σ ξ) = w * (w * g) + (w * (w * g))⁻¹ := by
    rw [h1, map_add, map_inv₀, map_mul, hσw, hσg]
  constructor
  · rw [h1]
    change ω * η + (ω * η)⁻¹ = _
    rw [mul_inv, iw]
  · rw [h2]
    change ω * (ω * η) + (ω * (ω * η))⁻¹ = _
    rw [mul_inv, mul_inv, iw]
    linear_combination ω * η⁻¹ * w3

end

/-- `fld.radical.eg-cosine`. The field `K(η)` is written as a field between `K` and `ℂ`, and `ξ` is
the number `x` as an element of it. -/
theorem main :
    -- the extension `L = ℚ(x)`
    (x ^ 3 - 3 * x + 1 = 0 ∧ IsGalois ℚ ℚ⟮x⟯ ∧ Nat.card (ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮x⟯) = 3 ∧
      IsCyclic (ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮x⟯) ∧ ∀ z ∈ ℚ⟮x⟯, z.im = 0) ∧
    -- not a cube root
    (¬ ∃ a : ℂ, ℚ⟮a⟯ = ℚ⟮x⟯ ∧ ∃ c : ℚ, a ^ 3 = c) ∧
    -- a cube root after all
    (η ^ 3 = ω ∧ x = η + η⁻¹ ∧ finrank K K⟮x⟯ = 3 ∧ K⟮x⟯ = K⟮η⟯) ∧
    -- how one finds it
    (∃ σ : K⟮η⟯ ≃ₐ[K] K⟮η⟯, (σ (AdjoinSimple.gen K η) : ℂ) = ω * η) ∧
    (∀ σ : K⟮η⟯ ≃ₐ[K] K⟮η⟯, (σ (AdjoinSimple.gen K η) : ℂ) = ω * η →
      ∃ ξ : K⟮η⟯, (ξ : ℂ) = x ∧ (σ ξ : ℂ) = ω * η + ω ^ 2 * η⁻¹ ∧
        (σ (σ ξ) : ℂ) = ω ^ 2 * η + ω * η⁻¹ ∧ x + ω ^ 2 * σ ξ + ω * σ (σ ξ) = 3 * η ∧
        (X ^ 3 - C 3 * X + 1 : ℂ[X]) = (X - C x) * (X - C (σ ξ : ℂ)) * (X - C (σ (σ ξ) : ℂ))) := by
  have card : Nat.card (ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮x⟯) = 3 := by
    have := L_galois
    have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional x_integral
    rw [IsGalois.card_aut_eq_finrank, x_degree]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨⟨x_eq, L_galois, card, isCyclic_of_prime_card card, fun z => L_real⟩,
    fun ⟨a, ha, c, hc⟩ => no_cube_root a ha c hc, ⟨eta_cube, x_eta, same⟩, automorphism, ?_⟩
  intro σ h
  obtain ⟨h1, h2⟩ := images σ h ⟨x, x_mem⟩ rfl
  have w1 := omega_eq
  have w3 := omega_cube
  have n1 : η * η⁻¹ = 1 := mul_inv_cancel₀ eta_ne
  have n3 : η ^ 3 = ω := eta_cube
  have i3 : η⁻¹ ^ 3 = ω ^ 2 := by
    have : ω * η⁻¹ ^ 3 = 1 := by rw [← n3, ← mul_pow, n1, one_pow]
    linear_combination ω ^ 2 * this - η⁻¹ ^ 3 * w3
  refine ⟨⟨x, x_mem⟩, rfl, h1, h2, ?_, ?_⟩
  · rw [h1, h2, x_eta]
    linear_combination (2 * η + ω * η⁻¹) * w3 + η⁻¹ * w1
  · rw [h1, h2, x_eta]
    have e1 : (η + η⁻¹) + (ω * η + ω ^ 2 * η⁻¹) + (ω ^ 2 * η + ω * η⁻¹) = 0 := by
      linear_combination (η + η⁻¹) * w1
    generalize η⁻¹ = θ at *
    have e2 : (η + θ) * (ω * η + ω ^ 2 * θ) + (η + θ) * (ω ^ 2 * η + ω * θ)
        + (ω * η + ω ^ 2 * θ) * (ω ^ 2 * η + ω * θ) = -3 := by
      linear_combination (η ^ 2 + θ ^ 2 + 3 * η * θ) * w1 + (η ^ 2 + θ ^ 2 + ω * η * θ) * w3
        - 3 * n1
    have e3 : (η + θ) * (ω * η + ω ^ 2 * θ) * (ω ^ 2 * η + ω * θ) = -1 := by
      linear_combination n3 + i3 + w1 + (η ^ 3 + θ ^ 3) * w3
        + η * θ * (η + θ) * ω ^ 2 * w1
    have p (a b c : ℂ) : (X - C a) * (X - C b) * (X - C c) = X ^ 3 - C (a + b + c) * X ^ 2
        + C (a * b + a * c + b * c) * X - C (a * b * c) := by
      simp only [map_add, map_mul]; ring
    rw [p, e1, e2, e3]
    simp only [map_neg, map_zero, map_one]; ring

end Arche.Lessons.Next.N3Radicals.Cosine
