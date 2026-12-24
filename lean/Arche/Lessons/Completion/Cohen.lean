import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Arche.Lessons.Completion.CoefficientField
import Arche.Lessons.Completion.MvSeries

/-!
# Cohen's structure theorem in characteristic zero
-/

namespace Arche.Lessons.Completion.Cohen

open IsLocalRing MvPowerSeries Finsupp CoefficientField MvSeries

variable {R : Type*} [CommRing R] {s : ℕ} {K : Subring R} {b : Fin s → R}

/-- The value of a polynomial over `K` at the elements `b₁, …, b_s`. -/
noncomputable def value (K : Subring R) (b : Fin s → R) : MvPolynomial (Fin s) K →+* R :=
  MvPolynomial.eval₂Hom K.subtype b

/-- A polynomial without terms of degree less than `n` has a value in `I ^ n`. -/
theorem value_mem {I : Ideal R} (hb : Ideal.span (Set.range b) = I) {n : ℕ}
    {p : MvPolynomial (Fin s) K} (hp : ∀ x, degree x < n → p.coeff x = 0) :
    value K b p ∈ I ^ n := by
  have h := Ideal.mem_map_of_mem (value K b) ((MvPolynomial.mem_pow_idealOfVars_iff' n p).mpr hp)
  rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp] at h
  convert h
  rw [← hb]
  congr 2
  ext i
  simp [value]

theorem coeff_component (d : ℕ) (F : MvPowerSeries (Fin s) K) (x : Fin s →₀ ℕ) :
    ((truncTotal (d + 1) F).coeff x : K) - (truncTotal d F).coeff x =
      if degree x = d then coeff x F else 0 := by
  rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs <;> first | omega | simp

/-- The part of degree `d` of a series, a homogeneous polynomial. -/
noncomputable def part (d : ℕ) (F : MvPowerSeries (Fin s) K) : MvPolynomial (Fin s) K :=
  truncTotal (d + 1) F - truncTotal d F

theorem coeff_part (d : ℕ) (F : MvPowerSeries (Fin s) K) (x : Fin s →₀ ℕ) :
    (part d F).coeff x = if degree x = d then coeff x F else 0 := by
  rw [part, AddMonoidAlgebra.coeff_sub_apply, coeff_component]

theorem sum_part (n : ℕ) (F : MvPowerSeries (Fin s) K) :
    ∑ d ∈ Finset.range n, part d F = truncTotal n F := by
  refine (Finset.sum_range_sub (fun d => truncTotal d F) n).trans (sub_eq_self.mpr ?_)
  ext x
  rw [coeff_truncTotal_eq_zero _ (Nat.zero_le _)]
  rfl

section Existence

variable {I : Ideal R} [IsAdicComplete I R]

theorem exists_value_sum (hb : Ideal.span (Set.range b) = I) (F : MvPowerSeries (Fin s) K) :
    ∃ L, ∀ n, L - ∑ d ∈ Finset.range n, value K b (part d F) ∈ I ^ n :=
  Limits.exists_sum _ fun d => value_mem hb fun x hx => by
    rw [coeff_part, ite_eq_right hx.ne]

/-- The sum `∑ F_d(b₁, …, b_s)`. -/
noncomputable def sumValue (hb : Ideal.span (Set.range b) = I) (F : MvPowerSeries (Fin s) K) : R :=
  (exists_value_sum hb F).choose

theorem sumValue_spec (hb : Ideal.span (Set.range b) = I) (F : MvPowerSeries (Fin s) K) (n : ℕ) :
    sumValue hb F - value K b (truncTotal n F) ∈ I ^ n := by
  have := (exists_value_sum hb F).choose_spec n
  rwa [← map_sum, sum_part] at this

/-- An element that is congruent to the partial values for every `n` is the sum. -/
theorem eq_sumValue (hb : Ideal.span (Set.range b) = I) {F : MvPowerSeries (Fin s) K} {y : R}
    (h : ∀ n, y - value K b (truncTotal n F) ∈ I ^ n) : sumValue hb F = y := by
  refine sub_eq_zero.mp (Limits.eq_zero (I := I) fun n => ?_)
  have := sub_mem (sumValue_spec hb F n) (h n)
  rwa [sub_sub_sub_cancel_right] at this

theorem sumValue_coe (hb : Ideal.span (Set.range b) = I) (p : MvPolynomial (Fin s) K) :
    sumValue hb (p : MvPowerSeries (Fin s) K) = value K b p := by
  refine eq_sumValue hb fun n => ?_
  rw [← map_sub]
  refine value_mem hb fun x hx => ?_
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_truncTotal _ hx, MvPolynomial.coeff_coe, sub_self]

/-- Step 1, existence: the homomorphism `Φ(F) = ∑ F_d(b₁, …, b_s)`. -/
noncomputable def Phi (hb : Ideal.span (Set.range b) = I) : MvPowerSeries (Fin s) K →+* R where
  toFun := sumValue hb
  map_zero' := by simpa using sumValue_coe hb 0
  map_one' := by simpa using sumValue_coe hb 1
  map_add' F G := eq_sumValue hb fun n => by
    rw [map_add, map_add]
    have := add_mem (sumValue_spec hb F n) (sumValue_spec hb G n)
    convert this using 1; ring
  map_mul' F G := eq_sumValue hb fun n => by
    -- modulo `I ^ n` only the parts of degree less than `n` matter
    have h1 : value K b (truncTotal n F * truncTotal n G - truncTotal n (F * G)) ∈ I ^ n :=
      value_mem hb fun x hx => by
        rw [AddMonoidAlgebra.coeff_sub_apply, coeff_truncTotal_mul_truncTotal_eq_coeff_mul _ _ hx,
          coeff_truncTotal _ hx, sub_self]
    have h2 := Ideal.mul_mem_right (sumValue hb G) _ (sumValue_spec hb F n)
    have h3 := Ideal.mul_mem_left _ (value K b (truncTotal n F)) (sumValue_spec hb G n)
    have := add_mem (add_mem h2 h3) h1
    rw [map_sub, map_mul] at this
    convert this using 1; ring

theorem Phi_coe (hb : Ideal.span (Set.range b) = I) (p : MvPolynomial (Fin s) K) :
    Phi hb (p : MvPowerSeries (Fin s) K) = value K b p := sumValue_coe hb p

/-- Step 1, uniqueness, for all ring homomorphisms. -/
theorem eq_Phi (hb : Ideal.span (Set.range b) = I) (Ψ : MvPowerSeries (Fin s) K →+* R)
    (hC : ∀ a : K, Ψ (C a) = a) (hX : ∀ i, Ψ (X i) = b i) : Ψ = Phi hb := by
  have hpoly : ∀ p : MvPolynomial (Fin s) K, Ψ (p : MvPowerSeries (Fin s) K) = value K b p := by
    intro p
    have : Ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom = value K b := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp [value, hC]
      · simp [value, hX]
    exact congrArg (fun φ : _ →+* R => φ p) this
  -- a series without terms of degree less than `n` is sent into `I ^ n`
  have hhigh : ∀ (n : ℕ) (F : MvPowerSeries (Fin s) K), (∀ x, degree x < n → coeff x F = 0) →
      Ψ F ∈ I ^ n := by
    intro n F hF
    have h := Ideal.mem_map_of_mem Ψ ((mem_vars_pow_iff n F).mpr hF)
    rw [Ideal.map_pow, vars, Ideal.map_span, ← Set.range_comp] at h
    rwa [show Ψ ∘ X = b from funext hX, hb] at h
  ext F
  symm
  refine eq_sumValue hb fun n => ?_
  rw [← hpoly, ← map_sub]
  refine hhigh n _ fun x hx => ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]

end Existence

section Surjective

variable [IsLocalRing R]

/-- Step 2, one step of the expansion: every element of `𝔪 ^ d` is the value of a homogeneous
polynomial of degree `d` over `K` plus an element of `𝔪 ^ (d + 1)`. -/
theorem exists_homogeneous (hK : IsCoefficientField K)
    (hb : Ideal.span (Set.range b) = maximalIdeal R) (d : ℕ) {y : R}
    (hy : y ∈ maximalIdeal R ^ d) :
    ∃ p : MvPolynomial (Fin s) K, (∀ x, degree x ≠ d → p.coeff x = 0) ∧
      y - value K b p ∈ maximalIdeal R ^ (d + 1) := by
  classical
  -- every element of `R` is an element of `K` plus an element of `𝔪`
  have hsplit : ∀ r : R, ∃ a : K, r - a ∈ maximalIdeal R := by
    intro r
    obtain ⟨a, ha⟩ := hK.2.2 (residue R r)
    exact ⟨a, by rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]; exact ha.symm⟩
  -- `𝔪 ^ d` is generated by the monomials of degree `d`
  have hgen : maximalIdeal R ^ d =
      Ideal.span ((fun x : Fin s →₀ ℕ => value K b (MvPolynomial.monomial x 1)) ''
        {x | degree x = d}) := by
    have h := congrArg (Ideal.map (value K b)) (MvPolynomial.pow_idealOfVars_eq_span
      (σ := Fin s) (R := K) d)
    rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, Ideal.map_span,
      ← Set.range_comp] at h
    rw [← hb]
    convert h using 2
    · congr 2; ext i; simp [value]
    · ext z; simp [Set.mem_image]
  rw [hgen] at hy
  refine Submodule.span_induction (p := fun y _ => ∃ p : MvPolynomial (Fin s) K,
    (∀ x, degree x ≠ d → p.coeff x = 0) ∧ y - value K b p ∈ maximalIdeal R ^ (d + 1))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨MvPolynomial.monomial x 1, fun z hz => ?_, by simp⟩
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    rintro rfl; exact hz hx
  · exact ⟨0, by simp, by simp⟩
  · rintro u v - - ⟨p, hp, h⟩ ⟨q, hq, h'⟩
    refine ⟨p + q, fun x hx => by
      rw [AddMonoidAlgebra.coeff_add, add_apply, hp x hx, hq x hx, add_zero], ?_⟩
    rw [map_add]
    convert add_mem h h' using 1; ring
  · rintro r u hu ⟨p, hp, h⟩
    obtain ⟨a, ha⟩ := hsplit r
    refine ⟨MvPolynomial.C a * p, fun x hx => by
      rw [MvPolynomial.coeff_C_mul, hp x hx, mul_zero], ?_⟩
    have hpm : value K b p ∈ maximalIdeal R ^ d := value_mem hb fun x hx => hp x hx.ne
    have h1 := Ideal.mul_mem_left _ r h
    have h2 := Ideal.mul_mem_mul ha hpm
    rw [← pow_succ'] at h2
    have hC : value K b (MvPolynomial.C a) = a := by simp [value]
    rw [map_mul, hC, smul_eq_mul]
    convert add_mem h1 h2 using 1; ring

/-- Step 2. The homomorphism `Φ` is surjective. -/
theorem Phi_surjective [IsAdicComplete (maximalIdeal R) R] (hK : IsCoefficientField K)
    (hb : Ideal.span (Set.range b) = maximalIdeal R) :
    Function.Surjective (Phi (K := K) hb) := by
  intro x
  choose! P hP hPm using fun d y (hy : y ∈ maximalIdeal R ^ d) =>
    exists_homogeneous (K := K) hK hb d hy
  -- the remainders `x - ∑_{d < n} F_d(b)`
  let y : ℕ → R := fun n => Nat.rec x (fun d z => z - value K b (P d z)) n
  have hy1 : ∀ d, y (d + 1) = y d - value K b (P d (y d)) := fun d => rfl
  have hy : ∀ d, y d ∈ maximalIdeal R ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [hy1]; exact hPm d _ ih
  let F : MvPowerSeries (Fin s) K := fun z => (P (degree z) (y (degree z))).coeff z
  have hF : ∀ d, part d F = P d (y d) := by
    intro d
    ext z : 1
    rw [coeff_part]
    split_ifs with h
    · subst h; rfl
    · exact (hP d _ (hy d) z h).symm
  have hsum : ∀ n, x - value K b (truncTotal n F) = y n := by
    intro n
    rw [← sum_part]
    induction n with
    | zero => simp [y]
    | succ n ih => rw [Finset.sum_range_succ, map_add, hF, hy1, ← ih]; ring
  exact ⟨F, eq_sumValue hb fun n => by rw [hsum]; exact hy n⟩

/-- `ring.completion.cohen`, proof `ring.completion.cohen.proof`: there is exactly one ring
homomorphism `K⟦X₁, …, X_s⟧ → R` that is the identity on `K` and sends `X_i` to `b_i`; it is
surjective, so `R` is isomorphic to a quotient of the ring of power series. -/
theorem cohen [IsAdicComplete (maximalIdeal R) R] (hK : IsCoefficientField K)
    (hb : Ideal.span (Set.range b) = maximalIdeal R) :
    ∃ Φ : MvPowerSeries (Fin s) K →+* R,
      ((∀ a : K, Φ (C a) = a) ∧ ∀ i, Φ (X i) = b i) ∧
      (∀ Ψ : MvPowerSeries (Fin s) K →+* R,
        (∀ a : K, Ψ (C a) = a) → (∀ i, Ψ (X i) = b i) → Ψ = Φ) ∧
      Function.Surjective Φ ∧
      ∃ 𝔞 : Ideal (MvPowerSeries (Fin s) K),
        Nonempty ((MvPowerSeries (Fin s) K ⧸ 𝔞) ≃+* R) := by
  have hsurj := Phi_surjective (K := K) hK hb
  refine ⟨Phi hb, ⟨fun a => ?_, fun i => ?_⟩, fun Ψ hC hX => eq_Phi hb Ψ hC hX, hsurj,
    RingHom.ker (Phi hb), ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩⟩
  · rw [← MvPolynomial.coe_C, Phi_coe]; simp [value]
  · rw [← MvPolynomial.coe_X, Phi_coe]; simp [value]

end Surjective

end Arche.Lessons.Completion.Cohen
