import Arche.Lessons.First.W8Whole.Index

/-! Two cubic fields: the discriminants `-23` and `-2700`. -/

namespace Arche.Lessons.First.W8Whole.CubicFields

open Polynomial Finset TraceForm IntegralBasis Index

variable {K : Type*} [Field K] [NumberField K] {θ : K}

/-- The list `1, θ, θ²`. -/
def powers (θ : K) : Fin 3 → K := fun j => θ ^ (j : ℕ)

/-- The cited formula `-4p³ - 27q²`, for the discriminant of `1, θ, θ²`. The three images of `θ` have
the elementary symmetric functions `0`, `p`, `-q`. -/
theorem disc_cubic (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hn : Module.finrank ℚ K = 3)
    {p q : ℚ} (hm : minpoly ℚ θ = X ^ 3 + C p * X + C q) :
    disc (powers θ) = -4 * p ^ 3 - 27 * q ^ 2 := by
  obtain ⟨σ⟩ := exists_images hn
  have h := disc_powers σ θ
  have hp := (minpoly_eq_prod hn σ hθ).2
  rw [hm, Fin.prod_univ_three] at hp
  have e0 := congrArg (eval 0) hp
  have e1 := congrArg (eval 1) hp
  have e2 := congrArg (eval (-1)) hp
  simp at e0 e1 e2
  have s2 : σ 2 θ = -σ 0 θ - σ 1 θ := by linear_combination (e1 + e2) / 2 - e0
  have hq : (q : ℂ) = -(σ 0 θ * σ 1 θ * σ 2 θ) := by linear_combination e0
  have hp' : (p : ℂ) = σ 0 θ * σ 1 θ + (σ 0 θ + σ 1 θ) * σ 2 θ := by
    linear_combination (e1 - e2) / 2
  have : ((disc (powers θ) : ℚ) : ℂ) = -4 * (p : ℂ) ^ 3 - 27 * (q : ℂ) ^ 2 := by
    unfold powers
    rw [h, Fin.prod_univ_three, show Ioi (0 : Fin 3) = {1, 2} by decide,
      show Ioi (1 : Fin 3) = {2} by decide, show Ioi (2 : Fin 3) = ∅ by decide,
      prod_pair (by decide), prod_singleton, prod_empty, hp', hq, s2]
    ring
  exact_mod_cast this

/-- A rational root of a monic integer polynomial `X³ + pX + q` is an integer. -/
theorem root_integer (p q : ℤ) {r : ℚ} (hr : r ^ 3 + p * r + q = 0) :
    ∃ z : ℤ, (z : ℚ) = r ∧ z ^ 3 + p * z + q = 0 := by
  have : IsIntegral ℤ r := ⟨X ^ 3 + C p * X + C q, by monicity!, by
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]; simpa using hr⟩
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  have hr : (z : ℚ) ^ 3 + p * z + q = 0 := hr
  exact ⟨z, rfl, by exact_mod_cast hr⟩

/-- If `X³ + pX + q` has no integer root, it is irreducible, and `1, θ, θ²` is a basis of whole
numbers with the discriminant `-4p³ - 27q²`. -/
theorem cubic_field (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (p q : ℤ)
    (h : θ ^ 3 + p * θ + q = 0) (no : ∀ z : ℤ, z ^ 3 + p * z + q ≠ 0) :
    Irreducible (X ^ 3 + C (p : ℚ) * X + C (q : ℚ)) ∧ Module.finrank ℚ K = 3 ∧
      IsBasis (powers θ) ∧ (∀ i, IsIntegral ℤ (powers θ i)) ∧
      disc (powers θ) = -4 * (p : ℚ) ^ 3 - 27 * (q : ℚ) ^ 2 := by
  have deg : (X ^ 3 + C (p : ℚ) * X + C (q : ℚ)).natDegree = 3 := by compute_degree!
  have mon : (X ^ 3 + C (p : ℚ) * X + C (q : ℚ)).Monic := by monicity!
  have irr : Irreducible (X ^ 3 + C (p : ℚ) * X + C (q : ℚ)) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun r hr => ?_
    obtain ⟨z, -, hz⟩ := root_integer p q (r := r) (by simpa using hr)
    exact no z hz
  obtain ⟨hm, hn, hb⟩ := generator hθ mon irr (by simpa using h) deg
  have hi : IsIntegral ℤ θ := ⟨X ^ 3 + C p * X + C q, by monicity!, by
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]; simpa using h⟩
  exact ⟨irr, hn, hb, fun i => hi.pow _, disc_cubic hθ hn hm⟩

/-- First part: for a root of `X³ - X - 1` nothing is missing. -/
theorem nothing_missing (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 - θ - 1 = 0) :
    Irreducible (X ^ 3 - X - 1 : ℚ[X]) ∧ IsBasis (powers θ) ∧ disc (powers θ) = -23 ∧
      IsIntegralBasis (powers θ) ∧ fieldDisc K = -23 := by
  obtain ⟨irr, hn, hb, hi, hd⟩ := cubic_field hθ (-1) (-1) (by push_cast; linear_combination h) (by
    intro z hz
    have hu : z * (z ^ 2 - 1) = 1 := by linarith
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hu) with rfl | rfl <;> norm_num at hz)
  have hd : disc (powers θ) = -23 := by rw [hd]; norm_num
  have hM := (index hn hb hi).2.2.2.2.1 (by
    rintro p hp ⟨z, hz⟩
    have h23 : p ^ 2 ∣ 23 := by
      have : (23 : ℤ) = (p : ℤ) ^ 2 * (-z) := by
        have : (23 : ℚ) = (p : ℚ) ^ 2 * (-z) := by linarith
        exact_mod_cast this
      exact_mod_cast Dvd.intro _ this.symm
    have : p ≤ 4 := by have := Nat.le_of_dvd (by norm_num) h23; nlinarith
    interval_cases p <;> revert h23 hp <;> decide)
  have hB := isIntegralBasis_of_eq hb hM
  refine ⟨?_, hb, hd, hB, ?_⟩
  · convert irr using 1
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]; ring
  · have := disc_eq_fieldDisc hn hB
    rw [hd] at this
    exact_mod_cast this.symm

/-- The index of the integer combinations of `1, θ, θ²` among the whole numbers. -/
noncomputable def missing (θ : K) : ℕ := (combos (powers θ)).relIndex (wholes K)

/-- Second part: for a cube root of ten something is missing. -/
theorem something_missing (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (h : θ ^ 3 = 10) :
    IsBasis (powers θ) ∧
    disc (powers θ) = -27 * 10 ^ 2 ∧ disc (powers θ) = -2 ^ 2 * 3 ^ 3 * 5 ^ 2 ∧
    missing θ ∣ 30 ∧
    (∃ hα : IsIntegral ℤ ((1 + θ + θ ^ 2) / 3), addOrderOf (QuotientAddGroup.mk
      ⟨(1 + θ + θ ^ 2) / 3, hα⟩ : wholes K ⧸ (combos (powers θ)).addSubgroupOf (wholes K)) = 3) ∧
    3 ∣ missing θ ∧
    (missing θ = 3 ∨ missing θ = 6 ∨ missing θ = 15 ∨ missing θ = 30) := by
  obtain ⟨-, hn, hb, hi, hd⟩ := cubic_field hθ 0 (-10) (by push_cast; linear_combination h) (by
    intro z hz
    have := congrArg (Int.cast : ℤ → ZMod 7) hz
    push_cast at this
    revert this; generalize (z : ZMod 7) = w; revert w; decide)
  obtain ⟨-, hf, hfd, -⟩ := index hn hb hi
  have f30 : missing θ ∣ 30 := by
    have h1 : missing θ ^ 2 ∣ 2700 := by
      have : (2700 : ℤ) = (missing θ : ℤ) ^ 2 * (-fieldDisc K) := by
        have : (2700 : ℚ) = (missing θ : ℚ) ^ 2 * (-fieldDisc K) := by
          rw [hd] at hfd; push_cast at hfd; unfold missing; linarith
        exact_mod_cast this
      exact_mod_cast Dvd.intro _ this.symm
    have : missing θ ≤ 51 := by have := Nat.le_of_dvd (by norm_num) h1; nlinarith
    generalize missing θ = f at *
    interval_cases f <;> revert h1 <;> decide
  have three : (3 : K) ≠ 0 := three_ne_zero
  have hα : IsIntegral ℤ ((1 + θ + θ ^ 2) / 3) := by
    refine ⟨X ^ 3 - X ^ 2 - C 3 * X - C 3, by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    rw [show (algebraMap ℤ K) 3 = 3 by simp]
    field_simp
    linear_combination (θ ^ 3 + 3 * θ ^ 2 + 3 * θ + 11) * h
  have ho : addOrderOf (QuotientAddGroup.mk ⟨(1 + θ + θ ^ 2) / 3, hα⟩ :
      wholes K ⧸ (combos (powers θ)).addSubgroupOf (wholes K)) = 3 := by
    have := Fact.mk Nat.prime_three
    refine addOrderOf_eq_prime ?_ fun h0 => ?_
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf]
      refine ⟨fun _ => 1, ?_⟩
      change ∑ i, (1 : ℤ) • powers θ i = 3 • ((1 + θ + θ ^ 2) / 3)
      simp [Fin.sum_univ_three, powers]
      field_simp
    · rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
      obtain ⟨x, hx⟩ := h0
      have hx : ∑ i, x i • powers θ i = (1 + θ + θ ^ 2) / 3 := hx
      have : (fun i => 3 * x i) = fun _ => 1 := by
        refine coordinates_unique hb.1 ?_
        simp only [mul_smul, ← smul_sum, hx, one_smul]
        simp [Fin.sum_univ_three, powers]
        field_simp
      have := congrFun this 0
      omega
  have f3 : 3 ∣ missing θ := ho ▸ addOrderOf_dvd_natCard _
  refine ⟨hb, by rw [hd]; norm_num, by rw [hd]; norm_num, f30, ⟨hα, ho⟩, f3, ?_⟩
  generalize missing θ = f at f30 f3
  have := Nat.le_of_dvd (by norm_num) f30
  interval_cases f <;> revert f30 f3 <;> decide

/-- `nt.whole.eg-cubic-fields`: both parts. -/
theorem cubic_fields {K : Type*} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    (θ ^ 3 - θ - 1 = 0 →
      Irreducible (X ^ 3 - X - 1 : ℚ[X]) ∧ IsBasis (powers θ) ∧ disc (powers θ) = -23 ∧
        IsIntegralBasis (powers θ) ∧ fieldDisc K = -23) ∧
    (θ ^ 3 = 10 →
      IsBasis (powers θ) ∧
      disc (powers θ) = -27 * 10 ^ 2 ∧ disc (powers θ) = -2 ^ 2 * 3 ^ 3 * 5 ^ 2 ∧
      missing θ ∣ 30 ∧
      (∃ hα : IsIntegral ℤ ((1 + θ + θ ^ 2) / 3), addOrderOf (QuotientAddGroup.mk
        ⟨(1 + θ + θ ^ 2) / 3, hα⟩ : wholes K ⧸ (combos (powers θ)).addSubgroupOf (wholes K)) = 3) ∧
      3 ∣ missing θ ∧
      (missing θ = 3 ∨ missing θ = 6 ∨ missing θ = 15 ∨ missing θ = 30)) :=
  ⟨nothing_missing hθ, something_missing hθ⟩

end Arche.Lessons.First.W8Whole.CubicFields
