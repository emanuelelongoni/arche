import Mathlib

noncomputable section
namespace Arche.FormalSeries
open PowerSeries Finset

variable {R : Type*} [CommRing R]

private theorem regroup (a b c : PowerSeries R) : a * b * c = a * (b * c) := by
  ext n
  simp only [coeff_mul, sum_mul, mul_sum, sum_sigma']
  apply sum_nbij' (fun s => ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun s => ⟨(s.1.1 + s.2.1, s.2.2), (s.1.1, s.2.1)⟩)
  all_goals
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    simp [mul_assoc]
  all_goals omega

theorem seriesLaws (a b c : PowerSeries R) (n : ℕ) :
    coeff n (a * b) = ∑ p ∈ antidiagonal n, coeff p.1 a * coeff p.2 b ∧
    a + b = b + a ∧ a + b + c = a + (b + c) ∧ a + 0 = a ∧ -a + a = 0 ∧
    a * b = b * a ∧ a * b * c = a * (b * c) ∧ a * 1 = a ∧
    a * (b + c) = a * b + a * c :=
  ⟨coeff_mul .., add_comm .., add_assoc .., add_zero _, neg_add_cancel _,
    mul_comm .., regroup .., mul_one _, mul_add ..⟩

def laws (A : Type*) [CommRing A] : Prop :=
  ∀ a b c : A, a + b = b + a ∧ a + b + c = a + (b + c) ∧ a + 0 = a ∧ -a + a = 0 ∧
    a * b = b * a ∧ a * b * c = a * (b * c) ∧ a * 1 = a ∧ a * (b + c) = a * b + a * c

private theorem checkLaws (A : Type*) [CommRing A] : laws A :=
  fun _ _ _ => ⟨add_comm .., add_assoc .., add_zero _, neg_add_cancel _,
    mul_comm .., mul_assoc .., mul_one _, mul_add ..⟩

theorem finiteVariables {I K : Type*} [CommRing K] (p : MvPolynomial I K) :
    laws (MvPolynomial I K) ∧
    ∃ S : Finset I, (∀ i, i ∈ S ↔ ∃ d ∈ p.support, i ∈ d.support) ∧
      ∃ q : MvPolynomial S K, MvPolynomial.rename (↑) q = p := by
  classical
  let S := p.support.biUnion (fun d => d.support)
  have he : S = p.vars := by
    ext i
    exact mem_biUnion.trans (MvPolynomial.mem_vars_iff_mem_support _).symm
  refine ⟨checkLaws _, S, fun _ => mem_biUnion, ?_⟩
  rw [he]
  exact MvPolynomial.exists_rename_coe_vars_eq p

theorem recursiveUnit (f : PowerSeries R) :
    IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h => h.map constantCoeff, ?_⟩
  rintro ⟨u, hu⟩
  let b := invOfUnit f u
  have recurrence (n : ℕ) : coeff n b =
      if n = 0 then ↑u⁻¹ else -↑u⁻¹ *
        ∑ p ∈ antidiagonal n, if p.2 < n then coeff p.1 f * coeff p.2 b else 0 :=
    coeff_invOfUnit n f u
  have product : f * b = 1 := by
    ext n
    by_cases hz : n = 0
    · subst n
      simp [b, ← hu]
    let term := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 b
    let tail := ∑ p ∈ antidiagonal n, if p.2 < n then term p else 0
    have split : coeff n (f * b) = tail + constantCoeff f * coeff n b := by
      have head : (∑ p ∈ antidiagonal n, if p.2 < n then 0 else term p) =
          constantCoeff f * coeff n b := by
        rw [sum_eq_single (0,n)]
        · simp [term, coeff_zero_eq_constantCoeff_apply]
        · intro p hp hne
          have := mem_antidiagonal.mp hp
          rw [ite_eq_left (show p.2 < n by by_contra h; apply hne; ext <;> omega)]
        · simp
      rw [coeff_mul, ← head]
      unfold tail
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases h : p.2 < n <;> simp [h, term]
    have bn : coeff n b = -↑u⁻¹ * tail := (recurrence n).trans (ite_eq_right hz)
    rw [split, bn, ← hu, ← mul_assoc, mul_neg, Units.mul_inv, neg_one_mul, add_neg_cancel]
    simp [coeff_one, hz]
  exact ⟨⟨f, b, product, by rw [mul_comm, product]⟩, rfl⟩

def geometric (g : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff n (∑ i ∈ range (n+1), g ^ i)

theorem telescope (g : PowerSeries R) (hg : constantCoeff g = 0) :
    (1 - g) * geometric g = 1 := by
  have vanish (i j : ℕ) (h : j < i) : coeff j (g ^ i) = 0 :=
    nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero i hg) j h
  have stable (n j : ℕ) (h : j ≤ n) :
      coeff j (geometric g) = coeff j (∑ i ∈ range (n+1), g ^ i) := by
    rw [geometric, coeff_mk, map_sum, map_sum]
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    exact vanish i j (by simp at hi; omega)
  ext n
  calc
    _ = coeff n ((1 - g) * ∑ i ∈ range (n+1), g ^ i) := by
      rw [coeff_mul, coeff_mul]
      apply sum_congr rfl
      intro p hp
      rw [stable n p.2 (by have := mem_antidiagonal.mp hp; omega)]
    _ = coeff n 1 := by
      rw [← neg_sub g 1, neg_mul, mul_geom_sum, map_neg, map_sub, vanish _ _ (by omega)]
      simp

theorem geometricUnit (f : PowerSeries R) :
    IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h => h.map constantCoeff, ?_⟩
  rintro ⟨u, hu⟩
  let g := 1 - C (↑u⁻¹ : R) * f
  have h : constantCoeff g = 0 := by simp [g, ← hu]
  have prod := telescope g h
  rw [show 1 - g = C (↑u⁻¹ : R) * f by simp [g], mul_comm _ f, mul_assoc] at prod
  exact ⟨⟨f, _, prod, by rw [mul_comm, prod]⟩, rfl⟩

open Polynomial in
theorem matrixInverse :
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]
    let t := Polynomial.C N * Polynomial.X
    N * N = 0 ∧ (1+t) * (1-t) = 1 ∧ (1-t) * (1+t) = 1 ∧
    (1+t).coeff 1 ≠ 0 := by
  intro N t
  have hn : N * N = 0 := by decide
  have ht : t * t = 0 := by
    unfold t
    rw [mul_assoc, ← mul_assoc Polynomial.X, Polynomial.X_mul_C, mul_assoc, ← mul_assoc, ← map_mul, hn, map_zero, zero_mul]
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [mul_sub, mul_one, add_mul, one_mul, ht, add_zero, add_sub_cancel_right]
  · rw [mul_add, mul_one, sub_mul, one_mul, ht, sub_zero, sub_add_cancel]
  · rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by decide), zero_add]
    simpa [t] using (show N ≠ 0 by decide)

theorem polynomialDomain {D : Type*} [CommRing D] [IsDomain D] :
    laws (Polynomial D) ∧ (1 : Polynomial D) ≠ 0 ∧
    ∀ p q : Polynomial D, p ≠ 0 → q ≠ 0 → p * q ≠ 0 := by
  refine ⟨checkLaws _, one_ne_zero, ?_⟩
  intro p q hp hq
  have top : (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff := by
    rw [Polynomial.coeff_mul, sum_eq_single (p.natDegree,q.natDegree)]
    · rfl
    · intro t ht hn
      have := mem_antidiagonal.mp ht
      by_cases h : p.natDegree < t.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
      have hq' : q.natDegree < t.2 := by by_contra; apply hn; ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hq', mul_zero]
    · simp
  intro h
  rw [h, Polynomial.coeff_zero] at top
  apply Ne.symm _ top
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
    (Polynomial.leadingCoeff_ne_zero.mpr hq)

theorem nonconstantUnit :
    ∃ f : Polynomial (Matrix (Fin 2) (Fin 2) ℤ), IsUnit f ∧ ∀ A, f ≠ Polynomial.C A := by
  obtain ⟨_, h, h', hn⟩ := matrixInverse
  refine ⟨_, ⟨⟨_, _, h, h'⟩, rfl⟩, ?_⟩
  intro A hA
  change 1 + Polynomial.C !![(0:ℤ),1;0,0] * Polynomial.X = Polynomial.C A at hA
  rw [hA, Polynomial.coeff_C] at hn
  simp at hn

end Arche.FormalSeries
