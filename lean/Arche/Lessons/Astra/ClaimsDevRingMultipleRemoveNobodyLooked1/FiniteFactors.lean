import Arche.Lessons.Next.N1Factoring.ZeroDerivative
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.FiniteFactors
open Polynomial UniqueFactorizationMonoid Arche.Lessons.Next.N1Factoring.ZeroDerivative
open scoped Classical

variable {K : Type*} [Field K]

/-- Divide out any available factor, decreasing degree until no listed factor remains. -/
private theorem strip (S : Finset K[X]) (hi : ∀ g ∈ S, Irreducible g)
    (D : K[X]) (hne : D ≠ 0) :
    ∃ (e : K[X] → ℕ) (R : K[X]), D = R * ∏ g ∈ S, g ^ e g ∧ ∀ g ∈ S, ¬ g ∣ R := by
  by_cases h : ∀ g ∈ S, ¬ g ∣ D
  · exact ⟨fun _ => 0, D, by simp, h⟩
  push Not at h
  obtain ⟨g, hg, B, hB⟩ := h
  have hb : B ≠ 0 := by intro e; exact hne (by simp [hB, e])
  have lt : B.natDegree < D.natDegree := by
    rw [hB, natDegree_mul (hi g hg).ne_zero hb]
    exact Nat.lt_add_of_pos_left (hi g hg).natDegree_pos
  obtain ⟨e, R, he, hr⟩ := strip S hi B hb
  refine ⟨fun x => e x + if x = g then 1 else 0, R, ?_, hr⟩
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, Finset.prod_eq_single_of_mem g hg
    (f := fun x => x ^ (if x = g then 1 else 0 : ℕ)) (by intro x _ hx; simp [hx])]
  simp [hB, he, mul_comm, mul_left_comm]
termination_by D.natDegree

/-- Each selected factor has exponent in f not divisible by the characteristic. -/
noncomputable def selected (p : ℕ) (f : K[X]) : Finset K[X] :=
  (normalizedFactors f).toFinset.filter fun g => ¬ p ∣ (normalizedFactors f).count g

variable [Finite K]

/-- For any gcd and quotient, complete removal is possible and every such
remainder is a p-th power, independently of the order of the divisions. -/
theorem finite_factors (p : ℕ) [CharP K p] (f : K[X]) :
    (derivative f = 0 ↔ ∃ g, f = g ^ p) ∧
    (derivative f ≠ 0 → ∀ D q : K[X], D ∣ derivative f →
      (∀ a, a ∣ f → a ∣ derivative f → a ∣ D) → f = D * q →
      Associated q (∏ g ∈ selected p f, g) ∧
      (∃ (e : K[X] → ℕ) (R : K[X]), D = R * ∏ g ∈ selected p f, g ^ e g ∧
        ∀ g ∈ selected p f, ¬ g ∣ R) ∧
      ∀ (e : K[X] → ℕ) (R : K[X]), D = R * ∏ g ∈ selected p f, g ^ e g →
        (∀ g ∈ selected p f, ¬ g ∣ R) → ∃ U, R = U ^ p) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have perfect := finite_field K p
  refine ⟨part_a p perfect f, ?_⟩
  intro hf D q hd hgcd hq
  have hf0 : f ≠ 0 := by intro h; exact hf (by simp [h])
  have hd0 : D ≠ 0 := by intro h; exact hf0 (by simp [hq, h])
  have mem (g : K[X]) (hg : g ∈ (normalizedFactors f).toFinset) :=
    (Polynomial.mem_normalizedFactors_iff hf0).mp (Multiset.mem_toFinset.mp hg)
  have hi (g : K[X]) (hg : g ∈ selected p f) : Irreducible g :=
    (mem g (Finset.mem_filter.mp hg).1).1
  have assoc : Associated q (∏ g ∈ selected p f, g) := by
    apply part_c p perfect (normalizedFactors f).toFinset id
      (fun g => (normalizedFactors f).count g) f.leadingCoeff (fun g h => (mem g h).1)
      (fun g h => (mem g h).2.1) (fun _ _ _ _ h => h) f _ hf D q hd hgcd hq
    simpa only [Finset.prod_multiset_count, id_eq] using
      (leadingCoeff_mul_prod_normalizedFactors f).symm
  refine ⟨assoc, strip _ hi D hd0, ?_⟩
  intro e R he hr
  have cop (g : K[X]) (hg : g ∈ selected p f) : IsCoprime R g :=
    ((hi g hg).coprime_iff_not_dvd.mpr (hr g hg)).symm
  have cq : IsCoprime R q := by
    have H : IsCoprime R (∏ g ∈ selected p f, g) := IsCoprime.prod_right cop
    obtain ⟨z, hz⟩ := assoc.dvd
    rw [hz] at H
    exact H.of_mul_right_left
  let B := (∏ g ∈ selected p f, g ^ e g) * q
  have cb : IsCoprime R B :=
    (IsCoprime.prod_right (fun g hg => (cop g hg).pow_right)).mul_right cq
  have eq : f = R * B := by rw [hq, he, mul_assoc]
  have dvd : R ∣ derivative f := (show R ∣ D from ⟨_, he⟩).trans hd
  rw [eq, derivative_mul, dvd_add_left (dvd_mul_right R _)] at dvd
  have hR : R ≠ 0 := by intro h; exact hf0 (by simp [eq, h])
  apply (part_a p perfect R).mp
  by_contra h
  exact (degree_derivative_lt hR).not_ge (degree_le_of_dvd (cb.dvd_of_dvd_mul_right dvd) h)

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.FiniteFactors
