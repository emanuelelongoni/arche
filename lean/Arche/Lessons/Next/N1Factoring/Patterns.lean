import Arche.Lessons.Rings.GaussTransfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# The degrees of factors modulo several primes

The degree of a rational factor of an integer polynomial is the degree of a divisor modulo every
prime that does not divide the leading coefficient.
-/

namespace Arche.Lessons.Next.N1Factoring.Patterns

open Polynomial

/-- The reduction of an integer polynomial modulo `p`. -/
noncomputable abbrev red (p : ℕ) (f : ℤ[X]) : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))

/-- The integer polynomial with its coefficients read as rational numbers. -/
noncomputable abbrev rat (f : ℤ[X]) : ℚ[X] := f.map (algebraMap ℤ ℚ)

/-- The set `S_p` of the degrees of all divisors of `f` modulo `p`. -/
def S (p : ℕ) (f : ℤ[X]) : Set ℕ := {d | ∃ g : (ZMod p)[X], g ∣ red p f ∧ g.natDegree = d}

/-! ## Step 1: a factor with whole coefficients -/

/-- A rational divisor of `f` may be replaced by a primitive integer divisor of the same degree. -/
theorem whole {f : ℤ[X]} (hf : f ≠ 0) {g : ℚ[X]} (hg : g ∣ rat f) :
    ∃ g' h : ℤ[X], f = g' * h ∧ g'.natDegree = g.natDegree := by
  have inj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have f0 : rat f ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 hf
  have g0 : g ≠ 0 := ne_zero_of_dvd_ne_zero f0 hg
  -- Remove the denominators, then the common divisor of the coefficients.
  obtain ⟨b, hb', e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb'
  set g₁ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have e1 : rat g₁ = C (b : ℚ) * g := by rw [rat, e, zsmul_eq_mul]; simp
  have g10 : g₁ ≠ 0 := by
    rintro h; rw [h, rat, Polynomial.map_zero] at e1
    exact mul_ne_zero (C_ne_zero.2 hbq) g0 e1.symm
  have hc : (g₁.content : ℚ) ≠ 0 := Int.cast_ne_zero.2 (content_eq_zero_iff.not.2 g10)
  have e2 : C (g₁.content : ℚ) * rat g₁.primPart = C (b : ℚ) * g := by
    rw [← e1]; conv_rhs => rw [g₁.eq_C_content_mul_primPart]
    simp [rat]
  have dvd : rat g₁.primPart ∣ rat f := by
    refine dvd_trans ?_ hg
    refine ⟨C ((b : ℚ)⁻¹ * g₁.content), ?_⟩
    have : (C ((b : ℚ)⁻¹) * C (b : ℚ) : ℚ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hbq, C_1]
    rw [C_mul]; linear_combination -g * this - C ((b : ℚ)⁻¹) * e2
  obtain ⟨h, eh⟩ := dvd
  obtain ⟨q, rfl⟩ := GaussTransfer.Full.descent g₁.isPrimitive_primPart eh
  refine ⟨g₁.primPart, q, Polynomial.map_injective _ inj (by rw [Polynomial.map_mul]; exact eh), ?_⟩
  rw [← natDegree_map_eq_of_injective inj, ← natDegree_C_mul hc]
  exact (congrArg natDegree e2).trans (natDegree_C_mul hbq)

/-! ## Step 2: the degree survives -/

/-- Part (a). -/
theorem degree_mem {f : ℤ[X]} (hf : f ≠ 0) {g : ℚ[X]} (hg : g ∣ rat f) {p : ℕ}
    (hp : ¬ (p : ℤ) ∣ f.leadingCoeff) : g.natDegree ∈ S p f := by
  obtain ⟨g', h, e, hd⟩ := whole hf hg
  have hl : ¬ (p : ℤ) ∣ g'.leadingCoeff := fun hh ↦ hp (by
    rw [e, leadingCoeff_mul]; exact hh.mul_right _)
  refine ⟨red p g', ⟨red p h, by rw [red, e, Polynomial.map_mul]⟩, ?_⟩
  rw [← hd]
  refine natDegree_map_of_leadingCoeff_ne_zero _ fun h0 ↦ hl ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa using h0)

/-- Unique factorisation: a divisor of a product of irreducible polynomials is, up to a constant, the
product of some of them. -/
theorem divisor_of_prod {K ι : Type*} [Field K] [DecidableEq ι] (q : ι → K[X])
    (hq : ∀ i, Irreducible (q i)) (s : Finset ι) :
    ∀ g : K[X], g ∣ ∏ i ∈ s, q i → ∃ I ⊆ s, Associated g (∏ i ∈ I, q i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    exact ⟨∅, subset_rfl, by simpa [associated_one_iff_isUnit, isUnit_iff_dvd_one] using hg⟩
  | insert i s hi ih =>
    rintro g ⟨k, e⟩
    rw [Finset.prod_insert hi] at e
    rcases (hq i).prime.dvd_or_dvd (Dvd.intro _ e) with ⟨g', rfl⟩ | ⟨k', rfl⟩
    · have e' : ∏ j ∈ s, q j = g' * k :=
        mul_left_cancel₀ (hq i).ne_zero (by rw [e, mul_assoc])
      obtain ⟨I, hI, ha⟩ := ih g' ⟨k, e'⟩
      refine ⟨insert i I, Finset.insert_subset_insert i hI, ?_⟩
      rw [Finset.prod_insert fun h ↦ hi (hI h)]
      exact ha.mul_left _
    · have e' : ∏ j ∈ s, q j = g * k' :=
        mul_left_cancel₀ (hq i).ne_zero (by rw [e]; ring)
      obtain ⟨I, hI, ha⟩ := ih g ⟨k', e'⟩
      exact ⟨I, hI.trans (Finset.subset_insert i s), ha⟩

/-- The description of `S_p` by the degrees of the irreducible factors. -/
theorem S_eq {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℕ} (q : Fin r → (ZMod p)[X])
    (hq : ∀ i, Irreducible (q i)) (h : Associated (∏ i, q i) (red p f)) :
    S p f = {d | ∃ I : Finset (Fin r), d = ∑ i ∈ I, (q i).natDegree} := by
  have deg (I : Finset (Fin r)) : (∏ i ∈ I, q i).natDegree = ∑ i ∈ I, (q i).natDegree :=
    natDegree_prod _ _ fun i _ ↦ (hq i).ne_zero
  ext d
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨I, -, ha⟩ := divisor_of_prod q hq Finset.univ g (hg.trans h.symm.dvd)
    exact ⟨I, by rw [← deg]; exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)⟩
  · rintro ⟨I, rfl⟩
    exact ⟨∏ i ∈ I, q i, (Finset.prod_dvd_prod_of_subset _ _ _ I.subset_univ).trans h.dvd, deg I⟩

/-- Such a list of irreducible factors exists. -/
theorem exists_factors {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hp : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    ∃ (r : ℕ) (q : Fin r → (ZMod p)[X]), (∀ i, Irreducible (q i)) ∧
      Associated (∏ i, q i) (red p f) := by
  have h0 : red p f ≠ 0 := fun h ↦ hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
    simpa using congrArg (fun t : (ZMod p)[X] ↦ t.coeff f.natDegree) h))
  obtain ⟨F, hF, ha⟩ := WfDvdMonoid.exists_factors _ h0
  refine ⟨F.toList.length, F.toList.get, fun i ↦ hF _ (Multiset.mem_toList.1 (F.toList.get_mem i)), ?_⟩
  have : ∏ i, F.toList.get i = F.prod := by
    rw [← List.prod_ofFn, List.ofFn_get, Multiset.prod_toList]
  rwa [this]

/-- Part (b). -/
theorem irreducible_of_common {f : ℤ[X]} (hn : 1 ≤ f.natDegree) (T : Set ℕ)
    (hT : ∀ p ∈ T, ¬ (p : ℤ) ∣ f.leadingCoeff)
    (h : ∀ d, (∀ p ∈ T, d ∈ S p f) → d = 0 ∨ d = f.natDegree) : Irreducible (rat f) := by
  have inj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have f0 : f ≠ 0 := by rintro rfl; simp at hn
  have fq : rat f ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 f0
  have hd : (rat f).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun {g k} e ↦ ?_⟩
  have g0 : g ≠ 0 := by rintro rfl; exact fq (by rw [e, zero_mul])
  have k0 : k ≠ 0 := by rintro rfl; exact fq (by rw [e, mul_zero])
  have hs : g.natDegree + k.natDegree = f.natDegree := by rw [← natDegree_mul g0 k0, ← e, hd]
  have unit {t : ℚ[X]} (t0 : t ≠ 0) (ht : t.natDegree = 0) : IsUnit t :=
    isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree t0, ht]; rfl)
  rcases h g.natDegree fun p hp ↦ degree_mem f0 ⟨k, e⟩ (hT p hp) with h0 | h0
  · exact .inl (unit g0 h0)
  · exact .inr (unit k0 (by omega))

/-! ## Step 3: the example -/

/-- `X ^ 4 + X ^ 3 + X + 2`. -/
noncomputable def ex : ℤ[X] := X ^ 4 + X ^ 3 + X + 2

theorem ex_degree : ex.natDegree = 4 := by unfold ex; compute_degree!

theorem ex_lead : ex.leadingCoeff = 1 := by
  rw [leadingCoeff, ex_degree, ex]; simp [coeff_X_pow, coeff_X]

theorem ex_two : red 2 ex = X * (X ^ 3 + X ^ 2 + 1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  simp only [red, ex, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination h2

theorem ex_three : red 3 ex = (X ^ 2 + 1) * (X ^ 2 + X + 2) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  simp only [red, ex, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination -X ^ 2 * h3

theorem cubic_irreducible : Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  have hd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x ↦ ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  revert x; decide

theorem quadratic_irreducible : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hd : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x ↦ ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  revert x; decide

theorem quadratic_irreducible' : Irreducible (X ^ 2 + X + 2 : (ZMod 3)[X]) := by
  have hd : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x ↦ ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_ofNat]
  revert x; decide

theorem S_two : S 2 ex = {0, 1, 3, 4} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  rw [S_eq ![X, X ^ 3 + X ^ 2 + 1] (by
      intro i; fin_cases i
      · exact irreducible_X
      · exact cubic_irreducible) (by rw [ex_two]; simp [Fin.prod_univ_two])]
  have hv (i : Fin 2) : (![X, X ^ 3 + X ^ 2 + 1] i : (ZMod 2)[X]).natDegree = ![1, 3] i := by
    fin_cases i
    · simp
    · simpa using hd
  simp only [hv]
  ext d
  constructor
  · rintro ⟨I, rfl⟩; revert I; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨∅, rfl⟩, ⟨{0}, rfl⟩, ⟨{1}, rfl⟩, ⟨{0, 1}, rfl⟩]

theorem S_three : S 3 ex = {0, 2, 4} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hd' : (X ^ 2 + X + 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  rw [S_eq ![X ^ 2 + 1, X ^ 2 + X + 2] (by
      intro i; fin_cases i
      · exact quadratic_irreducible
      · exact quadratic_irreducible') (by rw [ex_three]; simp [Fin.prod_univ_two])]
  have hv (i : Fin 2) : (![X ^ 2 + 1, X ^ 2 + X + 2] i : (ZMod 3)[X]).natDegree = ![2, 2] i := by
    fin_cases i
    · simp [hd]
    · simp [hd']
  simp only [hv]
  ext d
  constructor
  · rintro ⟨I, rfl⟩; revert I; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · rintro (rfl | rfl | rfl)
    exacts [⟨∅, rfl⟩, ⟨{0}, rfl⟩, ⟨{0, 1}, rfl⟩]

theorem ex_irreducible : Irreducible (rat ex) := by
  refine irreducible_of_common (by rw [ex_degree]; omega) {2, 3} ?_ fun d hd ↦ ?_
  · rintro p (rfl | rfl) <;> rw [ex_lead] <;> decide
  · have h2 := hd 2 (by simp)
    have h3 := hd 3 (by simp)
    rw [S_two] at h2
    rw [S_three] at h3
    rw [ex_degree]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 h3
    omega

/-- ring.factoring.degree-patterns.proof. The description of `S_p` by the irreducible factors, the parts
(a) and (b), and the example. -/
theorem degree_patterns :
    (∀ f : ℤ[X], 1 ≤ f.natDegree →
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff →
        (∃ (r : ℕ) (q : Fin r → (ZMod p)[X]), (∀ i, Irreducible (q i)) ∧
          Associated (∏ i, q i) (red p f)) ∧
        (∀ (r : ℕ) (q : Fin r → (ZMod p)[X]), (∀ i, Irreducible (q i)) →
          Associated (∏ i, q i) (red p f) →
          S p f = {d | ∃ I : Finset (Fin r), d = ∑ i ∈ I, (q i).natDegree}) ∧
        ∀ g : ℚ[X], g ∣ rat f → g.natDegree ∈ S p f) ∧
      ∀ T : Set ℕ, (∀ p ∈ T, p.Prime ∧ ¬ (p : ℤ) ∣ f.leadingCoeff) →
        (⋂ p ∈ T, S p f) = {0, f.natDegree} → Irreducible (rat f)) ∧
    (red 2 ex = X * (X ^ 3 + X ^ 2 + 1) ∧ Irreducible (X : (ZMod 2)[X]) ∧
      Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) ∧
    (red 3 ex = (X ^ 2 + 1) * (X ^ 2 + X + 2) ∧ Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) ∧
      Irreducible (X ^ 2 + X + 2 : (ZMod 3)[X])) ∧
    S 2 ex = {0, 1, 3, 4} ∧ S 3 ex = {0, 2, 4} ∧ Irreducible (rat ex) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun f hn ↦ ⟨fun p hp hl ↦ ?_, fun T hT h ↦ ?_⟩, ⟨ex_two, irreducible_X, cubic_irreducible⟩,
    ⟨ex_three, quadratic_irreducible, quadratic_irreducible'⟩, S_two, S_three, ex_irreducible⟩
  · have : Fact p.Prime := ⟨hp⟩
    have f0 : f ≠ 0 := by rintro rfl; simp at hn
    exact ⟨exists_factors hl, fun r q hq ha ↦ S_eq q hq ha, fun g hg ↦ degree_mem f0 hg hl⟩
  · refine irreducible_of_common hn T (fun p hp ↦ (hT p hp).2) fun d hd ↦ ?_
    have : d ∈ ⋂ p ∈ T, S p f := Set.mem_iInter₂.2 hd
    rwa [h] at this

end Arche.Lessons.Next.N1Factoring.Patterns
