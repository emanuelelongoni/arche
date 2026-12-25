import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-!
# When every slope is zero
-/

namespace Arche.Lessons.Next.N1Factoring.ZeroDerivative

open Polynomial

/-- In a finite field of characteristic `p` every element is a `p`th power. -/
theorem finite_field (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) :
    ∃ b : K, b ^ p = a := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  refine ⟨a ^ p ^ ((n : ℕ) - 1), ?_⟩
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel n.pos, ← hn, FiniteField.pow_card]

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

omit hp in
/-- Step 1. The derivative of a `p`th power is `0`. -/
theorem deriv_pow (g : K[X]) : derivative (g ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero, C_0, zero_mul, zero_mul]

omit hp in
/-- Step 1. If `f' = 0`, then `aᵢ = 0` for all `i` that `p` does not divide. -/
theorem coeff_zero {f : K[X]} (hf : derivative f = 0) {i : ℕ} (hi : ¬ p ∣ i) : f.coeff i = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h : i = 0 => hi (h ▸ dvd_zero p)
  have h := congrArg (fun q : K[X] => q.coeff j) hf
  simp only [coeff_derivative, Polynomial.coeff_zero] at h
  refine (mul_eq_zero.1 h).resolve_right fun h0 => hi ?_
  exact (CharP.cast_eq_zero_iff K p _).1 (by push_cast; exact h0)

/-- Part (a). -/
theorem part_a (hK : ∀ a : K, ∃ b, b ^ p = a) (f : K[X]) :
    derivative f = 0 ↔ ∃ g, f = g ^ p := by
  constructor
  · intro hf
    choose r hr using hK
    refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), C (r (f.coeff (p * j))) * X ^ j, ?_⟩
    -- the `p`th power of a sum is the sum of the `p`th powers
    have : ExpChar K[X] p := ExpChar.prime hp.out
    rw [sum_pow_char p]
    have h1 (j : ℕ) : (C (r (f.coeff (p * j))) * X ^ j : K[X]) ^ p =
        C (f.coeff (p * j)) * X ^ (p * j) := by
      rw [mul_pow, ← C_pow, hr, ← pow_mul, mul_comm j]
    simp_rw [h1]
    ext i
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hi : p ∣ i
    · obtain ⟨q, rfl⟩ := hi
      by_cases hq : q ∈ Finset.range (f.natDegree + 1)
      · rw [Finset.sum_eq_single_of_mem q hq fun j _ hj => ?_]
        · simp
        · exact ite_eq_right fun h => hj (Nat.eq_of_mul_eq_mul_left hp.out.pos h).symm
      · rw [Finset.mem_range, not_lt] at hq
        have h2 : f.coeff (p * q) = 0 := coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le hq (Nat.le_mul_of_pos_left q hp.out.pos))
        rw [h2]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        split_ifs with h
        · rw [← h, h2]
        · rfl
    · rw [coeff_zero p hf hi]
      refine (Finset.sum_eq_zero fun j _ => ite_eq_right ?_).symm
      rintro rfl; exact hi (dvd_mul_right p j)
  · rintro ⟨g, rfl⟩; exact deriv_pow p g

/-- Step 1. An irreducible polynomial has a derivative different from `0`. -/
theorem deriv_ne_zero (hK : ∀ a : K, ∃ b, b ^ p = a) {g : K[X]} (hg : Irreducible g) :
    derivative g ≠ 0 := fun h => by
  obtain ⟨q, rfl⟩ := (part_a p hK g).1 h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hp.out.one_le
  have h1 : q ^ p = q * q ^ k := by rw [hk, pow_succ']
  have hu : IsUnit q := by
    rcases hg.isUnit_or_isUnit h1 with h | h
    · exact h
    · have : k ≠ 0 := by have := hp.out.two_le; omega
      exact (isUnit_pow_iff this).1 h
  exact hg.not_isUnit (hu.pow p)

/-- Step 2. An irreducible polynomial does not divide its derivative. -/
theorem not_dvd_deriv (hK : ∀ a : K, ∃ b, b ^ p = a) {g : K[X]} (hg : Irreducible g) :
    ¬ g ∣ derivative g := fun h => by
  have h1 := degree_le_of_dvd h (deriv_ne_zero p hK hg)
  exact absurd h1 (not_le.2 (degree_derivative_lt hg.ne_zero))

/-- Part (b). -/
theorem part_b (hK : ∀ a : K, ∃ b, b ^ p = a) (f : K[X]) :
    (∃ g : K[X], 0 < g.natDegree ∧ g ^ 2 ∣ f) ↔
      ∃ g : K[X], 0 < g.natDegree ∧ g ∣ f ∧ g ∣ derivative f := by
  constructor
  · rintro ⟨g, hg, h, rfl⟩
    refine ⟨g, hg, ⟨g * h, by ring⟩, ⟨2 * derivative g * h + g * derivative h, ?_⟩⟩
    rw [derivative_mul, sq, derivative_mul]; ring
  · rintro ⟨q, hq, h1, h2⟩
    obtain ⟨g, hg, hgq⟩ := exists_irreducible_of_natDegree_pos hq
    obtain ⟨u, rfl⟩ := hgq.trans h1
    have h3 : g ∣ derivative g * u := by
      have h4 := dvd_sub (hgq.trans h2) (dvd_mul_right g (derivative u))
      rwa [derivative_mul, add_sub_cancel_right] at h4
    obtain ⟨v, rfl⟩ := (hg.prime.dvd_or_dvd h3).resolve_left (not_dvd_deriv p hK hg)
    exact ⟨g, hg.natDegree_pos, ⟨v, by ring⟩⟩

/-- Step 3. The factor `g` in `q = f / gcd(f, f')`, where `f = gᵐ u` and `g ∤ u`: it occurs exactly
once if `p ∤ m`, and not at all if `p ∣ m`. -/
theorem step3 (hK : ∀ a : K, ∃ b, b ^ p = a) {g u d q : K[X]} (hg : Irreducible g) (m : ℕ)
    (hu : ¬ g ∣ u) (h1 : d ∣ derivative (g ^ m * u))
    (h2 : ∀ e, e ∣ g ^ m * u → e ∣ derivative (g ^ m * u) → e ∣ d) (hq : g ^ m * u = d * q) :
    (¬ p ∣ m → g ∣ q ∧ ¬ g ^ 2 ∣ q) ∧ (p ∣ m → ¬ g ∣ q) := by
  constructor
  · intro hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.pos_of_ne_zero fun h : m = 0 => hm (h ▸ dvd_zero p))
    have hgk : g ^ k ≠ 0 := pow_ne_zero k hg.ne_zero
    have hd : derivative (g ^ (k + 1) * u) =
        g ^ k * (C ((k + 1 : ℕ) : K) * (derivative g * u) + g * derivative u) := by
      rw [derivative_mul, derivative_pow, Nat.add_sub_cancel]; ring
    -- `g` does not divide `m g' u`
    have hb : ¬ g ∣ C ((k + 1 : ℕ) : K) * (derivative g * u) + g * derivative u := by
      rw [dvd_add_left (dvd_mul_right _ _)]
      intro h
      have hc : IsUnit (C ((k + 1 : ℕ) : K)) := isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 =>
        hm ((CharP.cast_eq_zero_iff K p _).1 h0))
      rcases hg.prime.dvd_or_dvd ((hc.dvd_mul_left).1 h) with h | h
      · exact not_dvd_deriv p hK hg h
      · exact hu h
    obtain ⟨e, rfl⟩ : g ^ k ∣ d :=
      h2 _ ⟨g * u, by ring⟩ (hd ▸ dvd_mul_right _ _)
    have he : ¬ g ∣ e := fun h => hb (by
      rw [hd] at h1
      exact h.trans ((mul_dvd_mul_iff_left hgk).1 h1))
    have hq' : g * u = e * q := mul_left_cancel₀ hgk (by linear_combination hq)
    have hgq : g ∣ q := (hg.prime.dvd_or_dvd ⟨u, hq'.symm⟩).resolve_left he
    refine ⟨hgq, ?_⟩
    rintro ⟨r, rfl⟩
    exact hu ⟨e * r, mul_left_cancel₀ hg.ne_zero (by linear_combination hq')⟩
  · intro hm
    have hgm : g ^ m ≠ 0 := pow_ne_zero m hg.ne_zero
    have hd : derivative (g ^ m * u) = g ^ m * derivative u := by
      rw [derivative_mul, derivative_pow, (CharP.cast_eq_zero_iff K p m).2 hm]; simp
    obtain ⟨e, rfl⟩ : g ^ m ∣ d := h2 _ (dvd_mul_right _ _) (hd ▸ dvd_mul_right _ _)
    have hq' : u = e * q := mul_left_cancel₀ hgm (by linear_combination hq)
    exact fun h => hu (hq' ▸ h.mul_left e)

/-- Part (c). -/
theorem part_c (hK : ∀ a : K, ∃ b, b ^ p = a) {ι : Type*} (s : Finset ι) (g : ι → K[X])
    (m : ι → ℕ) (c : K) (hirr : ∀ i ∈ s, Irreducible (g i)) (hmon : ∀ i ∈ s, (g i).Monic)
    (hne : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) (f : K[X]) (hf : f = C c * ∏ i ∈ s, g i ^ m i)
    (hf' : derivative f ≠ 0) (d q : K[X]) (hd : d ∣ derivative f)
    (hgcd : ∀ e, e ∣ f → e ∣ derivative f → e ∣ d) (hq : f = d * q) :
    Associated q (∏ i ∈ s with ¬ p ∣ m i, g i) := by
  classical
  have hf0 : f ≠ 0 := fun h => hf' (by rw [h, derivative_zero])
  have hc : IsUnit (C c) := isUnit_C.2 (isUnit_iff_ne_zero.2 fun h => hf0 (by
    rw [hf, h, C_0, zero_mul]))
  have hq0 : q ≠ 0 := fun h => hf0 (by rw [hq, h, mul_zero])
  -- a prime dividing a product of powers of the `gⱼ` is associated to one of them
  have hdiv (t : Finset ι) (ht : t ⊆ s) (r : K[X]) (hr : Prime r)
      (h : r ∣ C c * ∏ i ∈ t, g i ^ m i) : ∃ j ∈ t, Associated r (g j) := by
    obtain ⟨j, hj, h1⟩ := (Prime.dvd_finsetProd_iff hr _).1 ((hc.dvd_mul_left).1 h)
    exact ⟨j, hj, hr.irreducible.associated_of_dvd (hirr j (ht hj)) (hr.dvd_of_dvd_pow h1)⟩
  have key (i : ι) (hi : i ∈ s) :
      (¬ p ∣ m i → g i ∣ q ∧ ¬ g i ^ 2 ∣ q) ∧ (p ∣ m i → ¬ g i ∣ q) := by
    have h1 : f = g i ^ m i * (C c * ∏ j ∈ s.erase i, g j ^ m j) := by
      rw [hf, ← Finset.mul_prod_erase s _ hi]; ring
    have h2 : ¬ g i ∣ C c * ∏ j ∈ s.erase i, g j ^ m j := fun h => by
      obtain ⟨j, hj, h3⟩ := hdiv _ (Finset.erase_subset i s) _ (hirr i hi).prime h
      obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
      exact hji (hne i hi j hj (eq_of_monic_of_associated (hmon i hi) (hmon j hj) h3)).symm
    exact step3 p hK (hirr i hi) (m i) h2 (h1 ▸ hd) (h1 ▸ hgcd) (h1 ▸ hq)
  refine associated_of_dvd_dvd ?_ ?_
  · -- every prime divides `q` at most once, and only if it divides the product
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hq0]
    intro r hr
    by_cases hrq : r ∣ q
    · obtain ⟨i, hi, hri⟩ := hdiv s subset_rfl r hr (hf ▸ hq ▸ hrq.mul_left d)
      have hgq : g i ∣ q := hri.symm.dvd.trans hrq
      have hpm : ¬ p ∣ m i := fun h => (key i hi).2 h hgq
      have h2 : ¬ r ^ 2 ∣ q := fun h => ((key i hi).1 hpm).2 ((hri.symm.pow_pow).dvd.trans h)
      have h3 : r ^ 1 ∣ ∏ i ∈ s with ¬ p ∣ m i, g i := by
        rw [pow_one]
        exact hri.dvd.trans (Finset.dvd_prod_of_mem g (Finset.mem_filter.2 ⟨hi, hpm⟩))
      have h4 : emultiplicity r q = (1 : ℕ) :=
        emultiplicity_eq_of_dvd_of_not_dvd (by rwa [pow_one]) h2
      rw [h4]
      exact pow_dvd_iff_le_emultiplicity.1 h3
    · rw [emultiplicity_eq_zero.2 hrq]; exact zero_le
  · -- the different `gᵢ` are prime to each other, and each divides `q`
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun i hi => ?_
    · have hi := (Finset.mem_filter.1 hi).1
      have hj := (Finset.mem_filter.1 hj).1
      refine ((hirr i hi).coprime_iff_not_dvd).2 fun h => hij (hne i hi j hj ?_)
      exact eq_of_monic_of_associated (hmon i hi) (hmon j hj)
        ((hirr i hi).associated_of_dvd (hirr j hj) h)
    · obtain ⟨hi, hpm⟩ := Finset.mem_filter.1 hi
      exact ((key i hi).1 hpm).1

omit hp in
/-- ring.factoring.zero-derivative.proof: every finite field of characteristic `p` satisfies the
hypothesis on `K`, and under this hypothesis (a), (b) and (c) hold. In (c) `d` is any greatest
common divisor of `f` and `f'`, and `q` is the quotient `f / d`. -/
theorem zero_derivative (hprime : p.Prime) :
    (∀ (F : Type*) [Field F] [Finite F] [CharP F p] (a : F), ∃ b : F, b ^ p = a) ∧
    ((∀ a : K, ∃ b, b ^ p = a) →
      (∀ f : K[X], derivative f = 0 ↔ ∃ g, f = g ^ p) ∧
      (∀ f : K[X], f ≠ 0 → ((∃ g : K[X], 0 < g.natDegree ∧ g ^ 2 ∣ f) ↔
        ∃ g : K[X], 0 < g.natDegree ∧ g ∣ f ∧ g ∣ derivative f)) ∧
      ∀ (ι : Type*) (s : Finset ι) (g : ι → K[X]) (m : ι → ℕ) (c : K) (f : K[X]),
        (∀ i ∈ s, Irreducible (g i)) → (∀ i ∈ s, (g i).Monic) →
        (∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j) → f = C c * ∏ i ∈ s, g i ^ m i →
        derivative f ≠ 0 → ∀ d q : K[X], d ∣ f → d ∣ derivative f →
        (∀ e, e ∣ f → e ∣ derivative f → e ∣ d) → f = d * q →
        Associated q (∏ i ∈ s with ¬ p ∣ m i, g i)) := by
  have : Fact p.Prime := ⟨hprime⟩
  exact ⟨fun F _ _ _ a => finite_field F p a, fun hK => ⟨part_a p hK, fun f _ => part_b p hK f,
    fun ι s g m c f h1 h2 h3 h4 h5 d q _ h7 h8 h9 =>
      part_c p hK s g m c h1 h2 h3 f h4 h5 d q h7 h8 h9⟩⟩

end Arche.Lessons.Next.N1Factoring.ZeroDerivative
