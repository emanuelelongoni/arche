import Arche.Lessons.DedekindZeta.SharedPrimes
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! The splitting of the prime numbers in a quadratic field and the function `χ_D` of
`nt.dedekind-zeta.quadratic`: definitions and auxiliary facts that several certificates of the
family share. The three cases are what the atoms cite from `nt.ideals.split`. -/

namespace Arche.Lessons.DedekindZeta.SharedQuadratic
open NumberField Ideal IsDedekindDomain Module
open Arche.Lessons.DedekindZeta.SharedPrimes
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- `p𝓞` is a product of two different prime ideals. -/
def Splits (p : ℕ) : Prop := ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
  span {(p : 𝓞 K)} = P * Q

/-- `p𝓞` is a prime ideal. -/
def Inert (p : ℕ) : Prop := (span {(p : 𝓞 K)}).IsPrime

/-- `p𝓞` is the square of a prime ideal. -/
def Ramifies (p : ℕ) : Prop := ∃ P : Ideal (𝓞 K), P.IsPrime ∧ span {(p : 𝓞 K)} = P ^ 2

open scoped Classical in
/-- The value `χ_D(p)` at a prime number: `1`, `-1` or `0` in the three cases. -/
def value (p : ℕ) : ℤ := if Splits K p then 1 else if Inert K p then -1 else 0

/-- The function `χ_D` on the positive integers: multiplicative in all products. -/
def chi (n : ℕ) : ℤ := n.factorization.prod fun p k => value K p ^ k

omit [NumberField K] in
lemma chi_one : chi K 1 = 1 := by simp [chi]

omit [NumberField K] in
lemma chi_mul {k n : ℕ} (hk : k ≠ 0) (hn : n ≠ 0) : chi K (k * n) = chi K k * chi K n := by
  rw [chi, Nat.factorization_mul hk hn, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
  rfl

omit [NumberField K] in
lemma chi_prime {p : ℕ} (hp : p.Prime) : chi K p = value K p := by
  rw [chi, hp.factorization, Finsupp.prod_single_index (by simp), pow_one]

/-- The numbers `g`, `e`, `f` for the prime number `p`. -/
structure Numbers (p g e f : ℕ) : Prop where
  count : (Over K p).ncard = g
  ram : ∀ P ∈ Over K p, P.ramificationIdx ℤ = e
  norm : ∀ P ∈ Over K p, absNorm P = p ^ f
  inertia : ∀ P ∈ Over K p, P.inertiaDeg ℤ = f

variable {K}

omit [NumberField K] in
lemma map_span_prime (p : ℕ) :
    Ideal.map (algebraMap ℤ (𝓞 K)) (span {(p : ℤ)}) = span {(p : 𝓞 K)} := by
  rw [map_span, Set.image_singleton]; simp

lemma factorisation {p g e f : ℕ} (hp : p.Prime) (h : Numbers K p g e f) :
    span {(p : 𝓞 K)} = ∏ P ∈ (over_finite K hp).toFinset, P ^ e := by
  have := maximal hp
  rw [← map_span_prime, map_algebraMap_eq_finsetProd_pow (bot_ne hp)]
  refine Finset.prod_congr (by ext P; simp) fun P hP => ?_
  rw [h.ram P (by simpa using hP)]

lemma not_prime_mul {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hQ : Q.IsPrime) (h0 : P * Q ≠ ⊥) :
    ¬ (P * Q).IsPrime := by
  intro h
  have P0 : P ≠ 0 := left_ne_zero_of_mul h0
  have Q0 : Q ≠ 0 := right_ne_zero_of_mul h0
  rcases h.mul_le.mp le_rfl with a | a
  · have e : P * Q = P * 1 := by rw [mul_one]; exact le_antisymm mul_le_left a
    exact hQ.ne_top (by simpa using mul_left_cancel₀ P0 e)
  · have e : P * Q = 1 * Q := by rw [one_mul]; exact le_antisymm mul_le_right a
    exact hP.ne_top (by simpa using mul_right_cancel₀ Q0 e)

omit [NumberField K] in
/-- The three cases exclude each other, so `χ_D` has the values `1`, `-1`, `0` in them. -/
lemma value_splits {p : ℕ} (h : Splits K p) : value K p = 1 := by simp [value, h]

lemma span_ne {p : ℕ} (hp : p.Prime) : span {(p : 𝓞 K)} ≠ ⊥ := by
  simpa using hp.ne_zero

lemma value_inert {p : ℕ} (hp : p.Prime) (h : Inert K p) : value K p = -1 := by
  have : ¬ Splits K p := by
    rintro ⟨P, Q, hP, hQ, -, e⟩
    exact not_prime_mul hP hQ (e ▸ span_ne hp) (e ▸ h)
  simp [value, h, this]

lemma value_ramifies {p : ℕ} (hp : p.Prime) (h : Ramifies K p) : value K p = 0 := by
  obtain ⟨R, hR, e⟩ := h
  have ne : R * R ≠ ⊥ := by rw [← sq, ← e]; exact span_ne hp
  have R0 : R ≠ ⊥ := left_ne_zero_of_mul ne
  have a : ¬ Inert K p := by
    intro h
    rw [Inert, e, sq] at h
    exact not_prime_mul hR hR ne h
  have b : ¬ Splits K p := by
    rintro ⟨P, Q, hP, hQ, hne, e'⟩
    have := hR.isMaximal R0
    rw [e] at e'
    have hP' : R = P := this.eq_of_le hP.ne_top (hP.le_of_pow_le (e' ▸ mul_le_left))
    have hQ' : R = Q := this.eq_of_le hQ.ne_top (hQ.le_of_pow_le (e' ▸ mul_le_right))
    exact hne (hP'.symm.trans hQ')
  simp [value, a, b]

/-- The decomposition law in a quadratic field. -/
theorem cases (h2 : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    (Numbers K p 2 1 1 ∧ Splits K p ∧ value K p = 1) ∨
    (Numbers K p 1 1 2 ∧ Inert K p ∧ value K p = -1) ∨
    (Numbers K p 1 2 1 ∧ Ramifies K p ∧ value K p = 0) := by
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := h2 }
  have := maximal hp
  let pp := span {(p : ℤ)}
  have main := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pp (𝓞 K) Gal(K/ℚ)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, h2] at main
  have N : Numbers K p (Over K p).ncard (pp.ramificationIdxIn (𝓞 K)) (pp.inertiaDegIn (𝓞 K)) := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rintro P ⟨h1, h2⟩
    · rw [← ramificationIdxIn_eq_ramificationIdx pp P Gal(K/ℚ)]
    · rw [← pow_inertiaDeg p P, ← inertiaDegIn_eq_inertiaDeg pp P Gal(K/ℚ)]
    · rw [← inertiaDegIn_eq_inertiaDeg pp P Gal(K/ℚ)]
  change (Over K p).ncard * _ = 2 at main
  generalize (Over K p).ncard = g at main N
  generalize pp.ramificationIdxIn (𝓞 K) = e at main N
  generalize pp.inertiaDegIn (𝓞 K) = f at main N
  have fac := factorisation hp N
  have three : (g = 2 ∧ e = 1 ∧ f = 1) ∨ (g = 1 ∧ e = 1 ∧ f = 2) ∨ (g = 1 ∧ e = 2 ∧ f = 1) := by
    have hg : g ∣ 2 := ⟨_, main.symm⟩
    have he : e ∣ 2 := ⟨g * f, by rw [← main]; ring⟩
    have hf : f ∣ 2 := ⟨g * e, by rw [← main]; ring⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with rfl | rfl <;>
      rcases (Nat.dvd_prime Nat.prime_two).mp he with rfl | rfl <;>
      rcases (Nat.dvd_prime Nat.prime_two).mp hf with rfl | rfl <;> simp_all
  rcases three with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨P, Q, ne, hPQ⟩ := Set.ncard_eq_two.mp N.count
    have hS : Splits K p := by
      refine ⟨P, Q, ?_, ?_, ne, ?_⟩
      · exact (show P ∈ Over K p by rw [hPQ]; simp).1
      · exact (show Q ∈ Over K p by rw [hPQ]; simp).1
      · have : (over_finite K hp).toFinset = {P, Q} := by ext; simp [hPQ]
        rw [fac, this, Finset.prod_pair ne, pow_one, pow_one]
    exact .inl ⟨N, hS, value_splits hS⟩
  · obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp N.count
    have hI : Inert K p := by
      have : (over_finite K hp).toFinset = {P} := by ext; simp [hP]
      rw [Inert, fac, this, Finset.prod_singleton, pow_one]
      exact (show P ∈ Over K p by rw [hP]; simp).1
    exact .inr (.inl ⟨N, hI, value_inert hp hI⟩)
  · obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp N.count
    have hR : Ramifies K p := by
      refine ⟨P, (show P ∈ Over K p by rw [hP]; simp).1, ?_⟩
      have : (over_finite K hp).toFinset = {P} := by ext; simp [hP]
      rw [fac, this, Finset.prod_singleton]
    exact .inr (.inr ⟨N, hR, value_ramifies hp hR⟩)

/-- `χ_D(p) = 0` exactly for the prime numbers `p` that divide the discriminant. -/
theorem value_eq_zero_iff (h2 : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    value K p = 0 ↔ (p : ℤ) ∣ discr K := by
  have key := not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)
  have mx := maximal hp
  have ne : (Over K p).Nonempty := by
    obtain ⟨⟨P, hP⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
    exact ⟨P, hP⟩
  have max {P : Ideal (𝓞 K)} (hP : P ∈ Over K p) : P.IsMaximal :=
    hP.1.isMaximal (ne_bot_of_mem_primesOver (bot_ne hp) hP)
  rcases cases h2 hp with ⟨N, -, v⟩ | ⟨N, -, v⟩ | ⟨N, -, v⟩
  · simp only [v, one_ne_zero, false_iff]
    rw [key]
    intro P hP hL
    have := hP.isPrime
    exact ramificationIdx_eq_one_iff.mp (N.ram P ⟨hP.isPrime, hL⟩)
  · simp only [v, neg_eq_zero, one_ne_zero, false_iff]
    rw [key]
    intro P hP hL
    have := hP.isPrime
    exact ramificationIdx_eq_one_iff.mp (N.ram P ⟨hP.isPrime, hL⟩)
  · simp only [v, true_iff]
    by_contra h
    obtain ⟨P, hP⟩ := ne
    have := hP.1
    have a := ramificationIdx_eq_one_iff.mpr (key.mp h P (max hP) hP.2)
    rw [N.ram P hP] at a
    omega

/-- The factor of `ζ_K(s)` at `p` is the factor of `ζ(s)` times the factor of `L(s, χ_D)`. -/
theorem localFactor_eq (h2 : finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    localFactor K p s = (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (value K p : ℂ) * (p : ℂ) ^ (-s))⁻¹ := by
  rcases cases h2 hp with ⟨N, -, v⟩ | ⟨N, -, v⟩ | ⟨N, -, v⟩ <;>
    rw [localFactor_const K hp N.norm, N.count, v]
  · simp [sq]
  · have : ((p ^ 2 : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul]
    rw [this, pow_one, ← mul_inv]
    congr 1
    push_cast
    ring
  · simp

end
end Arche.Lessons.DedekindZeta.SharedQuadratic
