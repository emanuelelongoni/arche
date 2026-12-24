import Arche.Lessons.DedekindZeta.Quadratic
import Arche.Lessons.DedekindZeta.GaussSum
import Arche.Lessons.DedekindZeta.SharedFiniteSums

/-! Dirichlet's class number formula with finite sums: `nt.dedekind-zeta.finite-sums.proof`. -/

namespace Arche.Lessons.DedekindZeta.FiniteSums
open Finset Filter
open Arche.Lessons.AnalyticPrimes Arche.Lessons.DedekindZeta.SharedCharacters
open Arche.Lessons.DedekindZeta.SharedQuadratic Arche.Lessons.DedekindZeta.SharedFiniteSums
open scoped Topology
noncomputable section

section Formula
open NumberField Module Units
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2) (hD : discr K < 0)
  {χ : DirichletCharacter ℂ (discr K).natAbs} (hχ : ∀ n : ℕ, 0 < n → χ n = chi K n)

set_option quotPrecheck false in
/-- The number `|D|`. -/
local notation "𝔪" => (discr K).natAbs

include h2 hD in
lemma three_le : 3 ≤ 𝔪 ∧ (𝔪 % 2 = 0 → 𝔪 % 4 = 0) := by
  have := (QuadraticCharacter.fundamental h2).1
  omega

include h2 hD hχ

/-- `χ(-1) = -1`. -/
lemma neg_values {a : ℕ} (h0 : 0 < a) (h1 : a < 𝔪) : chi K (𝔪 - a) = -chi K a := by
  obtain ⟨-, -, -, -, H₀⟩ := Quadratic.quadratic K h2
  have n1 := (H₀ χ hχ).2.2.2.1 hD
  have : ((chi K (𝔪 - a) : ℤ) : ℂ) = ((-chi K a : ℤ) : ℂ) := by
    rw [← hχ _ (by omega), Nat.cast_sub h1.le, ZMod.natCast_self, zero_sub, ← neg_one_mul, map_mul,
      n1, hχ a h0]
    push_cast; ring
  exact_mod_cast this

omit h2 hD in
lemma value_zero {a : ℕ} (h0 : 0 < a) (h : ¬ a.Coprime 𝔪) : chi K a = 0 := by
  have : ((chi K a : ℤ) : ℂ) = 0 := by
    rw [← hχ a h0]
    exact χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
  exact_mod_cast this

/-- The Gauss sums of `χ` are `i` times sums of sines. -/
lemma sine_sum (n : ℕ) : ∑ a ∈ Icc 1 𝔪, χ a * Complex.exp (2 * Real.pi * Complex.I * n * a / 𝔪) =
    Complex.I * ((∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.sin (2 * Real.pi * n * (a / 𝔪)) : ℝ) : ℂ) := by
  obtain ⟨m3, -⟩ := three_le h2 hD
  have m0 : (𝔪 : ℝ) ≠ 0 := by exact_mod_cast (show 𝔪 ≠ 0 by omega)
  have cosines : ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.cos (2 * Real.pi * n * (a / 𝔪)) = 0 := by
    have : ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.cos (2 * Real.pi * n * (a / 𝔪)) =
        ∑ a ∈ Icc 1 (𝔪 - 1), -((chi K a : ℝ) * Real.cos (2 * Real.pi * n * (a / 𝔪))) := by
      refine sum_nbij' (fun a => 𝔪 - a) (fun a => 𝔪 - a) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_Icc]
      · omega
      · omega
      · omega
      · omega
      · intro a ha
        rw [neg_values h2 hD hχ (by omega) (by omega), Nat.cast_sub (by omega), sub_div, div_self m0,
          show 2 * Real.pi * n * (1 - a / 𝔪) = n * (2 * Real.pi) - 2 * Real.pi * n * (a / 𝔪) by ring,
          Real.cos_nat_mul_two_pi_sub]
        push_cast; ring
    rw [sum_neg_distrib] at this
    linarith
  have top : Icc 1 𝔪 = insert 𝔪 (Icc 1 (𝔪 - 1)) := by ext; simp; omega
  have χm : χ (𝔪 : ZMod 𝔪) = 0 := by
    rw [hχ 𝔪 (by omega), value_zero hχ (by omega) (by rw [Nat.coprime_self]; omega), Int.cast_zero]
  rw [top, sum_insert (by simp; omega), χm, zero_mul, zero_add]
  have : ∑ a ∈ Icc 1 (𝔪 - 1), χ a * Complex.exp (2 * Real.pi * Complex.I * n * a / 𝔪) =
      ((∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.cos (2 * Real.pi * n * (a / 𝔪)) : ℝ) : ℂ) +
      Complex.I * ((∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.sin (2 * Real.pi * n * (a / 𝔪)) : ℝ) : ℂ) := by
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [hχ a (by simp at ha; omega), show 2 * (Real.pi : ℂ) * Complex.I * n * a / 𝔪 =
      (2 * Real.pi * n * (a / 𝔪)) * Complex.I by ring, Complex.exp_mul_I]
    ring
  rw [this, cosines, Complex.ofReal_zero, zero_add]

/-- Step 2. `G L(1, χ) = -(π/m) S` with `|G| = √m`. -/
theorem step_two : ∃ G : ℝ, |G| = √𝔪 ∧ (G : ℂ) * χ.LFunction 1 =
    ((-(Real.pi / 𝔪) * (∑ a ∈ Icc 1 (𝔪 - 1), (a : ℤ) * chi K a : ℤ) : ℝ) : ℂ) := by
  obtain ⟨m3, -⟩ := three_le h2 hD
  have m0 : (0 : ℝ) < 𝔪 := by exact_mod_cast (show 0 < 𝔪 by omega)
  obtain ⟨-, -, -, -, H₀⟩ := Quadratic.quadratic K h2
  obtain ⟨prim, ne1, -⟩ := H₀ χ hχ
  obtain ⟨gauss, norm⟩ := GaussSum.gaussSum 𝔪 χ prim
  let G : ℝ := ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.sin (2 * Real.pi * (1 : ℕ) * (a / 𝔪))
  have hg : GaussSum.g χ = Complex.I * G := by
    rw [← sine_sum h2 hD hχ 1, GaussSum.g]; simp
  refine ⟨G, ?_, ?_⟩
  · rw [← norm, hg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  -- `∑ χ(a) sin(2πna/m) = χ(n) G`
  have sines (n : ℕ) (hn : 0 < n) :
      ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * Real.sin (2 * Real.pi * n * (a / 𝔪)) = chi K n * G := by
    have h := gauss n
    simp only [Int.cast_natCast] at h
    rw [sine_sum h2 hD hχ n, hg, hχ n hn, map_intCast] at h
    have := mul_left_cancel₀ Complex.I_ne_zero (h.trans (by ring :
      _ = Complex.I * ((chi K n : ℂ) * G)))
    exact_mod_cast this
  -- divide by `n` and add over `n`
  have left := (tendsto_LFunction χ ne1 (s := 1) (by simp)).const_mul (G : ℂ)
  have right : Tendsto (fun N => ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) *
      ∑ n ∈ range N, Real.sin (2 * Real.pi * (n + 1) * (a / 𝔪)) / (n + 1)) atTop
      (𝓝 (∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * (Real.pi * (1 / 2 - a / 𝔪)))) := by
    refine tendsto_finsetSum _ fun a ha => (sin_series ?_ ?_).const_mul _
    · have : 0 < a := by simp at ha; omega
      positivity
    · rw [div_lt_one m0]; exact_mod_cast (show a < 𝔪 by simp at ha; omega)
  have eq (N : ℕ) : (G : ℂ) * Characters.partialSums χ N 1 = ((∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) *
      ∑ n ∈ range N, Real.sin (2 * Real.pi * (n + 1) * (a / 𝔪)) / (n + 1) : ℝ) : ℂ) := by
    have : ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) *
        ∑ n ∈ range N, Real.sin (2 * Real.pi * (n + 1) * (a / 𝔪)) / (n + 1) =
        ∑ n ∈ range N, G * (chi K (n + 1) / (n + 1)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      have := sines (n + 1) (by omega)
      push_cast at this
      rw [mul_div_assoc', mul_comm G, ← this, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [this, Characters.partialSums, mul_sum]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    have := hχ (n + 1) (by omega)
    push_cast at this
    rw [this, Complex.cpow_neg_one, div_eq_mul_inv]
  have lim := tendsto_nhds_unique (left.congr eq) ((Complex.continuous_ofReal.tendsto _).comp right)
  rw [lim]
  congr 1
  -- `∑ χ(a) = 0`
  have zero : ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) = 0 := by
    have z := pairs (m := 𝔪) (chi K) (fun a ha => value_zero hχ (by omega) (fun h => by
      have := Nat.Coprime.eq_one_of_dvd h ⟨2, by omega⟩; omega))
    rw [sum_eq_zero (s := H 𝔪) (fun a ha => by
      rw [mem_H] at ha; rw [neg_values h2 hD hχ (by omega) (by omega)]; ring)] at z
    exact_mod_cast z
  have : ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) * (Real.pi * (1 / 2 - a / 𝔪)) =
      Real.pi / 2 * ∑ a ∈ Icc 1 (𝔪 - 1), (chi K a : ℝ) -
      Real.pi / 𝔪 * ∑ a ∈ Icc 1 (𝔪 - 1), (a : ℝ) * chi K a := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this, zero]
  push_cast; ring

/-- Step 3. `(2 - χ(2)) S = -m A`. -/
theorem step_three : (2 - chi K 2) * ∑ a ∈ Icc 1 (𝔪 - 1), (a : ℤ) * chi K a =
    -(𝔪 * ∑ a ∈ H 𝔪, chi K a) := by
  obtain ⟨m3, four⟩ := three_le h2 hD
  obtain ⟨val, -, mul, -, H₀⟩ := Quadratic.quadratic K h2
  have neg : ∀ a, 0 < a → a < 𝔪 → chi K (𝔪 - a) = -chi K a := fun a => neg_values h2 hD hχ
  rcases Nat.mod_two_eq_zero_or_one 𝔪 with hm | hm
  · have two : chi K 2 = 0 := value_zero hχ (by omega) (by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega)
    have m4 := four hm
    rw [two, sub_zero]
    have half : ((𝔪 / 2 : ℕ) : ZMod 𝔪) + (𝔪 / 2 : ℕ) = 0 := by
      rw [← Nat.cast_add, show 𝔪 / 2 + 𝔪 / 2 = 𝔪 by omega, ZMod.natCast_self]
    refine even_case hm (value_zero hχ (by omega) ?_) fun a ha => ?_
    · intro h
      have := Nat.Coprime.eq_one_of_dvd h (Nat.div_dvd_of_dvd (by omega)); omega
    rw [mem_H] at ha
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
    · rw [value_zero hχ (by omega), value_zero hχ (by omega), neg_zero]
      · exact fun h => by have := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ 𝔪 by omega); rw [h] at this; omega
      · exact fun h => by have := Nat.dvd_gcd (show 2 ∣ a + 𝔪 / 2 by omega) (show 2 ∣ 𝔪 by omega); rw [h] at this; omega
    -- `c = 1 + m/2` has `c² ≡ 1`, so `χ(c) = ±1`, and `χ(c) = 1` is impossible
    let c : ZMod 𝔪 := 1 + (𝔪 / 2 : ℕ)
    have quarter : ((𝔪 / 2 : ℕ) : ZMod 𝔪) * (𝔪 / 2 : ℕ) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨𝔪 / 4, by
        obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero m4
        rw [hr, show 4 * r / 2 = 2 * r by omega, show 4 * r / 4 = r by omega]; ring⟩
    have cc : c * c = 1 := by
      simp only [c]; linear_combination half + quarter
    have χc : χ c = 1 ∨ χ c = -1 := by
      rw [← mul_self_eq_one_iff, ← map_mul, cc, map_one]
    have not_one : χ c ≠ 1 := by
      intro h1
      refine (H₀ χ hχ).1 (𝔪 / 2) (by omega) ⟨Nat.div_dvd_of_dvd (by omega), fun n _ hn => ?_⟩
      obtain ⟨k, hk⟩ := hn.symm.dvd
      have e : (n : ZMod 𝔪) = 1 + (𝔪 / 2 : ℕ) * k := by
        rw [show n = 1 + (𝔪 / 2 : ℕ) * k by linarith, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Int.cast_one]
      obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · rw [e]; push_cast
        rw [show (1 : ZMod 𝔪) + (𝔪 / 2 : ℕ) * (2 * j) = 1 by linear_combination (j : ZMod 𝔪) * half, map_one]
      · rw [e]; push_cast
        rw [show (1 : ZMod 𝔪) + (𝔪 / 2 : ℕ) * (2 * j + 1) = c by
          simp only [c]; linear_combination (j : ZMod 𝔪) * half, h1]
    have shift : (a : ZMod 𝔪) + (𝔪 / 2 : ℕ) = a * c := by
      obtain ⟨b, hb⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
      simp only [c]; rw [hb]; push_cast; linear_combination -(b : ZMod 𝔪) * half
    have : ((chi K (a + 𝔪 / 2) : ℤ) : ℂ) = ((-chi K a : ℤ) : ℂ) := by
      rw [← hχ _ (by omega), Nat.cast_add, shift, map_mul, χc.resolve_left not_one, hχ a (by omega)]
      push_cast; ring
    exact_mod_cast this
  · refine odd_case (fun a b ha hb => mul a b ha hb) neg hm ?_
    have nz : chi K 2 ≠ 0 := by
      intro h
      have := hχ 2 (by omega)
      rw [h, Int.cast_zero] at this
      have u : IsUnit ((2 : ℕ) : ZMod 𝔪) := (ZMod.isUnit_iff_coprime 2 𝔪).mpr (by
        rw [Nat.coprime_two_left, Nat.odd_iff]; exact hm)
      exact (u.map χ).ne_zero this
    rcases val 2 Nat.prime_two with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; norm_num
    · rw [h]; norm_num
    · exact absurd h nz

end Formula

section Roots
open NumberField Module Units Polynomial
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
include h2

lemma totient_le {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) : n.totient ≤ 2 := by
  rw [← h2, ← natDegree_cyclotomic n ℚ, cyclotomic_eq_minpoly_rat hζ hn]
  exact minpoly.natDegree_le ζ

/-- A quadratic field that contains a primitive root of unity of order `n` with `φ(n) = 2`
is the cyclotomic field. -/
lemma isCyclotomic {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : n.totient = 2) :
    IsCyclotomicExtension {n} ℚ K := by
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have fr : finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = finrank ℚ K := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ),
      ← cyclotomic_eq_minpoly_rat hζ (NeZero.pos n), natDegree_cyclotomic, hn, h2]
  have top : IntermediateField.adjoin ℚ {ζ} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [fr, IntermediateField.finrank_top'])
  rw [top] at this
  exact IsCyclotomicExtension.equiv {n} ℚ _ IntermediateField.topEquiv

/-- There are two roots of unity in `K` for `|D| > 4`. -/
lemma torsion_two (hm : 4 < (discr K).natAbs) : torsionOrder K = 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := torsion K)
  have w0 := torsionOrder_pos K
  have prim : IsPrimitiveRoot ((g : (𝓞 K)ˣ) : K) (torsionOrder K) := by
    have : IsPrimitiveRoot g (torsionOrder K) := by
      rw [torsionOrder, ← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact IsPrimitiveRoot.orderOf g
    have h1 := this.map_of_injective (f := (torsion K).subtype) Subtype.val_injective
    have h2 := h1.map_of_injective (f := Units.coeHom (𝓞 K)) Units.val_injective
    exact h2.map_of_injective (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  have no4 : ¬ 4 ∣ torsionOrder K := by
    rintro ⟨r, hr⟩
    have : IsCyclotomicExtension {2 ^ 2} ℚ K :=
      isCyclotomic h2 (prim.pow w0 (show _ = r * 2 ^ 2 by rw [hr]; ring)) (by decide)
    have := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 K
    rw [this, show Nat.totient (2 ^ 2) = 2 by decide] at hm
    norm_num at hm
  have no3 : ¬ 3 ∣ torsionOrder K := by
    rintro ⟨r, hr⟩
    have : IsCyclotomicExtension {3} ℚ K :=
      isCyclotomic h2 (prim.pow w0 (show _ = r * 3 by rw [hr]; ring)) (by decide)
    have := IsCyclotomicExtension.Rat.discr_prime 3 K
    rw [this] at hm
    norm_num at hm
  obtain ⟨r, hr⟩ := (even_torsionOrder K).two_dvd
  by_cases r1 : r = 1
  · rw [hr, r1, mul_one]
  obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd r1
  have a := totient_le h2 (prim.pow w0 (show _ = (2 * t) * p by rw [hr]; ring)) hp.pos
  rw [Nat.totient_prime hp] at a
  have : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  rcases this with rfl | rfl
  · exact absurd ⟨t, by rw [hr]; ring⟩ no4
  · exact absurd ⟨2 * t, by rw [hr]; ring⟩ no3
end Roots

open NumberField Module Units in
/-- nt.dedekind-zeta.finite-sums.proof. Parts (a) and (b) for every number field of degree `2`
with a negative discriminant, and the simpler form for `|D| > 4`. The values `χ(a)` are
`chi K a`; by `nt.dedekind-zeta.quadratic` they are the values of a Dirichlet character. -/
theorem finite_sums (K : Type*) [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
    (hD : discr K < 0) :
    (classNumber K : ℚ) = torsionOrder K / (2 * (discr K).natAbs) *
      |∑ a ∈ Icc 1 ((discr K).natAbs - 1), (a : ℚ) * chi K a| ∧
    (classNumber K : ℚ) = torsionOrder K / (2 * (2 - chi K 2)) *
      |∑ a ∈ Icc 1 ((discr K).natAbs - 1) with 2 * a < (discr K).natAbs, (chi K a : ℚ)| ∧
    (4 < (discr K).natAbs → torsionOrder K = 2 ∧ (classNumber K : ℚ) = 1 / (2 - chi K 2) *
      |∑ a ∈ Icc 1 ((discr K).natAbs - 1) with 2 * a < (discr K).natAbs, (chi K a : ℚ)|) := by
  obtain ⟨χ, hχ, -⟩ := (Quadratic.quadratic K h2).2.2.2.1
  obtain ⟨G, hG, e⟩ := step_two h2 hD hχ
  have three := step_three h2 hD hχ
  have m3 := (three_le h2 hD).1
  have val := ((Quadratic.quadratic K h2).2.2.2.2 χ hχ).2.2.2.2.2.2 hD
  have w0 : (0 : ℝ) < torsionOrder K := by exact_mod_cast torsionOrder_pos K
  have m_eq : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [m_eq] at val
  have m0 : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast (show 0 < (discr K).natAbs by omega)
  generalize hS : ∑ a ∈ Icc 1 ((discr K).natAbs - 1), (a : ℤ) * chi K a = S at e three
  have hS' : ∑ a ∈ Icc 1 ((discr K).natAbs - 1), (a : ℚ) * chi K a = S := by
    rw [← hS]; push_cast; rfl
  have hA' : ∑ a ∈ Icc 1 ((discr K).natAbs - 1) with 2 * a < (discr K).natAbs, (chi K a : ℚ) =
      (∑ a ∈ H (discr K).natAbs, chi K a : ℤ) := by push_cast; rfl
  generalize ∑ a ∈ H (discr K).natAbs, chi K a = A at three hA'
  rw [hS', hA']
  have w := torsion_two h2
  rw [val, ← Complex.ofReal_mul, Complex.ofReal_inj] at e
  clear val hχ χ hS hS' hA' m_eq
  generalize (discr K).natAbs = m at *
  -- part (a)
  have a : (classNumber K : ℝ) = torsionOrder K / (2 * m) * |(S : ℝ)| := by
    have := congrArg abs e
    rw [abs_mul, abs_mul, hG, abs_neg, abs_of_pos (show (0 : ℝ) < Real.pi / m by positivity),
      abs_of_nonneg (by positivity)] at this
    have sq := Real.mul_self_sqrt m0.le
    have s0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
    field_simp at this ⊢
    linarith
  have a' : (classNumber K : ℚ) = torsionOrder K / (2 * m) * |(S : ℚ)| := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact_mod_cast a
  -- part (b)
  have two : 0 < 2 - chi K 2 := by
    rcases (Quadratic.quadratic K h2).1 2 Nat.prime_two with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [h] <;> norm_num
  have b : (classNumber K : ℚ) = torsionOrder K / (2 * (2 - chi K 2)) * |(A : ℚ)| := by
    have two' : (0 : ℚ) < 2 - chi K 2 := by exact_mod_cast two
    have m0' : (0 : ℚ) < m := by exact_mod_cast m0
    have := congrArg (fun x : ℤ => |(x : ℚ)|) three
    push_cast at this
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos two', abs_of_pos m0'] at this
    rw [a']
    field_simp
    linear_combination (torsionOrder K : ℚ) * this
  refine ⟨a', b, fun hm => ?_⟩
  refine ⟨w hm, ?_⟩
  rw [b, w hm]
  push_cast
  field_simp

end
end Arche.Lessons.DedekindZeta.FiniteSums
