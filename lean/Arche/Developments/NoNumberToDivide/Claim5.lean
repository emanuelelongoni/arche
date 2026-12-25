import Arche.Lessons.First.W8Whole.CubicSplitting
import Arche.Lessons.First.W8Whole.Index
import Arche.Lessons.First.W8Whole.QuadraticDiscriminant

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the pause
on the index.

`K d` is the field `ℚ(√d)` and `root d` is `√d` in it. `𝓞 (K d)` is the ring of whole numbers, and
`wholes (K d)` is its additive group, as a subgroup of `K d`. The first theorems hold for every
squarefree `d` with the remainder `5` modulo `8`; the certificate is the case `d = 5`.
-/

open NumberField Polynomial Module
open Arche.Lessons.First.W8Whole
open CubicSplitting Index IntegralBasis TraceForm QuadraticDiscriminant
open Arche.Lessons.QuadraticIdeals.Integers (K)

section general
variable (d : ℤ) [no : Fact (¬ IsSquare d)]

omit no in
theorem deg_two : finrank ℚ (K d) = 2 := QuadraticAlgebra.finrank_eq_two _ _

/-- The group of the numbers `a + b √d` with integers `a, b`. -/
def small : AddSubgroup (K d) := combos ![1, root d]

theorem mem_small (z : K d) : z ∈ small d ↔ ∃ a b : ℤ, z = a + b * root d := by
  rw [small, mem_combos]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x 0, x 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨![a, b], by simp [Fin.sum_univ_two]⟩

variable {d} (sf : Squarefree d) (h8 : d % 8 = 5)
include sf h8

theorem int_basis : IsIntegralBasis ![1, (1 + root d) / 2] :=
  ((field_disc d sf).1 (by omega)).1

/-- The whole numbers are the `a + b (1 + √d)/2` with integers `a, b`. -/
theorem whole_iff (z : K d) :
    IsIntegral ℤ z ↔ ∃ a b : ℤ, z = a + b * ((1 + root d) / 2) := by
  have B := int_basis sf h8
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := B.2 z h
    exact ⟨x 0, x 1, by simpa [Fin.sum_univ_two] using hx⟩
  · rintro ⟨a, b, rfl⟩
    have := combos_le B.1 ⟨![a, b], rfl⟩
    have e : combine ![1, (1 + root d) / 2] ![a, b] = a + b * ((1 + root d) / 2) := by
      simp [combine, Fin.sum_univ_two]
    rw [← e]; exact this

/-- The numbers `a + b √d` have the index `2`. -/
theorem index_two : small d ≤ wholes (K d) ∧ (small d).relIndex (wholes (K d)) = 2 := by
  have B := int_basis sf h8
  have basis : IsBasis ![1, root d] := by
    rw [isBasis_iff (deg_two d)]
    by_contra h
    have := disc_eq_zero h
    rw [(two_bases d).1] at this
    have : d = 0 := by exact_mod_cast (by linarith : (d : ℚ) = 0)
    omega
  constructor
  · intro z hz
    obtain ⟨a, b, rfl⟩ := (mem_small d z).mp hz
    exact (whole_iff sf h8 _).mpr ⟨a - b, 2 * b, by push_cast; ring⟩
  · have := (index_eq_det (deg_two d) B basis !![1, -1; 0, 2] (by
      intro j; fin_cases j
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two]; ring)).2
    rw [small, this]; simp [Matrix.det_fin_two]

/-- `(1 + √d)/2` as an element of the ring of whole numbers. -/
noncomputable def ω : 𝓞 (K d) := ⟨(1 + root d) / 2, (whole_iff sf h8 _).mpr ⟨0, 1, by simp⟩⟩

theorem coe_ω : algebraMap (𝓞 (K d)) (K d) (ω sf h8) = (1 + root d) / 2 := rfl

theorem ω_root : ω sf h8 ^ 2 - ω sf h8 - ((d / 4 : ℤ) : 𝓞 (K d)) = 0 := by
  apply RingOfIntegers.ext
  have e : (d : K d) = 4 * ((d / 4 : ℤ) : K d) + 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K d) (show d = 4 * (d / 4) + 1 by omega)
  change algebraMap (𝓞 (K d)) (K d) _ = algebraMap (𝓞 (K d)) (K d) 0
  rw [map_sub, map_sub, map_pow, coe_ω, map_intCast, map_zero]
  linear_combination (root_sq d) / 4 + e / 4

theorem whole_eq (z : 𝓞 (K d)) : ∃ a b : ℤ, z = a + b * ω sf h8 := by
  obtain ⟨a, b, h⟩ := (whole_iff sf h8 _).mp z.isIntegral_coe
  refine ⟨a, b, RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 (K d)) (K d) _ = algebraMap (𝓞 (K d)) (K d) _
  rw [map_add, map_mul, map_intCast, map_intCast, coe_ω]
  exact h

/-- The powers of `(1 + √d)/2` give all whole numbers. -/
theorem adjoin_ω : Algebra.adjoin ℤ {ω sf h8} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := whole_eq sf h8 z
  exact add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) (Algebra.self_mem_adjoin_singleton ℤ _))

omit sf h8 in
lemma decompose (z : K d) : z = algebraMap ℚ (K d) (z.re - z.im) +
    algebraMap ℚ (K d) (2 * z.im) * ⟨1 / 2, 1 / 2⟩ := by
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im]; ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im]; ring

theorem gen_ω : IntermediateField.adjoin ℚ {(ω sf h8 : K d)} = ⊤ := by
  rw [eq_top_iff]
  rintro z _
  have : z = algebraMap ℚ (K d) (z.re - z.im) +
      algebraMap ℚ (K d) (2 * z.im) * algebraMap (𝓞 (K d)) (K d) (ω sf h8) := by
    rw [coe_ω, half]; exact decompose z
  rw [this]
  exact add_mem (algebraMap_mem _ _) (mul_mem (algebraMap_mem _ _)
    (IntermediateField.mem_adjoin_simple_self ℚ _))

/-- The minimal polynomial of `(1 + √d)/2` is `X² - X - (d - 1)/4`. -/
theorem minpoly_ω : minpoly ℤ (ω sf h8) = X ^ 2 - X - C (d / 4) := by
  have m : (X ^ 2 - X - C (d / 4) : ℤ[X]).Monic := by monicity!
  have int : IsIntegral ℤ (ω sf h8) := (ω sf h8).isIntegral
  have dv := minpoly.isIntegrallyClosed_dvd int (p := X ^ 2 - X - C (d / 4)) (by
    rw [map_sub, map_sub, map_pow, aeval_X, aeval_C]; exact ω_root sf h8)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) m dv ?_).symm
  rw [Arche.Lessons.Frobenius.Factorisation.degree _ (gen_ω sf h8), deg_two]
  compute_degree

omit no sf in
/-- `X² - X - (d - 1)/4` has no root modulo `2`, so it is irreducible. -/
theorem irreducible_mod_two :
    (∀ x : ZMod 2, x ^ 2 - x - ((d / 4 : ℤ) : ZMod 2) ≠ 0) ∧
    Irreducible ((X ^ 2 - X - C (d / 4) : ℤ[X]).map (Int.castRingHom (ZMod 2))) := by
  have odd : ((d / 4 : ℤ) : ZMod 2) = 1 := by
    rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff]
    change d / 4 % 2 = 1 % 2
    omega
  have nr : ∀ x : ZMod 2, x ^ 2 - x - ((d / 4 : ℤ) : ZMod 2) ≠ 0 := by rw [odd]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dg : ((X ^ 2 - X - C (d / 4) : ℤ[X]).map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [Monic.natDegree_map (by monicity!)]; compute_degree!
  exact ⟨nr, no_root (by omega) (by omega) fun x => by simpa using nr x⟩

/-- `2` generates a prime ideal, with `4` cosets. -/
theorem two_prime : (Ideal.span {(2 : 𝓞 (K d))}).IsPrime ∧
    Nat.card (𝓞 (K d) ⧸ Ideal.span {(2 : 𝓞 (K d))}) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : ℤ[X] := X ^ 2 - X - C (d / 4)
  have fm : f.Monic := by unfold f; monicity!
  have h := (kummer (p := 2) (ω sf h8) (gen_ω sf h8) (adjoin_ω sf h8) ![f] ![1] (by simp)
    (by simpa using ⟨fm.map _, (irreducible_mod_two h8).2⟩) (Function.injective_of_subsingleton _)
    (by simp [minpoly_ω sf h8, f])).2.1 0
  have z : aeval (ω sf h8) f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C]; exact ω_root sf h8
  have dg : (f.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [fm.natDegree_map]; unfold f; compute_degree!
  simp only [Matrix.cons_val_zero, z, dg] at h
  rw [Set.pair_comm, Ideal.span_insert_zero, Nat.cast_ofNat] at h
  exact h

end general

instance : Fact (¬ IsSquare (5 : ℤ)) := ⟨by
  rintro ⟨x, h⟩
  have a : x ≤ 2 := by nlinarith
  have b : -2 ≤ x := by nlinarith
  interval_cases x <;> omega⟩

theorem sf5 : Squarefree (5 : ℤ) := by
  rw [← Int.squarefree_natAbs]; exact Nat.prime_five.prime.irreducible.squarefree

/-- The claim `m5`. -/
theorem certificate :
    -- the field is `ℚ(√5)`
    (root 5 ^ 2 = 5 ∧ finrank ℚ (K 5) = 2) ∧
    -- modulo `2` the polynomial `X² - 5` is `(X + 1)²`
    (X ^ 2 - 5 : (ZMod 2)[X]) = (X + 1) ^ 2 ∧
    -- and `X² - X - 1` has no root modulo `2`; both `0` and `1` give `-1`
    (∀ x : ZMod 2, x ^ 2 - x - 1 = -1 ∧ x ^ 2 - x - 1 ≠ 0) ∧
    -- `(1 + √5)/2` is a root of `X² - X - 1`
    ((1 + root 5) / 2) ^ 2 - (1 + root 5) / 2 - 1 = 0 ∧
    -- the whole numbers of the field are the `a + b (1 + √5)/2` with integers `a, b`
    (∀ z : K 5, IsIntegral ℤ z ↔ ∃ a b : ℤ, z = a + b * ((1 + root 5) / 2)) ∧
    -- the numbers `a + b √5` form a subgroup of the whole numbers, of the index `2`
    ((∀ z : K 5, z ∈ small 5 ↔ ∃ a b : ℤ, z = a + b * root 5) ∧
      (∀ z : K 5, z ∈ wholes (K 5) ↔ IsIntegral ℤ z) ∧
      small 5 ≤ wholes (K 5) ∧ (small 5).relIndex (wholes (K 5)) = 2) ∧
    -- `2` generates a prime ideal in the ring of whole numbers
    (Ideal.span {(2 : 𝓞 (K 5))}).IsPrime := by
  have sq : root 5 ^ 2 = 5 := by simpa using root_sq 5
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have : (C (2 : ZMod 2) : (ZMod 2)[X]) = 0 := by rw [show (2 : ZMod 2) = 0 by decide, C_0]
    rwa [C_ofNat] at this
  exact ⟨⟨sq, deg_two 5⟩, by linear_combination (-X - 3) * two, by decide,
    by linear_combination sq / 4, whole_iff sf5 (by norm_num),
    ⟨mem_small 5, fun _ => Iff.rfl, index_two sf5 (by norm_num)⟩, (two_prime sf5 (by norm_num)).1⟩

end Arche.Developments.NoNumberToDivide.Claim5
