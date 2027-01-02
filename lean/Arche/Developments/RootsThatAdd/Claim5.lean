import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Selmer

set_option autoImplicit false

open Polynomial
open scoped NumberField

namespace Arche.Developments.RootsThatAdd.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.tensors.side.roots-that-add`, stated in the opening.

The way of the proof. Let `p = t^5 - t - 1`. It is irreducible over the rational numbers. Modulo 2 it
is `(t^2 + t + 1)(t^3 + t^2 + 1)`, and its five zeros stay different. So a Frobenius element at 2 in the
Galois group exchanges two zeros and moves the other three in a circle, and its third power exchanges
two zeros and fixes the others. As 5 is prime, the Galois group is the group of all permutations of the
five zeros. It is not solvable, and by the theorem of Abel and Ruffini no zero of `p` is obtained by
radicals.
-/

/-- The complex numbers that are obtained from rational numbers by adding, subtracting, multiplying,
dividing and taking `n`-th roots, in any order and any number of steps. Every `x` with `x ^ n = y` counts
as an `n`-th root of `y`. -/
inductive Obtained : ℂ → Prop
  | rat (q : ℚ) : Obtained q
  | add {x y : ℂ} : Obtained x → Obtained y → Obtained (x + y)
  | sub {x y : ℂ} : Obtained x → Obtained y → Obtained (x - y)
  | mul {x y : ℂ} : Obtained x → Obtained y → Obtained (x * y)
  | div {x y : ℂ} : Obtained x → Obtained y → y ≠ 0 → Obtained (x / y)
  | root {x y : ℂ} {n : ℕ} : Obtained y → n ≠ 0 → x ^ n = y → Obtained x

/-- Such numbers lie in Mathlib's field of the numbers solvable by radicals. -/
theorem Obtained.mem {z : ℂ} (h : Obtained z) : z ∈ solvableByRad ℚ ℂ := by
  induction h with
  | rat q => exact (solvableByRad ℚ ℂ).algebraMap_mem q
  | add _ _ hx hy => exact add_mem hx hy
  | sub _ _ hx hy => exact sub_mem hx hy
  | mul _ _ hx hy => exact mul_mem hx hy
  | div _ _ _ hx hy => exact div_mem hx hy
  | root _ hn e hy => exact solvableByRad.rad_mem hn (e ▸ hy)

/-! ### Zeros modulo 2 -/

section ModTwo

variable {k : Type*} [Field k] (two : (2 : k) = 0)
include two

/-- Where `2 = 0`, a zero of `t^5 - t - 1` is a zero of `t^2 + t + 1` or of `t^3 + t^2 + 1`. -/
theorem factor {r : k} (h : r ^ 5 - r - 1 = 0) : r ^ 2 + r + 1 = 0 ∨ r ^ 3 + r ^ 2 + 1 = 0 := by
  refine mul_eq_zero.1 ?_
  linear_combination h + (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) * two

/-- The two factors have no common zero. -/
theorem not_both {r : k} (h : r ^ 2 + r + 1 = 0) (h' : r ^ 3 + r ^ 2 + 1 = 0) : False := by
  have e : r = 1 := by linear_combination r * h - h'
  subst e
  exact one_ne_zero (α := k) (by linear_combination h - two)

/-- Different zeros of `t^5 - t - 1` in a domain stay different under a homomorphism to a field
with `2 = 0`. -/
theorem eq_of_map_eq {B : Type*} [CommRing B] [IsDomain B] (φ : B →+* k) {x y : B}
    (hx : x ^ 5 - x - 1 = 0) (hy : y ^ 5 - y - 1 = 0) (h : φ x = φ y) : x = y := by
  by_contra ne
  have q : x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 - 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (x - y) * _ = 0)).resolve_left (sub_ne_zero.2 ne)
    linear_combination hx - hy
  have q' := congrArg φ q
  have y' := congrArg φ hy
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, h] at q' y'
  refine one_ne_zero (α := k) ?_
  linear_combination φ y * q' - y' - 2 * φ y ^ 5 * two

/-- Five elements are numbered by zeros of `t^5 - t - 1` in a field with `2 = 0`, and a permutation `g`
of them acts as squaring. Then `g ^ 3` exchanges two of them and fixes the others. -/
theorem isSwap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (card : Fintype.card Ω = 5) (ρ : Ω → k)
    (inj : Function.Injective ρ) (zero : ∀ x, ρ x ^ 5 - ρ x - 1 = 0) (g : Equiv.Perm Ω)
    (hg : ∀ x, ρ (g x) = ρ x ^ 2) : (g ^ 3).IsSwap := by
  classical
  have h8 : ∀ x, ρ ((g ^ 3) x) = ρ x ^ 8 := by
    intro x
    change ρ (g (g (g x))) = _
    rw [hg, hg, hg]
    ring
  -- the zeros of the factor of degree three are fixed
  have cubic : ∀ x, ρ x ^ 3 + ρ x ^ 2 + 1 = 0 → (g ^ 3) x = x := by
    intro x h
    apply inj
    rw [h8]
    linear_combination ρ x * (ρ x - 1) * (ρ x ^ 3 + ρ x + 1) * h - ρ x ^ 4 * (ρ x - 1) * two
  -- there are at most three of them, so there is a zero of the other factor
  obtain ⟨x, hx⟩ : ∃ x, ρ x ^ 2 + ρ x + 1 = 0 := by
    by_contra! none
    let c : k[X] := X ^ 3 + X ^ 2 + 1
    have deg : c.natDegree = 3 := by simp only [c]; compute_degree!
    have ne : c ≠ 0 := by
      intro e
      rw [e, natDegree_zero] at deg
      omega
    have sub : Finset.univ.image ρ ⊆ c.roots.toFinset := by
      intro r hr
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hr
      have := (factor two (zero x)).resolve_left (none x)
      simpa [c, ne] using this
    have := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans c.card_roots')
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, card, deg] at this
    omega
  -- the third power of `g` adds `1` to it
  have step : ∀ y, ρ y ^ 2 + ρ y + 1 = 0 → ρ ((g ^ 3) y) = ρ y + 1 := by
    intro y h
    rw [h8]
    linear_combination (ρ y ^ 6 - ρ y ^ 5 + ρ y ^ 3 - ρ y ^ 2 + 1) * h - (ρ y + 1) * two
  have hx' : ρ ((g ^ 3) x) ^ 2 + ρ ((g ^ 3) x) + 1 = 0 := by
    rw [step x hx]
    linear_combination hx + (ρ x + 1) * two
  refine ⟨x, (g ^ 3) x, fun e => ?_, ?_⟩
  · have := step x hx
    rw [← e] at this
    exact one_ne_zero (α := k) (by linear_combination -this)
  · ext z
    rcases factor two (zero z) with hz | hz
    · have : z = x ∨ z = (g ^ 3) x := by
        have : (ρ z - ρ x) * (ρ z - ρ ((g ^ 3) x)) = 0 := by
          rw [step x hx]
          linear_combination hz + hx - (ρ z * ρ x + ρ z + 1) * two
        exact (mul_eq_zero.1 this).imp (fun h => inj (sub_eq_zero.1 h))
          fun h => inj (sub_eq_zero.1 h)
      rcases this with rfl | rfl
      · rw [Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_right]
        apply inj
        rw [step _ hx', step x hx]
        linear_combination two
    · rw [cubic z hz, Equiv.swap_apply_of_ne_of_ne]
      · rintro rfl
        exact not_both two hx hz
      · rintro rfl
        exact not_both two hx' hz

end ModTwo

/-! ### A Frobenius element at 2 -/

/-- In the ring of integers of a Galois number field there is a maximal ideal that contains `2`, and an
element of the Galois group that acts modulo this ideal as squaring. -/
theorem exists_frobenius (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (2 : 𝓞 L) ∈ Q ∧
      ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, σ • x - x ^ 2 ∈ Q := by
  have prime : Prime (2 : ℤ) := Int.prime_two
  have max : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible prime.irreducible
  obtain ⟨Q, hQ, over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {(2 : ℤ)})
  have mem : (2 : 𝓞 L) ∈ Q := by
    have : (2 : ℤ) ∈ Q.under ℤ := over.over ▸ Ideal.mem_span_singleton_self 2
    simpa using this
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q
    fun e => two_ne_zero (α := 𝓞 L) (by simp [e] at mem)
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := inferInstance
  have : Algebra.IsInvariant ℤ (𝓞 L) Gal(L/ℚ) := this.isInvariant
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  have card : Nat.card (ℤ ⧸ Q.under ℤ) = 2 := by
    rw [← over.over]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv).trans (Nat.card_zmod 2)
  refine ⟨Q, hQ, mem, σ, fun x => ?_⟩
  have := hσ x
  rwa [card] at this

/-! ### The Galois group -/

/-- The polynomial `t^5 - t - 1` over the rational numbers. -/
noncomputable def p : ℚ[X] := X ^ 5 - X - 1

theorem p_irreducible : Irreducible p := X_pow_sub_X_sub_one_irreducible_rat (by norm_num)

theorem p_natDegree : p.natDegree = 5 := by
  unfold p
  compute_degree!

theorem aeval_p {E : Type*} [Field E] [Algebra ℚ E] (x : E) :
    aeval x p = x ^ 5 - x - 1 := by
  simp [p]

/-- The Galois group of `t^5 - t - 1` acts on the five zeros by all permutations, and is not
solvable. -/
theorem not_isSolvable : ¬ Group.IsSolvable p.Gal := by
  classical
  let L := p.SplittingField
  have splits : (p.map (algebraMap ℚ L)).Splits := SplittingField.splits p
  have : Fact (p.map (algebraMap ℚ L)).Splits := ⟨splits⟩
  have : CharZero L := algebraRat.charZero L
  have : NumberField L := {}
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field p_irreducible.separable
  have card : Fintype.card (p.rootSet L) = 5 :=
    (card_rootSet_eq_natDegree p_irreducible.separable splits).trans p_natDegree
  obtain ⟨Q, hQ, mem, σ, hσ⟩ := exists_frobenius L
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let φ : 𝓞 L →+* 𝓞 L ⧸ Q := Ideal.Quotient.mk Q
  have two : (2 : 𝓞 L ⧸ Q) = 0 := by
    exact (map_ofNat φ 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 mem)
  have root (x : p.rootSet L) : (x : L) ^ 5 - x - 1 = 0 := by
    rw [← aeval_p]
    exact aeval_eq_zero_of_mem_rootSet x.2
  -- the zeros are algebraic integers
  have int (x : p.rootSet L) : IsIntegral ℤ (x : L) := by
    refine ⟨X ^ 5 - X - 1, by monicity!, ?_⟩
    simpa using root x
  let ι : p.rootSet L → 𝓞 L := fun x => ⟨x, int x⟩
  have ι_root (x) : ι x ^ 5 - ι x - 1 = 0 := by
    apply NumberField.RingOfIntegers.ext
    simp only [map_sub, map_pow, map_one, map_zero]
    exact root x
  let g : Equiv.Perm (p.rootSet L) := Gal.galActionHom p L (Gal.restrict p L σ)
  have ι_g (x) : ι (g x) = σ • ι x := by
    apply NumberField.RingOfIntegers.ext
    exact Gal.galActionHom_restrict p L σ x
  have swap : (g ^ 3).IsSwap := by
    refine isSwap two card (fun x => φ (ι x)) (fun x y h => ?_) (fun x => ?_) g fun x => ?_
    · have := eq_of_map_eq two φ (ι_root x) (ι_root y) h
      exact Subtype.ext (congrArg (fun z : 𝓞 L => (z : L)) this)
    · have := congrArg φ (ι_root x)
      simpa only [map_sub, map_pow, map_one, map_zero] using this
    · rw [ι_g, ← map_pow]
      exact Ideal.Quotient.eq.2 (hσ _)
  have top : (Gal.galActionHom p L).range = ⊤ := by
    apply Equiv.Perm.subgroup_eq_top_of_swap_mem (τ := g ^ 3)
    · rw [card]
      exact Nat.prime_five
    · rw [card, ← p_natDegree]
      simpa only [Fintype.card_eq_nat_card,
        Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective p L)).toEquiv.symm]
        using Gal.prime_degree_dvd_card p_irreducible (by rw [p_natDegree]; exact Nat.prime_five)
    · exact pow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) 3
    · exact swap
  intro h
  refine Equiv.Perm.not_isSolvable (p.rootSet L) ?_
    (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.1 top))
  rw [Cardinal.mk_fintype, card]
  norm_num

/-- The claim `m5`: no complex zero of `t^5 - t - 1` is obtained from rational numbers by the four
operations and by taking roots. -/
theorem certificate : ∀ z : ℂ, z ^ 5 - z - 1 = 0 → ¬ Obtained z := by
  intro z hz h
  exact not_isSolvable (isSolvable_gal_of_irreducible h.mem p_irreducible ((aeval_p z).trans hz))

end Arche.Developments.RootsThatAdd.Claim5
