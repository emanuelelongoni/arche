import Arche.Lessons.InverseGalois.Discriminant
import Arche.Lessons.First.W7Extensions.FalseFinite
import Mathlib.Analysis.Complex.Basic

/-!
# Two diagonals with the same sum

Certifies `fld.equation.false-rational-value.witness`. The group of `f` is `group h`, and `σP` is
`rename (toPerm h σ) P`.
-/

namespace Arche.Lessons.Next.N3Equation.FalseRationalValue

open Polynomial IntermediateField
open Arche.Lessons.InverseGalois Arche.Lessons.InverseGalois.Shared
open MvPolynomial (rename)
open Complex (I)

noncomputable section

/-- The refuted claim, for all fields, all polynomials with different roots and all expressions. -/
def Claim : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) (f : K[X]) [IsSplittingField K L f]
    (α : Fin n → L) (h : Roots f α), f.Monic → f.natDegree = n → ∀ P : MvPolynomial (Fin n) K,
    MvPolynomial.aeval α P ∈ (algebraMap K L).range → ∀ π ∈ group h, rename π P = P

theorem irreducible : Irreducible (X ^ 4 - 2 : ℚ[X]) := by
  simpa only [Nat.cast_ofNat, C_ofNat] using
    First.W7Extensions.FalseFinite.irreducible_X_pow_sub (n := 4) Nat.prime_two (by norm_num)

theorem no_root (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  refine irrational_sqrt_two ⟨|q|, ?_⟩
  have h : (q : ℝ) ^ 2 = 2 := by exact_mod_cast h
  rw [← h, Real.sqrt_sq_eq_abs, Rat.cast_abs]

section Any

variable {L : Type*} [Field L] [Algebra ℚ L] {c i : L} (hc : c ^ 4 = 2) (hi : i ^ 2 = -1)

omit [Algebra ℚ L] in
include hc hi in
theorem fac : (X ^ 4 - 2 : L[X]) = (X - C c) * (X - C (i * c)) * (X - C (-c)) * (X - C (-(i * c))) := by
  have h2 : (2 : L[X]) = C c ^ 4 := by rw [← C_pow, hc, C_ofNat]
  have h1 : (C i : L[X]) ^ 2 = -1 := by rw [← C_pow, hi, C_neg, C_1]
  rw [h2]
  simp only [C_neg, C_mul]
  linear_combination (C c ^ 2 * X ^ 2 - C c ^ 4) * h1

include hc hi in
theorem mem_roots (x : L) : x ∈ (X ^ 4 - 2 : ℚ[X]).rootSet L ↔
    x = c ∨ x = i * c ∨ x = -c ∨ x = -(i * c) := by
  rw [mem_rootSet, and_iff_right irreducible.ne_zero, ← eval_map_algebraMap]
  have m : (X ^ 4 - 2 : ℚ[X]).map (algebraMap ℚ L) = X ^ 4 - 2 := by simp
  rw [m, fac hc hi]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, or_assoc]

include hc hi in
/-- The four roots are different. -/
theorem roots : Roots (X ^ 4 - 2 : ℚ[X]) ![c, i * c, -c, -(i * c)] := by
  have : CharZero L := algebraRat.charZero L
  have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have i1 : i ≠ 1 := by rintro rfl; norm_num at hi
  have i2 : i ≠ -1 := by rintro rfl; norm_num at hi
  have i0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have h1 : c ≠ i * c := fun h => i1 (mul_right_cancel₀ c0 (by rw [← h, one_mul]))
  have h2 : c ≠ -c := self_ne_neg.mpr c0
  have h3 : c ≠ -(i * c) := fun h => i2 (mul_right_cancel₀ c0 (by linear_combination h))
  have h4 : i * c ≠ -c := fun h => i2 (mul_right_cancel₀ c0 (by rw [h]; ring))
  have h5 : i * c ≠ -(i * c) := self_ne_neg.mpr (mul_ne_zero i0 c0)
  have h6 : -c ≠ -(i * c) := fun h => h1 (neg_injective h)
  constructor
  · intro a b e
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd e h1 | exact absurd e h2 | exact absurd e h3
      | exact absurd e h4 | exact absurd e h5 | exact absurd e h6
      | exact absurd e.symm h1 | exact absurd e.symm h2 | exact absurd e.symm h3
      | exact absurd e.symm h4 | exact absurd e.symm h5 | exact absurd e.symm h6
  · ext x
    rw [mem_roots hc hi, Set.mem_range]
    simp [Fin.exists_fin_succ, eq_comm]

include hc hi in
/-- The splitting field is `ℚ(c, i)`. -/
theorem splitting (top : adjoin ℚ {c, i} = ⊤) : IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X]) := by
  have c0 : c ≠ 0 := by
    have : CharZero L := algebraRat.charZero L
    rintro rfl; norm_num at hc
  rw [isSplittingField_iff_intermediateField]
  constructor
  · have m : (X ^ 4 - 2 : ℚ[X]).map (algebraMap ℚ L) = X ^ 4 - 2 := by simp
    rw [m, fac hc hi]
    exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
      (Splits.X_sub_C _)
  · rw [← top_le_iff, ← top, adjoin_le_iff]
    have mc : c ∈ adjoin ℚ ((X ^ 4 - 2 : ℚ[X]).rootSet L) :=
      subset_adjoin _ _ ((mem_roots hc hi c).mpr (Or.inl rfl))
    have mi : i * c ∈ adjoin ℚ ((X ^ 4 - 2 : ℚ[X]).rootSet L) :=
      subset_adjoin _ _ ((mem_roots hc hi _).mpr (Or.inr (Or.inl rfl)))
    rintro x (rfl | rfl)
    · exact mc
    · simpa [mul_div_cancel_right₀ _ c0] using div_mem mi mc

include hc hi in
/-- There is a `σ` with `σ(c) = ic`, and it moves `x₁ + x₃` to `x₂ + x₄`. -/
theorem moves [IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X])] : ∃ σ : L ≃ₐ[ℚ] L,
    σ c = i * c ∧ σ (-c) = -(i * c) ∧ rename (toPerm (roots hc hi) σ)
      (.X 0 + .X 2 : MvPolynomial (Fin 4) ℚ) = .X 1 + .X 3 := by
  have mon : (X ^ 4 - 2 : ℚ[X]).Monic := by monicity!
  have h := roots hc hi
  obtain ⟨σ, hσ⟩ := (Discriminant.irreducible_iff h mon irreducible.separable).mp irreducible 0 1
  have hσ : σ c = i * c := hσ
  have hσ' : σ (-c) = -(i * c) := by rw [map_neg, hσ]
  have p0 : toPerm h σ 0 = 1 := h.inj ((acts h σ 0).trans hσ)
  have p2 : toPerm h σ 2 = 3 := h.inj ((acts h σ 2).trans hσ')
  exact ⟨σ, hσ, hσ', by rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_X, p0, p2]⟩

end Any

theorem different : (.X 1 + .X 3 : MvPolynomial (Fin 4) ℚ) ≠ .X 0 + .X 2 := fun h => by
  have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h
  simp at this

/-- `fld.equation.false-rational-value.witness`. The field is `E = ℚ(c, i)`, a subfield of `ℂ`. -/
theorem main : ∃ (E : IntermediateField ℚ ℂ) (c i : E),
    (c : ℂ) = ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) ∧ (i : ℂ) = I ∧ E = adjoin ℚ {(c : ℂ), I} ∧
    Irreducible (X ^ 4 - 2 : ℚ[X]) ∧ IsSplittingField ℚ E (X ^ 4 - 2 : ℚ[X]) ∧
    ∃ h : Roots (X ^ 4 - 2 : ℚ[X]) ![c, i * c, -c, -(i * c)],
      -- the value of `x₁ + x₃` is 0, and it is also the value of `x₂ + x₄`
      MvPolynomial.aeval ![c, i * c, -c, -(i * c)] (.X 0 + .X 2 : MvPolynomial (Fin 4) ℚ) = 0 ∧
      MvPolynomial.aeval ![c, i * c, -c, -(i * c)] (.X 1 + .X 3 : MvPolynomial (Fin 4) ℚ) = 0 ∧
      -- the symmetry
      (∃ σ : E ≃ₐ[ℚ] E, σ c = i * c ∧ σ (-c) = -(i * c) ∧
        rename (toPerm h σ) (.X 0 + .X 2 : MvPolynomial (Fin 4) ℚ) = .X 1 + .X 3) ∧
      (.X 1 + .X 3 : MvPolynomial (Fin 4) ℚ) ≠ .X 0 + .X 2 ∧
      -- the products
      ((MvPolynomial.aeval ![c, i * c, -c, -(i * c)]
        (.X 0 * .X 2 : MvPolynomial (Fin 4) ℚ) : E) : ℂ) = -(√2 : ℝ) ∧
      ((MvPolynomial.aeval ![c, i * c, -c, -(i * c)]
        (.X 1 * .X 3 : MvPolynomial (Fin 4) ℚ) : E) : ℂ) = (√2 : ℝ) ∧
      (∀ q : ℚ, (q : ℂ) ≠ -(√2 : ℝ) ∧ (q : ℂ) ≠ (√2 : ℝ)) ∧
      ¬ Claim := by
  let c' : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hc2 : c' ^ 2 = √2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc4 : c' ^ 4 = 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hc2, Real.sq_sqrt (by norm_num)]
  let S : Set ℂ := {(c' : ℂ), I}
  let c : adjoin ℚ S := ⟨c', subset_adjoin ℚ S (Or.inl rfl)⟩
  let i : adjoin ℚ S := ⟨I, subset_adjoin ℚ S (Or.inr rfl)⟩
  have hc : c ^ 4 = 2 := Subtype.ext (by change (c' : ℂ) ^ 4 = 2; exact_mod_cast hc4)
  have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  have top : adjoin ℚ {c, i} = ⊤ := by
    apply map_injective (adjoin ℚ S).val
    rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  have sp := splitting hc hi top
  have v2 : ((c : ℂ)) ^ 2 = (√2 : ℝ) := by rw [← hc2]; push_cast; rfl
  have e0 : MvPolynomial.aeval ![c, i * c, -c, -(i * c)]
      (.X 0 + .X 2 : MvPolynomial (Fin 4) ℚ) = 0 := by simp
  obtain ⟨σ, h1, h2, h3⟩ := moves hc hi
  refine ⟨adjoin ℚ S, c, i, rfl, rfl, rfl, irreducible, sp, roots hc hi, e0, by simp,
    ⟨σ, h1, h2, h3⟩, different, ?_, ?_, fun q => ⟨fun h => ?_, fun h => ?_⟩, fun claim => ?_⟩
  · rw [← v2]; simp; ring
  · rw [← v2]
    have : (i * c * -(i * c) : adjoin ℚ S) = c ^ 2 := by linear_combination -c ^ 2 * hi
    simp only [map_mul, MvPolynomial.aeval_X]
    exact congrArg Subtype.val this
  · refine no_root q ?_
    have h : (q : ℝ) = -√2 := by exact_mod_cast h
    have : (q : ℝ) ^ 2 = 2 := by rw [h, neg_sq, Real.sq_sqrt (by norm_num)]
    exact_mod_cast this
  · refine no_root q ?_
    have h : (q : ℝ) = √2 := by exact_mod_cast h
    have : (q : ℝ) ^ 2 = 2 := by rw [h, Real.sq_sqrt (by norm_num)]
    exact_mod_cast this
  · have := claim ℚ (adjoin ℚ S) 4 (X ^ 4 - 2) _ (roots hc hi) (by monicity!) (by compute_degree!)
      (.X 0 + .X 2) (by rw [e0]; exact zero_mem _) _ ⟨σ, rfl⟩
    exact different (h3.symm.trans this)

end

end Arche.Lessons.Next.N3Equation.FalseRationalValue
