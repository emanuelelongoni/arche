import Arche.Drills.Items.WhichPermutations
import Arche.Lessons.First.W7Symmetry.FalseLargerBase
import Arche.Lessons.First.W7Symmetry.Product
import Mathlib.FieldTheory.Finite.Extension

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.symmetry.larger-base.what-is-left.yaml`.

`adjoin ℚ S` is the field that `ℚ` and `S` generate, and `ℚ⟮a⟯` is `ℚ(a)`. For two fields `L`, `E`
between `K` and `Ω` the field `LE` is `joint L E`, as an extension of `E`, and `L ⊔ E`, as an extension
of `K`; `L ⊓ E` is the intersection, and `meet L E` is the same field, regarded as a field between `K`
and `L`. `finrank K L` is `[L : K]`; in Mathlib it is `0` for an infinite dimension. `IsGal K L` says that
only the elements of `K` are fixed by all automorphisms of `L` over `K`. For the positive real number `c`
with `c⁴ = 2` the field `L c` is `ℚ(c, i)` in `ℂ`, and `cL c`, `iL c` are the numbers `c` and `i` in it.
-/

namespace Arche.Drills.Items.WhatIsLeft

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.NormalLattice (ω ω_eq)
open Arche.Lessons.First.W7Symmetry
open Arche.Lessons.First.W7Symmetry.Torsor (IsGal gal_iff)
open Arche.Lessons.First.W7Symmetry.LargerBase (joint meet)
open Arche.Lessons.First.W7Symmetry.Square (L cL iL iL_sq)
open Arche.Drills.Items.NoPreferredRoot (s2 s3 s2_sq s3_sq)
open Arche.Drills.Items.AllOrNone (IsReal squares_split omega_value I_not_real omega_not_real)
open Arche.Drills.Items.WhichPermutations (s5 s5_sq exists_c roots_L fixes descend no_rational)
open Complex (I)

universe u v

noncomputable section

/-! ### Tools -/

/-- A splitting field over `ℚ` is a finite Galois extension. -/
theorem gal_split {F : IntermediateField ℚ ℂ} {f : ℚ[X]} (h : IsSplittingField ℚ F f) :
    FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ IsGal ℚ F := by
  have fd := AllOrNone.finite_of_splitting h
  have : Normal ℚ F := Normal.of_isSplittingField f
  have g : IsGalois ℚ F := ⟨⟩
  exact ⟨fd, g, gal_iff.2.2 (IsGalois.card_aut_eq_finrank ℚ F)⟩

section Degrees
variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] (M E : IntermediateField K Ω)

theorem finrank_meet : finrank K (meet M E) = finrank K ↥(M ⊓ E) := by
  have h : lift (meet M E) = M ⊓ E := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  rw [(liftAlgEquiv (meet M E)).toLinearEquiv.finrank_eq, h]

/-- `[M : M ∩ E] · [M ∩ E : K] = [M : K]`. -/
theorem degree_over_meet [FiniteDimensional K M] :
    finrank (meet M E) M * finrank K ↥(M ⊓ E) = finrank K M := by
  rw [← finrank_meet, mul_comm, finrank_mul_finrank K (meet M E) M]

/-- `[ME : E] · [M ∩ E : K] = [M : K]` if `M/K` is Galois. -/
theorem degree_joint [FiniteDimensional K M] (hM : IsGal K M) :
    finrank E (joint M E) * finrank K ↥(M ⊓ E) = finrank K M := by
  rw [(LargerBase.step4 M E hM).1, degree_over_meet]

/-- `[ME : K] · [M ∩ E : K] = [M : K] · [E : K]` if `M/K` is Galois. -/
theorem degree_sup [FiniteDimensional K M] [FiniteDimensional K E] (hM : IsGal K M) :
    finrank K ↥(M ⊔ E) * finrank K ↥(M ⊓ E) = finrank K M * finrank K E := by
  rw [Product.step4_degree M E hM, mul_assoc, inf_comm, degree_over_meet]

/-- A field inside another one of the same finite degree is the same field. -/
theorem same [FiniteDimensional K M] (h : E ≤ M) (d : finrank K E = finrank K M) : E = M :=
  eq_of_le_of_finrank_eq h d

end Degrees

theorem fin_le {E M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ M] (h : E ≤ M) :
    FiniteDimensional ℚ E :=
  FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective

/-- The automorphisms of `M` over `ℚ` that fix all elements of `M` that lie in `F`. -/
def Fixing (M F : IntermediateField ℚ ℂ) : Set (M ≃ₐ[ℚ] M) := {σ | ∀ x : M, (x : ℂ) ∈ F → σ x = x}

/-- They are as many as the degree over the common part. -/
theorem card_fixing (M F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] [IsGalois ℚ M] :
    (Fixing M F).ncard = finrank (meet M F) M := by
  have e : Fixing M F = ((meet M F).fixingSubgroup : Set (M ≃ₐ[ℚ] M)) := by
    ext σ
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    exact Iff.rfl
  rw [← IsGalois.card_fixingSubgroup_eq_finrank, e]
  rfl

/-- If `F` lies in `M`, then `|Fixing M F| · [F : ℚ] = [M : ℚ]`. -/
theorem fixing_mul {M F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (h : F ≤ M) : (Fixing M F).ncard * finrank ℚ F = finrank ℚ M := by
  rw [card_fixing, ← degree_over_meet M F, inf_eq_right.2 h]

/-- To fix `ℚ(s)` is to fix `s`. -/
theorem fixing_simple {M : IntermediateField ℚ ℂ} (s : M) : Fixing M ℚ⟮(s : ℂ)⟯ = {σ | σ s = s} := by
  ext σ
  exact ⟨fun h => h s (mem_adjoin_simple_self ℚ (s : ℂ)), fun h x hx => fixes σ h hx⟩

/-! ### What does the base forbid? -/

section Fourth
variable {c : ℝ} (hpos : 0 < c) (hc : c ^ 4 = 2)

include hpos hc in
theorem gal_L : FiniteDimensional ℚ (L c) ∧ IsGalois ℚ (L c) ∧ IsGal ℚ (L c) :=
  gal_split (FourthRoot.splitting hpos hc)

theorem roots_I (y : L c) : y ^ 2 = -1 ↔ y = iL c ∨ y = -iL c := by
  rw [← iL_sq c, sq_eq_sq_iff_eq_or_eq_neg]

theorem image_c (hc : c ^ 4 = 2) (σ : L c ≃ₐ[ℚ] L c) : σ (cL c) = cL c ∨ σ (cL c) = iL c * cL c ∨
    σ (cL c) = -cL c ∨ σ (cL c) = -(iL c * cL c) := by
  rw [← roots_L hc, ← map_pow, (roots_L hc _).2 (.inl rfl), map_ofNat]

theorem image_I (σ : L c ≃ₐ[ℚ] L c) : σ (iL c) = iL c ∨ σ (iL c) = -iL c := by
  rw [← roots_I, ← map_pow, iL_sq, map_neg, map_one]

/-- No other images of `c` and `i` have the sum `c + i`. -/
theorem sum_determines (hpos : 0 < c) (hc : c ^ 4 = 2) {a b : L c} (ha : a ^ 4 = 2) (hb : b ^ 2 = -1)
    (h : a + b = cL c + iL c) : a = cL c ∧ b = iL c := by
  have h0 := congrArg (Subtype.val : L c → ℂ) h
  have c0 : c ≠ 0 := hpos.ne'
  have re := congrArg Complex.re h0
  rcases (roots_L hc a).1 ha with rfl | rfl | rfl | rfl <;> rcases (roots_I b).1 hb with rfl | rfl
  case inl.inl => exact ⟨rfl, rfl⟩
  case inl.inr => exact ⟨rfl, add_left_cancel h⟩
  all_goals
    exfalso
    simp [cL, iL] at re
    first
      | exact c0 re.symm
      | linarith

theorem degree_I : finrank ℚ ℚ⟮I⟯ = 2 :=
  (OneRoot.square NoPreferredRoot.ns_neg_one (s := I) (by simp)).2.2

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/how-many-are-left`, for the positive `c` with
`c⁴ = 2`; there is one. Of the eight automorphisms `4`, `4` and `1` fix all elements of `ℚ(i)`, `ℚ(√2)`
and `ℚ(c + i)`. Then the explanation: the three fields lie in `L`, and over them `L` is Galois of the
degree `4`, `4` and `1`; the first two have the degree `2`, and the third is `L`; no other image of `c` and
`i` (a root of `X⁴ - 2` and one of `X² + 1`) gives the sum `c + i`; and so an automorphism that
fixes `c + i` fixes `c` and `i`. -/
theorem how_many_are_left :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      Nat.card (L c ≃ₐ[ℚ] L c) = 8 ∧
      ((Fixing (L c) ℚ⟮I⟯).ncard = 4 ∧ (Fixing (L c) ℚ⟮s2⟯).ncard = 4 ∧
        (Fixing (L c) ℚ⟮(c : ℂ) + I⟯).ncard = 1) ∧
      (finrank ℚ (L c) = 8 ∧ finrank ℚ ℚ⟮I⟯ = 2 ∧ finrank ℚ ℚ⟮s2⟯ = 2) ∧
      (ℚ⟮I⟯ ≤ L c ∧ finrank (meet (L c) ℚ⟮I⟯) (L c) = 4 ∧ IsGal (meet (L c) ℚ⟮I⟯) (L c)) ∧
      (ℚ⟮s2⟯ ≤ L c ∧ finrank (meet (L c) ℚ⟮s2⟯) (L c) = 4 ∧ IsGal (meet (L c) ℚ⟮s2⟯) (L c)) ∧
      (ℚ⟮(c : ℂ) + I⟯ = L c ∧ finrank (meet (L c) ℚ⟮(c : ℂ) + I⟯) (L c) = 1) ∧
      (∀ a b : L c, a ^ 4 = 2 → b ^ 2 = -1 → a + b = cL c + iL c → a = cL c ∧ b = iL c) ∧
      ∀ σ : L c ≃ₐ[ℚ] L c, σ (cL c + iL c) = cL c + iL c → σ (cL c) = cL c ∧ σ (iL c) = iL c) ∧
    ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 := by
  refine ⟨fun c hpos hc => ?_, exists_c⟩
  obtain ⟨fd, g, hg⟩ := gal_L hpos hc
  have d8 : finrank ℚ (L c) = 8 := FourthRoot.closure_degree hc
  have lI : ℚ⟮I⟯ ≤ L c := adjoin_simple_le_iff.2 (iL c).2
  have l2 : ℚ⟮s2⟯ ≤ L c := adjoin_simple_le_iff.2 (by
    rw [show s2 = (c : ℂ) ^ 2 from FourthRoot.s_eq hpos hc]
    exact pow_mem (cL c).2 2)
  have ls : ℚ⟮(c : ℂ) + I⟯ ≤ L c := adjoin_simple_le_iff.2 (add_mem (cL c).2 (iL c).2)
  have fix (σ : L c ≃ₐ[ℚ] L c) (h : σ (cL c + iL c) = cL c + iL c) :
      σ (cL c) = cL c ∧ σ (iL c) = iL c := by
    refine sum_determines hpos hc ?_ ?_ ((map_add σ _ _).symm.trans h)
    · exact (roots_L hc _).2 (image_c hc σ)
    · exact (roots_I _).2 (image_I σ)
  have nI : (Fixing (L c) ℚ⟮I⟯).ncard = 4 := by
    have := fixing_mul lI
    rw [d8, degree_I] at this
    omega
  have n2 : (Fixing (L c) ℚ⟮s2⟯).ncard = 4 := by
    have := fixing_mul l2
    rw [d8, NoPreferredRoot.deg2] at this
    omega
  have ns : (Fixing (L c) ℚ⟮(c : ℂ) + I⟯).ncard = 1 := by
    have : Fixing (L c) ℚ⟮(c : ℂ) + I⟯ = {σ | σ (cL c + iL c) = cL c + iL c} :=
      fixing_simple (cL c + iL c)
    rw [this, Set.ncard_eq_one]
    refine ⟨1, Set.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact Square.determined (fix σ h).1 (fix σ h).2
    · rw [Set.mem_singleton_iff.1 h]
      rfl
  refine ⟨Square.card_aut hpos hc, ⟨nI, n2, ns⟩, ⟨d8, degree_I, NoPreferredRoot.deg2⟩,
    ⟨lI, by rw [← card_fixing, nI], LargerBase.gal_meet _ _ hg⟩,
    ⟨l2, by rw [← card_fixing, n2], LargerBase.gal_meet _ _ hg⟩,
    ⟨same _ _ ls ?_, by rw [← card_fixing, ns]⟩, fun a b => sum_determines hpos hc, fix⟩
  have := fixing_mul ls
  rwa [ns, one_mul] at this

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/who-fixes-the-element`, for the positive `c` with
`c⁴ = 2`; there is one. Each of the four descriptions belongs to exactly one automorphism; the second
and the third fix `ic²`, the first and the fourth do not. Then the explanation: `c²` stays if `c` goes
to `±c`, and changes its sign if `c` goes to `±ic`, and there are no other images; `ic²` stays exactly if
none or both of `i` and `c²` change their sign; of the eight automorphisms four fix `ic²`; and
`ic² = i√2`. -/
theorem who_fixes_the_element :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      ((∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = cL c ∧ σ (iL c) = -iL c) ∧
        (∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c ∧ σ (iL c) = -iL c) ∧
        (∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = -cL c ∧ σ (iL c) = iL c) ∧
        ∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c ∧ σ (iL c) = iL c) ∧
      (∀ σ : L c ≃ₐ[ℚ] L c,
        (σ (cL c) = cL c → σ (iL c) = -iL c → σ (iL c * cL c ^ 2) ≠ iL c * cL c ^ 2) ∧
        (σ (cL c) = iL c * cL c → σ (iL c) = -iL c → σ (iL c * cL c ^ 2) = iL c * cL c ^ 2) ∧
        (σ (cL c) = -cL c → σ (iL c) = iL c → σ (iL c * cL c ^ 2) = iL c * cL c ^ 2) ∧
        (σ (cL c) = iL c * cL c → σ (iL c) = iL c → σ (iL c * cL c ^ 2) ≠ iL c * cL c ^ 2)) ∧
      (∀ σ : L c ≃ₐ[ℚ] L c,
        ((σ (cL c) = cL c ∨ σ (cL c) = -cL c) ∨
          σ (cL c) = iL c * cL c ∨ σ (cL c) = -(iL c * cL c)) ∧
        (σ (cL c) = cL c ∨ σ (cL c) = -cL c → σ (cL c ^ 2) = cL c ^ 2) ∧
        (σ (cL c) = iL c * cL c ∨ σ (cL c) = -(iL c * cL c) → σ (cL c ^ 2) = -cL c ^ 2) ∧
        (σ (iL c * cL c ^ 2) = iL c * cL c ^ 2 ↔
          (σ (iL c) = iL c ∧ σ (cL c ^ 2) = cL c ^ 2) ∨
            (σ (iL c) = -iL c ∧ σ (cL c ^ 2) = -cL c ^ 2))) ∧
      Nat.card (L c ≃ₐ[ℚ] L c) = 8 ∧
      {σ : L c ≃ₐ[ℚ] L c | σ (iL c * cL c ^ 2) = iL c * cL c ^ 2}.ncard = 4 ∧
      ((iL c * cL c ^ 2 : L c) : ℂ) = I * s2) ∧
    ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 := by
  refine ⟨fun c hpos hc => ?_, exists_c⟩
  obtain ⟨fd, g, hg⟩ := gal_L hpos hc
  obtain ⟨ρ, ⟨⟨r1, r2⟩, -⟩, -⟩ := Square.quarter_turn hpos hc
  obtain ⟨s, ⟨⟨t1, t2⟩, -⟩, -⟩ := Square.reflection hpos hc
  have hi := iL_sq c
  have i0 : iL c ≠ 0 := fun h => by simp [h] at hi
  have c0 := Square.cL_ne hpos
  have uni {a b : L c} (σ : L c ≃ₐ[ℚ] L c) (h : σ (cL c) = a ∧ σ (iL c) = b) :
      ∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = a ∧ σ (iL c) = b :=
    ⟨σ, h, fun τ hτ => Square.determined (hτ.1.trans h.1.symm) (hτ.2.trans h.2.symm)⟩
  have p0 : iL c * cL c ^ 2 ≠ 0 := mul_ne_zero i0 (pow_ne_zero 2 c0)
  have ne : -(iL c * cL c ^ 2) ≠ iL c * cL c ^ 2 := fun h => p0 (self_eq_neg.1 h.symm)
  have ne2 : -cL c ^ 2 ≠ cL c ^ 2 := fun h => pow_ne_zero 2 c0 (self_eq_neg.1 h.symm)
  have nei : -iL c ≠ iL c := fun h => i0 (self_eq_neg.1 h.symm)
  have sq1 (σ : L c ≃ₐ[ℚ] L c) (h : σ (cL c) = cL c ∨ σ (cL c) = -cL c) :
      σ (cL c ^ 2) = cL c ^ 2 := by
    rcases h with h | h <;> rw [map_pow, h]
    ring
  have sq2 (σ : L c ≃ₐ[ℚ] L c) (h : σ (cL c) = iL c * cL c ∨ σ (cL c) = -(iL c * cL c)) :
      σ (cL c ^ 2) = -cL c ^ 2 := by
    rcases h with h | h <;> rw [map_pow, h] <;> linear_combination cL c ^ 2 * hi
  have two (σ : L c ≃ₐ[ℚ] L c) : (σ (cL c) = cL c ∨ σ (cL c) = -cL c) ∨
      σ (cL c) = iL c * cL c ∨ σ (cL c) = -(iL c * cL c) := by
    rcases image_c hc σ with h | h | h | h <;> simp [h]
  have val : ((iL c * cL c ^ 2 : L c) : ℂ) = I * s2 := by
    rw [show s2 = (c : ℂ) ^ 2 from FourthRoot.s_eq hpos hc]
    rfl
  refine ⟨⟨uni s ⟨t1, t2⟩, uni (ρ * s) ⟨?_, ?_⟩, uni (ρ * ρ) ⟨?_, ?_⟩, uni ρ ⟨r1, r2⟩⟩,
    fun σ => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩,
    fun σ => ⟨two σ, sq1 σ, sq2 σ, ?_⟩, Square.card_aut hpos hc, ?_, val⟩
  · change ρ (s _) = _
    rw [t1, r1]
  · change ρ (s _) = _
    rw [t2, map_neg, r2]
  · change ρ (ρ _) = _
    rw [r1, map_mul, r1, r2]
    linear_combination cL c * hi
  · change ρ (ρ _) = _
    rw [r2, r2]
  · rw [map_mul, h2, sq1 σ (.inl h1), neg_mul]
    exact ne
  · rw [map_mul, h2, sq2 σ (.inl h1), neg_mul_neg]
  · rw [map_mul, h2, sq1 σ (.inr h1)]
  · rw [map_mul, h2, sq2 σ (.inl h1), mul_neg]
    exact ne
  · rw [map_mul]
    rcases image_I σ with h | h <;> rcases two σ with h' | h'
    · simp [h, sq1 σ h']
    · simp only [h, sq2 σ h', mul_neg, ne, ne2, nei.symm, false_and, and_false, or_self]
    · simp only [h, sq1 σ h', neg_mul, ne, ne2.symm, nei, false_and, and_false, or_self]
    · simp [h, sq2 σ h']
  · have e : Fixing (L c) ℚ⟮I * s2⟯ = {σ | σ (iL c * cL c ^ 2) = iL c * cL c ^ 2} := by
      rw [← val]
      exact fixing_simple _
    have le : ℚ⟮I * s2⟯ ≤ L c := adjoin_simple_le_iff.2 (val ▸ (iL c * cL c ^ 2).2)
    have d : finrank ℚ ℚ⟮I * s2⟯ = 2 := AllOrNone.square_degree (d := -2) (by norm_num) (by
      rw [mul_pow, s2_sq, Complex.I_sq]; simp)
    have := fixing_mul le
    rw [d, e, show finrank ℚ (L c) = 8 from FourthRoot.closure_degree hc] at this
    omega

end Fourth

/-! ### How far can the degree fall? -/

/-- The field of the real numbers inside `ℂ`. -/
def Reals : IntermediateField ℚ ℂ := (Complex.ofRealAm.restrictScalars ℚ).fieldRange

theorem mem_Reals {z : ℂ} : z ∈ Reals ↔ IsReal z := Iff.rfl

/-- The field of a square root of a rational number is a finite Galois extension. -/
theorem gal_quad {a : ℂ} {d : ℚ} (h : a ^ 2 = d) : FiniteDimensional ℚ ℚ⟮a⟯ ∧ IsGal ℚ ℚ⟮a⟯ := by
  have := gal_split (squares_split h h)
  rw [Set.pair_eq_singleton] at this
  exact ⟨this.1, this.2.2⟩

theorem sq_neg_three : (I * s3) ^ 2 = ((-3 : ℚ) : ℂ) := by
  rw [mul_pow, s3_sq, Complex.I_sq]; simp

/-- `ℚ(√-3) = ℚ(ω)`. -/
theorem field_omega : ℚ⟮I * s3⟯ = ℚ⟮ω⟯ := by
  have m := mem_adjoin_simple_self ℚ ω
  have m' := mem_adjoin_simple_self ℚ (I * s3)
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · rw [show I * s3 = 2 * ω + 1 by rw [omega_value]; ring]
    exact add_mem (mul_mem (ofNat_mem _ 2) m) (one_mem _)
  · rw [omega_value]
    exact div_mem (add_mem (neg_mem (one_mem _)) m') (ofNat_mem _ 2)

theorem gal_omega : FiniteDimensional ℚ ℚ⟮ω⟯ ∧ IsGal ℚ ℚ⟮ω⟯ := by
  have := gal_quad sq_neg_three
  rwa [field_omega] at this

/-- In a field of degree `6` with `ω` the only field of degree `2` is `ℚ(ω)`. -/
theorem only_quadratic {N F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ N]
    (d6 : finrank ℚ N = 6) (hω : ω ∈ N) (h : F ≤ N) (d : finrank ℚ F = 2) : F = ℚ⟮ω⟯ := by
  obtain ⟨fd, g⟩ := gal_omega
  have fd' : FiniteDimensional ℚ F := .of_finrank_pos (by omega)
  have hs := degree_sup ℚ⟮ω⟯ F g
  have d1 : finrank ℚ ↥(ℚ⟮ω⟯ ⊔ F) ∣ 6 :=
    d6 ▸ finrank_dvd_of_le_right (sup_le (adjoin_simple_le_iff.2 hω) h)
  have d2 : finrank ℚ ↥(ℚ⟮ω⟯ ⊓ F) ∣ 2 := d ▸ finrank_dvd_of_le_right inf_le_right
  rw [NormalLattice.ω_degree, d] at hs
  rcases (Nat.dvd_prime Nat.prime_two).1 d2 with e | e
  · rw [e] at hs
    rw [show finrank ℚ ↥(ℚ⟮ω⟯ ⊔ F) = 4 by omega] at d1
    omega
  · exact (same F _ inf_le_right (e.trans d.symm)).symm.trans
      (same ℚ⟮ω⟯ _ inf_le_left (e.trans NormalLattice.ω_degree.symm))

/-- `ℚ(∛2, ω)`, for the real number `c` with `c³ = 2`. -/
abbrev N (c : ℝ) : IntermediateField ℚ ℂ := adjoin ℚ {(c : ℂ), ω}

theorem c_mem (c : ℝ) : (c : ℂ) ∈ N c := subset_adjoin ℚ _ (by simp)
theorem ω_mem (c : ℝ) : ω ∈ N c := subset_adjoin ℚ _ (by simp)

theorem cube_coe {c : ℝ} (hc : c ^ 3 = 2) : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc

theorem gal_N {c : ℝ} (hc : c ^ 3 = 2) :
    FiniteDimensional ℚ (N c) ∧ IsGal ℚ (N c) ∧ finrank ℚ (N c) = 6 := by
  have e := AllOrNone.cube_field (cube_coe hc) two_ne_zero
  have h := gal_split (AllOrNone.cube_split 2 (d := 2) (by simp))
  have d := AllOrNone.cube_six Nat.prime_two (c := c) (by exact_mod_cast hc)
  rw [Nat.cast_ofNat, e] at d
  rw [e] at h
  exact ⟨h.1, h.2.2, d⟩

theorem degree_c {c : ℝ} (hc : c ^ 3 = 2) : finrank ℚ ℚ⟮(c : ℂ)⟯ = 3 :=
  AllOrNone.cube_degree Nat.prime_two (by exact_mod_cast hc)

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/degree-over-the-new-base`, for the real `c` with
`c³ = 2`; there is one. All fields are inside `ℂ`, and `√-3` is `i√3`. The field `L = ℚ(c, ω)` is Galois
over `ℚ` of the degree `6`, and the three degrees are `2`, `3` and `6`. Then the explanation:
`L ∩ ℝ = ℚ(c)` has the degree `3`; `ℚ(√-3) = ℚ(ω)` lies in `L` and has the degree `2`; it is the only
field of degree `2` in `L`; `√2` is not in `L`; and `L ∩ ℚ(√2) = ℚ`. -/
theorem degree_over_the_new_base :
    (∀ c : ℝ, c ^ 3 = 2 →
      (IsGal ℚ (N c) ∧ finrank ℚ (N c) = 6) ∧
      (finrank Reals (joint (N c) Reals) = 2 ∧ finrank ℚ⟮I * s3⟯ (joint (N c) ℚ⟮I * s3⟯) = 3 ∧
        finrank ℚ⟮s2⟯ (joint (N c) ℚ⟮s2⟯) = 6) ∧
      (N c ⊓ Reals = ℚ⟮(c : ℂ)⟯ ∧ finrank ℚ ℚ⟮(c : ℂ)⟯ = 3) ∧
      (ℚ⟮I * s3⟯ = ℚ⟮ω⟯ ∧ ℚ⟮ω⟯ ≤ N c ∧ finrank ℚ ℚ⟮ω⟯ = 2) ∧
      (∀ F ≤ N c, finrank ℚ F = 2 → F = ℚ⟮ω⟯) ∧ s2 ∉ N c ∧ N c ⊓ ℚ⟮s2⟯ = ⊥) ∧
    ∃ c : ℝ, c ^ 3 = 2 := by
  refine ⟨fun c hc => ?_, RoomToDivide.cbrt, RoomToDivide.cbrt_cube⟩
  obtain ⟨fd, g, d6⟩ := gal_N hc
  have only (F : IntermediateField ℚ ℂ) (h : F ≤ N c) (d : finrank ℚ F = 2) : F = ℚ⟮ω⟯ :=
    only_quadratic d6 (ω_mem c) h d
  have lω : ℚ⟮ω⟯ ≤ N c := adjoin_simple_le_iff.2 (ω_mem c)
  have n2 : s2 ∉ N c := fun h => by
    have e := only ℚ⟮s2⟯ (adjoin_simple_le_iff.2 h) NoPreferredRoot.deg2
    exact omega_not_real ω_eq (AllOrNone.real_field ⟨√2, rfl⟩ ω (e ▸ mem_adjoin_simple_self ℚ ω))
  -- the common part with the real numbers
  have fR : FiniteDimensional ℚ ↥(N c ⊓ Reals) := fin_le inf_le_left
  have lc : ℚ⟮(c : ℂ)⟯ ≤ N c ⊓ Reals := adjoin_simple_le_iff.2 ⟨c_mem c, ⟨c, rfl⟩⟩
  have hR : finrank ℚ ↥(N c ⊓ Reals) = 3 := by
    have h1 : finrank ℚ ↥(N c ⊓ Reals) ∣ 6 := d6 ▸ finrank_dvd_of_le_right inf_le_left
    have h2 : 3 ∣ finrank ℚ ↥(N c ⊓ Reals) := degree_c hc ▸ finrank_dvd_of_le_right lc
    have h3 : finrank ℚ ↥(N c ⊓ Reals) ≠ 6 := fun h => by
      have e := same (N c) _ inf_le_left (h.trans d6.symm)
      have m : ω ∈ N c ⊓ Reals := by rw [e]; exact ω_mem c
      exact omega_not_real ω_eq m.2
    have := Nat.le_of_dvd (by norm_num) h1
    have pos : 0 < finrank ℚ ↥(N c ⊓ Reals) := finrank_pos
    omega
  have hω : N c ⊓ ℚ⟮I * s3⟯ = ℚ⟮ω⟯ := by rw [field_omega, inf_eq_right.2 lω]
  have h2 : finrank ℚ ↥(N c ⊓ ℚ⟮s2⟯) = 1 := by
    have h : finrank ℚ ↥(N c ⊓ ℚ⟮s2⟯) ∣ 2 :=
      NoPreferredRoot.deg2 ▸ finrank_dvd_of_le_right inf_le_right
    refine ((Nat.dvd_prime Nat.prime_two).1 h).resolve_right fun h => n2 ?_
    have e := same ℚ⟮s2⟯ _ inf_le_right (h.trans NoPreferredRoot.deg2.symm)
    have m : s2 ∈ N c ⊓ ℚ⟮s2⟯ := by rw [e]; exact mem_adjoin_simple_self ℚ s2
    exact m.1
  refine ⟨⟨g, d6⟩, ⟨?_, ?_, ?_⟩,
    ⟨(same _ _ lc ((degree_c hc).trans hR.symm)).symm, degree_c hc⟩,
    ⟨field_omega, lω, NormalLattice.ω_degree⟩, only, n2, IntermediateField.finrank_eq_one_iff.1 h2⟩
  · have := degree_joint (N c) Reals g
    rw [hR, d6] at this
    omega
  · have := degree_joint (N c) ℚ⟮I * s3⟯ g
    rw [hω, NormalLattice.ω_degree, d6] at this
    omega
  · have := degree_joint (N c) ℚ⟮s2⟯ g
    rwa [h2, mul_one, d6] at this

section Fifteen
variable (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] (M E : IntermediateField K Ω)

theorem degrees_divide (hM : IsGal K M) (d : finrank K M = 15) :
    finrank E (joint M E) = finrank (meet M E) M ∧ finrank E (joint M E) ∣ 15 := by
  have : FiniteDimensional K M := .of_finrank_pos (by omega)
  obtain ⟨h1, h2⟩ := LargerBase.step4 M E hM
  exact ⟨h1, by rw [h1, ← d]; exact h2⟩

theorem finite_example (hK : Nat.card K = 2) (hM : Nat.card M = 2 ^ 15) :
    IsGal K M ∧ finrank K M = 15 ∧ ∀ d ∈ ({1, 3, 5, 15} : Set ℕ),
      (∃ E ≤ M, Nat.card E = 2 ^ d) ∧
        ∀ E ≤ M, Nat.card E = 2 ^ d → finrank E (joint M E) = 15 / d := by
  have fK : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have fM : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; norm_num)
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- the number of elements gives the degree
  have deg (E : IntermediateField K Ω) (d : ℕ) (h : Nat.card E = 2 ^ d) : finrank K E = d := by
    have : Finite E := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
    have h' := Module.natCard_eq_pow_finrank (K := K) (V := E)
    rw [h, hK] at h'
    exact (Nat.pow_right_injective le_rfl h').symm
  have d15 := deg M 15 hM
  have g : IsGal K M := gal_iff.2.2 (IsGalois.card_aut_eq_finrank K M)
  refine ⟨g, d15, fun d hd => ⟨?_, fun E le hE => ?_⟩⟩
  · have dvd : d ∣ 15 := by rcases hd with rfl | rfl | rfl | rfl <;> decide
    have pos : 0 < d := Nat.pos_of_dvd_of_pos dvd (by norm_num)
    have : NeZero d := ⟨pos.ne'⟩
    have : CharP K 2 := by
      have := Fintype.ofFinite K
      exact charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hK])
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K)
      (K := FiniteField.Extension K 2 d) (L := M)
      (by rw [FiniteField.finrank_extension, d15]; exact dvd)
    refine ⟨(M.val.comp φ).fieldRange, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (φ x).2
    · refine (Nat.card_congr (AlgEquiv.ofInjectiveField (M.val.comp φ)).toEquiv).symm.trans ?_
      rw [FiniteField.natCard_extension, hK]
  · have h := degree_joint M E g
    rw [inf_eq_right.2 le, deg E d hE, d15] at h
    have : 0 < d := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
    rw [← h, Nat.mul_div_cancel _ this]

end Fifteen

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/which-degrees-can-occur`. For every Galois extension
`L/K` of degree `15` and every extension `E` of `K` in the same field, `[LE : E] = [L : L ∩ E]` divides
`15`, so it is not `2` and not `4`. Then the example: let `K` have `2` and `L` have `2¹⁵` elements. Then
`L/K` is Galois of degree `15`; for `d = 1, 3, 5, 15` the field `L` contains a field with `2ᵈ` elements,
and if `E` is one, then `[LE : E] = 15/d`; and there are such `K` and `L`. So the numbers that occur are
the divisors of `15`, among them `1`, `3` and `15`. -/
theorem which_degrees_can_occur :
    (∀ (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] (M E : IntermediateField K Ω),
      IsGal K M → finrank K M = 15 →
        finrank E (joint M E) = finrank (meet M E) M ∧ finrank E (joint M E) ∣ 15 ∧
          finrank E (joint M E) ≠ 2 ∧ finrank E (joint M E) ≠ 4) ∧
    (∀ (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω),
      Nat.card K = 2 → Nat.card M = 2 ^ 15 → IsGal K M ∧ finrank K M = 15 ∧
        ∀ d ∈ ({1, 3, 5, 15} : Set ℕ), (∃ E ≤ M, Nat.card E = 2 ^ d) ∧
          ∀ E ≤ M, Nat.card E = 2 ^ d → finrank E (joint M E) = 15 / d) ∧
    (∃ (K Ω : Type) (_ : Field K) (_ : Field Ω) (_ : Algebra K Ω) (M : IntermediateField K Ω),
      Nat.card K = 2 ∧ Nat.card M = 2 ^ 15) ∧
    ∀ n : ℕ, (∃ (K Ω : Type) (_ : Field K) (_ : Field Ω) (_ : Algebra K Ω)
      (M E : IntermediateField K Ω), IsGal K M ∧ finrank K M = 15 ∧ finrank E (joint M E) = n) ↔
        n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have div {n : ℕ} (h : n ∣ 15) : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
    have : n ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
    rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide +kernel] at this
    simpa using this
  have model : ∃ (K Ω : Type) (_ : Field K) (_ : Field Ω) (_ : Algebra K Ω)
      (M : IntermediateField K Ω), Nat.card K = 2 ∧ Nat.card M = 2 ^ 15 := by
    refine ⟨ZMod 2, GaloisField 2 15, inferInstance, inferInstance, inferInstance, ⊤, by simp, ?_⟩
    rw [Nat.card_congr topEquiv.toEquiv, GaloisField.card 2 15 (by norm_num)]
  refine ⟨fun K Ω _ _ _ M E hM d => ?_, fun K Ω _ _ _ => finite_example K Ω, model, fun n => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := degrees_divide K Ω M E hM d
    refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩ <;> rw [h] at h2 <;> omega
  · rintro ⟨K, Ω, _, _, _, M, E, hM, d, rfl⟩
    exact div (degrees_divide K Ω M E hM d).2
  · obtain ⟨K, Ω, _, _, _, M, hK, hM⟩ := model
    obtain ⟨g, d15, all⟩ := finite_example K Ω M hK hM
    have use (d : ℕ) (hd : d ∈ ({1, 3, 5, 15} : Set ℕ)) (e : 15 / d = n) :
        ∃ (K Ω : Type) (_ : Field K) (_ : Field Ω) (_ : Algebra K Ω) (M E : IntermediateField K Ω),
          IsGal K M ∧ finrank K M = 15 ∧ finrank E (joint M E) = n := by
      obtain ⟨⟨E, le, hE⟩, h⟩ := all d hd
      exact ⟨K, Ω, _, _, _, M, E, g, d15, (h E le hE).trans e⟩
    rcases h with rfl | rfl | rfl | rfl
    exacts [use 15 (by simp) rfl, use 5 (by simp) rfl, use 3 (by simp) rfl, use 1 (by simp) rfl]

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/divides-without-galois-fault`. For all fields the
first, the second and the fourth line are true, for `L = K(a)` of finite degree over `K` and every `E`;
and the degree of `m₁` is at most the degree of `m`. The third line does not follow, for the claim is
false: `∛2` is the real number `c` with `c³ = 2`, and for `a = ω∛2` and `E = ℚ(∛2)` one gets
`[LE : E] = 2` and `[L : ℚ] = 3`, and these are the degrees of `m₁` and `m`. Over `ℚ(∛2)` the
polynomial `X³ - 2` has a factor of degree `2`. -/
theorem divides_without_galois_fault :
    (∀ (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] (a : Ω) (E : IntermediateField K Ω),
      FiniteDimensional K K⟮a⟯ →
        ((minpoly K a).natDegree = finrank K K⟮a⟯ ∧ joint K⟮a⟯ E = E⟮a⟯) ∧
        minpoly E a ∣ (minpoly K a).map (algebraMap K E) ∧
        ((minpoly E a).natDegree = finrank E (joint K⟮a⟯ E) ∧
          (minpoly K a).natDegree = finrank K K⟮a⟯) ∧
        (minpoly E a).natDegree ≤ (minpoly K a).natDegree) ∧
    (∀ c : ℝ, c ^ 3 = 2 →
      (finrank ℚ⟮(c : ℂ)⟯ (joint ℚ⟮ω * c⟯ ℚ⟮(c : ℂ)⟯) = 2 ∧ finrank ℚ ℚ⟮ω * c⟯ = 3) ∧
      ((minpoly ℚ⟮(c : ℂ)⟯ (ω * c)).natDegree = 2 ∧ (minpoly ℚ (ω * c)).natDegree = 3) ∧
      ¬ (minpoly ℚ⟮(c : ℂ)⟯ (ω * c)).natDegree ∣ (minpoly ℚ (ω * c)).natDegree ∧
      ¬ finrank ℚ⟮(c : ℂ)⟯ (joint ℚ⟮ω * c⟯ ℚ⟮(c : ℂ)⟯) ∣ finrank ℚ ℚ⟮ω * c⟯ ∧
      ∃ g : ℚ⟮(c : ℂ)⟯[X], g ∣ (X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ ℚ⟮(c : ℂ)⟯) ∧
        g.natDegree = 2) ∧
    (∃ c : ℝ, c ^ 3 = 2) ∧ ω = Complex.exp (2 * Real.pi * I / 3) := by
  have gen (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] (a : Ω)
      (E : IntermediateField K Ω) (fd : FiniteDimensional K K⟮a⟯) :
      ((minpoly K a).natDegree = finrank K K⟮a⟯ ∧ joint K⟮a⟯ E = E⟮a⟯) ∧
        minpoly E a ∣ (minpoly K a).map (algebraMap K E) ∧
        ((minpoly E a).natDegree = finrank E (joint K⟮a⟯ E) ∧
          (minpoly K a).natDegree = finrank K K⟮a⟯) ∧
        (minpoly E a).natDegree ≤ (minpoly K a).natDegree := by
    have int : IsIntegral K a :=
      (AdjoinSimple.isIntegral_gen K a).1 (IsIntegral.of_finite K (AdjoinSimple.gen K a))
    have d : minpoly E a ∣ (minpoly K a).map (algebraMap K E) := minpoly.dvd_map_of_isScalarTower K E a
    have e := FalseLargerBase.joint_simple E a
    refine ⟨⟨(adjoin.finrank int).symm, e⟩, d, ⟨?_, (adjoin.finrank int).symm⟩, ?_⟩
    · rw [e, adjoin.finrank int.tower_top]
    · have := natDegree_le_of_dvd d (Polynomial.map_ne_zero (minpoly.ne_zero int))
      rwa [natDegree_map] at this
  refine ⟨gen, fun c hc => ?_, ⟨RoomToDivide.cbrt, RoomToDivide.cbrt_cube⟩, rfl⟩
  obtain rfl : c = W7Extensions.CubeRoots.root :=
    EgCount.real_unique hc W7Extensions.CubeRoots.root_cube
  have d3 := (FalseLargerBase.degree NormalLattice.ωc_cube).2
  have d2 := FalseLargerBase.degree_joint
  have int := (FalseLargerBase.degree NormalLattice.ωc_cube).1
  have m2 : (minpoly FalseLargerBase.E (ω * NormalLattice.c)).natDegree = 2 := by
    rw [← d2, FalseLargerBase.joint_simple, adjoin.finrank int.tower_top]
  have m3 : (minpoly ℚ (ω * NormalLattice.c)).natDegree = 3 := by rw [← d3, adjoin.finrank int]
  refine ⟨⟨d2, d3⟩, ⟨m2, m3⟩, ?_, ?_, FalseLargerBase.quad, ?_, FalseLargerBase.quad_natDegree⟩
  · change ¬ (minpoly FalseLargerBase.E (ω * NormalLattice.c)).natDegree ∣
      (minpoly ℚ (ω * NormalLattice.c)).natDegree
    rw [m2, m3]
    decide
  · change ¬ finrank FalseLargerBase.E (joint FalseLargerBase.L FalseLargerBase.E) ∣
      finrank ℚ FalseLargerBase.L
    rw [d2, d3]
    decide
  · have := FalseLargerBase.factor
    rw [NormalLattice.cubic, show (C 2 : ℚ[X]) = 2 from rfl] at this
    exact ⟨_, this.trans (mul_comm _ _)⟩

/-! ### Do they agree? -/

/-- The square root of `6` as a complex number. -/
abbrev s6 : ℂ := ((√6 : ℝ) : ℂ)

theorem s6_eq : s6 = s2 * s3 := by
  rw [s6, W7Extensions.FourNumbers.root6, Complex.ofReal_mul]

theorem s6_sq : s6 ^ 2 = 6 := by
  rw [s6_eq, mul_pow, s2_sq, s3_sq]; norm_num

section Two
variable {a b : ℂ} {p q : ℤ} (ha : a ^ 2 = p) (hb : b ^ 2 = q)

include ha hb in
theorem gal_two : FiniteDimensional ℚ (adjoin ℚ {a, b}) ∧ IsGal ℚ (adjoin ℚ {a, b}) := by
  have h := gal_split (squares_split (x := a) (y := b) (a := p) (b := q) (by simpa using ha)
    (by simpa using hb))
  exact ⟨h.1, h.2.2⟩

variable (hp : ¬ IsSquare p) (hq : ¬ IsSquare q) (hpq : ¬ IsSquare (q * p))

include ha hp in
theorem deg_one : finrank ℚ ℚ⟮a⟯ = 2 :=
  AllOrNone.square_degree (d := p) (fun h => hp (Rat.isSquare_intCast_iff.1 h)) (by simpa using ha)

include ha hb hp hq hpq in
/-- Two independent square roots generate a field of degree `4`. -/
theorem deg_two : finrank ℚ (adjoin ℚ {a, b}) = 4 := by
  obtain ⟨fa, ga⟩ := gal_quad (d := p) (by simpa using ha)
  obtain ⟨fb, gb⟩ := gal_quad (d := q) (by simpa using hb)
  have h := degree_sup ℚ⟮a⟯ ℚ⟮b⟯ ga
  have d1 := deg_one ha hp
  have d2 := deg_one hb hq
  have hi : finrank ℚ ↥(ℚ⟮a⟯ ⊓ ℚ⟮b⟯) = 1 := by
    have h' : finrank ℚ ↥(ℚ⟮a⟯ ⊓ ℚ⟮b⟯) ∣ 2 := d1 ▸ finrank_dvd_of_le_right inf_le_left
    refine ((Nat.dvd_prime Nat.prime_two).1 h').resolve_right fun h' => ?_
    have e := same ℚ⟮b⟯ _ inf_le_right (h'.trans d2.symm)
    have m : b ∈ ℚ⟮a⟯ ⊓ ℚ⟮b⟯ := by rw [e]; exact mem_adjoin_simple_self ℚ b
    have m : b ∈ adjoin ℚ (insert a ∅) := by rw [insert_empty_eq]; exact m.1
    rcases descend ha (intCast_mem _ p) (intCast_mem _ q) ⟨b, m, hb⟩ with h | h
    · exact no_rational hq h
    · exact no_rational hpq (by push_cast; exact h)
  rw [hi, d1, d2, mul_one] at h
  rw [Set.insert_eq, adjoin_union]
  exact h

end Two

/-- The automorphism `σ` of `ℚ(a, b)` sends `a` to `εa` and `b` to `δb`, with signs `ε` and `δ`. -/
def Acts {a b : ℂ} (σ : adjoin ℚ {a, b} ≃ₐ[ℚ] adjoin ℚ {a, b}) (ε δ : ℤˣ) : Prop :=
  (σ ⟨a, subset_adjoin ℚ _ (by simp)⟩ : ℂ) = ((ε : ℤ) : ℂ) * a ∧
    (σ ⟨b, subset_adjoin ℚ _ (by simp)⟩ : ℂ) = ((δ : ℤ) : ℂ) * b

section Signs
variable {a b : ℂ} {p q : ℤ} (ha : a ^ 2 = p) (hb : b ^ 2 = q)

theorem sign_unique {x : ℂ} (hx : x ≠ 0) {ε δ : ℤˣ} (h : ((ε : ℤ) : ℂ) * x = ((δ : ℤ) : ℂ) * x) :
    ε = δ :=
  Units.ext (by exact_mod_cast mul_right_cancel₀ hx h)

theorem image_sign {M : IntermediateField ℚ ℂ} (σ : M ≃ₐ[ℚ] M) (x : M) {n : ℤ}
    (h : (x : ℂ) ^ 2 = n) : ∃ ε : ℤˣ, (σ x : ℂ) = ((ε : ℤ) : ℂ) * x := by
  have h1 : x ^ 2 = (n : M) := Subtype.ext (by simpa using h)
  have h2 : (σ x) ^ 2 = x ^ 2 := by rw [← map_pow, h1, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
  exacts [⟨1, by rw [e]; simp⟩, ⟨-1, by rw [e]; simp⟩]

theorem value {M : IntermediateField ℚ ℂ} (σ : M ≃ₐ[ℚ] M) (s x : M) {u w : ℚ}
    (e : (x : ℂ) = u + w * s) : (σ x : ℂ) = u + w * σ s := by
  have : x = (u : M) + (w : M) * s := Subtype.ext (by push_cast; exact e)
  rw [this, map_add, map_mul, map_ratCast, map_ratCast]
  push_cast
  rfl

theorem acts_determined {σ τ : adjoin ℚ {a, b} ≃ₐ[ℚ] adjoin ℚ {a, b}} {ε δ : ℤˣ}
    (h : Acts σ ε δ) (h' : Acts τ ε δ) : σ = τ := by
  have : (σ : adjoin ℚ {a, b} →ₐ[ℚ] adjoin ℚ {a, b}) = τ := by
    refine algHom_ext_of_eq_adjoin ℚ (s := {a, b}) rfl fun x hx => ?_
    rcases hx with rfl | rfl
    · exact Subtype.ext (h.1.trans h'.1.symm)
    · exact Subtype.ext (h.2.trans h'.2.symm)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

include ha hb in
theorem acts_some (σ : adjoin ℚ {a, b} ≃ₐ[ℚ] adjoin ℚ {a, b}) : ∃ ε δ : ℤˣ, Acts σ ε δ := by
  obtain ⟨ε, h1⟩ := image_sign σ ⟨a, subset_adjoin ℚ _ (by simp)⟩ ha
  obtain ⟨δ, h2⟩ := image_sign σ ⟨b, subset_adjoin ℚ _ (by simp)⟩ hb
  exact ⟨ε, δ, h1, h2⟩

include ha hb in
/-- If the degree is `4`, all four choices of signs occur, each for one automorphism. -/
theorem acts_all (d : finrank ℚ (adjoin ℚ {a, b}) = 4) (ε δ : ℤˣ) :
    ∃! σ : adjoin ℚ {a, b} ≃ₐ[ℚ] adjoin ℚ {a, b}, Acts σ ε δ := by
  obtain ⟨fd, g⟩ := gal_two ha hb
  choose e₁ e₂ he using acts_some ha hb
  let F (σ : adjoin ℚ {a, b} ≃ₐ[ℚ] adjoin ℚ {a, b}) : ℤˣ × ℤˣ := (e₁ σ, e₂ σ)
  have inj : Function.Injective F := fun σ τ h => by
    have h1 : e₁ σ = e₁ τ := congrArg Prod.fst h
    have h2 : e₂ σ = e₂ τ := congrArg Prod.snd h
    have := he σ
    rw [h1, h2] at this
    exact acts_determined this (he τ)
  have card : Nat.card (ℤˣ × ℤˣ) = 4 := by rw [Nat.card_eq_fintype_card]; decide
  obtain ⟨σ, h⟩ := (inj.bijective_of_nat_card_le (by rw [gal_iff.2.1 g, d, card])).2 (ε, δ)
  have := he σ
  rw [show e₁ σ = ε from congrArg Prod.fst h, show e₂ σ = δ from congrArg Prod.snd h] at this
  exact ⟨σ, this, fun τ hτ => acts_determined hτ this⟩

end Signs

/-- The automorphisms `σ₁` of `L₁` and `σ₂` of `L₂` come from an automorphism `σ` of `M`: it has the same
values as `σ₁` on `L₁` and the same values as `σ₂` on `L₂`. -/
def ComeFrom {L₁ L₂ : IntermediateField ℚ ℂ} (M : IntermediateField ℚ ℂ) (σ₁ : L₁ ≃ₐ[ℚ] L₁)
    (σ₂ : L₂ ≃ₐ[ℚ] L₂) : Prop :=
  ∃ σ : M ≃ₐ[ℚ] M, (∀ x (h : x ∈ L₁) (h' : x ∈ M), (σ ⟨x, h'⟩ : ℂ) = σ₁ ⟨x, h⟩) ∧
    ∀ x (h : x ∈ L₂) (h' : x ∈ M), (σ ⟨x, h'⟩ : ℂ) = σ₂ ⟨x, h⟩

theorem come_from_iff {L₁ L₂ M : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L₁]
    [FiniteDimensional ℚ L₂] (h₁ : IsGal ℚ L₁) (h₂ : IsGal ℚ L₂) (hM : L₁ ⊔ L₂ = M)
    (σ₁ : L₁ ≃ₐ[ℚ] L₁) (σ₂ : L₂ ≃ₐ[ℚ] L₂) : ComeFrom M σ₁ σ₂ ↔
      ∀ (x : ℂ) (m₁ : x ∈ L₁) (m₂ : x ∈ L₂), (σ₁ ⟨x, m₁⟩ : ℂ) = σ₂ ⟨x, m₂⟩ := by
  subst hM
  obtain ⟨-, hP, φ, hφ, -, hr, -⟩ := Product.product L₁ L₂ h₁ h₂
  constructor
  · rintro ⟨σ, k₁, k₂⟩ x m₁ m₂
    have m : x ∈ L₁ ⊔ L₂ := (le_sup_left : L₁ ≤ L₁ ⊔ L₂) m₁
    exact (k₁ x m₁ m).symm.trans (k₂ x m₂ m)
  · intro h
    have h : (σ₁, σ₂) ∈ φ.range := by rw [hr]; exact (hP _).2 h
    obtain ⟨σ, hσ⟩ := h
    refine ⟨σ, fun x h h' => ?_, fun x h h' => ?_⟩
    · have := (hφ σ).1 ⟨x, h⟩
      rw [hσ] at this
      exact this.symm
    · have := (hφ σ).2 ⟨x, h⟩
      rw [hσ] at this
      exact this.symm

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/which-pairs-fit`, with the real numbers inside `ℂ`. For
each of the three options there is exactly one automorphism `σ₁` of `ℚ(√2, √3)` and exactly one `σ₂` of
`ℚ(√5, √6)` with these signs. The first and the second pair come from an automorphism of `ℚ(√2, √3, √5)`,
the third does not. Then the explanation: `√6 = √2√3`; the common part of the two fields is `ℚ(√6)`; every
automorphism of one of the two fields is given by two signs; and a pair comes from an automorphism of
`ℚ(√2, √3, √5)` exactly if the sign of `√6` is the product of those of `√2` and `√3`, whatever the sign of
`√5` is. -/
theorem which_pairs_fit :
    (((∃! σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3}, Acts σ₁ (-1) 1) ∧
        ∃! σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}, Acts σ₂ 1 (-1)) ∧
      ∀ (σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3})
        (σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}), Acts σ₁ (-1) 1 → Acts σ₂ 1 (-1) →
          ComeFrom (adjoin ℚ {s2, s3, s5}) σ₁ σ₂) ∧
    (((∃! σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3}, Acts σ₁ (-1) (-1)) ∧
        ∃! σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}, Acts σ₂ (-1) 1) ∧
      ∀ (σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3})
        (σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}), Acts σ₁ (-1) (-1) → Acts σ₂ (-1) 1 →
          ComeFrom (adjoin ℚ {s2, s3, s5}) σ₁ σ₂) ∧
    (((∃! σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3}, Acts σ₁ 1 (-1)) ∧
        ∃! σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}, Acts σ₂ (-1) 1) ∧
      ∀ (σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3})
        (σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}), Acts σ₁ 1 (-1) → Acts σ₂ (-1) 1 →
          ¬ ComeFrom (adjoin ℚ {s2, s3, s5}) σ₁ σ₂) ∧
    (s6 = s2 * s3 ∧ adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6} = ℚ⟮s6⟯) ∧
    ((∀ σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3}, ∃ ε δ : ℤˣ, Acts σ₁ ε δ) ∧
      ∀ σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}, ∃ η θ : ℤˣ, Acts σ₂ η θ) ∧
    ∀ (σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3})
      (σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}) (ε δ η θ : ℤˣ), Acts σ₁ ε δ → Acts σ₂ η θ →
        (ComeFrom (adjoin ℚ {s2, s3, s5}) σ₁ σ₂ ↔ θ = ε * δ) := by
  have h2 : s2 ^ 2 = ((2 : ℤ) : ℂ) := by exact_mod_cast s2_sq
  have h3 : s3 ^ 2 = ((3 : ℤ) : ℂ) := by exact_mod_cast s3_sq
  have h5 : s5 ^ 2 = ((5 : ℤ) : ℂ) := by exact_mod_cast s5_sq
  have h6 : s6 ^ 2 = ((6 : ℤ) : ℂ) := by exact_mod_cast s6_sq
  obtain ⟨f₁, g₁⟩ := gal_two h2 h3
  obtain ⟨f₂, g₂⟩ := gal_two h5 h6
  have d₁ : finrank ℚ (adjoin ℚ {s2, s3}) = 4 :=
    deg_two h2 h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₂ : finrank ℚ (adjoin ℚ {s5, s6}) = 4 :=
    deg_two h5 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m2 : s2 ∈ adjoin ℚ {s2, s3} := subset_adjoin ℚ _ (by simp)
  have m3 : s3 ∈ adjoin ℚ {s2, s3} := subset_adjoin ℚ _ (by simp)
  have m5 : s5 ∈ adjoin ℚ {s5, s6} := subset_adjoin ℚ _ (by simp)
  have m6 : s6 ∈ adjoin ℚ {s5, s6} := subset_adjoin ℚ _ (by simp)
  have m6' : s6 ∈ adjoin ℚ {s2, s3} := by rw [s6_eq]; exact mul_mem m2 m3
  -- `√5` is not in the first field
  have n5 : s5 ∉ adjoin ℚ {s2, s3} := by
    intro m
    have no {n : ℤ} (hn : ¬ IsSquare n) (h3n : ¬ IsSquare (n * 3)) :
        ¬ ∃ z ∈ adjoin ℚ ({s3} : Set ℂ), z ^ 2 = n := by
      intro h
      rw [← insert_empty_eq] at h
      rcases descend h3 (intCast_mem _ 3) (intCast_mem _ n) h with h | h
      · exact no_rational hn h
      · exact no_rational h3n (by push_cast at h ⊢; exact h)
    rcases descend h2 (intCast_mem _ 2) (intCast_mem _ 5) ⟨s5, m, h5⟩ with h | h
    · exact no (n := 5) (by decide +kernel) (by decide +kernel) h
    · exact no (n := 10) (by decide +kernel) (by decide +kernel) (by
        obtain ⟨z, hz, e⟩ := h
        exact ⟨z, hz, by rw [e]; norm_num⟩)
  -- the common part
  have le : ℚ⟮s6⟯ ≤ adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6} := adjoin_simple_le_iff.2 ⟨m6', m6⟩
  have fd : FiniteDimensional ℚ ↥(adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6}) :=
    fin_le inf_le_left
  have d6 : finrank ℚ ℚ⟮s6⟯ = 2 := deg_one h6 (by decide +kernel)
  have common : adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6} = ℚ⟮s6⟯ := by
    refine (same _ _ le (d6.trans ?_)).symm
    have k1 : finrank ℚ ↥(adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6}) ∣ 4 :=
      d₁ ▸ finrank_dvd_of_le_right inf_le_left
    have k2 : 2 ∣ finrank ℚ ↥(adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6}) :=
      d6 ▸ finrank_dvd_of_le_right le
    have k3 : finrank ℚ ↥(adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6}) ≠ 4 := fun h => n5 (by
      have e := same (adjoin ℚ {s5, s6}) _ inf_le_right (h.trans d₂.symm)
      have m : s5 ∈ adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6} := by rw [e]; exact m5
      exact m.1)
    have := Nat.le_of_dvd (by norm_num) k1
    have pos : 0 < finrank ℚ ↥(adjoin ℚ {s2, s3} ⊓ adjoin ℚ {s5, s6}) := finrank_pos
    omega
  have sup : adjoin ℚ {s2, s3} ⊔ adjoin ℚ {s5, s6} = adjoin ℚ {s2, s3, s5} := by
    rw [← adjoin_union]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · have k2 : s2 ∈ adjoin ℚ {s2, s3, s5} := subset_adjoin ℚ _ (by simp)
      have k3 : s3 ∈ adjoin ℚ {s2, s3, s5} := subset_adjoin ℚ _ (by simp)
      have k5 : s5 ∈ adjoin ℚ {s2, s3, s5} := subset_adjoin ℚ _ (by simp)
      rintro x ((rfl | rfl) | (rfl | rfl))
      exacts [k2, k3, k5, by rw [SetLike.mem_coe, s6_eq]; exact mul_mem k2 k3]
    · rintro x (rfl | rfl | rfl) <;> simp
  have s60 : s6 ≠ 0 := fun h => by have := s6_sq; rw [h] at this; norm_num at this
  have key (σ₁ : adjoin ℚ {s2, s3} ≃ₐ[ℚ] adjoin ℚ {s2, s3})
      (σ₂ : adjoin ℚ {s5, s6} ≃ₐ[ℚ] adjoin ℚ {s5, s6}) (ε δ η θ : ℤˣ) (a₁ : Acts σ₁ ε δ)
      (a₂ : Acts σ₂ η θ) : ComeFrom (adjoin ℚ {s2, s3, s5}) σ₁ σ₂ ↔ θ = ε * δ := by
    have v₁ : (σ₁ ⟨s6, m6'⟩ : ℂ) = (((ε * δ : ℤˣ) : ℤ) : ℂ) * s6 := by
      have e : (⟨s6, m6'⟩ : adjoin ℚ {s2, s3}) = ⟨s2, m2⟩ * ⟨s3, m3⟩ := Subtype.ext s6_eq
      rw [e, map_mul, MulMemClass.coe_mul, a₁.1, a₁.2, s6_eq]
      push_cast
      ring
    rw [come_from_iff g₁ g₂ sup]
    constructor
    · intro h
      exact sign_unique s60 (a₂.2.symm.trans ((h s6 m6' m6).symm.trans v₁))
    · rintro rfl x x₁ x₂
      have hx : x ∈ ℚ⟮s6⟯ := common ▸ ⟨x₁, x₂⟩
      obtain ⟨u, w, e⟩ := (W7Extensions.Quadratic.mem_iff (d := (6 : ℚ)) (by norm_num)
        (by rw [s6_sq, map_ofNat]) x).1 hx
      rw [eq_ratCast, eq_ratCast] at e
      rw [value σ₁ ⟨s6, m6'⟩ ⟨x, x₁⟩ e, value σ₂ ⟨s6, m6⟩ ⟨x, x₂⟩ e, v₁, a₂.2]
  have all₁ := acts_all h2 h3 d₁
  have all₂ := acts_all h5 h6 d₂
  exact ⟨⟨⟨all₁ _ _, all₂ _ _⟩, fun σ₁ σ₂ a₁ a₂ => (key σ₁ σ₂ _ _ _ _ a₁ a₂).2 (by decide)⟩,
    ⟨⟨all₁ _ _, all₂ _ _⟩, fun σ₁ σ₂ a₁ a₂ => (key σ₁ σ₂ _ _ _ _ a₁ a₂).2 (by decide)⟩,
    ⟨⟨all₁ _ _, all₂ _ _⟩, fun σ₁ σ₂ a₁ a₂ h => absurd ((key σ₁ σ₂ _ _ _ _ a₁ a₂).1 h) (by decide)⟩,
    ⟨s6_eq, common⟩, ⟨acts_some h2 h3, acts_some h5 h6⟩, key⟩

/-- The field `F` has as many automorphisms as its degree if it is Galois. -/
theorem card_auto {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] (h : IsGal ℚ F) :
    Nat.card (F ≃+* F) = finrank ℚ F := by
  rw [Nat.card_congr (RingEquiv.equivRatAlgEquiv F F), gal_iff.2.1 h]

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/degree-of-two-together`, inside `ℂ`, for the real `c`
with `c³ = 2`; there is one. All six fields are Galois over `ℚ`. The field `L₁L₂` has `12`, `6` and `8`
automorphisms. Then the explanation: in the first line the common part is `ℚ`, and the degrees are `2`
and `6`; in the second line `L₁ = ℚ(ω)` lies in `L₂`, and `L₁L₂ = L₂`; in the third line the common part is
`ℚ(i)`, of degree `2`, and both degrees are `4`. For all finite Galois extensions of `ℚ` the number of
automorphisms of `L₁L₂`, multiplied by `[L₁ ∩ L₂ : ℚ]`, is the product of those of `L₁` and `L₂`. -/
theorem degree_of_two_together :
    (∀ c : ℝ, c ^ 3 = 2 →
      (Nat.card (↥(ℚ⟮I⟯ ⊔ N c) ≃+* ↥(ℚ⟮I⟯ ⊔ N c)) = 12 ∧
        Nat.card (↥(ℚ⟮I * s3⟯ ⊔ N c) ≃+* ↥(ℚ⟮I * s3⟯ ⊔ N c)) = 6 ∧
        Nat.card (↥(adjoin ℚ {s2, I} ⊔ adjoin ℚ {s3, I}) ≃+*
          ↥(adjoin ℚ {s2, I} ⊔ adjoin ℚ {s3, I})) = 8) ∧
      (IsGal ℚ ℚ⟮I⟯ ∧ IsGal ℚ (N c) ∧ IsGal ℚ ℚ⟮I * s3⟯ ∧ IsGal ℚ (adjoin ℚ {s2, I}) ∧
        IsGal ℚ (adjoin ℚ {s3, I})) ∧
      (ℚ⟮I⟯ ⊓ N c = ⊥ ∧ finrank ℚ ℚ⟮I⟯ = 2 ∧ finrank ℚ (N c) = 6) ∧
      (ℚ⟮I * s3⟯ = ℚ⟮ω⟯ ∧ ℚ⟮ω⟯ ≤ N c ∧ ℚ⟮I * s3⟯ ⊔ N c = N c)) ∧
    (∃ c : ℝ, c ^ 3 = 2) ∧
    (adjoin ℚ {s2, I} ⊓ adjoin ℚ {s3, I} = ℚ⟮I⟯ ∧ finrank ℚ (adjoin ℚ {s2, I}) = 4 ∧
      finrank ℚ (adjoin ℚ {s3, I}) = 4) ∧
    ∀ L₁ L₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ L₁ → FiniteDimensional ℚ L₂ → IsGal ℚ L₁ →
      IsGal ℚ L₂ → Nat.card (↥(L₁ ⊔ L₂) ≃+* ↥(L₁ ⊔ L₂)) * finrank ℚ ↥(L₁ ⊓ L₂) =
        Nat.card (L₁ ≃+* L₁) * Nat.card (L₂ ≃+* L₂) := by
  have count (L₁ L₂ : IntermediateField ℚ ℂ) (f₁ : FiniteDimensional ℚ L₁)
      (f₂ : FiniteDimensional ℚ L₂) (g₁ : IsGal ℚ L₁) (g₂ : IsGal ℚ L₂) :
      Nat.card (↥(L₁ ⊔ L₂) ≃+* ↥(L₁ ⊔ L₂)) = finrank ℚ ↥(L₁ ⊔ L₂) := by
    obtain ⟨f, g⟩ := Product.step1 L₁ L₂ g₁ g₂
    exact card_auto g
  have h1 : I ^ 2 = ((-1 : ℤ) : ℂ) := by simp
  have h2 : s2 ^ 2 = ((2 : ℤ) : ℂ) := by exact_mod_cast s2_sq
  have h3 : s3 ^ 2 = ((3 : ℤ) : ℂ) := by exact_mod_cast s3_sq
  obtain ⟨fI, gI⟩ := gal_quad (a := I) (d := -1) (by simp)
  obtain ⟨f3, g3⟩ := gal_quad sq_neg_three
  obtain ⟨f₁, g₁⟩ := gal_two h2 h1
  obtain ⟨f₂, g₂⟩ := gal_two h3 h1
  have d₁ : finrank ℚ (adjoin ℚ {s2, I}) = 4 :=
    deg_two h2 h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d₂ : finrank ℚ (adjoin ℚ {s3, I}) = 4 :=
    deg_two h3 h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sup8 : finrank ℚ ↥(adjoin ℚ {s2, I} ⊔ adjoin ℚ {s3, I}) = 8 := by
    have e : adjoin ℚ {s2, I} ⊔ adjoin ℚ {s3, I} = adjoin ℚ (insert I {s2, s3}) := by
      rw [← adjoin_union]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e, AllOrNone.double (by rintro s (rfl | rfl); exacts [⟨_, rfl⟩, ⟨_, rfl⟩]) I_not_real 0 1
      (by simp), NoPreferredRoot.deg4]
  have inf2 : finrank ℚ ↥(adjoin ℚ {s2, I} ⊓ adjoin ℚ {s3, I}) = 2 := by
    have := degree_sup (adjoin ℚ {s2, I}) (adjoin ℚ {s3, I}) g₁
    rw [sup8, d₁, d₂] at this
    omega
  have common : adjoin ℚ {s2, I} ⊓ adjoin ℚ {s3, I} = ℚ⟮I⟯ := by
    have : FiniteDimensional ℚ ↥(adjoin ℚ {s2, I} ⊓ adjoin ℚ {s3, I}) :=
      fin_le inf_le_left
    have le : ℚ⟮I⟯ ≤ adjoin ℚ {s2, I} ⊓ adjoin ℚ {s3, I} :=
      adjoin_simple_le_iff.2 ⟨subset_adjoin ℚ _ (by simp), subset_adjoin ℚ _ (by simp)⟩
    exact (same _ _ le (degree_I.trans inf2.symm)).symm
  refine ⟨fun c hc => ?_, ⟨RoomToDivide.cbrt, RoomToDivide.cbrt_cube⟩, ⟨common, d₁, d₂⟩,
    fun L₁ L₂ f₁ f₂ g₁ g₂ => ?_⟩
  · obtain ⟨fN, gN, d6⟩ := gal_N hc
    have lω : ℚ⟮ω⟯ ≤ N c := adjoin_simple_le_iff.2 (ω_mem c)
    have inf1 : finrank ℚ ↥(ℚ⟮I⟯ ⊓ N c) = 1 := by
      have h : finrank ℚ ↥(ℚ⟮I⟯ ⊓ N c) ∣ 2 := degree_I ▸ finrank_dvd_of_le_right inf_le_left
      refine ((Nat.dvd_prime Nat.prime_two).1 h).resolve_right fun h => ?_
      -- otherwise `ℚ(i) = ℚ(ω)` contains `i` and `i√3`
      have e := only_quadratic d6 (ω_mem c) inf_le_right h
      have e' := same ℚ⟮I⟯ _ inf_le_left (h.trans degree_I.symm)
      have m : I * s3 ∈ ℚ⟮I⟯ := by
        rw [← e', e, ← field_omega]
        exact mem_adjoin_simple_self ℚ _
      have mI := mem_adjoin_simple_self ℚ I
      have m3 : s3 ∈ ℚ⟮I⟯ := by
        have := div_mem m mI
        rwa [mul_div_cancel_left₀ _ Complex.I_ne_zero] at this
      have le : adjoin ℚ {s3, I} ≤ ℚ⟮I⟯ := adjoin_le_iff.2 (by
        rintro x (rfl | rfl)
        exacts [m3, mI])
      have := finrank_dvd_of_le_right le
      rw [d₂, degree_I] at this
      omega
    have sup : ℚ⟮I * s3⟯ ⊔ N c = N c := by rw [field_omega, sup_eq_right.2 lω]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨gI, gN, g3, g₁, g₂⟩,
      ⟨IntermediateField.finrank_eq_one_iff.1 inf1, degree_I, d6⟩, field_omega, lω, sup⟩
    · have := degree_sup ℚ⟮I⟯ (N c) gI
      rw [inf1, degree_I, d6, mul_one] at this
      rw [count _ _ fI fN gI gN, this]
    · rw [count _ _ f3 fN g3 gN, sup, d6]
    · rw [count _ _ f₁ f₂ g₁ g₂, sup8]
  · rw [count _ _ f₁ f₂ g₁ g₂, card_auto g₁, card_auto g₂, degree_sup _ _ g₁]

/-- Drill `dev.fld.symmetry.larger-base.what-is-left/two-remainders`. For integers `n % 6` and `n % 10` are
the remainders `r` and `s`. Exactly `30` pairs occur, and `29` is the smallest number `≥ 0` with `r = 5`
and `s = 9`. Then the explanation: `r - s` is always even; every pair of possible remainders with this
property occurs; two integers have the same pair exactly if they have the same remainder modulo `30`; and
`-1` has the remainders `5` and `9`. -/
theorem two_remainders :
    ({t : ℤ × ℤ | ∃ n : ℤ, n % 6 = t.1 ∧ n % 10 = t.2}.ncard = 30 ∧
      IsLeast {n : ℤ | 0 ≤ n ∧ n % 6 = 5 ∧ n % 10 = 9} 29) ∧
    (∀ n : ℤ, Even (n % 6 - n % 10)) ∧
    (∀ r s : ℤ, 0 ≤ r → r < 6 → 0 ≤ s → s < 10 → Even (r - s) → ∃ n : ℤ, n % 6 = r ∧ n % 10 = s) ∧
    (∀ n m : ℤ, (n % 6 = m % 6 ∧ n % 10 = m % 10) ↔ n % 30 = m % 30) ∧
    (-1 : ℤ) % 6 = 5 ∧ (-1 : ℤ) % 10 = 9 := by
  have same (n m : ℤ) : (n % 6 = m % 6 ∧ n % 10 = m % 10) ↔ n % 30 = m % 30 := by omega
  refine ⟨⟨?_, ⟨by norm_num, fun n h => ?_⟩⟩, fun n => ?_, fun r s h1 h2 h3 h4 h => ?_, same,
    by norm_num, by norm_num⟩
  · have e : {t : ℤ × ℤ | ∃ n : ℤ, n % 6 = t.1 ∧ n % 10 = t.2} =
        (fun n : ℤ => (n % 6, n % 10)) '' (Finset.Ico (0 : ℤ) 30 : Set ℤ) := by
      ext ⟨r, s⟩
      constructor
      · rintro ⟨n, h1, h2⟩
        refine ⟨n % 30, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ico]; omega
        · have := (same (n % 30) n).2 (by omega)
          exact Prod.ext (this.1.trans h1) (this.2.trans h2)
      · rintro ⟨n, -, h⟩
        exact ⟨n, congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Int.card_Ico]
    · rfl
    · intro n hn m hm h
      rw [Finset.mem_coe, Finset.mem_Ico] at hn hm
      have := (same n m).1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      omega
  · obtain ⟨h0, h1, h2⟩ := h
    omega
  · rw [Int.even_iff]; omega
  · rw [Int.even_iff] at h
    exact ⟨(10 * r - 9 * s) % 30, by omega, by omega⟩

end

end Arche.Drills.Items.WhatIsLeft
