import Arche.Lessons.Transcendental.Moebius
import Mathlib

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Rational
open IntermediateField Polynomial Module
open Arche.Lessons.Transcendental

noncomputable section

local notation "L" => RatFunc ℝ
local notation "x" => (RatFunc.X : L)
local notation "Aut" => (L ≃ₐ[ℝ] L)

lemma negate : ∃! σ : Aut, σ x = -x := by
  simpa [Moebius.mob, FunctionDegree.frac] using
    (Moebius.automorphisms (K := ℝ)).2.1 (-1) 0 0 1 (by norm_num)

lemma invert : ∃! τ : Aut, τ x = x⁻¹ := by
  simpa [Moebius.mob, FunctionDegree.frac] using
    (Moebius.automorphisms (K := ℝ)).2.1 0 1 1 0 (by norm_num)

abbrev fixed (σ : Aut) := fixedField (Subgroup.zpowers σ)

lemma fixed_iff (σ : Aut) (f : L) : f ∈ fixed σ ↔ σ f = f := by
  rw [fixed, mem_fixedField_iff]
  refine ⟨fun h => h σ (Subgroup.mem_zpowers σ), fun h g hg => ?_⟩
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer Aut f :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
  exact MulAction.mem_stabilizer_iff.mp (hle hg)

lemma quadratic (K : IntermediateField ℝ L) {y : L} (hy : y ∉ K)
    (p : K[X]) (hm : p.Monic) (hd : p.natDegree = 2) (hr : aeval y p = 0) :
    minpoly K y = p := by
  have hi : IsIntegral K y := ⟨p,hm,hr⟩
  have h2 := (minpoly.two_le_natDegree_iff hi).mpr (by
    rintro ⟨a,ha⟩
    exact hy (ha ▸ a.property))
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly K y hm hr
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (minpoly.ne_zero hi), hd]
  exact_mod_cast h2

lemma x_ne : x ≠ 0 := RatFunc.X_ne_zero

lemma square_not_fixed (τ : Aut) (ht : τ x = x⁻¹) : x ^ 2 ∉ fixed τ := by
  rw [fixed_iff, map_pow, ht, inv_pow]
  intro he
  have hp : x ^ 4 = 1 := by
    rw [show 4 = 2 + 2 by rfl, pow_add]
    exact (congrArg (fun z : L => z * x^2) he.symm).trans <| inv_mul_cancel₀ (pow_ne_zero 2 x_ne)
  exact RatFunc.transcendental_X (K := ℝ) (IsAlgebraic.of_pow (n := 4) (by decide)
    (by rw [hp]; exact isAlgebraic_one))

lemma degree (K : IntermediateField ℝ L) (hx : x ∉ K) (hs : x+x⁻¹ ∈ K) :
    finrank K L = 2 := by
  let u : K := ⟨x+x⁻¹,hs⟩
  let p : K[X] := X^2 - C u * X + 1
  have hm : p.Monic := by unfold p; monicity!
  have hd : p.natDegree = 2 := by unfold p; compute_degree!
  have hr : aeval x p = 0 := by
    have hu : algebraMap K L u = x+x⁻¹ := rfl
    simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, hu]
    have := x_ne
    field_simp
    ring
  have hi : IsIntegral K x := ⟨p,hm,hr⟩
  rw [← hd, ← quadratic K hx p hm hd hr, ← adjoin.finrank hi]
  exact (RatFunc.IntermediateField.adjoinXEquiv K).symm.toLinearEquiv.finrank_eq

theorem xAndInverse :
    (∃! τ : Aut, τ x = x⁻¹) ∧ ∀ τ : Aut, τ x = x⁻¹ →
      finrank (fixed τ) L = 2 ∧
      ℝ⟮x^2⟯ ≠ fixed τ ∧
      ℝ⟮x+x⁻¹⟯ = fixed τ ∧
      ℝ⟮x^2 + (x^2)⁻¹⟯ < fixed τ ∧
      (⊥ : IntermediateField ℝ L) < fixed τ := by
  refine ⟨invert,fun τ ht => ?_⟩
  have hx : x ∉ fixed τ := fun h => square_not_fixed τ ht (pow_mem h 2)
  have hs : x+x⁻¹ ∈ fixed τ := (fixed_iff τ _).mpr (by simp [ht, add_comm])
  have hd := degree _ hx hs
  have hi : ℝ⟮x+x⁻¹⟯ ≤ fixed τ := adjoin_simple_le_iff.mpr hs
  have hm := degree ℝ⟮x+x⁻¹⟯ (fun h => hx (hi h)) (mem_adjoin_simple_self _ _)
  let := FiniteDimensional.of_finrank_pos (show 0 < finrank ℝ⟮x+x⁻¹⟯ L by rw [hm]; decide)
  have heq := eq_of_le_of_finrank_le' hi (hm.le.trans hd.ge)
  have hsub : ℝ⟮x^2 + (x^2)⁻¹⟯ ≤ fixed τ :=
    adjoin_simple_le_iff.mpr ((fixed_iff τ _).mpr (by simp [ht, inv_pow, add_comm]))
  obtain ⟨σ,hσ⟩ := negate.exists
  have hother : ℝ⟮x^2 + (x^2)⁻¹⟯ ≤ fixed σ :=
    adjoin_simple_le_iff.mpr ((fixed_iff σ _).mpr (by simp [hσ]))
  have hlt : ℝ⟮x^2 + (x^2)⁻¹⟯ < fixed τ := by
    refine lt_of_le_not_ge hsub (fun hh => ?_)
    have h := (fixed_iff σ _).mp (hother (hh hs))
    rw [map_add, map_inv₀, hσ, inv_neg, ← neg_add] at h
    have hz := self_eq_neg.mp h.symm
    have hp : x^2 = -1 := by
      have h1 := congrArg (fun z : L => z * x) hz
      simp only [add_mul,inv_mul_cancel₀ x_ne,zero_mul] at h1
      linear_combination h1
    exact square_not_fixed τ ht (by rw [hp]; exact neg_mem (one_mem _))
  refine ⟨hd, fun h => square_not_fixed τ ht ?_,heq,hlt,bot_le.trans_lt hlt⟩
  rw [← h]
  exact mem_adjoin_simple_self _ _

theorem onePlusX :
    (∃! σ : Aut, σ x = -x) ∧ ∀ σ : Aut, σ x = -x →
      1+x ∉ fixed σ ∧ ∃ u : fixed σ, (u : L) = x^2 ∧
        minpoly (fixed σ) (1+x) = X^2 - 2*X + 1 - C u := by
  refine ⟨negate,fun σ hσ => ?_⟩
  have hn : 1+x ∉ fixed σ := by
    rw [fixed_iff, map_add, map_one, hσ]
    exact fun h => x_ne (self_eq_neg.mp (add_left_cancel h).symm)
  let u : fixed σ := ⟨x^2, (fixed_iff σ _).mpr (by simp [hσ])⟩
  refine ⟨hn,u,rfl, quadratic _ hn _ (by monicity!) (by compute_degree!) ?_⟩
  have hu : algebraMap (fixed σ) L u = x^2 := rfl
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X, aeval_C, hu]
  ring

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Rational
