import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Relations
open TensorProduct Module Submodule
noncomputable section

abbrev V := ℤ × ℤ
def rel (v : V) : Submodule ℤ V := ℤ ∙ ((2 : ℤ) • v)
abbrev M (v : V) := V ⧸ rel v
def c (v : V) : M v := (rel v).mkQ v

lemma rank (K : Type) [Field K] (v : V) :
    finrank K (K ⊗[ℤ] M v) +
    finrank K (K ∙ ((1:K) ⊗ₜ[ℤ] ((2:ℤ) • v))) = 2 := by
  have e : Function.Exact ((rel v).subtype.baseChange K) ((rel v).mkQ.baseChange K) :=
    lTensor_exact K (LinearMap.exact_subtype_mkQ (rel v))
      (Submodule.mkQ_surjective _)
  have h := ((rel v).mkQ.baseChange K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective K
    (Submodule.mkQ_surjective _)), finrank_top, e.linearMap_ker_eq, LinearMap.range_baseChange,
    Submodule.range_subtype, Module.finrank_baseChange (M' := V), Module.finrank_prod] at h
  have hspan : (rel v).baseChange K = K ∙ ((1:K) ⊗ₜ[ℤ] ((2:ℤ) • v)) := by
    refine Eq.trans (Submodule.baseChange_span (R := ℤ) K ({(2:ℤ) • v} : Set V)) ?_
    rw [Set.image_singleton]
    rfl
  rw [hspan] at h
  simpa using h

lemma oddRank (K : Type) [Field K] (v : V) (h : ((v.1 : ℤ) : K) ≠ 0) (h2 : (2:K) ≠ 0) :
    finrank K (K ⊗[ℤ] M v) = 1 := by
  have hn : (1:K) ⊗ₜ[ℤ] ((2:ℤ) • v) ≠ 0 := by
    intro eq
    have h' := congrArg (fun z => TensorProduct.rid ℤ K
      ((LinearMap.fst ℤ ℤ ℤ).baseChange K z)) eq
    simp [zsmul_eq_mul, h2, h] at h'
  have r := rank K v
  rw [finrank_span_singleton hn] at r
  omega

lemma evenRank (v : V) : finrank (ZMod 2) (ZMod 2 ⊗[ℤ] M v) = 2 := by
  have r := rank (ZMod 2) v
  rw [← smul_tmul, show (2:ℤ) • (1 : ZMod 2) = 0 by decide, zero_tmul,
    span_singleton_eq_bot.mpr rfl, finrank_bot, add_zero] at r
  exact r

lemma nonzero (v : V) (hv : v.1 ≠ 0) : c v ≠ 0 := by
  intro h
  have hm : v ∈ rel v := (Submodule.Quotient.mk_eq_zero (rel v)).mp h
  obtain ⟨z,hz⟩ := mem_span_singleton.mp hm
  have e := congrArg Prod.fst hz
  simp [zsmul_eq_mul] at e
  have : z*2 = 1 := mul_right_cancel₀ hv (by rw [mul_assoc, one_mul]; exact e)
  omega

lemma dies (v : V) : (1:ℚ) ⊗ₜ[ℤ] c v = 0 := by
  have h : (2:ℤ) • c v = 0 := by
    unfold c
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (rel v)).mpr (subset_span (Set.mem_singleton _))
  calc
    _ = ((2:ℤ) • (1/2:ℚ)) ⊗ₜ[ℤ] c v := by norm_num [zsmul_eq_mul]
    _ = 0 := by rw [smul_tmul, h, tmul_zero]

/-- The relation in each presentation is twice the indicated vector of
coefficients, with a and b given by the two standard generators. -/
def first : V := (1,-1)
def second : V := (2,-3)

theorem certificate :
    (finrank ℚ (ℚ ⊗[ℤ] M first) = 1 ∧
      finrank (ZMod 2) (ZMod 2 ⊗[ℤ] M first) = 2 ∧
      c first ≠ 0 ∧ (1:ℚ) ⊗ₜ[ℤ] c first = 0) ∧
    ((∀ p : ℕ, ∀ [Fact p.Prime], finrank (ZMod p) (ZMod p ⊗[ℤ] M second) =
      if p = 2 then 2 else 1) ∧
      finrank ℚ (ℚ ⊗[ℤ] M second) = 1 ∧ c second ≠ 0 ∧
      (1:ℚ) ⊗ₜ[ℤ] c second = 0) := by
  refine ⟨⟨oddRank ℚ first (by norm_num [first]) (by norm_num), evenRank first,
    nonzero first (by decide), dies first⟩, ?_,
    oddRank ℚ second (by norm_num [second]) (by norm_num), nonzero second (by decide),
    dies second⟩
  intro p hp
  split
  · subst p
    exact evenRank second
  · rename_i h
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff,
        Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]
      exact h
    exact oddRank _ second (by simpa only [second, Int.cast_ofNat] using h2) h2

theorem firstClaim :
    (finrank ℚ (ℚ ⊗[ℤ] M first) = 1 ∧
      finrank (ZMod 2) (ZMod 2 ⊗[ℤ] M first) = 2 ∧
      c first ≠ 0 ∧ (1:ℚ) ⊗ₜ[ℤ] c first = 0) := certificate.1

theorem secondClaim :
    ((∀ p : ℕ, ∀ [Fact p.Prime], finrank (ZMod p) (ZMod p ⊗[ℤ] M second) =
      if p = 2 then 2 else 1) ∧
      finrank ℚ (ℚ ⊗[ℤ] M second) = 1 ∧ c second ≠ 0 ∧
      (1:ℚ) ⊗ₜ[ℤ] c second = 0) := certificate.2

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Relations
