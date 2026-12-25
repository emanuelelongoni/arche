import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim6

open Module

/-!
Certificate for the claim `m6` of `dev.lin.invariant.blocks.deck-of-cards`, the problem "A partner
by averaging". The proof is the one of the page: the average `Q` of the maps `T^i P T^(-i)`.
-/

/-- An operator `T` with `T ^ m = 1` and `m ≠ 0` in the field: every invariant subspace has an
invariant partner. The dimension may be infinite. -/
theorem exists_partner {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) (m : ℕ)
    (hT : T ^ m = 1) (hm : (m : K) ≠ 0) (U : Submodule K V) (hU : ∀ u ∈ U, T u ∈ U) :
    ∃ W : Submodule K V, (∀ w ∈ W, T w ∈ W) ∧ IsCompl U W := by
  obtain ⟨g, hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hm0 : m ≠ 0 := fun h => hm (by simp [h])
  -- `S` is the inverse of `T`
  let S : End K V := T ^ (m - 1)
  have hTS : T * S = 1 := by rw [mul_pow_sub_one hm0, hT]
  have hST : S * T = 1 := by rw [pow_sub_one_mul hm0, hT]
  have hSm : S ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hT, one_pow]
  have hpow : ∀ (R : End K V), (∀ u ∈ U, R u ∈ U) → ∀ i : ℕ, ∀ u ∈ U, (R ^ i) u ∈ U := by
    intro R hR i
    induction i with
    | zero => exact fun u hu => hu
    | succ i ih =>
      intro u hu
      rw [pow_succ']
      exact hR _ (ih u hu)
  have hSU : ∀ u ∈ U, S u ∈ U := hpow T hU (m - 1)
  let P : End K V := U.subtype ∘ₗ g
  have hPU : ∀ v, P v ∈ U := fun v => (g v).2
  have hPu : ∀ u ∈ U, P u = u := fun u hu =>
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨u, hu⟩)
  let F : ℕ → End K V := fun i => T ^ i * P * S ^ i
  let Q : End K V := (m : K)⁻¹ • ∑ i ∈ Finset.range m, F i
  have hinv : ∀ i, T ^ i * S ^ i = 1 := fun i => by
    rw [← (show Commute T S from hTS.trans hST.symm).mul_pow, hTS, one_pow]
  have hQU : ∀ v, Q v ∈ U := fun v => by
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply]
    exact U.smul_mem _ (U.sum_mem fun i _ => hpow T hU i _ (hPU _))
  have hQu : ∀ u ∈ U, Q u = u := fun u hu => by
    have hF : ∀ i, F i u = u := fun i => by
      change (T ^ i) (P ((S ^ i) u)) = u
      rw [hPu _ (hpow S hSU i u hu)]
      exact LinearMap.congr_fun (hinv i) u
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, hF]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hm, one_smul]
  have hconj : T * Q * S = Q := by
    have hF : ∀ i, T * F i * S = F (i + 1) := fun i => by
      simp only [F, pow_succ' T, pow_succ S, mul_assoc]
    have h0 : F m = F 0 := by simp only [F, hT, hSm, pow_zero]
    simp only [Q, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, hF]
    congr 1
    have h1 := Finset.sum_range_succ F m
    rw [Finset.sum_range_succ', h0] at h1
    exact add_right_cancel h1
  have hcomm : Q * T = T * Q := by
    conv_lhs => rw [← hconj]
    rw [mul_assoc, hST, mul_one]
  refine ⟨LinearMap.ker Q, fun w hw => ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hw ⊢
    have := LinearMap.congr_fun hcomm w
    change Q (T w) = T (Q w) at this
    rw [this, hw, map_zero]
  · rw [Submodule.disjoint_def]
    intro v hv hw
    rw [← hQu v hv]
    exact hw
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨Q v, hQU v, v - Q v, ?_, by simp⟩
    rw [LinearMap.mem_ker, map_sub, hQu _ (hQU v), sub_self]

/-- The shear `(x, y) ↦ (x + y, y)` over the field with two elements. -/
def shear : End (ZMod 2) (ZMod 2 × ZMod 2) :=
  (LinearMap.fst _ _ _ + LinearMap.snd _ _ _).prod (LinearMap.snd _ _ _)

/-- The line of the vectors `(x, 0)`. -/
def line : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := LinearMap.ker (LinearMap.snd _ _ _)

/-- The claim `m6`: the first part for vector spaces of any dimension, and then the shear over the
field with two elements. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (T : End K V) (m : ℕ),
      T ^ m = 1 → (m : K) ≠ 0 → ∀ U : Submodule K V, (∀ u ∈ U, T u ∈ U) →
        ∃ W : Submodule K V, (∀ w ∈ W, T w ∈ W) ∧ IsCompl U W) ∧
    (∀ v, shear v = (v.1 + v.2, v.2)) ∧
    (∀ v, v ∈ line ↔ ∃ x, v = (x, 0)) ∧
    shear ^ 2 = 1 ∧
    (∀ u ∈ line, shear u ∈ line) ∧
    ¬ ∃ W : Submodule (ZMod 2) (ZMod 2 × ZMod 2), (∀ w ∈ W, shear w ∈ W) ∧ IsCompl line W := by
  refine ⟨fun K V _ _ _ T m hT hm U hU => exists_partner T m hT hm U hU, fun _ => rfl, fun v => ?_,
    ?_, fun _ h => h, ?_⟩
  · exact ⟨fun h => ⟨v.1, Prod.ext rfl h⟩, by rintro ⟨x, rfl⟩; rfl⟩
  · refine LinearMap.ext fun v => ?_
    rw [pow_two]
    change ((v.1 + v.2) + v.2, v.2) = v
    revert v
    decide
  · rintro ⟨W, hW, hc⟩
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : ((0, 1) : ZMod 2 × ZMod 2) ∈ line ⊔ W)
    have hu0 : u.2 = 0 := hu
    have hw1 : w.2 = 1 := by
      have := congrArg Prod.snd huw
      rw [Prod.snd_add, hu0, zero_add] at this
      exact this
    have hd : shear w - w = (1, 0) := by
      change (w.1 + w.2, w.2) - w = _
      ext <;> simp [hw1]
    have h0 := Submodule.disjoint_def.1 hc.disjoint (1, 0) rfl (hd ▸ W.sub_mem (hW w hw) hw)
    exact absurd h0 (by decide)

end Arche.Developments.DeckOfCards.Claim6
