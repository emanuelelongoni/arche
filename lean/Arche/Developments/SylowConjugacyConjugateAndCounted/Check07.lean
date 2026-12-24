import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check07

open Subgroup
open scoped Pointwise

abbrev C := Multiplicative (ZMod 2)
abbrev V := C × C
def A := (MonoidHom.snd C C).ker
def B := (MonoidHom.fst C C).ker

theorem certificate :
    (∀ {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (S T : Subgroup G),
      IsPGroup p S → IsPGroup p T → T ≤ normalizer S →
      (↑(S ⊔ T) : Set G) = (S : Set G) * T ∧ IsPGroup p ↥(S ⊔ T) ∧
      (Maximal (fun K : Subgroup G => IsPGroup p K) S → S ⊔ T = S ∧ T ≤ S)) ∧
    IsPGroup 2 A ∧ IsPGroup 2 B ∧ B ≤ normalizer A ∧ A ⊔ B ≠ A ∧ ¬ B ≤ A := by
  constructor
  · intro G _ p _ S T hs ht hn
    have h := hs.to_sup_of_normal_left' ht hn
    refine ⟨coe_mul_of_right_le_normalizer_left _ _ hn, h, fun mx => ?_⟩
    have he := mx.eq_of_ge h (show S ≤ S ⊔ T from le_sup_left)
    exact ⟨he, sup_eq_left.mp he⟩
  · have hv : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by
      rw [Nat.card_prod, Nat.card_eq_fintype_card]
      decide)
    have ne : ¬ B ≤ A := by
      intro h
      have e := h (show ((1, Multiplicative.ofAdd 1) : V) ∈ B from rfl)
      exact (by decide : (Multiplicative.ofAdd 1 : C) ≠ 1) e
    exact ⟨hv.to_subgroup A, hv.to_subgroup B, le_normalizer_of_normal,
      fun e => ne (sup_eq_left.mp e), ne⟩
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check07
