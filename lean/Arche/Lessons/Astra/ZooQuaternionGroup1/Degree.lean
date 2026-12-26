import Mathlib
namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Degree
open MulAction QuaternionGroup Equiv
abbrev Q := QuaternionGroup 2
theorem regular (X : Type*) [MulAction Q X] [FaithfulSMul Q X] :
    ∃ x : X, stabilizer Q x = ⊥ ∧ Nat.card (orbit Q x) = 8 ∧ Nonempty (Fin 8 ↪ X) := by
  classical
  have neg : (a 2 : Q) ≠ 1 := by decide
  obtain ⟨x, hx⟩ : ∃ x : X, (a 2 : Q) • x ≠ x := by
    by_contra! h
    exact neg (eq_of_smul_eq_smul (α := X) fun y => by rw [h, one_smul])
  have hs : stabilizer Q x = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hn
    have all : ∀ q : Q, q ≠ 1 → q = a 2 ∨ q * q = a 2 := by decide
    apply hx
    rcases all g hn with h | h
    · rw [← h]; exact hg
    · rw [← h]; exact (stabilizer Q x).mul_mem hg hg
  let _ : Finite (orbit Q x) := Finite.of_equiv _ (orbitEquivQuotientStabilizer Q x).symm
  have hc : Nat.card (orbit Q x) = 8 := by
    let _ := Fintype.ofFinite (orbit Q x)
    let _ := Fintype.ofFinite (stabilizer Q x)
    have h := card_orbit_mul_card_stabilizer_eq_card_group Q x
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hs] at h
    simpa [Q, QuaternionGroup.card] using h
  let e := Finite.equivFinOfCardEq hc
  exact ⟨x, hs, hc, ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _)⟩⟩

theorem certificate :
    (∀ (X : Type*) [MulAction Q X] [FaithfulSMul Q X],
      ∃ x : X, stabilizer Q x = ⊥ ∧ Nat.card (orbit Q x) = 8 ∧ Nonempty (Fin 8 ↪ X)) ∧
    (∀ n : ℕ, ∀ φ : Q →* Perm (Fin n), Function.Injective φ → 8 ≤ n) ∧
    (∃ φ : Q →* Perm (Fin 8), Function.Injective φ) := by
  refine ⟨regular, ?_, ?_⟩
  · intro n φ hφ
    let _ := MulAction.compHom (Fin n) φ
    let _ : FaithfulSMul Q (Fin n) := ⟨fun h => hφ (Equiv.ext h)⟩
    obtain ⟨_, _, _, ⟨e⟩⟩ := regular (Fin n)
    simpa using Fintype.card_le_of_embedding e
  · let e : Q ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [QuaternionGroup.card])
    exact ⟨e.permCongrHom.toMonoidHom.comp (toPermHom Q Q),
      e.permCongrHom.injective.comp (toPerm_injective (β := Q))⟩

end Arche.Lessons.Astra.ZooQuaternionGroup1.Degree
