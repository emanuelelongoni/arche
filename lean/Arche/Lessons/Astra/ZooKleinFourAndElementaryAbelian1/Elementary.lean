import Mathlib
namespace Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Elementary
open Matrix
variable (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]

lemma bySums (a : ZMod p) (v : V) : a • v = a.val • v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

def linear : Multiplicative (AddAut V) ≃* (V ≃ₗ[ZMod p] V) where
  toFun f := { f.toAdd with
    map_smul' := by
      intro a v
      change f.toAdd (a • v) = a • f.toAdd v
      rw [bySums p V, bySums p V, map_nsmul] }
  invFun f := .ofAdd f.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem automorphisms (n : ℕ) :
    let E := Fin n → ZMod p
    (∃ e : Multiplicative (AddAut E) ≃* (E ≃ₗ[ZMod p] E), ∀ f x, e f x = f.toAdd x) ∧
    Nonempty (Multiplicative (AddAut E) ≃* GL (Fin n) (ZMod p)) ∧
    Nat.card (Multiplicative (AddAut E)) = ∏ i : Fin n, (p^n - p^i.val) := by
  intro E
  let g : GL (Fin n) (ZMod p) ≃* (E ≃ₗ[ZMod p] E) :=
    GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  let e := (linear p E).trans g.symm
  refine ⟨⟨linear p E, fun _ _ => rfl⟩, ⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]

def space (H : AddSubgroup V) : Submodule (ZMod p) V where
  __ := H
  smul_mem' a v hv := by
    rw [bySums p V]
    exact H.nsmul_mem hv _

theorem subspaces :
    (∀ s : Set V, (∃ H : AddSubgroup V, ↑H = s) ↔
      ∃ W : Submodule (ZMod p) V, ↑W = s) ∧
    ∀ n : ℕ, ∀ H : AddSubgroup (Fin n → ZMod p),
      ∃ W : Submodule (ZMod p) (Fin n → ZMod p), W.toAddSubgroup = H ∧
        Module.finrank (ZMod p) W ≤ n ∧
        ∀ k : ℕ, Nat.card H = p^k ↔ Module.finrank (ZMod p) W = k := by
  constructor
  · intro s
    exact ⟨fun ⟨H,h⟩ => ⟨space p V H,h⟩, fun ⟨W,h⟩ => ⟨W.toAddSubgroup,h⟩⟩
  intro n H
  let W := space p _ H
  refine ⟨W, rfl, ?_, ?_⟩
  · simpa using W.finrank_le
  intro k
  change Nat.card W = p^k ↔ _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
  exact (pow_right_strictMono₀ (Fact.out : Nat.Prime p).one_lt).injective.eq_iff
end Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Elementary
