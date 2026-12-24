import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check10

open QuotientGroup

abbrev C := Multiplicative (ZMod 3)

theorem certificate {G H : Type*} [Group G] [Group H] (f g : G →* H)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    (∃ θ : H ≃* H, ∀ a, θ (f a) = g a) ∧
    (∀ a b, f a = f b ↔ g a = g b) ∧
    ∃ p q : C →* C, Function.Surjective p ∧ Function.Surjective q ∧
      p.ker = ⊥ ∧ q.ker = ⊥ ∧ p ≠ q := by
  let i := quotientKerEquivOfSurjective f hf
  let j := quotientKerEquivOfSurjective g hg
  let t := i.symm.trans ((quotientMulEquivOfEq h).trans j)
  have ht (a : G) : t (f a) = g a := by
    change j (quotientMulEquivOfEq h (i.symm (i (a : G ⧸ f.ker)))) = g a
    rw [i.symm_apply_apply]
    rfl
  refine ⟨⟨t, ht⟩, fun a b => by rw [← ht, ← ht, t.injective.eq_iff], ?_⟩
  let p := MonoidHom.id C
  let q := (MulEquiv.inv C).toMonoidHom
  refine ⟨p, q, fun x => ⟨x,rfl⟩, (MulEquiv.inv C).surjective,
    (MonoidHom.ker_eq_bot_iff p).mpr (fun _ _ e => e),
    (MonoidHom.ker_eq_bot_iff q).mpr (MulEquiv.inv C).injective, ?_⟩
  intro e
  have bad := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ (Multiplicative.ofAdd 1)⁻¹) bad

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check10
