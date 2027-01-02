import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Count

theorem count (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :
    (FiniteDimensional (ZMod 2) V →
      Nat.card {f : V →ₗ[ZMod 2] ZMod 2 // f ≠ 0} = 2 ^ Module.finrank (ZMod 2) V - 1) ∧
    (¬ FiniteDimensional (ZMod 2) V → Infinite {f : V →ₗ[ZMod 2] ZMod 2 // f ≠ 0}) := by
  classical
  constructor
  · intro h
    let := Module.finite_of_finite (ZMod 2) (M := V →ₗ[ZMod 2] ZMod 2)
    let := Fintype.ofFinite (V →ₗ[ZMod 2] ZMod 2)
    rw [Nat.card_eq_fintype_card]
    have e := Set.card_ne_eq (0 : V →ₗ[ZMod 2] ZMod 2)
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V →ₗ[ZMod 2] ZMod 2),
      ZMod.card, Module.finrank_linearMap_self] at e
    exact e
  · intro h
    let ι := Module.Free.ChooseBasisIndex (ZMod 2) V
    let b : Module.Basis ι (ZMod 2) V := Module.Free.chooseBasis (ZMod 2) V
    have : Infinite ι := ⟨fun _ => h (Module.Finite.of_basis b)⟩
    have nz (i : ι) : b.coord i ≠ 0 := by
      intro e
      have := DFunLike.congr_fun e (b i)
      simp [Module.Basis.coord_apply] at this
    refine Infinite.of_injective (fun i => (⟨b.coord i, nz i⟩ :
      {f : V →ₗ[ZMod 2] ZMod 2 // f ≠ 0})) ?_
    intro i j e
    by_contra ne
    have eq : b.coord i = b.coord j := congrArg Subtype.val e
    have := DFunLike.congr_fun eq (b i)
    simp [Module.Basis.coord_apply, Ne.symm ne] at this

end Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Count
