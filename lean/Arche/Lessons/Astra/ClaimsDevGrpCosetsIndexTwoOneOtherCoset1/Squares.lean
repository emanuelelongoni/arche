import Mathlib
import Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Count
import Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Kernels
namespace Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Squares
variable (G : Type*) [Group G]
open Subgroup

def S : Subgroup G := closure (Set.range fun x : G => x^2)

instance normal : (S G).Normal where
  conj_mem x hx g := by
    have le : S G ≤ (S G).comap (MulAut.conj g).toMonoidHom := by
      rw [S, closure_le]
      rintro _ ⟨y,rfl⟩
      change MulAut.conj g (y ^ 2) ∈ S G
      rw [map_pow]
      exact subset_closure (Set.mem_range_self _)
    exact le hx

theorem square (x : G ⧸ S G) : x^2 = 1 := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (S G) x
  rw [← map_pow]
  exact QuotientGroup.eq_one_iff _ |>.mpr (subset_closure (Set.mem_range_self _))

instance comm : CommGroup (G ⧸ S G) where
  mul_comm x y := by
    have inv (z : G ⧸ S G) : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq, square])
    calc
      x*y = (x*y)⁻¹ := (inv _).symm
      _ = y*x := by rw [mul_inv_rev, inv, inv]

abbrev V := Additive (G ⧸ S G)

instance module : Module (ZMod 2) (V G) :=
  AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    change x.toMul * x.toMul = 1
    rw [← sq, square]

abbrev C := Multiplicative (ZMod 2)

private theorem vanishes (f : G →* C) : S G ≤ f.ker := by
  rw [S, closure_le]
  rintro _ ⟨x, rfl⟩
  change f (x^2) = 1
  rw [map_pow]
  exact (show ∀ z : C, z^2 = 1 by decide) _

noncomputable def lift : (G →* C) ≃ ((G ⧸ S G) →* C) where
  toFun f := QuotientGroup.lift (S G) f (vanishes G f)
  invFun f := f.comp (QuotientGroup.mk' (S G))
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl

noncomputable def forms : (G →* C) ≃ (V G →ₗ[ZMod 2] ZMod 2) :=
  (lift G).trans (MonoidHom.toAdditiveLeft.trans (AddMonoidHom.toZModLinearMapEquiv 2).toEquiv)

noncomputable def nonzero : {f : G →* C // f ≠ 1} ≃ {f : V G →ₗ[ZMod 2] ZMod 2 // f ≠ 0} :=
  (forms G).subtypeEquiv fun f => by
    have one : forms G 1 = 0 := by
      ext x
      obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective (S G) x.toMul
      have h : x = Additive.ofMul (QuotientGroup.mk' (S G) y) := congrArg Additive.ofMul hy.symm
      rw [h]
      rfl
    simp only [ne_eq, ← one, (forms G).injective.eq_iff]

/-- The quotient carries the vector structure constructed above, on its own
additive group. Finiteness is explicit even in dimension zero. -/
theorem certificate :
    (S G).Normal ∧ Nonempty (Module (ZMod 2) (V G)) ∧
    (FiniteDimensional (ZMod 2) (V G) →
      Finite {H : Subgroup G // H.index = 2} ∧
      Nat.card {H : Subgroup G // H.index = 2} = 2 ^ Module.finrank (ZMod 2) (V G) - 1) ∧
    (¬ FiniteDimensional (ZMod 2) (V G) → Infinite {H : Subgroup G // H.index = 2}) := by
  let e := (Kernels.kernels G).symm.trans (nonzero G)
  refine ⟨normal G, ⟨module G⟩, ?_, ?_⟩
  · intro h
    let := Module.finite_of_finite (ZMod 2) (M := V G →ₗ[ZMod 2] ZMod 2)
    exact ⟨Finite.of_injective _ e.injective, (Nat.card_congr e).trans ((Count.count _).1 h)⟩
  · intro h
    let := (Count.count _).2 h
    exact Infinite.of_injective _ e.symm.injective

end Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Squares
