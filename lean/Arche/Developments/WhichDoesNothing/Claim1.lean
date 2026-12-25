import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
bullets after the first theorem.

`Pi.single i 1` is the standard basis vector number `i` of `K^n`. The integers with addition are
`Multiplicative ℤ`, and `Multiplicative.ofAdd 1` is the number `1` in them. `Set.BijOn F univ S` says that
`F` matches everything one to one with `S`.
-/

/-- The lists of `n` vectors that are independent and span `V`: the ordered bases with `n` vectors. -/
def orderedBases (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) : Set (Fin n → V) :=
  {v | LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤}

/-- The elements whose powers are the whole group. -/
def generators (C : Type*) [Group C] : Set C := {g | ∀ x : C, x ∈ Subgroup.zpowers g}

/-- Claim `m1`. The space `V` may be any one: if it has no basis with `n` vectors, both sides are empty. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ),
      Set.BijOn (fun (f : (Fin n → K) ≃ₗ[K] V) (i : Fin n) => f (Pi.single i 1)) Set.univ
        (orderedBases K V n)) ∧
    ∀ (C : Type*) [Group C] [IsCyclic C] [Infinite C],
      (generators C).ncard = 2 ∧
      Set.BijOn (fun f : Multiplicative ℤ ≃* C => f (Multiplicative.ofAdd 1)) Set.univ
        (generators C) := by
  refine ⟨fun K V _ _ _ n => ⟨fun f _ => ?_, fun f _ g _ h => ?_, fun v hv => ?_⟩, fun C _ _ _ => ?_⟩
  · let b := (Pi.basisFun K (Fin n)).map f
    have hb : ⇑b = fun i => f (Pi.single i 1) := by
      funext i
      simp [b]
    change LinearIndependent K (fun i => f (Pi.single i 1)) ∧
      Submodule.span K (Set.range fun i => f (Pi.single i 1)) = ⊤
    rw [← hb]
    exact ⟨b.linearIndependent, b.span_eq⟩
  · refine LinearEquiv.toLinearMap_injective ((Pi.basisFun K (Fin n)).ext fun i => ?_)
    simpa using congrFun h i
  · let b := Module.Basis.mk hv.1 hv.2.ge
    refine ⟨b.equivFun.symm, trivial, ?_⟩
    funext i
    simp [b]
  · have hom_eq {f g : Multiplicative ℤ ≃* C}
        (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g :=
      MulEquiv.toMonoidHom_injective ((zpowersHom C).symm.injective h)
    have bij : Set.BijOn (fun f : Multiplicative ℤ ≃* C => f (Multiplicative.ofAdd 1)) Set.univ
        (generators C) := by
      refine ⟨fun f _ x => ?_, fun f _ g _ h => hom_eq h, fun g hg => ?_⟩
      · refine ⟨(f.symm x).toAdd, ?_⟩
        change f (Multiplicative.ofAdd 1) ^ _ = x
        rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd, f.apply_symm_apply]
      · have inj : Function.Injective (zpowersHom C g) := by
          have free : ¬ IsOfFinOrder g := fun h => by
            have : Finite C := (Set.finite_univ_iff.mp
              ((Set.eq_univ_of_forall hg) ▸ h.finite_zpowers))
            exact not_finite C
          exact fun a b h => Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 free h)
        have onto : Function.Surjective (zpowersHom C g) := fun x => by
          obtain ⟨k, hk⟩ := hg x
          exact ⟨Multiplicative.ofAdd k, hk⟩
        exact ⟨MulEquiv.ofBijective _ ⟨inj, onto⟩, trivial, zpow_one g⟩
    refine ⟨?_, bij⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
    obtain ⟨f, -, hf⟩ := bij.2.2 hg
    have hf : f (Multiplicative.ofAdd 1) = g := hf
    have inv : g ≠ g⁻¹ := by
      rw [← hf, ← map_inv]
      intro h
      exact absurd (congrArg Multiplicative.toAdd (f.injective h)) (by decide)
    have two : generators C = {g, g⁻¹} := by
      ext x
      constructor
      · intro hx
        obtain ⟨m, rfl⟩ := hg x
        obtain ⟨k, hk⟩ := hx g
        have e : f (Multiplicative.ofAdd (m * k)) = f (Multiplicative.ofAdd 1) := by
          have : (Multiplicative.ofAdd (m * k) : Multiplicative ℤ) = (Multiplicative.ofAdd 1) ^ (m * k) := by
            rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
          rw [this, map_zpow, hf, zpow_mul]
          exact hk
        have mk : m * k = 1 := congrArg Multiplicative.toAdd (f.injective e)
        rcases Int.eq_one_or_neg_one_of_mul_eq_one mk with rfl | rfl
        · exact .inl (zpow_one g)
        · exact .inr (zpow_neg_one g)
      · rintro (rfl | rfl)
        · exact hg
        · intro x
          rw [Subgroup.zpowers_inv]
          exact hg x
    rw [two, Set.ncard_pair inv]

end Arche.Developments.WhichDoesNothing.Claim1
