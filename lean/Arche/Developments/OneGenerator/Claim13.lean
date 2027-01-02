import Arche.Developments.OneGenerator.Claim6
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim13

/-!
Certificate for the claim `m13` of `dev.mod.first.cyclic.one-element`, stated in the problem
"When every element generates everything". The ring need not be commutative.
-/

/-- `M` has more than one element, and `Rx = M` for every `x ≠ 0` in `M`. -/
def EveryGenerates (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  (∃ x y : M, x ≠ y) ∧ ∀ x : M, x ≠ 0 → ∀ y : M, ∃ r : R, y = r • x

/-- The claim `m13`. -/
theorem certificate :
    -- every linear map `f ≠ 0` from `M` to `M` is bijective, and its inverse is linear
    (∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M], EveryGenerates R M →
      ∀ f : M →ₗ[R] M, f ≠ 0 → Function.Bijective f ∧
        ∃ g : M →ₗ[R] M, (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x) ∧
    -- the `ℤ`-modules with more than one element that each `x ≠ 0` generates are those isomorphic to `ℤ/p` for a prime number `p`
    ∀ (A : Type*) [AddCommGroup A],
      EveryGenerates ℤ A ↔ ∃ p : ℕ, p.Prime ∧ Nonempty (A ≃+ ZMod p) := by
  refine ⟨fun R M _ _ _ h f hf => ?_, fun A _ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hf (LinearMap.ext hn)
    have inj : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
      by_contra hx0
      obtain ⟨r, rfl⟩ := h.2 x hx0 a
      exact ha (by rw [map_smul, hx, smul_zero])
    have sur : Function.Surjective f := fun y => by
      obtain ⟨r, rfl⟩ := h.2 (f a) ha y
      exact ⟨r • a, map_smul f r a⟩
    let e := LinearEquiv.ofBijective f ⟨inj, sur⟩
    exact ⟨⟨inj, sur⟩, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩
  · obtain ⟨⟨x, y, hxy⟩, h2⟩ := h
    obtain ⟨z, hz⟩ : ∃ z : A, z ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hxy ((hn x).trans (hn y).symm)
    rcases Claim6.cyclic_group A ⟨z, h2 z hz⟩ with ⟨⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
    · -- in `ℤ` the element `2` does not generate everything
      exfalso
      obtain ⟨r, hr⟩ := h2 (e.symm 2) (by simp) (e.symm 1)
      have := congrArg e hr
      rw [map_zsmul, e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul] at this
      omega
    · refine ⟨n, ?_, ⟨e⟩⟩
      have hn1 : n ≠ 1 := by
        rintro rfl
        exact hz (e.injective (Subsingleton.elim _ _))
      refine Nat.prime_def.2 ⟨by omega, fun k hk => ?_⟩
      -- if `k` divides `n` and is not `n`, the coset of `k` is not `0`, so it generates `1`
      by_cases hkn : k = n
      · exact Or.inr hkn
      left
      have hk0 : (k : ZMod n) ≠ 0 := fun h0 =>
        hkn (Nat.dvd_antisymm hk ((ZMod.natCast_eq_zero_iff k n).1 h0))
      obtain ⟨r, hr⟩ := h2 (e.symm k) (by simpa using hk0) (e.symm 1)
      have h3 := congrArg e hr
      rw [map_zsmul, e.apply_symm_apply, e.apply_symm_apply, zsmul_eq_mul] at h3
      have h4 : (n : ℤ) ∣ r * k - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← h3, sub_self]
      have h5 : (k : ℤ) ∣ 1 := by
        have h6 := (Int.natCast_dvd_natCast.2 hk).trans h4
        have h7 := dvd_sub (Dvd.intro_left r rfl : (k : ℤ) ∣ r * k) h6
        rwa [sub_sub_cancel] at h7
      exact Nat.dvd_one.1 (by exact_mod_cast h5)
  · rintro ⟨p, hp, ⟨e⟩⟩
    have := Fact.mk hp
    refine ⟨⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩, fun x hx y => ?_⟩
    have hx' : e x ≠ 0 := by simpa using hx
    obtain ⟨r, hr⟩ := ZMod.intCast_surjective (e y * (e x)⁻¹)
    refine ⟨r, e.injective ?_⟩
    rw [map_zsmul, zsmul_eq_mul, hr, mul_assoc, inv_mul_cancel₀ hx', mul_one]

end Arche.Developments.OneGenerator.Claim13
