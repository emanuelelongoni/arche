import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.spaces.quotient.make-it-zero`:
real numbers as convergent sequences up to sequences with limit 0.

A sequence is a function on the natural numbers 0, 1, 2, ... .
-/

open Filter Topology

/-- The space of the convergent real sequences. -/
def Conv : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | ∃ L : ℝ, Tendsto a atTop (𝓝 L)}
  add_mem' := by
    rintro a b ⟨L, hL⟩ ⟨M, hM⟩
    exact ⟨L + M, hL.add hM⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' := by
    rintro r a ⟨L, hL⟩
    exact ⟨r * L, hL.const_mul r⟩

/-- The limit of a convergent sequence. -/
noncomputable def limit (a : Conv) : ℝ := a.2.choose

theorem tendsto_limit (a : Conv) : Tendsto a.1 atTop (𝓝 (limit a)) := a.2.choose_spec

/-- The limit, as a linear map. -/
noncomputable def Lim : Conv →ₗ[ℝ] ℝ where
  toFun := limit
  map_add' a b := tendsto_nhds_unique (tendsto_limit (a + b))
    ((tendsto_limit a).add (tendsto_limit b))
  map_smul' r a := tendsto_nhds_unique (tendsto_limit (r • a)) ((tendsto_limit a).const_mul r)

/-- The subspace of the sequences with limit 0. -/
def Null : Submodule ℝ Conv where
  carrier := {a | Tendsto a.1 atTop (𝓝 0)}
  add_mem' := by
    intro a b ha hb
    have h := Tendsto.add ha hb
    rw [add_zero] at h
    exact h
  zero_mem' := tendsto_const_nhds
  smul_mem' := by
    intro r a ha
    have h := Tendsto.const_mul r ha
    rw [mul_zero] at h
    exact h

theorem Lim_surjective : Function.Surjective Lim := fun x =>
  ⟨⟨fun _ => x, x, tendsto_const_nhds⟩, tendsto_nhds_unique (tendsto_limit _) tendsto_const_nhds⟩

theorem ker_Lim : LinearMap.ker Lim = Null := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := tendsto_limit a
    rw [show limit a = 0 from h] at h1
    exact h1
  · intro h
    exact tendsto_nhds_unique (tendsto_limit a) h

/-- The claim `m5`. -/
theorem certificate :
    -- the limit is a linear map on the space of the convergent sequences
    ∃ T : Conv →ₗ[ℝ] ℝ, (∀ a : Conv, Tendsto a.1 atTop (𝓝 (T a))) ∧
      -- it reaches every real number, and its kernel consists of the sequences with limit 0
      Function.Surjective T ∧ LinearMap.ker T = Null ∧
      -- so it gives an isomorphism from the quotient to the real numbers
      ∃ e : (Conv ⧸ Null) ≃ₗ[ℝ] ℝ, ∀ a : Conv, e (Submodule.Quotient.mk a) = T a :=
  ⟨Lim, tendsto_limit, Lim_surjective, ker_Lim,
    (Submodule.quotEquivOfEq _ _ ker_Lim.symm).trans
      (Lim.quotKerEquivOfSurjective Lim_surjective), fun _ => rfl⟩

end Arche.Developments.MakeItZero.Claim5
