import Arche.Lessons.Homological.Lifting
import TauCeti.LinearAlgebra.FreeModule.PID

/-! `mod.homological.false-finite.witness`: over `ℤ/4` the module `ℤ/2` has no projective
resolution of finite length. -/

noncomputable section

namespace Arche.Lessons.Homological.FalseFinite

open Function TensorProduct SharedA Lifting
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u v w

/-- The module `ℤ/2`. -/
def Two : Type := ZMod 2

instance : AddCommGroup Two := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Finite Two := inferInstanceAs (Finite (ZMod 2))
instance : Nontrivial Two := inferInstanceAs (Nontrivial (ZMod 2))
instance : DecidableEq Two := inferInstanceAs (DecidableEq (ZMod 2))

/-- The reduction modulo `2`. -/
def reduce : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- `ℤ/4` acts on `ℤ/2` through the reduction modulo `2`. -/
instance : Module (ZMod 4) Two := Module.compHom (ZMod 2) reduce

theorem smul_def (r : ZMod 4) (x : Two) : r • x = (reduce r * (show ZMod 2 from x) : ZMod 2) := rfl

theorem two_smul_two (x : Two) : (2 : ZMod 4) • x = 0 := by
  change reduce 2 * (show ZMod 2 from x) = (0 : ZMod 2)
  rw [show reduce 2 = 0 from by decide, zero_mul]

/-- The multiplication by `2` on `R = ℤ/4`. -/
def double : ZMod 4 →ₗ[ZMod 4] ZMod 4 := LinearMap.mulLeft (ZMod 4) 2

/-- The map `R → M`. -/
def onto : ZMod 4 →ₗ[ZMod 4] Two where
  toFun := reduce
  map_add' := map_add reduce
  map_smul' := map_mul reduce

/-- The kernel of `R → M` is the image `{0, 2}` of the multiplication by `2`. -/
theorem exact_onto : Exact double onto := by
  intro y
  change reduce y = 0 ↔ ∃ x : ZMod 4, 2 * x = y
  revert y; decide

/-- The image of the multiplication by `2` is also its kernel. -/
theorem exact_double : Exact double double := by
  intro y
  change 2 * y = 0 ↔ ∃ x : ZMod 4, 2 * x = y
  revert y; decide

/-- The free resolution `⋯ → R → R → R → M → 0` with the multiplication by `2`. -/
def periodic : Resolution (ZMod 4) Two where
  X _ := ZMod 4
  d _ := double
  ε := onto
  surj := by
    intro y
    change ∃ x : ZMod 4, reduce x = (y : ZMod 2)
    revert y; change ∀ y : ZMod 2, _; decide
  exact₀ := exact_onto
  exact _ := exact_double

/-- After `- ⊗ M` all maps are zero. -/
theorem double_tensor : double.rTensor Two = 0 := by
  refine TensorProduct.ext' fun r x => ?_
  change ((2 : ZMod 4) * r) ⊗ₜ[ZMod 4] x = 0
  rw [← smul_eq_mul, TensorProduct.smul_tmul, two_smul_two, TensorProduct.tmul_zero]

theorem low_tensor (n : ℕ) : (periodic.low n).rTensor Two = 0 := by
  cases n with
  | zero => exact LinearMap.rTensor_zero _
  | succ n => exact double_tensor

/-- If both maps are zero, the homology is the middle module. -/
def homologyOfZero {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (a : A →ₗ[R] B) (b : B →ₗ[R] C) (ha : a = 0)
    (hb : b = 0) : B ≃ₗ[R] homology a b :=
  LinearEquiv.ofBijective
    ((boundaries a b).mkQ ∘ₗ LinearMap.id.codRestrict b.ker fun x => by simp [hb])
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx => by
      obtain ⟨t, ht⟩ := (cls_eq_zero a b (hx := by simp [hb])).mp hx
      exact ht.symm.trans (by rw [ha, LinearMap.zero_apply]),
    fun z => by
      obtain ⟨x, hx, rfl⟩ := exists_cls a b z
      exact ⟨x, rfl⟩⟩

/-- `Tor_n(M,M) ≅ ℤ/2` for all `n`. -/
def torTwo (n : ℕ) : Tor Two periodic n ≃ₗ[ZMod 4] Two :=
  (homologyOfZero _ _ double_tensor (low_tensor n)).symm.trans (TensorProduct.lid (ZMod 4) Two)

/-- A resolution of length `m` would give `Tor_n(M,M) = 0` for `n > m`. -/
theorem no_finite (P : Resolution.{0, 0, w} (ZMod 4) Two) (m : ℕ) : ¬ P.LengthLE m := by
  intro h
  have := tor_of_length Two h (Nat.lt_succ_self m)
  have := ((torEquiv Two P periodic (m + 1)).trans (torTwo (m + 1))).symm.toEquiv.subsingleton
  exact not_subsingleton Two this

/-! ### What is true -/

/-- Over a principal ideal domain there are always resolutions of length `1`: a submodule of a
free module is free. -/
theorem principal (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    ∃ P : Resolution.{u, max u v, max u v} R M, P.LengthLE 1 := by
  let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have : Module.Free R p.ker := p.ker.free_of_isPrincipalIdealRing
  let S := (LeftSequence.self (R := R) p.ker).cons p
    (Finsupp.linearCombination_id_surjective R M)
  have zero (n) : Subsingleton (S.X (n + 2)) :=
    inferInstanceAs (Subsingleton (LeftSequence.selfX p.ker (n + 1)))
  refine ⟨S.toResolution fun
    | 0 => inferInstanceAs (Module.Projective R (M →₀ R))
    | 1 => inferInstanceAs (Module.Projective R p.ker)
    | n + 2 => ?_, fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (lt_irrefl 1)
    | n + 2, _ => zero n⟩
  have := zero n
  have := Module.Free.of_subsingleton R (S.X (n + 2))
  infer_instance

/-- `mod.homological.false-finite.witness`. For `R = ℤ/4` and `M = ℤ/2` the multiplication by `2`
gives a free resolution with `Tor_n(M,M) ≅ ℤ/2 ≠ 0` for all `n`; so no projective resolution of `M`
has finite length, and the claim for all finite rings and finitely generated modules is false.
The last part is the true statement over principal ideal domains. -/
theorem certificate :
    ((∀ n, periodic.X n = ZMod 4) ∧ (∀ n (x : ZMod 4), periodic.d n x = (2 * x : ZMod 4)) ∧
      ∀ n, Nonempty (Tor Two periodic n ≃ₗ[ZMod 4] Two)) ∧
    (∀ (P : Resolution.{0, 0, w} (ZMod 4) Two) (m : ℕ), ¬ P.LengthLE m) ∧
    (¬ ∀ (R : Type) [CommRing R] [Finite R] (M : Type) [AddCommGroup M] [Module R M]
      [Module.Finite R M], ∃ (P : Resolution.{0, 0, w} R M) (m : ℕ), P.LengthLE m) ∧
    (∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (M : Type (max u v))
      [AddCommGroup M] [Module R M],
      ∃ P : Resolution.{u, max u v, max u v} R M, P.LengthLE 1) :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, fun n => ⟨torTwo n⟩⟩, no_finite, fun h => by
    have : Module.Finite (ZMod 4) Two := Module.Finite.of_finite
    obtain ⟨P, m, hP⟩ := h (ZMod 4) Two
    exact no_finite P m hP, fun R _ _ _ M _ _ => principal.{u, v} R M⟩

end Arche.Lessons.Homological.FalseFinite
