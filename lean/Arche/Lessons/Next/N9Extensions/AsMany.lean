import Arche.Lessons.Next.N9Extensions.OneRule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! `mod.glue.as-many.proof`: for a torsion module `C` over a principal ideal domain there are as
many classes of extensions of `C` by `A` as homomorphisms from `C` to `A`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.AsMany

open Function
open Arche.Lessons.ExactSequences.Extensions (restrictions)

section Ext

variable {R : Type*} [CommRing R]
variable {A : Type*} [AddCommGroup A] [Module R A] {C : Type*} [AddCommGroup C] [Module R C]
variable {K : Type*} [AddCommGroup K] [Module R K] {P : Type*} [AddCommGroup P] [Module R P]
variable {K' : Type*} [AddCommGroup K'] [Module R K'] {P' : Type*} [AddCommGroup P'] [Module R P']

/-- The restrictions `v|_K` of the maps `v : P → A`, as an `R`-submodule of `Hom(K,A)`. -/
abbrev restr (k : K →ₗ[R] P) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (K →ₗ[R] A) := LinearMap.range (LinearMap.lcomp R A k)

/-- `Ext(C,A) = Hom(K,A) / {v|_K : v ∈ Hom(P,A)}` for a sequence `0 → K → P → C → 0`. -/
abbrev Ext (k : K →ₗ[R] P) (A : Type*) [AddCommGroup A] [Module R A] := (K →ₗ[R] A) ⧸ restr k A

/-- These are the elements that `mod.exact.extensions` divides out. -/
theorem mem_restr (k : K →ₗ[R] P) (u : K →ₗ[R] A) : u ∈ restr k A ↔ u ∈ restrictions k A := Iff.rfl

/-- A map of the sequences over the identity of `C`. -/
theorem exists_over [Module.Projective R P] {k : K →ₗ[R] P} {π : P →ₗ[R] C} {k' : K' →ₗ[R] P'}
    {π' : P' →ₗ[R] C} (ep : Exact k π) (ik' : Injective k') (ep' : Exact k' π')
    (sp' : Surjective π') :
    ∃ (φ : P →ₗ[R] P') (κ : K →ₗ[R] K'), π' ∘ₗ φ = π ∧ k' ∘ₗ κ = φ ∘ₗ k := by
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property π' π sp'
  have h (x) : φ (k x) ∈ LinearMap.range k' := by
    refine (ep' _).mp ((DFunLike.congr_fun hφ _).trans (ep.apply_apply_eq_zero x))
  let e := LinearEquiv.ofInjective k' ik'
  refine ⟨φ, e.symm.toLinearMap ∘ₗ (φ ∘ₗ k).codRestrict _ h, hφ, LinearMap.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ (k x), h x⟩)

/-- Two such maps, one after the other, change no class. -/
theorem back [Module.Projective R P] {k : K →ₗ[R] P} {π : P →ₗ[R] C} (ik : Injective k)
    (ep : Exact k π) {φ : P →ₗ[R] P} {κ : K →ₗ[R] K} (hφ : π ∘ₗ φ = π) (hκ : k ∘ₗ κ = φ ∘ₗ k)
    (u : K →ₗ[R] A) : u ∘ₗ κ - u ∈ restr k A := by
  have h (x) : φ x - x ∈ LinearMap.range k := (ep _).mp (by
    rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hφ x)
  let e := LinearEquiv.ofInjective k ik
  let s : P →ₗ[R] K := e.symm.toLinearMap ∘ₗ (φ - LinearMap.id).codRestrict _ h
  have hs (x) : k (s x) = φ x - x := congrArg Subtype.val (e.apply_symm_apply ⟨_, h x⟩)
  refine ⟨u ∘ₗ s, LinearMap.ext fun x => ?_⟩
  change u (s (k x)) = u (κ x) - u x
  rw [← map_sub]
  refine congrArg u (ik ?_)
  rw [hs, map_sub]
  exact congrArg (· - k x) (DFunLike.congr_fun hκ x).symm

/-- `Ext(C,A)` does not depend on the sequence `0 → K → P → C → 0` with a projective `P`. -/
theorem independent [Module.Projective R P] [Module.Projective R P'] {k : K →ₗ[R] P}
    {π : P →ₗ[R] C} {k' : K' →ₗ[R] P'} {π' : P' →ₗ[R] C} (ik : Injective k) (ep : Exact k π)
    (sp : Surjective π) (ik' : Injective k') (ep' : Exact k' π') (sp' : Surjective π')
    (A : Type*) [AddCommGroup A] [Module R A] : Nonempty (Ext k A ≃ₗ[R] Ext k' A) := by
  obtain ⟨φ, κ, h₁, h₂⟩ := exists_over ep ik' ep' sp'
  obtain ⟨ψ, l, h₃, h₄⟩ := exists_over ep' ik ep sp
  have m₁ : restr k' A ≤ (restr k A).comap (LinearMap.lcomp R A κ) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v ∘ₗ φ, LinearMap.ext fun x => congrArg v (DFunLike.congr_fun h₂ x).symm⟩
  have m₂ : restr k A ≤ (restr k' A).comap (LinearMap.lcomp R A l) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v ∘ₗ ψ, LinearMap.ext fun x => congrArg v (DFunLike.congr_fun h₄ x).symm⟩
  refine ⟨LinearEquiv.ofLinearMap ((restr k A).mapQ _ _ m₂) ((restr k' A).mapQ _ _ m₁) ?_ ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun u => ?_)
    refine (Submodule.Quotient.eq _).mpr (back (φ := φ ∘ₗ ψ) (κ := κ ∘ₗ l) ik' ep' ?_ ?_ u)
    · rw [← LinearMap.comp_assoc, h₁, h₃]
    · rw [← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc, h₄, LinearMap.comp_assoc]
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun u => ?_)
    refine (Submodule.Quotient.eq _).mpr (back (φ := ψ ∘ₗ φ) (κ := l ∘ₗ κ) ik ep ?_ ?_ u)
    · rw [← LinearMap.comp_assoc, h₃, h₁]
    · rw [← LinearMap.comp_assoc, h₄, LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]

/-- The left part of the sequence of step 2: `Hom(C,A)` is the kernel of the restriction. -/
theorem kernel {k : K →ₗ[R] P} {π : P →ₗ[R] C} (ep : Exact k π) (sp : Surjective π) :
    Nonempty ((C →ₗ[R] A) ≃ₗ[R] LinearMap.ker (LinearMap.lcomp R A k)) := by
  have mem (f : C →ₗ[R] A) : f ∘ₗ π ∈ LinearMap.ker (LinearMap.lcomp R A k) :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun x => by
      change f (π (k x)) = 0
      rw [ep.apply_apply_eq_zero, map_zero])
  refine ⟨LinearEquiv.ofBijective ((LinearMap.lcomp R A π).codRestrict _ mem) ⟨?_, ?_⟩⟩
  · intro f g h
    exact LinearMap.cancel_right sp |>.mp (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    have le : LinearMap.ker π ≤ LinearMap.ker w := fun x hx => by
      obtain ⟨z, rfl⟩ := (ep x).mp hx
      exact DFunLike.congr_fun hw z
    refine ⟨(LinearMap.ker π).liftQ w le ∘ₗ (π.quotKerEquivOfSurjective sp).symm.toLinearMap,
      Subtype.ext (LinearMap.ext fun x => ?_)⟩
    change (LinearMap.ker π).liftQ w le ((π.quotKerEquivOfSurjective sp).symm (π x)) = w x
    rw [show (π.quotKerEquivOfSurjective sp).symm (π x) = (LinearMap.ker π).mkQ x from
      (LinearEquiv.symm_apply_eq _).mpr rfl]
    rfl

end Ext

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {C : Type*} [AddCommGroup C] [Module R C]

/-- Step 1. The kernel `K` of a surjection `R^n → C` has a basis with `n` elements. -/
theorem basis {c : R} (hc : c ≠ 0) (hC : ∀ y : C, c • y = 0) {n : ℕ} (π : (Fin n → R) →ₗ[R] C) :
    Nonempty (Module.Basis (Fin n) R (LinearMap.ker π)) := by
  obtain ⟨l, hl, ⟨b⟩⟩ : ∃ l ≤ n, Nonempty (Module.Basis (Fin l) R (LinearMap.ker π)) := by
    obtain ⟨l, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) (LinearMap.ker π)
    exact ⟨l, by
      simpa using (Pi.basisFun R (Fin n)).card_le_card_of_linearIndependent
        (b.linearIndependent.map' _ (LinearMap.ker π).ker_subtype), ⟨b⟩⟩
  -- The elements `c e_i` are independent members of `K`.
  let v (i : Fin n) : LinearMap.ker π := ⟨c • Pi.basisFun R (Fin n) i, by
    rw [LinearMap.mem_ker, map_smul, hC]⟩
  have ind : LinearIndependent R v := by
    refine LinearIndependent.of_comp (LinearMap.ker π).subtype ?_
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have := congrFun hg i
    simp only [comp_apply, Submodule.subtype_apply, v, Finset.sum_apply, Pi.smul_apply,
      Pi.basisFun_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact (mul_eq_zero.mp this).resolve_right hc
  have : n ≤ l := by simpa using b.card_le_card_of_linearIndependent ind
  obtain rfl : l = n := le_antisymm hl this
  exact ⟨b⟩

variable {A : Type*} [AddCommGroup A] [Module R A]

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Step 2 for a finite `A`. -/
theorem count [Finite A] {K P : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    {n : ℕ} (bK : Module.Basis (Fin n) R K) (bP : Module.Basis (Fin n) R P) {k : K →ₗ[R] P}
    {π : P →ₗ[R] C} (ep : Exact k π) (sp : Surjective π) :
    Finite (Ext k A) ∧ Finite (C →ₗ[R] A) ∧ Nat.card (Ext k A) = Nat.card (C →ₗ[R] A) := by
  obtain ⟨e⟩ := kernel (A := A) ep sp
  let ρ := LinearMap.lcomp R A k
  -- Both groups in the middle are `A^n`.
  have eK : (Fin n → A) ≃ (K →ₗ[R] A) := (bK.constr R).toEquiv
  have eP : (Fin n → A) ≃ (P →ₗ[R] A) := (bP.constr R).toEquiv
  have : Finite (K →ₗ[R] A) := .of_equiv _ eK
  have : Finite (P →ₗ[R] A) := .of_equiv _ eP
  have fE : Finite (Ext k A) := .of_surjective _ (Submodule.mkQ_surjective _)
  refine ⟨fE, .of_equiv _ e.symm.toEquiv, ?_⟩
  have h₁ : Nat.card (K →ₗ[R] A) = Nat.card (LinearMap.range ρ) * Nat.card (Ext k A) :=
    Submodule.card_eq_card_quotient_mul_card _ |>.trans (by ring)
  have h₂ : Nat.card (P →ₗ[R] A) = Nat.card (LinearMap.ker ρ) * Nat.card (LinearMap.range ρ) :=
    (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ρ)).trans (by
      rw [Nat.card_congr ρ.quotKerEquivRange.toEquiv])
  have h₃ : Nat.card (K →ₗ[R] A) = Nat.card (P →ₗ[R] A) := Nat.card_congr (eK.symm.trans eP)
  rw [Nat.card_congr e.toEquiv]
  have pos : 0 < Nat.card (LinearMap.range ρ) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left pos (by rw [← h₁, h₃, h₂, mul_comm])

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Step 2 for an `A` of finite dimension over a field `k₀ ⊆ R`. -/
theorem dimension {F : Type*} [Field F] [Algebra F R] [Module F A] [IsScalarTower F R A]
    [Module.Finite F A] {K P : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    {n : ℕ} (bK : Module.Basis (Fin n) R K) (bP : Module.Basis (Fin n) R P) {k : K →ₗ[R] P}
    {π : P →ₗ[R] C} (ep : Exact k π) (sp : Surjective π) :
    Module.Finite F (Ext k A) ∧ Module.Finite F (C →ₗ[R] A) ∧
      Module.finrank F (Ext k A) = Module.finrank F (C →ₗ[R] A) := by
  obtain ⟨e⟩ := kernel (A := A) ep sp
  let ρ : (P →ₗ[R] A) →ₗ[F] (K →ₗ[R] A) := (LinearMap.lcomp R A k).restrictScalars F
  have eK : (Fin n → A) ≃ₗ[F] (K →ₗ[R] A) := (bK.constr R).restrictScalars F
  have eP : (Fin n → A) ≃ₗ[F] (P →ₗ[R] A) := (bP.constr R).restrictScalars F
  have : Module.Finite F (K →ₗ[R] A) := .equiv eK
  have : Module.Finite F (P →ₗ[R] A) := .equiv eP
  have e' : (C →ₗ[R] A) ≃ₗ[F] LinearMap.ker ρ := e.restrictScalars F
  have q : ((K →ₗ[R] A) ⧸ LinearMap.range ρ) ≃ₗ[F] Ext k A :=
    Submodule.Quotient.restrictScalarsEquiv F (restr k A)
  refine ⟨.equiv q, .equiv e'.symm, ?_⟩
  have h₁ := (LinearMap.range ρ).finrank_quotient_add_finrank
  have h₂ := ρ.finrank_range_add_finrank_ker
  have h₃ := (eK.symm.trans eP).finrank_eq
  rw [e'.finrank_eq, ← q.finrank_eq]
  omega

end Domain

/-! ### The remark on the condition -/

open OneRule in
/-- There are six classes of extensions of `ℤ/6` by `ℤ`. -/
theorem six_classes : Nat.card (Ext (multiples 6).subtype ℤ) = 6 := by
  let f : (multiples 6 →ₗ[ℤ] ℤ) →ₗ[ℤ] ZMod 6 := residue 6 ∘ₗ LinearMap.applyₗ (gen 6)
  have hf (u) : f u = residue 6 (u (gen 6)) := rfl
  have sur : Surjective f := fun z => by
    obtain ⟨a, rfl⟩ := residue_surjective 6 z
    obtain ⟨u, hu⟩ := exists_map (m := 6) (by norm_num) a
    exact ⟨u, by rw [hf, hu]⟩
  have ker : restr (multiples 6).subtype ℤ = LinearMap.ker f := by
    ext u
    rw [LinearMap.mem_ker, hf, residue_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := same_class (u := u) (v := 0) rfl rfl
    rw [LinearMap.zero_apply, sub_zero, map_zero] at this
    exact ((Submodule.Quotient.mk_eq_zero _).symm.trans this)
  have e := (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective sur)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- `mod.glue.as-many.proof`. Let `R` be a principal ideal domain, `C` a finitely generated module
with `cC = 0` for some `c ≠ 0`, and let `Ext(C,A)` be formed with any exact sequence
`0 → K → P → C → 0` with a projective `P`. (a) If `A` is finite, then `Ext(C,A)` and `Hom(C,A)` have
the same finite number of elements. (b) If `R` contains a field `F` and `A` has finite dimension
over `F`, they have the same finite dimension. For `C = ℤ/6` and `A = ℤ` there are six classes and
only the map `0`. -/
theorem as_many :
    (∀ {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      {C A K P : Type*} [AddCommGroup C] [Module R C] [Module.Finite R C] [AddCommGroup A]
      [Module R A] [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
      [Module.Projective R P] (k : K →ₗ[R] P) (π : P →ₗ[R] C),
      Injective k → Exact k π → Surjective π → (∃ c : R, c ≠ 0 ∧ ∀ y : C, c • y = 0) →
      (Finite A → Finite (Ext k A) ∧ Finite (C →ₗ[R] A) ∧
        Nat.card (Ext k A) = Nat.card (C →ₗ[R] A)) ∧
      ∀ (F : Type*) [Field F] [Algebra F R] [Module F A] [IsScalarTower F R A] [Module.Finite F A],
        Module.Finite F (Ext k A) ∧ Module.Finite F (C →ₗ[R] A) ∧
          Module.finrank F (Ext k A) = Module.finrank F (C →ₗ[R] A)) ∧
    ((∀ {K P : Type*} [AddCommGroup K] [AddCommGroup P] [Module.Projective ℤ P] (k : K →ₗ[ℤ] P)
        (π : P →ₗ[ℤ] ZMod 6), Injective k → Exact k π → Surjective π →
        Nat.card (Ext k ℤ) = 6) ∧ ∀ f : ZMod 6 →ₗ[ℤ] ℤ, f = 0) := by
  refine ⟨?_, ?_, fun f => LinearMap.ext fun x => ?_⟩
  · intro R _ _ _ C A K P _ _ _ _ _ _ _ _ _ _ k π ik ep sp ⟨c, hc, hC⟩
    obtain ⟨n, σ, hσ⟩ := Module.Finite.exists_fin' R C
    obtain ⟨b⟩ := basis hc hC σ
    have ex : Exact (LinearMap.ker σ).subtype σ := LinearMap.exact_subtype_ker_map σ
    obtain ⟨e⟩ := independent ik ep sp (LinearMap.ker σ).subtype_injective ex hσ A
    refine ⟨fun _ => ?_, fun F _ _ _ _ _ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := count (A := A) b (Pi.basisFun R (Fin n)) ex hσ
      exact ⟨.of_equiv _ e.symm.toEquiv, h₂, (Nat.card_congr e.toEquiv).trans h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := dimension (A := A) (F := F) b (Pi.basisFun R (Fin n)) ex hσ
      have e' := e.restrictScalars F
      exact ⟨.equiv e'.symm, h₂, e'.finrank_eq.trans h₃⟩
  · intro K P _ _ _ k π ik ep sp
    obtain ⟨e⟩ := independent ik ep sp (OneRule.multiples 6).subtype_injective
      (OneRule.residue_exact 6) (OneRule.residue_surjective 6) ℤ
    exact (Nat.card_congr e.toEquiv).trans six_classes
  · have h : (6 : ℤ) • f x = 0 := by
      rw [← map_smul, show (6 : ℤ) • x = 0 by revert x; decide, map_zero]
    simpa using h

end Arche.Lessons.Next.N9Extensions.AsMany
