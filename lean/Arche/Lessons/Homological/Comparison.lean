import Arche.Lessons.Homological.SharedA

/-! The `Tor` and `Ext` of this family, which are kernels modulo images computed by a resolution
of the first module, agree with Mathlib's `Tor'` (derived in the first variable) and
`CategoryTheory.Abelian.Ext`. -/

noncomputable section

namespace Arche.Lessons.Homological.Comparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory SharedA
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u

variable {R : Type u} [CommRing R]

/-- Mathlib's homology of a short complex of modules is a kernel modulo an image. -/
def shortHomology (S : ShortComplex (ModuleCat.{u} R)) :
    S.homology ≃ₗ[R] homology S.f.hom S.g.hom :=
  S.moduleCatHomologyIso.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ (by
    ext x
    exact exists_congr fun y => Subtype.ext_iff))

variable {M : Type u} [AddCommGroup M] [Module R M] (P : Resolution.{u, u, u} R M)

/-- The complex `⋯ → P 1 → P 0`. -/
def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (P.X n)) (fun n => ModuleCat.ofHom (P.d n))
    fun n => by rw [← ModuleCat.ofHom_comp, P.d_comp_d]; rfl

theorem complex_d (n : ℕ) : (complex P).d (n + 1) n = ModuleCat.ofHom (P.d n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (P.X n)) (fun n => ModuleCat.ofHom (P.d n)) n

theorem complex_low (n : ℕ) : (complex P).d n (n - 1) = ModuleCat.ofHom (P.low n) := by
  cases n with
  | zero => exact (complex P).shape _ _ (by simp)
  | succ n => exact complex_d P n

/-- The augmentation. -/
def augmentation : complex P ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of R M) :=
  ((complex P).toSingle₀Equiv _).symm ⟨ModuleCat.ofHom P.ε, by
    rw [complex_d]
    exact (ModuleCat.ofHom_comp _ _).symm.trans
      (congrArg ModuleCat.ofHom P.exact₀.linearMap_comp_eq_zero)⟩

theorem augmentation_zero : (augmentation P).f 0 = ModuleCat.ofHom P.ε := by
  simp [augmentation, ChainComplex.toSingle₀Equiv]
  rfl

/-- The resolution as one of Mathlib's. -/
def toMathlib : ProjectiveResolution (ModuleCat.of R M) where
  complex := complex P
  projective n := inferInstanceAs (Projective (ModuleCat.of R (P.X n)))
  π := augmentation P
  quasiIso := ⟨fun i => by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range ((complex P).d 1 0).hom = LinearMap.ker ((augmentation P).f 0).hom
        rw [complex_d, augmentation_zero]
        exact (LinearMap.exact_iff.mp P.exact₀).symm
      · rw [ModuleCat.epi_iff_surjective]
        change Function.Surjective ((augmentation P).f 0).hom
        rw [augmentation_zero]
        exact P.surj
    | succ i =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (i + 2) (i + 1) i (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change LinearMap.range ((complex P).d (i + 2) (i + 1)).hom =
        LinearMap.ker ((complex P).d (i + 1) i).hom
      rw [complex_d, complex_d]
      exact (LinearMap.exact_iff.mp (P.exact i)).symm⟩

variable (N : Type u) [AddCommGroup N] [Module R N]

/-- The homology of `P ⊗ N` is Mathlib's `Tor'`. -/
theorem tor_mathlib (n : ℕ) : Nonempty (Tor N P n ≃ₗ[R]
    ((Tor' (ModuleCat.{u} R) n).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)) := by
  let F := (tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R N)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex P)
  have h₁ : (K.d (n + 1) n).hom = (P.d n).rTensor N := by
    change (F.map ((complex P).d (n + 1) n)).hom = _
    rw [complex_d]; rfl
  have h₂ : (K.d n (n - 1)).hom = (P.low n).rTensor N := by
    change (F.map ((complex P).d n (n - 1))).hom = _
    rw [complex_low]; rfl
  let e₁ := ((toMathlib P).isoLeftDerivedObj F n ≪≫
    K.homologyIsoSc' (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).toLinearEquiv
  let e₂ := shortHomology (K.sc' (n + 1) n (n - 1))
  exact ⟨((homologyEquiv _ _ _ _ (LinearEquiv.refl R _) (LinearEquiv.refl R _)
    (LinearEquiv.refl R _) (fun x => LinearMap.congr_fun h₁ x)
    (fun x => LinearMap.congr_fun h₂ x)).trans e₂.symm).trans e₁.symm⟩

/-- The homology of `Hom(P,N)` is Mathlib's `Abelian.Ext`. -/
theorem ext_mathlib (n : ℕ) : Nonempty (Ext N P n ≃ₗ[R]
    Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R N) n) := by
  let K := (complex P).linearYonedaObj R (ModuleCat.of R N)
  let h (i) : (P.X i →ₗ[R] N) ≃ₗ[R] K.X i :=
    (ModuleCat.homLinearEquiv (S := R) (M := ModuleCat.of R (P.X i)) (N := ModuleCat.of R N)).symm
  let e₁ := ((toMathlib P).extIsoHomologyLinearYonedaObj (R := R) (ModuleCat.of R N) n ≪≫
    K.homologyIsoSc' (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).toLinearEquiv
  let e₂ := shortHomology (K.sc' (n - 1) n (n + 1))
  refine ⟨((homologyEquiv _ _ _ _ (h (n - 1)) (h n) (h (n + 1)) (fun x => ?_)
    (fun x => ?_)).trans e₂.symm).trans e₁.symm⟩
  · change (complex P).d n (n - 1) ≫ ModuleCat.ofHom x = ModuleCat.ofHom (x ∘ₗ P.low n)
    rw [complex_low]; rfl
  · change (complex P).d (n + 1) n ≫ ModuleCat.ofHom x = ModuleCat.ofHom (x ∘ₗ P.d n)
    rw [complex_d]; rfl

end Arche.Lessons.Homological.Comparison
