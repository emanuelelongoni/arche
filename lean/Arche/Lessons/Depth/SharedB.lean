import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic

/-! Projective resolutions as sequences of linear maps, and their link with `Tor` and with the
projective dimension of Mathlib. -/

namespace Arche.Lessons.Depth.SharedB
open CategoryTheory TensorProduct
universe u

/-- A projective resolution `⋯ → X₂ → X₁ → X₀ → M → 0`, as an exact sequence of linear maps. -/
structure Res (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] where
  X : ℕ → ModuleCat.{u} R
  d : ∀ i, X (i + 1) →ₗ[R] X i
  ε : X 0 →ₗ[R] M
  surj : Function.Surjective ε
  exact₀ : Function.Exact (d 0) ε
  exact : ∀ i, Function.Exact (d (i + 1)) (d i)
  proj : ∀ i, Module.Projective R (X i)

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The projective dimension of a module. -/
noncomputable abbrev pd (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    WithBot ℕ∞ := projectiveDimension (ModuleCat.of R M)

/-- `Tor_i(M, N)`: the homology of `P ⊗ N` for a projective resolution `P` of `M`. -/
noncomputable abbrev tor (R : Type u) [CommRing R] (i : ℕ) (M N : Type u) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] : ModuleCat.{u} R :=
  ((Tor' (ModuleCat.{u} R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)

namespace Res

/-- The complex without `M`. -/
noncomputable def complex (P : Res R M) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of P.X (fun i => ModuleCat.ofHom (P.d i)) fun i => by
    ext x; exact (P.exact i).apply_apply_eq_zero x

lemma complex_d (P : Res R M) (i : ℕ) :
    P.complex.d (i + 1) i = ModuleCat.ofHom (P.d i) := by
  simp [complex]

/-- The same resolution as an object of Mathlib. -/
noncomputable def toProjective (P : Res R M) : ProjectiveResolution (ModuleCat.of R M) where
  complex := P.complex
  projective n := by
    have := P.proj n
    exact (IsProjective.iff_projective (P.X n)).mp this
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom P.ε, by
    rw [complex_d]; ext x; exact P.exact₀.apply_apply_eq_zero x⟩
  quasiIso := ⟨fun n => by
    rcases n with _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        have : Epi (ModuleCat.ofHom P.ε) := (ModuleCat.epi_iff_surjective _).mpr P.surj
        let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk (ModuleCat.ofHom (P.d 0))
          (ModuleCat.ofHom P.ε) (by ext x; exact P.exact₀.apply_apply_eq_zero x)
        refine (ShortComplex.exact_and_epi_g_iff_of_iso (S₂ := S) ?_).2
          ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr P.exact₀, this⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [S, complex_d]; rfl)
          (by
            have h := ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := P.complex)
              (ModuleCat.ofHom P.ε) (by rw [complex_d]; ext x; exact P.exact₀.apply_apply_eq_zero x)
            exact (Category.id_comp _).trans (h.symm.trans (Category.comp_id _).symm))
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
          ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex_d]
        exact P.exact n
      · apply ChainComplex.exactAt_succ_single_obj⟩

/-- The complex `P ⊗ N`. -/
noncomputable abbrev tensor (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (((MonoidalCategory.tensoringRight _).obj (ModuleCat.of R N)).mapHomologicalComplex _).obj
    P.complex

lemma tensor_d (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
    (P.tensor N).d (i + 1) i = ModuleCat.ofHom ((P.d i).rTensor N) := by
  change MonoidalCategory.whiskerRight (P.complex.d (i + 1) i) _ = _
  rw [complex_d]; rfl

/-- `Tor` is computed by every resolution. -/
noncomputable def torIso (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
    tor R i M N ≅ (P.tensor N).homology i :=
  P.toProjective.isoLeftDerivedObj
    ((MonoidalCategory.tensoringRight _).obj (ModuleCat.of R N)) i

lemma tor_zero_iff (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
    Subsingleton (tor R (i + 1) M N) ↔
      Function.Exact ((P.d (i + 1)).rTensor N) ((P.d i).rTensor N) := by
  rw [← ModuleCat.isZero_iff_subsingleton, (P.torIso N (i + 1)).isZero_iff,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (i + 1 + 1) (i + 1) i (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', tensor_d]
  rfl

/-- If all maps of `P ⊗ N` are zero, then `Tor_i(M, N) ≅ P_i ⊗ N`. -/
lemma tor_of_zero (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N]
    (h : ∀ i, (P.d i).rTensor N = 0) (i : ℕ) :
    Nonempty (tor R i M N ≃ₗ[R] (P.X i ⊗[R] N)) := by
  have z (a b) : (P.tensor N).d a b = 0 := by
    by_cases e : b + 1 = a
    · subst e; rw [tensor_d, h]; rfl
    · exact (P.tensor N).shape _ _ e
  exact ⟨(P.torIso N i ≪≫ (ShortComplex.HomologyData.ofZeros ((P.tensor N).sc i)
    (z _ _) (z _ _)).left.homologyIso).toLinearEquiv⟩

/-- The resolution of the first kernel. -/
def shift (P : Res R M) : Res R (LinearMap.ker P.ε) where
  X i := P.X (i + 1)
  d i := P.d (i + 1)
  ε := (P.d 0).codRestrict _ fun x => P.exact₀.apply_apply_eq_zero x
  surj := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx⟩ := (P.exact₀ y).mp hy
    exact ⟨x, Subtype.ext hx⟩
  exact₀ x := by
    rw [← P.exact 0 x, ← Submodule.coe_eq_zero]; rfl
  exact i := P.exact (i + 1)
  proj i := P.proj (i + 1)

end Res

/-- The first kernel lowers the projective dimension by one. -/
lemma pd_ker {F : Type u} [AddCommGroup F] [Module R F] [Module.Projective R F]
    (f : F →ₗ[R] M) (hf : Function.Surjective f) (n : ℕ) :
    pd R M ≤ (n + 1 : ℕ) ↔ pd R (LinearMap.ker f) ≤ n := by
  let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom f) (by ext x; exact x.2)
  have ex : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
        (LinearMap.exact_subtype_ker_map f)
    · exact (ModuleCat.mono_iff_injective _).mpr (LinearMap.ker f).injective_subtype
    · exact (ModuleCat.epi_iff_surjective _).mpr hf
  rw [projectiveDimension_le_iff, projectiveDimension_le_iff]
  exact ex.hasProjectiveDimensionLT_X₃_iff n
    ((IsProjective.iff_projective F).mp inferInstance)

lemma pd_zero : pd R M ≤ (0 : ℕ) ↔ Module.Projective R M := by
  rw [projectiveDimension_le_iff, ← projective_iff_hasProjectiveDimensionLE_zero,
    IsProjective.iff_projective]

/-- To compare two projective dimensions it is enough to compare the finite bounds. -/
lemma pd_mono {S : Type u} [CommRing S] {N : Type u} [AddCommGroup N] [Module S N]
    (h₀ : Subsingleton M → Subsingleton N) (h : ∀ n : ℕ, pd R M ≤ n → pd S N ≤ n) :
    pd S N ≤ pd R M := by
  rcases e : pd R M with _ | _ | n
  · have := h₀ (ModuleCat.isZero_iff_subsingleton.mp ((projectiveDimension_eq_bot_iff _).mp e))
    exact ((projectiveDimension_eq_bot_iff _).mpr
      (ModuleCat.isZero_iff_subsingleton.mpr this)).le
  · exact le_top
  · exact h n e.le

lemma pd_congr {N : Type u} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) : pd R M = pd R N :=
  projectiveDimension_eq_of_iso e.toModuleIso

namespace Res

/-- A resolution that stops after the degree `n` bounds the projective dimension. -/
lemma pd_le (P : Res R M) (n : ℕ) (h : Subsingleton (P.X (n + 1))) : pd R M ≤ n := by
  induction n generalizing M with
  | zero =>
    have := P.proj 0
    have inj : Function.Injective P.ε := (injective_iff_map_eq_zero _).mpr fun x hx => by
      obtain ⟨y, rfl⟩ := (P.exact₀ x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
    exact pd_zero.mpr (.of_equiv (LinearEquiv.ofBijective P.ε ⟨inj, P.surj⟩))
  | succ n ih =>
    have := P.proj 0
    exact (pd_ker P.ε P.surj n).mpr (ih P.shift h)

/-- If the projective dimension is at most `n`, then `P ⊗ N` is exact in the degrees above `n`:
the kernel in the degree `n` is projective, and from there on the sequence splits. -/
lemma exact_of_pd (P : Res R M) (N : Type u) [AddCommGroup N] [Module R N] (n : ℕ)
    (h : pd R M ≤ n) : Function.Exact ((P.d (n + 1)).rTensor N) ((P.d n).rTensor N) := by
  induction n generalizing M with
  | zero =>
    have := pd_zero.mp h
    obtain ⟨s, hs⟩ := Module.projective_lifting_property P.ε LinearMap.id P.surj
    let r : P.X 0 →ₗ[R] LinearMap.ker P.ε := (LinearMap.id - s ∘ₗ P.ε).codRestrict _ fun x => by
      have := LinearMap.congr_fun hs (P.ε x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simp [this]
    have split : r ∘ₗ (LinearMap.ker P.ε).subtype = LinearMap.id := by
      ext x; have := x.2; simp [r]
    have inj : Function.Injective ((LinearMap.ker P.ε).subtype.rTensor N) := by
      refine Function.LeftInverse.injective (g := r.rTensor N) fun x => ?_
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, split, LinearMap.rTensor_id]; rfl
    have ex := rTensor_exact N P.shift.exact₀ P.shift.surj
    have e : (P.d 0).rTensor N = (LinearMap.ker P.ε).subtype.rTensor N ∘ₗ P.shift.ε.rTensor N := by
      rw [← LinearMap.rTensor_comp]; rfl
    intro x
    have ex' : P.shift.ε.rTensor N x = 0 ↔ x ∈ Set.range ((P.d 1).rTensor N) := ex x
    rw [← ex', ← map_eq_zero_iff _ inj, e]; rfl
  | succ n ih =>
    have := P.proj 0
    exact ih P.shift ((pd_ker P.ε P.surj n).mp h)

end Res

/-- The step in the long exact sequence for `0 → N' → N → N'' → 0` in the second place. The
modules `Aᵢ` are flat where needed: the last hypothesis is that `A₀ ⊗ N' → A₀ ⊗ N` is injective. -/
lemma exact_second {A₀ A₁ A₂ A₃ N' N N'' : Type u} [AddCommGroup A₀] [AddCommGroup A₁]
    [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup N'] [AddCommGroup N] [AddCommGroup N'']
    [Module R A₀] [Module R A₁] [Module R A₂] [Module R A₃] [Module R N'] [Module R N]
    [Module R N''] (f₃ : A₃ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₁) (f₁ : A₁ →ₗ[R] A₀)
    (ι : N' →ₗ[R] N) (p : N →ₗ[R] N'') (hp : Function.Surjective p) (ex : Function.Exact ι p)
    (h₁₂ : f₁ ∘ₗ f₂ = 0) (h₂₃ : f₂ ∘ₗ f₃ = 0)
    (e₂ : Function.Exact (f₃.rTensor N) (f₂.rTensor N))
    (e₁ : Function.Exact (f₂.rTensor N') (f₁.rTensor N'))
    (inj : Function.Injective (ι.lTensor A₀)) :
    Function.Exact (f₃.rTensor N'') (f₂.rTensor N'') := by
  have comm {A B U V : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] [AddCommGroup V]
      [Module R A] [Module R B] [Module R U] [Module R V] (f : A →ₗ[R] B) (g : U →ₗ[R] V)
      (x : A ⊗[R] U) : f.rTensor V (g.lTensor A x) = g.lTensor B (f.rTensor U x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  intro z
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective A₂ hp z
    rw [comm] at hz
    obtain ⟨w, hw⟩ := (lTensor_exact A₁ ex hp _).mp hz
    have w0 : f₁.rTensor N' w = 0 := inj (by
      rw [← comm, hw, map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h₁₂,
        LinearMap.rTensor_zero, LinearMap.zero_apply])
    obtain ⟨w', rfl⟩ := (e₁ w).mp w0
    obtain ⟨y, hy⟩ := (e₂ (z - ι.lTensor A₂ w')).mp (by rw [map_sub, comm, hw, sub_self])
    refine ⟨p.lTensor A₃ y, ?_⟩
    rw [comm, hy, map_sub, (lTensor_exact A₂ ex hp).apply_apply_eq_zero, sub_zero]
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h₂₃, LinearMap.rTensor_zero]; rfl

end Arche.Lessons.Depth.SharedB
