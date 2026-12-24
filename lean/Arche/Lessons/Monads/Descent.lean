import Mathlib

namespace Arche.Lessons.Monads.Descent

open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped ChangeOfRings
noncomputable section
universe u
variable {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)

abbrev adj := extendRestrictScalarsAdj.{u,u,u} f
abbrev extSc := extendScalars.{u,u,u} f
abbrev res := restrictScalars.{u,u,u} f

-- Tensor factors are written B first throughout.
def datum (N : ModuleCat.{u} B) (ρ : N ⟶ (extSc f).obj ((res f).obj N))
    (h : ρ ≫ (adj f).counit.app N = 𝟙 N)
    (k : ρ ≫ (extSc f).map ((adj f).unit.app ((res f).obj N)) = ρ ≫ (extSc f).map ((res f).map ρ)) :
    (adj f).toComonad.Coalgebra :=
  ⟨N, ρ, h, k⟩

/-- cat.monads.descent.proof, step 1. Counit, comultiplication and comparison on tensors. -/
theorem formulas (N : ModuleCat.{u} B) (n : (res f).obj N) (b : B)
    (M : ModuleCat.{u} R) (m : M) :
    (adj f).counit.app N (b ⊗ₜ[R,f] n) = b • (show N from n) ∧
    (adj f).toComonad.δ.app N (b ⊗ₜ[R,f] n) =
      (extSc f).map ((adj f).unit.app ((res f).obj N)) (b ⊗ₜ[R,f] n) ∧
    ((Comonad.comparison (adj f)).obj M).a (b ⊗ₜ[R,f] m) =
      b ⊗ₜ[R,f] ((adj f).unit.app M m) ∧
    (adj f).unit.app M m = (1 : B) ⊗ₜ[R,f] m := by
  exact ⟨rfl,rfl,rfl,rfl⟩

variable (flat : f.Flat) (detect : ∀ M : ModuleCat.{u} R, IsZero ((extSc f).obj M) → IsZero M)
include flat detect

theorem reflects : (extSc f).ReflectsIsomorphisms := by
  have := preservesFiniteLimits_extendScalars_of_flat flat
  refine ⟨fun {M N} k hk => ?_⟩
  have ker : IsZero ((extSc f).obj (kernel k)) :=
    (isZero_kernel_of_mono ((extSc f).map k)).of_iso (PreservesKernel.iso (extSc f) k)
  have coker : IsZero ((extSc f).obj (cokernel k)) :=
    (isZero_cokernel_of_epi ((extSc f).map k)).of_iso (PreservesCokernel.iso (extSc f) k)
  have := Preadditive.mono_of_isZero_kernel k (detect _ ker)
  have := Preadditive.epi_of_isZero_cokernel k (detect _ coker)
  exact isIso_of_mono_of_epi k

/-- cat.monads.descent.proof, steps 2 and 3. Dual Beck and the equalizer inverse. -/
theorem descent :
    (Comonad.comparison (adj f)).IsEquivalence ∧
    ∃ L : (adj f).toComonad.Coalgebra ⥤ ModuleCat.{u} R,
      Nonempty (Comonad.comparison (adj f) ⊣ L) ∧
      ∀ A, L.obj A = equalizer ((res f).map A.a) ((adj f).unit.app ((res f).obj A.A)) := by
  have := preservesFiniteLimits_extendScalars_of_flat flat
  have := reflects f flat detect
  have : Comonad.HasEqualizerOfIsCosplitPair (extSc f) := ⟨inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (extSc f) := ⟨inferInstance⟩
  let beck := Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms (adj f)
  exact ⟨beck.eqv, Comonad.ComonadicityInternal.rightAdjointComparison (adj f),
    ⟨Comonad.ComonadicityInternal.comparisonAdjunction (adj f)⟩, fun _ => rfl⟩

omit flat detect in
/-- cat.monads.descent.proof, step 3. Elements of the equalizer are precisely the fixed vectors. -/
theorem elements (A : (adj f).toComonad.Coalgebra) (n : (res f).obj A.A) :
    n ∈ Set.range (equalizer.ι ((res f).map A.a)
      ((adj f).unit.app ((res f).obj A.A))).hom ↔
      ((res f).map A.a) n = (adj f).unit.app ((res f).obj A.A) n := by
  let g := (res f).map A.a
  let h := (adj f).unit.app ((res f).obj A.A)
  constructor
  · rintro ⟨x,rfl⟩
    exact ConcreteCategory.congr_hom (equalizer.condition g h) x
  · intro hn
    let l := ModuleCat.ofHom (LinearMap.toSpanSingleton R ((res f).obj A.A) n)
    have w : l ≫ g = l ≫ h := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change g.hom (r • n) = h.hom (r • n)
      rw [map_smul,map_smul,show g.hom n = h.hom n from hn]
      rfl
    refine ⟨equalizer.lift l w (1 : R), ?_⟩
    have e := ConcreteCategory.congr_hom (equalizer.lift_ι l w) (1 : R)
    exact e.trans (one_smul R n)

end
end Arche.Lessons.Monads.Descent
