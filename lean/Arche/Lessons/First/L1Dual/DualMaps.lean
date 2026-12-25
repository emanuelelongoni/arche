import Arche.Lessons.First.L1Dual.Functionals
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Image and kernel of the dual map

The dual of a linear map between spaces of any dimension, and the functionals on a subspace and
on a quotient. Mathlib's own theorems on the range of a dual map are not used.
-/

namespace Arche.Lessons.First.L1Dual.DualMaps

open Module Submodule Functionals

universe u v w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

section Image

variable {Y : Type w} [AddCommGroup Y] [Module K Y]

/-- Step 1. The functionals of the form `g ∘ T` are those that are zero on `ker T`. -/
theorem factors_iff (T : V →ₗ[K] Y) (f : Dual K V) :
    (∃ g : Dual K Y, f = g ∘ₗ T) ↔ ∀ v ∈ LinearMap.ker T, f v = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ v hv
    rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]
  · intro h
    exact factor T f h

/-- `lin.dual.image.proof`. For the dual map `T* g = g ∘ T`: (a) the image of `T*` consists of the
functionals that are zero on `ker T`; (b) `T*` is surjective exactly if `T` is injective; (c) `T*`
is injective exactly if `T` is surjective. -/
theorem image (T : V →ₗ[K] Y) :
    (∀ g : Dual K Y, T.dualMap g = g ∘ₗ T) ∧
    (LinearMap.range T.dualMap : Set (Dual K V)) = {f | ∀ v ∈ LinearMap.ker T, f v = 0} ∧
    (∀ f : Dual K V, (∃ g : Dual K Y, f = g ∘ₗ T) ↔ ∀ v ∈ LinearMap.ker T, f v = 0) ∧
    (Function.Surjective T.dualMap ↔ Function.Injective T) ∧
    (Function.Injective T.dualMap ↔ Function.Surjective T) := by
  have himage : (LinearMap.range T.dualMap : Set (Dual K V)) =
      {f | ∀ v ∈ LinearMap.ker T, f v = 0} := by
    ext f
    refine Iff.trans ?_ (factors_iff T f)
    exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  refine ⟨fun _ => rfl, himage, factors_iff T, ?_, ?_⟩
  · -- Step 2.
    have h1 : Function.Surjective T.dualMap ↔
        ∀ f : Dual K V, ∀ v ∈ LinearMap.ker T, f v = 0 := by
      constructor
      · intro hs f
        have : f ∈ (LinearMap.range T.dualMap : Set (Dual K V)) := hs f
        rwa [himage] at this
      · intro h f
        have : f ∈ (LinearMap.range T.dualMap : Set (Dual K V)) := by rw [himage]; exact h f
        exact this
    rw [h1, ← LinearMap.ker_eq_bot]
    constructor
    · intro h
      rw [eq_bot_iff]
      intro v hv
      by_contra hne
      obtain ⟨f, -, hf⟩ := separate_one ⊥ v hne
      exact one_ne_zero (hf.symm.trans (h f v hv))
    · intro h f v hv
      rw [h, mem_bot] at hv
      rw [hv, map_zero]
  · -- Step 3. The kernel of the dual map consists of the functionals that are zero on the image.
    have hker : ∀ g : Dual K Y, g ∈ LinearMap.ker T.dualMap ↔ ∀ y ∈ LinearMap.range T, g y = 0 := by
      intro g
      rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, mem_dualAnnihilator]
    constructor
    · intro hinj
      by_contra hT
      obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range T := by
        by_contra hall
        push Not at hall
        exact hT hall
      obtain ⟨g, hg, h1⟩ := separate_one _ y hy
      have hg0 : g = 0 := by
        have hmem := (hker g).2 hg
        rwa [LinearMap.ker_eq_bot.2 hinj, mem_bot] at hmem
      rw [hg0] at h1
      exact zero_ne_one h1
    · intro hT
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro g hg
      exact LinearMap.ext fun y => (hker g).1 hg y (hT y)

end Image

/-- `lin.dual.quotient.proof`. `Z` is the space `W⁰` of the functionals that are zero on `W`.
(a) `g ↦ g ∘ π` is an isomorphism from `(V / W)*` to `W⁰`. (b) The restriction of functionals is
linear and surjective with kernel `W⁰`, and it induces an isomorphism from `V* / W⁰` to `W*`. -/
theorem quotient (W : Submodule K V) :
    ∃ Z : Submodule K (Dual K V), (∀ f, f ∈ Z ↔ ∀ w ∈ W, f w = 0) ∧
      (∃ e : Dual K (V ⧸ W) ≃ₗ[K] Z, ∀ g, (e g : Dual K V) = g ∘ₗ W.mkQ) ∧
      ∃ ρ : Dual K V →ₗ[K] Dual K W, (∀ f (w : W), ρ f w = f w) ∧
        Function.Surjective ρ ∧ LinearMap.ker ρ = Z ∧
        ∃ e : (Dual K V ⧸ Z) ≃ₗ[K] Dual K W, ∀ f, e (Submodule.Quotient.mk f) = ρ f := by
  -- Step 1. The maps out of the quotient, with values in `K`.
  obtain ⟨Z, hZ, e, he⟩ := (L1Spaces.Quotients.quotient_maps (Y := K) W).2
  refine ⟨Z, hZ, ⟨e, he⟩, W.subtype.dualMap, fun _ _ => rfl, ?_⟩
  -- Step 2. The restriction is the dual map of the inclusion, which is injective.
  have hsurj : Function.Surjective W.subtype.dualMap :=
    (image W.subtype).2.2.2.1.2 W.injective_subtype
  have hker : LinearMap.ker W.subtype.dualMap = Z := by
    ext f
    rw [hZ, LinearMap.mem_ker]
    constructor
    · intro h w hw
      exact LinearMap.congr_fun h ⟨w, hw⟩
    · intro h
      exact LinearMap.ext fun w => h w w.2
  refine ⟨hsurj, hker, ?_⟩
  subst hker
  obtain ⟨e', he'⟩ := L1Spaces.Quotients.quotient_by_kernel W.subtype.dualMap
  exact ⟨e'.trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj)), he'⟩

end Arche.Lessons.First.L1Dual.DualMaps
