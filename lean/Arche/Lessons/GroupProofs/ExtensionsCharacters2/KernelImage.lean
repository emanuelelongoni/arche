import Mathlib.RepresentationTheory.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.KernelImage

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {ρ : Representation F G V} {σ : Representation F G W}

/-- Item 1 for the kernel: `T(ρ(g)v) = σ(g)(Tv) = 0`. -/
lemma ker_invariant {T : V →ₗ[F] W} (hT : ∀ g, T ∘ₗ ρ g = σ g ∘ₗ T) (g : G) (v : V)
    (hv : v ∈ LinearMap.ker T) : ρ g v ∈ LinearMap.ker T := by
  have h : T (ρ g v) = σ g (T v) := LinearMap.congr_fun (hT g) v
  rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hv, map_zero]

/-- Item 1 for the image: `σ(g)(Tv) = T(ρ(g)v)`. -/
lemma range_invariant {T : V →ₗ[F] W} (hT : ∀ g, T ∘ₗ ρ g = σ g ∘ₗ T) (g : G) (w : W)
    (hw : w ∈ LinearMap.range T) : σ g w ∈ LinearMap.range T := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨ρ g v, LinearMap.congr_fun (hT g) v⟩

/-- Item 3: `(T - c)ρ(g) = ρ(g)(T - c)`. -/
lemma sub_scalar {T : V →ₗ[F] V} (hT : ∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T) (c : F) (g : G) :
    (T - c • LinearMap.id) ∘ₗ ρ g = ρ g ∘ₗ (T - c • LinearMap.id) := by
  rw [LinearMap.sub_comp, hT, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, LinearMap.comp_id]

/-- Certifies `grp.extensions.kernel-and-image-invariant.proof-move-the-map-past-the-action`. The clauses are
item 1 (kernel, image), item 2 (`S` is the inverse map) and item 3 (the map `T - c`, its kernel). -/
theorem kernel_and_image (ρ : Representation F G V) (σ : Representation F G W) :
    (∀ T : V →ₗ[F] W, (∀ g, T ∘ₗ ρ g = σ g ∘ₗ T) →
      (∀ g, ∀ v ∈ LinearMap.ker T, ρ g v ∈ LinearMap.ker T) ∧
      (∀ g, ∀ w ∈ LinearMap.range T, σ g w ∈ LinearMap.range T) ∧
      (Function.Bijective T → ∃ S : W →ₗ[F] V, S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S = LinearMap.id ∧
        ∀ g, S ∘ₗ σ g = ρ g ∘ₗ S)) ∧
    (∀ T : V →ₗ[F] V, (∀ g, T ∘ₗ ρ g = ρ g ∘ₗ T) → ∀ c : F,
      (∀ g, (T - c • LinearMap.id) ∘ₗ ρ g = ρ g ∘ₗ (T - c • LinearMap.id)) ∧
      ∀ g, ∀ v ∈ LinearMap.ker (T - c • LinearMap.id), ρ g v ∈ LinearMap.ker (T - c • LinearMap.id)) := by
  refine ⟨fun T hT => ⟨ker_invariant hT, range_invariant hT, fun bij => ?_⟩,
    fun T hT c => ⟨sub_scalar hT c, ker_invariant (sub_scalar hT c)⟩⟩
  let e := LinearEquiv.ofBijective T bij
  have left : e.symm.toLinearMap ∘ₗ T = LinearMap.id := LinearMap.ext fun v => e.symm_apply_apply v
  have right : T ∘ₗ e.symm.toLinearMap = LinearMap.id := LinearMap.ext fun w => e.apply_symm_apply w
  refine ⟨e.symm, left, right, fun g => ?_⟩
  -- `T⁻¹σ(g) = T⁻¹σ(g)TT⁻¹ = T⁻¹Tρ(g)T⁻¹ = ρ(g)T⁻¹`
  calc e.symm.toLinearMap ∘ₗ σ g = e.symm.toLinearMap ∘ₗ (σ g ∘ₗ T) ∘ₗ e.symm.toLinearMap := by
        rw [LinearMap.comp_assoc, right, LinearMap.comp_id]
    _ = (e.symm.toLinearMap ∘ₗ T) ∘ₗ ρ g ∘ₗ e.symm.toLinearMap := by
        rw [← hT]; simp only [LinearMap.comp_assoc]
    _ = ρ g ∘ₗ e.symm.toLinearMap := by rw [left, LinearMap.id_comp]

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.KernelImage
