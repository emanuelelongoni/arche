import Arche.Lessons.RootSystems.WeylGroup

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
  Arche.Lessons.RootSystems.WeylGroup
namespace Arche.Lessons.RootSystems.LongestElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E} {v : E} (h : IsRootSystem Φ) (hv : Regular Φ v)

/-- `w` sends all positive roots to negative ones. -/
def Reverses (Φ : Set E) (v : E) (w : E ≃ₗᵢ[ℝ] E) : Prop := ∀ β ∈ pos Φ v, -w β ∈ pos Φ v

include h hv in
/-- The equivalence in Step 1: `w(-x) ∈ C` says that `w⁻¹` reverses the signs. -/
lemma to_C_iff {x : E} (hx : x ∈ C Φ v) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) :
    w (-x) ∈ C Φ v ↔ Reverses Φ v w⁻¹ := by
  have h1 : ∀ α, ⟪w (-x), α⟫ = ⟪x, -w⁻¹ α⟫ := fun α => by
    rw [inner_map_left, inner_neg_left, inner_neg_right]
  constructor
  · intro h2 β hβ
    have h3 := inner_pos_of_C h hv h2 hβ
    rw [h1] at h3
    exact pos_of_C h hv hx (h.neg_mem (h.weyl_mem (inv_mem hw) hβ.1)) h3
  · intro h2 α hα
    rw [h1]
    exact inner_pos_of_C h hv hx (h2 α hα.1)

include h in
/-- The inverse of an element that reverses the signs does the same, by counting. -/
lemma reverses_inv {w : E ≃ₗᵢ[ℝ] E} (hr : Reverses Φ v w) : Reverses Φ v w⁻¹ := by
  have himg : (fun β => -w β) '' pos Φ v = pos Φ v := by
    apply Set.eq_of_subset_of_ncard_le _ _ (finite_pos h)
    · rintro _ ⟨β, hβ, rfl⟩; exact hr β hβ
    · exact (Set.ncard_image_of_injective _ (neg_injective.comp w.injective)).ge
  intro β hβ
  obtain ⟨γ, hγ, rfl⟩ := himg.symm ▸ hβ
  simpa using hγ

include h hv in
/-- Step 1, part (a): existence and uniqueness. -/
theorem exists_unique_reverses : ∃! w, w ∈ weyl Φ ∧ Reverses Φ v w := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ C Φ v := ⟨v, fun α hα => hα.1.2⟩
  have hreg : Regular Φ (-x) := IsRootSystem.regular_neg (regular_of_C h hv hx)
  obtain ⟨w, hw, h1⟩ := exists_to_C h hv hreg
  refine ⟨w⁻¹, ⟨inv_mem hw, (to_C_iff h hv hx hw).1 h1⟩, ?_⟩
  rintro w' ⟨hw', h2⟩
  have h3 : w'⁻¹ (-x) ∈ C Φ v := (to_C_iff h hv hx (inv_mem hw')).2 (by rwa [inv_inv])
  rw [← unique_to_C h hv hw (inv_mem hw') h1 h3, inv_inv]

/-- The longest element `w₀`. -/
def w0 : E ≃ₗᵢ[ℝ] E := (exists_unique_reverses h hv).choose
lemma w0_mem : w0 h hv ∈ weyl Φ := (exists_unique_reverses h hv).choose_spec.1.1
lemma w0_reverses : Reverses Φ v (w0 h hv) := (exists_unique_reverses h hv).choose_spec.1.2
lemma eq_w0 {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) (hr : Reverses Φ v w) : w = w0 h hv :=
  (exists_unique_reverses h hv).choose_spec.2 w ⟨hw, hr⟩

/-- Step 1: `w₀² = e`. -/
theorem w0_mul_self : w0 h hv * w0 h hv = 1 := by
  have := eq_w0 h hv (inv_mem (w0_mem h hv)) (reverses_inv h (w0_reverses h hv))
  nth_rw 1 [← this]; simp
lemma w0_w0 (x : E) : w0 h hv (w0 h hv x) = x := by
  rw [← mul_app, w0_mul_self]; rfl

/-- Step 2: `-w₀` maps simple roots to simple roots, since it respects sums. -/
lemma neg_w0_simple {α : E} (hα : α ∈ simple Φ v) : -w0 h hv α ∈ simple Φ v := by
  refine ⟨w0_reverses h hv α hα.1, ?_⟩
  rintro ⟨β, hβ, γ, hγ, h1⟩
  refine hα.2 ⟨_, w0_reverses h hv β hβ, _, w0_reverses h hv γ hγ, ?_⟩
  rw [← neg_add, ← map_add, ← h1, map_neg, w0_w0, neg_neg]

/-- The permutation `σ(α) = -w₀ α` of the simple roots. -/
def sigma : Equiv.Perm (simple Φ v) :=
  Function.Involutive.toPerm (fun α => ⟨-w0 h hv α, neg_w0_simple h hv α.2⟩)
    fun α => Subtype.ext (by simp [w0_w0])
lemma sigma_apply (α : simple Φ v) : (sigma h hv α : E) = -w0 h hv α := rfl

lemma n_sigma (α β : simple Φ v) :
    n (sigma h hv α : E) (sigma h hv β : E) = n (α : E) (β : E) := by
  rw [sigma_apply, sigma_apply, n_neg, n_neg_right, n_map, neg_neg]

/-- The map `-id`. -/
abbrev negOne : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ

/-- Step 3, part (c). -/
theorem neg_mem_iff : (negOne : E ≃ₗᵢ[ℝ] E) ∈ weyl Φ ↔ sigma h hv = 1 := by
  constructor
  · intro h1
    have h2 := eq_w0 h hv h1 (fun β hβ => by simpa using hβ)
    ext α
    rw [sigma_apply, ← h2]; simp
  · intro h1
    have h2 : (w0 h hv).toLinearEquiv.toLinearMap = (negOne : E ≃ₗᵢ[ℝ] E).toLinearEquiv := by
      apply (basis h hv).ext
      intro α
      have := sigma_apply h hv α
      rw [h1] at this
      simp only [Equiv.Perm.coe_one, id_eq] at this
      rw [basis_apply]
      change w0 h hv (α : E) = -(α : E)
      exact neg_eq_iff_eq_neg.1 this.symm
    have h3 : w0 h hv = negOne := by
      ext x; exact LinearMap.congr_fun h2 x
    rw [← h3]; exact w0_mem h hv

/-- Certifies grp.root-systems.longest.proof: (a), (b), (c). -/
theorem longest (h : IsRootSystem Φ) (hv : Regular Φ v) :
    ∃ w₀ ∈ weyl Φ, (∀ β ∈ pos Φ v, -w₀ β ∈ pos Φ v) ∧
      (∀ w ∈ weyl Φ, (∀ β ∈ pos Φ v, -w β ∈ pos Φ v) → w = w₀) ∧ w₀ * w₀ = 1 ∧
      ∃ σ : Equiv.Perm (simple Φ v), (∀ α, (σ α : E) = -w₀ α) ∧
        (∀ α β, n (σ α : E) (σ β : E) = n (α : E) (β : E)) ∧ σ * σ = 1 ∧
        ((negOne : E ≃ₗᵢ[ℝ] E) ∈ weyl Φ ↔ σ = 1) :=
  ⟨w0 h hv, w0_mem h hv, w0_reverses h hv, fun _ hw hr => eq_w0 h hv hw hr, w0_mul_self h hv,
    sigma h hv, sigma_apply h hv, n_sigma h hv,
    by ext α; simp [sigma_apply, w0_w0], neg_mem_iff h hv⟩

end Arche.Lessons.RootSystems.LongestElement
