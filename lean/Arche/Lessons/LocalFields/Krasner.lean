import Arche.Lessons.LocalFields.ExtensionClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Krasner's lemma

Certificate for `nt.local-fields.krasner.proof`. The conjugates of `α` over `K` are the roots of its
minimal polynomial over `K`. Mathlib's own version of the lemma is not used.
-/

namespace Arche.Lessons.LocalFields.Krasner

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-! ### The field `L = K(β)(α₁, …, αₙ)` -/

/-- The field `L`, generated over `K(β)` by the conjugates of `α` over `K`. -/
noncomputable def conjField (K : Type*) [Field K] [Algebra K Ω] (α β : Ω) : IntermediateField K⟮β⟯ Ω :=
  adjoin K⟮β⟯ (((minpoly K α).map (algebraMap K K⟮β⟯)).rootSet Ω)

theorem mem_rootSet_iff {α : Ω} (hα : IsIntegral K α) (β x : Ω) :
    x ∈ ((minpoly K α).map (algebraMap K K⟮β⟯)).rootSet Ω ↔ aeval x (minpoly K α) = 0 := by
  rw [mem_rootSet_of_ne ((minpoly.monic hα).map _).ne_zero, aeval_map_algebraMap]

theorem isSplittingField [IsAlgClosed Ω] (α β : Ω) :
    ((minpoly K α).map (algebraMap K K⟮β⟯)).IsSplittingField K⟮β⟯ (conjField K α β) :=
  adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- `L / K(β)` is Galois, as the splitting field of a separable polynomial. -/
theorem isGalois_conjField [IsAlgClosed Ω] {α : Ω} (hα : IsSeparable K α) (β : Ω) :
    IsGalois K⟮β⟯ (conjField K α β) := by
  have := isSplittingField (K := K) α β
  exact IsGalois.of_separable_splitting_field
    (p := (minpoly K α).map (algebraMap K K⟮β⟯)) (Separable.map hα)

theorem self_mem {α : Ω} (hα : IsIntegral K α) (β : Ω) : α ∈ conjField K α β :=
  subset_adjoin _ _ ((mem_rootSet_iff hα β α).2 (minpoly.aeval K α))

/-! ### Step 1: an automorphism over `K(β)` fixes `α` -/

/-- An automorphism `σ` of a finite extension `L ⊆ Ω` does not change the values. -/
theorem closureVal_aut [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {L : Type*} [Field L]
    [Algebra K L] [FiniteDimensional K L] (φ : L →ₐ[K] Ω) (σ : L ≃ₐ[K] L) (x : L) :
    closureVal Ω hv (φ (σ x)) = closureVal Ω hv (φ x) := by
  rw [closureVal_algHom, closureVal_algHom, extVal_algEquiv]

theorem fixes [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {α β : Ω}
    (h : ∀ α' : Ω, aeval α' (minpoly K α) = 0 → α' ≠ α →
      closureVal Ω hv (α' - α) < closureVal Ω hv (β - α))
    (a : conjField K α β) (ha : (a : Ω) = α)
    (σ : conjField K α β ≃ₐ[K⟮β⟯] conjField K α β) : σ a = a := by
  have := finite_adjoin (K := K) Ω β
  have := isSplittingField (K := K) α β
  have : FiniteDimensional K⟮β⟯ (conjField K α β) :=
    IsSplittingField.finiteDimensional _ ((minpoly K α).map (algebraMap K K⟮β⟯))
  have : FiniteDimensional K (conjField K α β) := FiniteDimensional.trans K K⟮β⟯ _
  let φ : conjField K α β →ₐ[K] Ω := (conjField K α β).val.restrictScalars K
  let b : conjField K α β := algebraMap K⟮β⟯ _ (AdjoinSimple.gen K β)
  have hσb : σ b = b := σ.commutes _
  -- `w(σ α - β) = w(σ (α - β)) = w(α - β)`
  have h1 : closureVal Ω hv ((σ a : Ω) - β) = closureVal Ω hv (α - β) := by
    have h2 := closureVal_aut hv φ (σ.restrictScalars K) (a - b)
    have e1 : φ (σ.restrictScalars K (a - b)) = (σ a : Ω) - β := by
      change ((σ (a - b) : conjField K α β) : Ω) = _
      rw [map_sub, hσb]; rfl
    have e2 : φ (a - b) = α - β := congrArg (· - β) ha
    rwa [e1, e2] at h2
  have h3 : closureVal Ω hv (β - α) ≤ closureVal Ω hv ((σ a : Ω) - α) := by
    have h4 := (closureVal Ω hv).map_add ((σ a : Ω) - β) (β - α)
    rwa [h1, (closureVal Ω hv).map_sub_swap α β, min_self, sub_add_sub_cancel] at h4
  -- `σ α` is one of the conjugates
  have h5 : aeval (σ a : Ω) (minpoly K α) = 0 := by
    have h6 : aeval a (minpoly K α) = 0 := by
      refine φ.injective ((aeval_algHom_apply φ a _).symm.trans ?_)
      rw [map_zero, show φ a = α from ha, minpoly.aeval]
    have h7 := aeval_algHom_apply (σ.restrictScalars K).toAlgHom a (minpoly K α)
    rw [h6, map_zero] at h7
    have h8 := aeval_algHom_apply φ (σ a) (minpoly K α)
    rw [show aeval (σ a) (minpoly K α) = 0 from h7, map_zero] at h8
    exact h8
  by_contra hne
  exact absurd (h _ h5 fun h8 => hne (Subtype.ext (h8.trans ha.symm))) (not_lt.2 h3)

/-! ### Step 2 and the statement -/

/-- **Krasner's lemma** (`nt.local-fields.krasner.proof`). Here `w = closureVal Ω hv` is the valuation
of the algebraic closure `Ω` that extends `v`, and the conjugates of `α` are the roots of its minimal
polynomial over `K`. -/
theorem krasner (hv : IsLocalField v) (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] {α β : Ω} (hα : IsSeparable K α)
    (h : ∀ α' : Ω, aeval α' (minpoly K α) = 0 → α' ≠ α →
      closureVal Ω hv (α' - α) < closureVal Ω hv (β - α)) :
    K⟮α⟯ ≤ K⟮β⟯ := by
  have := isSplittingField (K := K) α β
  have : FiniteDimensional K⟮β⟯ (conjField K α β) :=
    IsSplittingField.finiteDimensional _ ((minpoly K α).map (algebraMap K K⟮β⟯))
  have := isGalois_conjField hα β
  let a : conjField K α β := ⟨α, self_mem (Algebra.IsIntegral.isIntegral α) β⟩
  -- `α` is in the fixed field, which is `K(β)`
  have h1 : a ∈ (⊥ : IntermediateField K⟮β⟯ (conjField K α β)) :=
    (IsGalois.mem_bot_iff_fixed a).2 (fixes hv h a rfl)
  obtain ⟨y, hy⟩ := mem_bot.1 h1
  have h2 : (y : Ω) = α := congrArg (Subtype.val : conjField K α β → Ω) hy
  exact adjoin_simple_le_iff.2 (h2 ▸ y.2)

/-- The closing remark of the statement: rational numbers come as close to `√2` as we like, although
`√2` is not rational. -/
theorem no_real_analogue : (∀ ε : ℝ, 0 < ε → ∃ r : ℚ, |(r : ℝ) - √2| < ε) ∧ ∀ r : ℚ, (r : ℝ) ≠ √2 :=
  ⟨fun ε hε => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show √2 < √2 + ε by linarith)
    exact ⟨r, abs_lt.2 ⟨by linarith, by linarith⟩⟩, fun r h => irrational_sqrt_two ⟨r, h⟩⟩

end Arche.Lessons.LocalFields.Krasner
