import Arche.Lessons.Crystals.FewSymmetries

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Mirrors

open Arche.Lessons.Crystals
open Bieberbach PlaneGroups FewSymmetries

local notation "I" => Complex.I
local notation "conj" => starRingEnd ℂ

noncomputable section

def glide : Motion := tr (1 / 2) * mot σ₀

def generated (p q : ℂ) : Subgroup Motion :=
  Subgroup.closure {tr p, tr q, glide}

/-- An orientation-reversing motion with a fixed point is a reflection. -/
def hasMirror (Γ : Subgroup Motion) : Prop :=
  ∃ γ ∈ Γ, dt (lin γ) = -1 ∧ ∃ z, γ z = z

private theorem lin_glide : lin glide = σ₀ := by simp [glide]

private theorem model_eq (p q : ℂ) (θ : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (invariant : ∀ v, lin glide (lc p q v) = lc p q (θ v)) :
    Grp (lc p q) glide θ invariant = generated p q := by
  apply le_antisymm
  · apply Grp_le
    · have h : tr p ∈ generated p q := Subgroup.subset_closure (by simp)
      simpa [lc_apply] using h
    · have h : tr q ∈ generated p q := Subgroup.subset_closure (by simp)
      simpa [lc_apply] using h
    · exact Subgroup.subset_closure (by simp)
  · rw [generated, Subgroup.closure_le]
    rintro γ (rfl | rfl | rfl)
    · simpa [lc_apply] using tr_mem (h := invariant) (1, 0)
    · simpa [lc_apply] using tr_mem (h := invariant) (0, 1)
    · exact g_mem

private theorem after_glide (d z : ℂ) : (tr d * glide) z = d + (1 / 2 + conj z) := by
  rfl

private theorem single_reflection_criterion (p q : ℂ) (θ : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (invariant : ∀ v, lin glide (lc p q v) = lc p q (θ v)) (e : ℤ × ℤ)
    (square : glide ^ 2 = tr (lc p q e)) :
    hasMirror (generated p q) ↔ ∃ v, (lc p q v).re = -1 / 2 := by
  rw [← model_eq p q θ invariant]
  constructor
  · rintro ⟨γ, hγ, direction, z, fixed⟩
    obtain ⟨v, j, hj, rfl⟩ := reduce (h := invariant) two_pos square hγ
    interval_cases j
    · have dOne : dt (1 : ℂ ≃ₗᵢ[ℝ] ℂ) = 1 := by
        change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1
        simp
      rw [pow_zero, mul_one, lin_tr, dOne] at direction
      norm_num at direction
    · rw [pow_one, after_glide] at fixed
      have re := congrArg Complex.re fixed
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.conj_re] at re
      exact ⟨v, by linarith⟩
  · rintro ⟨v, hv⟩
    let d := lc p q v
    refine ⟨tr d * glide, mem_Grp.2 ⟨v, 1, by simp [d]⟩, ?_, ⟨0, d.im / 2⟩, ?_⟩
    · rw [map_mul, lin_tr, one_mul, lin_glide, dt_σ₀]
    · rw [after_glide]
      apply Complex.ext
      · norm_num [d, hv]
      · simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.conj_im]
        linarith

private theorem diag_action (a b : ℝ) (v : ℤ × ℤ) :
    lin glide (lc a (b * I) v) = lc a (b * I) (diag v) := by
  rw [lin_glide, σ₀_apply, lc_apply, lc_apply, diag_apply]
  simp

private theorem square_normal : glide ^ 2 = tr 1 := by
  simpa [glide, lc_apply] using pg_sq

theorem whichHasAMirror :
    ¬ hasMirror (generated 1 I) ∧
    hasMirror (generated (1 / 2) I) ∧
    hasMirror (generated (1 / 2 + 1 / 2 * I) (1 / 2 - 1 / 2 * I)) ∧
    ¬ hasMirror (generated 1 (5 * I)) := by
  have act1 : ∀ v, lin glide (lc 1 I v) = lc 1 I (diag v) := by
    intro v
    simpa using diag_action 1 1 v
  have act2 : ∀ v, lin glide (lc (1 / 2) I v) = lc (1 / 2) I (diag v) := by
    intro v
    simpa using diag_action (1 / 2) 1 v
  have act3 : ∀ v, lin glide (lc (1 / 2 + 1 / 2 * I) (1 / 2 - 1 / 2 * I) v) =
      lc (1 / 2 + 1 / 2 * I) (1 / 2 - 1 / 2 * I) (swap v) := by
    intro v
    rw [lin_glide]
    exact act_swap v
  have act4 : ∀ v, lin glide (lc 1 (5 * I) v) = lc 1 (5 * I) (diag v) := by
    intro v
    simpa using diag_action 1 5 v
  have sq1 : glide ^ 2 = tr (lc 1 I (1, 0)) := by simpa [lc_apply] using square_normal
  have sq2 : glide ^ 2 = tr (lc (1 / 2) I (2, 0)) := by
    convert square_normal using 2
    norm_num [lc_apply]
  have sq3 : glide ^ 2 = tr (lc (1 / 2 + 1 / 2 * I) (1 / 2 - 1 / 2 * I) (1, 1)) := by
    convert square_normal using 2
    simp [lc_apply]
    ring
  have sq4 : glide ^ 2 = tr (lc 1 (5 * I) (1, 0)) := by simpa [lc_apply] using square_normal
  rw [single_reflection_criterion _ _ _ act1 _ sq1, single_reflection_criterion _ _ _ act2 _ sq2,
    single_reflection_criterion _ _ _ act3 _ sq3, single_reflection_criterion _ _ _ act4 _ sq4]
  refine ⟨?_, ⟨(-1, 0), by norm_num [lc_re]⟩, ⟨(0, -1), by norm_num [lc_re, Complex.mul_re]⟩, ?_⟩
  · rintro ⟨⟨k, l⟩, hk⟩
    norm_num [lc_re] at hk
    have e : (2 * k : ℤ) = -1 := by exact_mod_cast (show 2 * (k : ℝ) = -1 by linarith)
    omega
  · rintro ⟨⟨k, l⟩, hk⟩
    norm_num [lc_re, Complex.mul_re] at hk
    have e : (2 * k : ℤ) = -1 := by exact_mod_cast (show 2 * (k : ℝ) = -1 by linarith)
    omega

end

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Mirrors
