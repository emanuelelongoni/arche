import Arche.Lessons.Manifolds.Submanifolds

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Critical

open Function Arche.Lessons.Manifolds.Submanifolds
open scoped Manifold ContDiff

noncomputable section
abbrev Plane := ℝ × ℝ

def regular (f : Plane → ℝ) (y : ℝ) : Prop :=
  ∀ p, f p = y → Surjective (fderiv ℝ f p)

def cubic (p : Plane) : ℝ := p.1^3 - 3*p.1 + p.2^2

lemma derivative (p v : Plane) :
    fderiv ℝ cubic p v = (3*p.1^2 - 3)*v.1 + 2*p.2*v.2 := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  unfold cubic
  erw [(((a.pow 3).sub (a.const_mul 3)).add (b.pow 2)).fderiv]
  norm_num [nsmul_eq_mul]
  ring

lemma fails (p : Plane) :
    ¬ Surjective (fderiv ℝ cubic p) ↔ (p.1 = 1 ∨ p.1 = -1) ∧ p.2 = 0 := by
  constructor
  · intro h
    have ha : 3*p.1^2 - 3 = 0 := by
      by_contra ne
      apply h
      intro r
      refine ⟨(r / (3*p.1^2 - 3), 0), ?_⟩
      rw [derivative]
      simp [mul_div_cancel₀ _ ne]
    have hb : 2*p.2 = 0 := by
      by_contra ne
      apply h
      intro r
      refine ⟨(0, r / (2*p.2)), ?_⟩
      rw [derivative]
      simp [mul_div_cancel₀ _ ne]
    have he : (p.1 - 1) * (p.1 - (-1)) = 0 := by nlinarith
    exact ⟨by simpa only [mul_eq_zero, sub_eq_zero] using he, by linarith⟩
  · rintro ⟨h,hy⟩ hs
    obtain ⟨v,hv⟩ := hs 1
    rw [derivative, hy] at hv
    rcases h with h | h <;> norm_num [h] at hv

theorem bad_values :
    ContDiff ℝ ∞ cubic ∧
    ∀ y : ℝ, ¬ regular cubic y ↔ y = -2 ∨ y = 2 := by
  refine ⟨by unfold cubic; fun_prop, fun y => ?_⟩
  unfold regular
  constructor
  · intro h
    push Not at h
    obtain ⟨p,rfl,hp⟩ := h
    obtain ⟨h1,h2⟩ := (fails p).mp hp
    rcases h1 with h1 | h1 <;> norm_num [cubic,h1,h2]
  · rintro (rfl | rfl) h
    · exact (fails (1,0)).mpr (by simp) (h (1,0) (by norm_num [cubic]))
    · exact (fails (-1,0)).mpr (by simp) (h (-1,0) (by norm_num [cubic]))

def square (p : Plane) : ℝ := p.2 ^ 2

theorem not_regular :
    ContDiff ℝ ∞ square ∧ ¬ regular square 0 ∧
    square ⁻¹' {0} = {p : Plane | p.2 = 0} ∧
    IsSubmanifold 𝓘(ℝ, Plane) 1 1 (square ⁻¹' {0}) := by
  have line : square ⁻¹' {0} = (Prod.snd : Plane → ℝ) ⁻¹' {0} := by
    ext x
    simp [square]
  refine ⟨by unfold square; fun_prop, ?_, line, ?_⟩
  · unfold regular
    intro h
    obtain ⟨p,hp⟩ := h (0,0) (by simp [square]) 1
    unfold square at hp
    rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,0) : Plane))).pow 2).fderiv] at hp
    norm_num at hp
  · rw [line]
    let a : ℝ ≃L[ℝ] (Fin 1 → ℝ) :=
      .ofFinrankEq (by rw [Module.finrank_fin_fun, Module.finrank_self])
    let A := a.prodCongr a
    let φ : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Coord 1 1) Plane (Coord 1 1) ∞ :=
      { toFun := A
        invFun := A.symm
        source := Set.univ
        target := Set.univ
        map_source' := fun _ _ => trivial
        map_target' := fun _ _ => trivial
        left_inv' := fun p _ => A.symm_apply_apply p
        right_inv' := fun p _ => A.apply_symm_apply p
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := A.contDiff.contMDiff.contMDiffOn
        contMDiffOn_invFun := A.symm.contDiff.contMDiff.contMDiffOn }
    intro p _
    refine ⟨φ, Set.mem_univ p, fun x _ => ?_⟩
    change x.2 = 0 ↔ a x.2 = 0
    rw [map_eq_zero_iff a a.injective]

end

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Critical
