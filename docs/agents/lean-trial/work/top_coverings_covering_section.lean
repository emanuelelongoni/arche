import Mathlib

namespace Trial

open scoped unitInterval
open Bundle Topology AddCircle

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The additive circle of length `1`, standing for the usual circle. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- Angle doubling, the covering `z ↦ z²` in additive coordinates. -/
def doubling : Circ → Circ := (2 • ·)

lemma doubling_isAddQuotientCovering :
    IsAddQuotientCoveringMap doubling (nsmulAddMonoidHom (α := Circ) 2).ker :=
  isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2

lemma doubling_covering : IsCoveringMap doubling :=
  doubling_isAddQuotientCovering.isCoveringMap

lemma doubling_surjective : Function.Surjective doubling :=
  doubling_isAddQuotientCovering.surjective

lemma doubling_continuous : Continuous doubling :=
  doubling_covering.continuous

/-- Line 0: every point of the base of a covering lies in an evenly covered open set. -/
lemma line0 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsEvenlyCovered p x (p ⁻¹' {x}) :=
    ⟨(hp x).2.choose, (hp x).2.choose_spec.2.1, (hp x).2.choose_spec.1, hp x⟩

/-- Line 1: over an evenly covered neighbourhood there is a continuous local section
(the inverse of `p` on a sheet). -/
lemma line1 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ s : X → E, ContinuousOn s U ∧ ∀ y ∈ U, p (s y) = y := by
  obtain ⟨e0, rfl⟩ := hsurj x
  have : Nonempty (p ⁻¹' {p e0}) := ⟨⟨e0, rfl⟩⟩
  let t := (hp (p e0)).toTrivialization
  have hx : p e0 ∈ t.baseSet := (hp (p e0)).mem_toTrivialization_baseSet
  refine ⟨t.baseSet, t.open_baseSet, hx,
    fun y => t.toPartialEquiv.symm (y, (t e0).2), ?_, ?_⟩
  · exact t.continuousOn_invFun.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => t.mem_target.2 hy
  · intro y hy
    exact t.proj_symm_apply' hy

lemma half_ne_zero : ((2⁻¹ : ℝ) : Circ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (coe_eq_zero_iff (p := (1 : ℝ))).1 h
  have hn' : (n : ℝ) = 2⁻¹ := by simpa [zsmul_eq_mul] using hn
  have : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℝ) = 1 := by rw [hn']; norm_num
    exact_mod_cast this
  have : Even (1 : ℤ) := ⟨n, by rw [← this, two_mul]⟩
  exact Int.not_even_one this

/-- The generating loop on the circle, winding once. -/
def once : Path (0 : Circ) 0 := zsmulLoop (1 : ℝ) 0 1

lemma winding_once : windingNumber (.of (.mk once)) = 1 :=
  windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1

/-- Lifting the generating loop through doubling starts on one sheet and ends on the other:
the square root comes back with the other sign. -/
lemma lift_once_changes_sheet :
    ∃ Γ : C(I, Circ), doubling ∘ Γ = once ∧ Γ 0 = 0 ∧ Γ 1 = (2⁻¹ : ℝ) := by
  let Γ : C(I, Circ) := ⟨fun t => (((t : ℝ) / (2 : ℝ) : ℝ) : Circ), by fun_prop⟩
  refine ⟨Γ, ?_, by simp [Γ], by simp [Γ]⟩
  ext t
  simp [doubling, Γ, once, zsmulLoop, ← coe_nsmul (p := (1 : ℝ)), nsmul_eq_mul]
  norm_cast
  ring

/-- There is no continuous global section of doubling. -/
lemma no_continuous_section :
    ¬ ∃ s : Circ → Circ, Continuous s ∧ ∀ x, doubling (s x) = x := by
  rintro ⟨s, hs, hsec⟩
  let γ : Path (0 : Circ) 0 := once
  let sγ : C(I, Circ) := ⟨fun t => s (γ t), hs.comp γ.continuous⟩
  have cov : IsCoveringMap ((↑) : ℝ → Circ) := isCoveringMap_coe (1 : ℝ)
  let e0 : ℝ := (equivIco (1 : ℝ) 0 (s 0) : ℝ)
  have he0 : (e0 : Circ) = s 0 := coe_equivIco
  have hsγ0 : sγ 0 = (e0 : Circ) := by
    change s (γ 0) = (e0 : Circ)
    rw [γ.source, he0]
  obtain ⟨F, hF, hF0⟩ := cov.exists_path_lifts sγ e0 hsγ0
  have hF1 : (F 1 : Circ) = s 0 := by
    have : (F 1 : Circ) = sγ 1 := congr_fun hF 1
    simpa [sγ, γ.target] using this
  have hF0' : (F 0 : Circ) = s 0 := by
    have : (F 0 : Circ) = sγ 0 := congr_fun hF 0
    simpa [sγ, γ.source] using this
  have hsub : (F 1 - F 0 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    (QuotientAddGroup.eq_iff_sub_mem (x := F 1) (y := F 0)).1 (by
      change (F 1 : Circ) = (F 0 : Circ)
      exact hF1.trans hF0'.symm)
  obtain ⟨n, hn⟩ := (AddSubgroup.mem_zmultiples_iff).1 hsub
  have hliftγ : ((fun t : I => ((2 : ℝ) * F t : ℝ)) : I → Circ) = γ := by
    funext t
    have hFt : (F t : Circ) = sγ t := congr_fun hF t
    have hcoe : (↑((2 : ℝ) * F t) : Circ) = 2 • (F t : Circ) := by
      have h : (2 : ℝ) * F t = (2 : ℕ) • F t := by
        rw [nsmul_eq_mul]; norm_cast
      rw [h]
      exact coe_nsmul (p := (1 : ℝ))
    calc
      (↑((2 : ℝ) * F t) : Circ) = 2 • (F t : Circ) := hcoe
      _ = 2 • sγ t := by rw [hFt]
      _ = 2 • s (γ t) := rfl
      _ = γ t := hsec _
  have hw : (windingNumber (.of (.mk γ)) : ℝ) =
      ((2 : ℝ) * F 1 - (2 : ℝ) * F 0) / 1 :=
    windingNumber_eq_div γ ⟨fun t => (2 : ℝ) * F t, by fun_prop⟩ hliftγ
  have hw1 : windingNumber (.of (.mk γ)) = 1 := winding_once
  have hmul : (1 : ℝ) = 2 * (n : ℝ) := by
    have : (1 : ℝ) = (2 : ℝ) * F 1 - (2 : ℝ) * F 0 := by
      simpa [hw1, div_one] using hw
    have : (1 : ℝ) = (2 : ℝ) * (F 1 - F 0) := by
      linarith
    rw [this, ← hn, zsmul_eq_mul, mul_one]
  have : Even (1 : ℤ) := ⟨n, by
    have : (1 : ℤ) = n + n := by
      have : (1 : ℝ) = (n : ℝ) + n := by linarith
      exact_mod_cast this
    exact this⟩
  exact Int.not_even_one this

/-- Lines 0 and 1 hold for every surjective covering; line 2 does not, because
local sheets of `z ↦ z²` on the circle need not glue (the square root changes sign). -/
theorem main :
    (∀ {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X),
      IsCoveringMap p → Function.Surjective p →
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          IsEvenlyCovered p x (p ⁻¹' {x})) ∧
    (∀ {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X),
      IsCoveringMap p → Function.Surjective p →
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          ∃ s : X → E, ContinuousOn s U ∧ ∀ y ∈ U, p (s y) = y) ∧
    IsCoveringMap doubling ∧
    Function.Surjective doubling ∧
    (∃ Γ : C(I, Circ), doubling ∘ Γ = once ∧ Γ 0 = 0 ∧ Γ 1 = (2⁻¹ : ℝ) ∧
      Γ 1 ≠ Γ 0) ∧
    (¬ ∃ s : Circ → Circ, Continuous s ∧ ∀ x, doubling (s x) = x) := by
  refine ⟨?_, ?_, doubling_covering, doubling_surjective, ?_, no_continuous_section⟩
  · intro E X _ _ p hp hsurj x; exact line0 hp x
  · intro E X _ _ p hp hsurj x; exact line1 hp hsurj x
  · obtain ⟨Γ, hΓ, h0, h1⟩ := lift_once_changes_sheet
    exact ⟨Γ, hΓ, h0, h1, h1.symm ▸ h0.symm ▸ half_ne_zero⟩

end Trial
