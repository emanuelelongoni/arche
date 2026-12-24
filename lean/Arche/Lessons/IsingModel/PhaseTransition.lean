import Arche.Lessons.IsingModel.Magnetisation
import Arche.Lessons.IsingModel.Peierls

/-!
`prob.ising.phase-transition.proof`. Step 1 is the file Monotone.lean and step 2 the file
Magnetisation.lean; here is step 3 and the whole statement.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.PhaseTransition
open Finset Filter Topology Magnetisation Arche.Lessons.IsingModel.Monotone

/-- The inverse temperatures without spontaneous magnetisation in the plane. -/
def vanishing : Set ℝ := {β | 0 ≤ β ∧ mag 2 β = 0}

/-- The critical value. -/
def critical : ℝ := sSup vanishing

lemma tanh_lt {β : ℝ} (h : 0 < β) : Real.tanh β < β := by
  have mono : StrictMonoOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => ?_
    rw [interior_Ici] at hx
    have d : HasDerivAt (fun x : ℝ => x * Real.cosh x - Real.sinh x)
        (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    rw [d.deriv]
    have := mul_pos hx (Real.sinh_pos_iff.mpr hx)
    linarith
  have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
  simp only [Real.sinh_zero, zero_mul, sub_self] at this
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos β)]
  linarith

/-- For `0 < β ≤ 1/4` there is no magnetisation. -/
lemma low {β : ℝ} (h0 : 0 < β) (h : β ≤ 1 / 4) : mag 2 β = 0 := by
  refine mag_zero (by norm_num) h0.le ?_
  have := tanh_lt h0
  push_cast; linarith

/-- For `β ≥ 1` the magnetisation is at least `9/10`. -/
lemma high {β : ℝ} (h : 1 ≤ β) : 9 / 10 ≤ mag 2 β :=
  ge_of_tendsto' (tendsto_mag 2 (by linarith)) fun n =>
    Peierls.certificate.2.2 (fun _ => -(n : ℤ)) (fun _ => (n : ℤ)) ⟨0, zero_mem 2 n⟩ β h

/-- Step 3. -/
lemma step3 : (1 / 4 ≤ critical ∧ critical ≤ 1) ∧
    (∀ β, 0 ≤ β → β < critical → mag 2 β = 0) ∧ ∀ β, critical < β → 0 < mag 2 β := by
  have quarter : (1 / 4 : ℝ) ∈ vanishing := ⟨by norm_num, low (by norm_num) le_rfl⟩
  have less : ∀ β ∈ vanishing, β < 1 := by
    rintro β ⟨_, h⟩
    by_contra no
    have := high (not_lt.mp no)
    rw [h] at this; norm_num at this
  have bdd : BddAbove vanishing := ⟨1, fun β h => (less β h).le⟩
  have lo : 1 / 4 ≤ critical := le_csSup bdd quarter
  refine ⟨⟨lo, csSup_le ⟨_, quarter⟩ fun β h => (less β h).le⟩, ?_, ?_⟩
  · intro β h0 h
    obtain ⟨β', ⟨_, z⟩, lt⟩ := exists_lt_of_lt_csSup ⟨_, quarter⟩ h
    exact le_antisymm (z ▸ mag_mono 2 h0 lt.le) (mag_nonneg 2 h0)
  · intro β h
    have h0 : 0 ≤ β := by linarith
    refine lt_of_le_of_ne (mag_nonneg 2 h0) fun z => ?_
    exact absurd (le_csSup bdd ⟨h0, z.symm⟩) (not_le.mpr h)

/-- `prob.ising.phase-transition.proof`: (a) monotonicity in the set and in `β`; (b) the limit
over the boxes and its properties; (c) the critical value in the plane. -/
theorem certificate :
    (∀ d : ℕ, 1 ≤ d →
      (∀ β : ℝ, 0 ≤ β → ∀ A Λ : Finset (Fin d → ℤ), A ⊆ Λ →
        (∀ Λ', Λ ⊆ Λ' → avg (bc Λ' β plus) (fun σ => mon σ (inside Λ' A)) ≤
          avg (bc Λ β plus) (fun σ => mon σ (inside Λ A))) ∧
        ∀ β', β ≤ β' → avg (bc Λ β plus) (fun σ => mon σ (inside Λ A)) ≤
          avg (bc Λ β' plus) (fun σ => mon σ (inside Λ A))) ∧
      (∀ β : ℝ, 0 ≤ β →
        Tendsto (fun n => avg (bc (cube d n) β plus) (fun σ => sp (σ ⟨0, zero_mem d n⟩))) atTop
          (𝓝 (mag d β)) ∧
        (0 ≤ mag d β ∧ mag d β ≤ 1) ∧
        (∀ β', β ≤ β' → mag d β ≤ mag d β') ∧
        (2 * d * Real.tanh β < 1 → mag d β = 0))) ∧
    ∃ βc : ℝ, (1 / 4 ≤ βc ∧ βc ≤ 1) ∧ (∀ β, 0 ≤ β → β < βc → mag 2 β = 0) ∧
      ∀ β, βc < β → 0 < mag 2 β :=
  ⟨fun d hd => ⟨fun _ hβ A Λ hA => monotone A Λ hA _ hβ, fun _ hβ =>
    ⟨tendsto_mag d hβ, ⟨mag_nonneg d hβ, mag_le d hβ⟩, fun _ h => mag_mono d hβ h,
      mag_zero hd hβ⟩⟩, critical, step3⟩

end Arche.Lessons.IsingModel.PhaseTransition
