import Arche.Lessons.Astra.NtOscillation1.Mellin

namespace Arche.Lessons.Astra.NtOscillation1.Bridge

open MeasureTheory Set Filter Complex Landau

theorem bridge {a : ℝ} (ha : a < 1) (K : ℝ) (H : ℂ → ℂ) (U : Set ℂ)
    (ho : IsOpen U) (hu : ∀ x : ℝ, 0 < x → (x:ℂ) ∈ U)
    (hh : DifferentiableOn ℂ H U)
    (he : ∀ z : ℂ, 1-a < z.re →
      H z = -deriv riemannZeta (z+a) / ((z+a)*riemannZeta (z+a)) - 1 / (z+a-1))
    (hb : (∀ᶠ u in atTop, Mellin.err a u ≤ K) ∨ (∀ᶠ u in atTop, -K ≤ Mellin.err a u)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      ∀ z : ℂ, 1-a < z.re → F z = H z := by
  obtain ⟨c,hc,hg⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in atTop, 0 ≤ K + c * Mellin.err a u := by
    rcases hb with h | h
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [h] with u hu
      linarith
    · refine ⟨1, one_ne_zero, ?_⟩
      filter_upwards [h] with u hu
      linarith
  let g := fun u => K + c * Mellin.err a u
  let J := fun z : ℂ => (K:ℂ)/z + (c:ℂ) * H z
  have init (z : ℂ) (hz : 1-a < z.re) :
      IntegrableOn (kernel g z) (Ici 0) ∧ laplace g z = J z := by
    have hn : (-z).re < 0 := by rw [neg_re]; linarith
    obtain ⟨hi,ht⟩ := Mellin.transform hz
    have hx : IntegrableOn (fun u : ℝ => exp (-z*u)) (Ici 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact integrableOn_exp_mul_complex_Ioi hn 0
    have eq : kernel g z = fun u : ℝ => (K:ℂ) * exp (-z*u) + (c:ℂ) * kernel (Mellin.err a) z u := by
      funext u
      simp only [kernel,g,ofReal_add,ofReal_mul,add_mul,mul_assoc]
    unfold laplace J
    rw [eq, integral_add (hx.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi hn,
      ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, he z hz, ← ht]
    exact ⟨(hx.const_mul _).add (hi.const_mul _), by unfold laplace; ring⟩
  let P := {z : ℂ | 0 < z.re}
  have nz : ∀ z ∈ P, z ≠ 0 := by
    rintro _ h rfl
    exact lt_irrefl (0:ℝ) h
  have dk : DifferentiableOn ℂ (fun z : ℂ => (K:ℂ)/z) P :=
    (differentiableOn_const _).div differentiableOn_id nz
  have hJ : DifferentiableOn ℂ J (U ∩ P) :=
    (dk.mono inter_subset_right).add ((differentiableOn_const _).mul (hh.mono inter_subset_left))
  have dl := (Landau.certificate (σ₀ := 0) (σ₁ := 1-a) g hg (fun z hz => (init z hz).1)
    (ho.inter (isOpen_lt continuous_const continuous_re))
    (fun x hx => ⟨hu x hx,hx⟩) hJ (fun x hx => (init x hx).2.symm)).2
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  refine ⟨fun z => (laplace g z - (K:ℂ)/z) / (c:ℂ),
    (dl.sub dk).div (differentiableOn_const _) (fun _ _ => hc'), ?_⟩
  intro z hz
  dsimp only
  rw [(init z hz).2]
  unfold J
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc']

end Arche.Lessons.Astra.NtOscillation1.Bridge
