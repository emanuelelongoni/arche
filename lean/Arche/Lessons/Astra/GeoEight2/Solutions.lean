import Arche.Lessons.Astra.GeoEight2.Plus
import Arche.Lessons.Astra.GeoEight2.Minus

namespace Arche.Lessons.Astra.GeoEight2.Solutions
open Shared Complex Set
open scoped Real
noncomputable section

/-- Recover nonvanishing on the disk from nonvanishing in the half-plane
and the displayed constant terms of the three series. -/
lemma extend {U V W : ℂ → ℂ} (nz : ∀ z ∈ H, U z ≠ 0 ∧ V z ≠ 0 ∧ W z ≠ 0)
    {u v w : ℂ → ℂ}
    (hs : ∀ z ∈ H, U z = p z * Minus.A u (p z) ∧
      V z = Minus.B v (p z) ∧ W z = Minus.D w (p z)) :
    ∀ x ∈ disk, Minus.A u x ≠ 0 ∧ Minus.B v x ≠ 0 ∧ Minus.D w x ≠ 0 := by
  intro x hx
  by_cases he : x = 0
  · norm_num [he, Minus.A, Minus.B, Minus.D]
  let z := Complex.log x / (π*I)
  have hz : z ∈ H := by
    have hl := Real.log_neg (norm_pos_iff.mpr he) (by simpa [disk] using hx)
    change 0 < z.im
    rw [show z = (Complex.log x / π) / I by rw [← div_mul_eq_div_div], div_I]
    simp only [neg_im, mul_I_im, div_ofReal_re, log_re]
    linarith [div_neg_of_neg_of_pos hl Real.pi_pos]
  have eq : p z = x := by
    have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [p, show (π:ℂ)*I*z = Complex.log x by unfold z; field_simp, Complex.exp_log he]
  obtain ⟨a,b,c⟩ := hs z hz
  have nn := nz z hz
  rw [a,b,c,eq] at nn
  exact ⟨right_ne_zero_of_mul nn.1, nn.2⟩

theorem certificate {E₂ E₄ E₆ D U V W : ℂ → ℂ} (hp : Plus.Data E₂ E₄ E₆ D)
    (du : DifferentiableOn ℂ U H) (dv : DifferentiableOn ℂ V H) (dw : DifferentiableOn ℂ W H)
    (nz : ∀ z ∈ H, U z ≠ 0 ∧ V z ≠ 0 ∧ W z ≠ 0)
    (rel : ∀ z ∈ H, V z = U z + W z)
    (shift : ∀ z ∈ H, U (z+1) = -U z ∧ V (z+1) = W z ∧ W (z+1) = V z)
    (inv : ∀ z ∈ H, U (-1/z) = -z^2 * W z ∧ V (-1/z) = -z^2 * V z ∧ W (-1/z) = -z^2 * U z)
    (series : ∃ u v w : ℂ → ℂ, ContinuousOn u disk ∧ ContinuousOn v disk ∧
      ContinuousOn w disk ∧ ∀ z ∈ H, U z = p z * Minus.A u (p z) ∧
        V z = Minus.B v (p z) ∧ W z = Minus.D w (p z)) :
    Conditions 1 (phi E₂ E₄ E₆ D) ∧ Conditions (-1) (psi U V W) ∧
    (∀ z ∈ H, T (-1) (psi U V W) z = 128*((V z + W z)/U z^2 + (W z-U z)/V z^2)) ∧
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖PlusError (phi E₂ E₄ E₆ D) t‖ ≤ C * Real.exp (-π*t) ∧
      ‖MinusError (psi U V W) t‖ ≤ C * Real.exp (-π*t) := by
  obtain ⟨u,v,w,a,b,c,e⟩ := series
  obtain ⟨pos, A, hA⟩ := Plus.plus hp
  have hm : Minus.Data U V W :=
    ⟨du,dv,dw,nz,rel,shift,inv,⟨u,v,w,a,b,c,extend nz e,e⟩⟩
  obtain ⟨neg,form,B,hB⟩ := Minus.minus hm
  exact ⟨pos, neg, form, max A B, fun t ht =>
    ⟨(hA t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
     (hB t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩

end
end Arche.Lessons.Astra.GeoEight2.Solutions

