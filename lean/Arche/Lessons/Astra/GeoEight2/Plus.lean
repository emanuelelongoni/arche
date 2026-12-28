import Arche.Lessons.Astra.GeoEight2.Shared
namespace Arche.Lessons.Astra.GeoEight2.Plus
open Arche.Lessons.Astra.GeoEight2.Shared
open Complex Set
open scoped Real
noncomputable section

/-- The cited series at the cusp with the first coefficients displayed.
The four tails are continuous on the open unit disk. -/
structure Jets (E₂ E₄ E₆ D : ℂ → ℂ) where
  a : ℂ → ℂ
  b : ℂ → ℂ
  c : ℂ → ℂ
  d : ℂ → ℂ
  ca : ContinuousOn a disk
  cb : ContinuousOn b disk
  cc : ContinuousOn c disk
  cd : ContinuousOn d disk
  h₂ : ∀ z ∈ H, E₂ z = 1 - 24*q z + q z^2*a (q z)
  h₄ : ∀ z ∈ H, E₄ z = 1 + 240*q z + q z^2*b (q z)
  h₆ : ∀ z ∈ H, E₆ z = 1 - 504*q z + q z^2*c (q z)
  hd : ∀ z ∈ H, D z = q z * (1 - 24*q z + q z^2*d (q z))

def periodic (f : ℂ → ℂ) := ∀ z ∈ H, f (z+1) = f z

structure Data (E₂ E₄ E₆ D : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ E₂ H ∧ DifferentiableOn ℂ E₄ H ∧
    DifferentiableOn ℂ E₆ H ∧ DifferentiableOn ℂ D H
  per : periodic E₂ ∧ periodic E₄ ∧ periodic E₆ ∧ periodic D
  nz : ∀ z ∈ H, D z ≠ 0
  s₂ : ∀ z ∈ H, E₂ (-1/z) = z^2*E₂ z + 6*z/(π*I)
  s₄ : ∀ z ∈ H, E₄ (-1/z) = z^4*E₄ z
  s₆ : ∀ z ∈ H, E₆ (-1/z) = z^6*E₆ z
  sd : ∀ z ∈ H, D (-1/z) = z^12*D z
  series : Nonempty (Jets E₂ E₄ E₆ D)

variable {E₂ E₄ E₆ D : ℂ → ℂ}
def P (E₂ E₄ E₆ D : ℂ → ℂ) (z : ℂ) := (E₂ z * E₄ z - E₆ z) * E₄ z / D z
def Q (E₄ D : ℂ → ℂ) (z : ℂ) := E₄ z ^ 2 / D z

lemma trans (h : Data E₂ E₄ E₆ D) (z : ℂ) (hz : z ∈ H) :
    T 1 (phi E₂ E₄ E₆ D) z =
      z^2 * phi E₂ E₄ E₆ D z - (12*I/π)*z*P E₂ E₄ E₆ D z - 36/(π:ℂ)^2*Q E₄ D z := by
  have hn : z ≠ 0 := by rintro rfl; simp [H] at hz
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := h.nz z hz
  unfold T phi P Q
  rw [h.s₂ z hz, h.s₄ z hz, h.s₆ z hz, h.sd z hz, div_mul_eq_div_div (6*z) (π:ℂ) I, div_I]
  field_simp
  ring_nf
  simp
  <;> ring

lemma basic (h : Data E₂ E₄ E₆ D) :
    DifferentiableOn ℂ (phi E₂ E₄ E₆ D) H ∧
    (∀ z ∈ H, phi E₂ E₄ E₆ D (z+1) = 1 * phi E₂ E₄ E₆ D z) ∧
    (∀ z ∈ H, T 1 (phi E₂ E₄ E₆ D) (z+1) - 2*T 1 (phi E₂ E₄ E₆ D) z +
      T 1 (phi E₂ E₄ E₆ D) (z-1) = 2*phi E₂ E₄ E₆ D z) := by
  obtain ⟨a,b,c,d⟩ := h.hol
  obtain ⟨u,v,w,y⟩ := h.per
  refine ⟨(((a.mul b).sub c).pow 2).div d h.nz, ?_, ?_⟩
  · intro z hz
    simp only [phi, u z hz, v z hz, w z hz, y z hz, one_mul]
  · intro z hz
    have hm : z - 1 ∈ H := by simpa [H] using hz
    have hp : z + 1 ∈ H := by simpa [H] using hz
    have back (f : ℂ → ℂ) (hf : periodic f) : f (z - 1) = f z :=
      by simpa using (hf _ hm).symm
    rw [trans h _ hp, trans h _ hz, trans h _ hm]
    simp only [phi, P, Q, u z hz, v z hz, w z hz, y z hz,
      back _ u, back _ v, back _ w, back _ y]
    ring

end
end Arche.Lessons.Astra.GeoEight2.Plus

