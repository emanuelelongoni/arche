import Arche.Lessons.HardySpaces.Blaschke
import Arche.Lessons.Conformal.Star

/-!
# Roots of functions in Hardy spaces

After division by the Blaschke product of its zeros a function in `H^p` has a holomorphic
logarithm. This is used by `Nehari.lean` (`p = 1`) and by `Carleson.lean` (every `p`).
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Roots
noncomputable section

lemma hnorm_exp {p : ℝ} (hp : 0 < p) {l : ℂ → ℂ} (dl : DifferentiableOn ℂ l D) :
    hnorm 2 (fun z => exp (p / 2 * l z)) ^ (2 : ℝ) =
      hnorm (ENNReal.ofReal p) (fun z => exp (l z)) ^ p := by
  have a := hnorm_rpow (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (f := fun z => exp (p / 2 * l z)) (dl.const_mul _).cexp.continuousOn
  have b := hnorm_rpow (p := ENNReal.ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top
    (f := fun z => exp (l z)) dl.cexp.continuousOn
  rw [ENNReal.toReal_ofNat] at a
  rw [ENNReal.toReal_ofReal hp.le] at b
  rw [a, b]
  refine iSup_congr fun r => iSup_congr fun _ => lintegral_congr fun ζ => ?_
  simp only [dil]
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, Real.rpow_two, ← Means.exp_half]

/-- `f = B exp l` with `|B| ≤ 1`, and `exp (p l / 2)` lies in `H²` with the square of the norm
equal to `‖f‖_p^p`. -/
lemma root {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : MemH (ENNReal.ofReal p) f)
    (nz : ∃ z ∈ D, f z ≠ 0) :
    ∃ B l : ℂ → ℂ, DifferentiableOn ℂ B D ∧ DifferentiableOn ℂ l D ∧ (∀ z ∈ D, ‖B z‖ ≤ 1) ∧
      (∀ z ∈ D, f z = B z * exp (l z)) ∧ MemH 2 (fun z => exp (p / 2 * l z)) ∧
      hnorm 2 (fun z => exp (p / 2 * l z)) ^ (2 : ℝ) = hnorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨⟨ι, a, L⟩, all⟩ := Blaschke.blaschke.{0, 0}.2 (ENNReal.ofReal p) (by simpa using hp) f hf nz
  obtain ⟨hs, q, hq, q0, eq, nq⟩ := all ι a L
  obtain ⟨-, dB, B1, -⟩ := Blaschke.blaschke.{0, 0}.1 ι a L.1 hs
  obtain ⟨l, _, dl, -, hl⟩ := (Conformal.Star.star openD (c := 0) (by simp [D])
    ((convex_ball (0 : ℂ) 1).starConvex (by simp)) hq.1).2 q0
  have same : hnorm (ENNReal.ofReal p) (fun z => exp (l z)) = hnorm (ENNReal.ofReal p) q := by
    refine iSup_congr fun r => iSup_congr fun hr => ?_
    congr 1
    ext ζ; exact (hl _ (rcirc hr ζ)).1.symm
  have N := hnorm_exp hp dl
  rw [same, nq] at N
  refine ⟨BlaschkeProduct.B a, l, dB, dl, B1, fun z hz => by rw [eq z hz, (hl z hz).1], ⟨(dl.const_mul _).cexp, ?_⟩, N⟩
  have : hnorm 2 (fun z => exp (p / 2 * l z)) ^ (2 : ℝ) < ∞ :=
    N ▸ ENNReal.rpow_lt_top_of_nonneg hp.le hf.2.ne
  exact (ENNReal.rpow_lt_top_iff_of_pos two_pos).mp this

end
end Arche.Lessons.HardySpaces.Roots
