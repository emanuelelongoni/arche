import Arche.Lessons.Astra.AnaEndsTwoEnds2.Tones
import Arche.Lessons.Astra.AnaEndsTwoEnds2.Green
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisData
open Set MeasureTheory Shared OneEnd Sturm
noncomputable section
structure Data (P : Coeff) (q w : ℝ → ℝ) (l r : BC) (Λ : ℕ → ℝ) (U V : ℕ → ℝ → ℝ) : Prop where
  cq : ContinuousOn q P.I
  cw : ContinuousOn w P.I
  pw : ∀ x ∈ P.I, 0 < w x
  mono : StrictMono Λ
  lim : Tendsto Λ atTop atTop
  all : ∀ L : ℂ, (∃ u v, Eigen P q w l r L u v) ↔ ∃ n, L = ↑(Λ n)
  eig : ∀ n, Eigen P q w l r (Λ n) (cx (U n)) (cx (V n))
  norm : ∀ n, (∫ x in P.a..P.b, w x * U n x ^ 2) = 1

variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}

lemma Data.cu (d : Data P q w l r Λ U V) (n : ℕ) : ContinuousOn (U n) P.I := by
  simpa [cx,Function.comp_def] using Complex.continuous_re.comp_continuousOn (d.eig n).1.1.cu

lemma Data.orth (d : Data P q w l r Λ U V) (i j : ℕ) :
    (∫ x in P.a..P.b, U i x * w x * U j x) = if i = j then 1 else 0 := by
  split
  · next h =>
    subst j
    rw [← d.norm i]
    congr 1
    ext x
    ring
  · next h => exact Sturm.orth d.cw (d.eig i) (d.eig j) (d.mono.injective.ne h)
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisData
