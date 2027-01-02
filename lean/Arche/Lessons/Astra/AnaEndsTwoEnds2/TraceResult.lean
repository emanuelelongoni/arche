import Arche.Lessons.Astra.AnaEndsTwoEnds2.Basis
import Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceApply
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceResult
open Set MeasureTheory Shared OneEnd Sturm BasisData
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {P : Coeff} {q w : ℝ → ℝ} {l r : BC} {Λ : ℕ → ℝ} {U V : ℕ → ℝ → ℝ}
open Green TraceApply
lemma expansion (d : Data P q w l r Λ U V) : Parseval P w U := by
  obtain ⟨B,hb⟩ := Basis.complete d
  exact BasisParseval.parseval d.cw d.pw d.cu B hb

theorem certificate (d : Data P q w l r Λ U V) (reg : Regular P q l r)
    {u v y z : ℝ → ℝ} (hl : Fits P q l P.a u v) (hr : Fits P q r P.b y z) :
    TraceApply.Result P w Λ U (kernel P u v y z) ∧
    Data unitRope 0 1 held held freq wave flux ∧ Basel :=
  ⟨TraceApply.trace d reg hl hr (expansion d),ropeData,basel (expansion ropeData)⟩
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceResult
