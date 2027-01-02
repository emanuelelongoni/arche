import Arche.Lessons.Astra.AnaEndsTwoEnds2.Forward
import Arche.Lessons.Astra.AnaEndsTwoEnds2.Identity
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd
open Set MeasureTheory Shared
noncomputable section
def cx (u : ℝ → ℝ) : F := fun x => u x
variable {P : Coeff} {q w : ℝ → ℝ} {f u v y z : F} {c : ℝ}
lemma cc (cq : ContinuousOn q P.I) : ContinuousOn (cx q) P.I :=
  Complex.continuous_ofReal.comp_continuousOn cq

lemma realSol (cq : ContinuousOn q P.I) (hc : c ∈ P.I) (A B : ℝ) :
    ∃ u v : ℝ → ℝ, u c = A ∧ v c = B ∧ Sol P (cx q) 0 (cx u) (cx v) ∧
      ∀ x ∈ P.I, HasDerivWithinAt u (v x / P.p x) P.I x ∧
        HasDerivWithinAt v (q x*u x) P.I x := by
  obtain ⟨u,v,e,d,h⟩ := Forward.both P.lt hc (P.cont.inv₀ (fun x hx => (P.pos x hx).ne'))
    cq (continuousOn_const (c := (0 : ℝ))) A B
  refine ⟨u,v,e,d,?_,?_⟩
  · intro x hx
    simpa [cx,Coeff.r,Function.comp_def] using!
      And.intro ((h x hx).1.ofReal_comp.hasDerivWithinAt (s := P.I)) ((h x hx).2.ofReal_comp.hasDerivWithinAt (s := P.I))
  · intro x hx
    rw [div_eq_inv_mul]
    exact ⟨(h x hx).1.hasDerivWithinAt,by simpa using (h x hx).2.hasDerivWithinAt (s := P.I)⟩

lemma realEnd (cq : ContinuousOn q P.I) (hc : c ∈ P.I) (d : BC) :
    ∃ u v : ℝ → ℝ, Sol P (cx q) 0 (cx u) (cx v) ∧ d.holds P c (cx u) (cx v) ∧
      ¬ EqOn u 0 P.I := by
  obtain ⟨u,v,a,b,h,_⟩ := realSol cq hc (-d.β) (P.p c*d.α)
  refine ⟨u,v,h,?_,?_⟩
  · simp only [BC.holds,Coeff.r,cx,a,b,Complex.ofReal_neg,Complex.ofReal_mul]
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (P.pos c hc).ne')]
    ring
  · intro e
    have E : EqOn (cx u) 0 P.I := fun t ht => by simp [cx,e ht]
    have V := Identity.fluxEq h (Sol.zero P (cx q)) E hc
    have U := e hc
    simp [cx,a,b,(P.pos c hc).ne'] at U V
    exact d.nz.elim (fun n => n V) (fun n => n U)
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd
