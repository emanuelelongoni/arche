import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared
open Set
noncomputable section
open MeasureTheory
abbrev Term := ℚ × ℕ × ℕ
abbrev Poly := List Term
def ev (p : Poly) (z : ℝ × ℝ) : ℝ :=
  (p.map fun t => (t.1:ℝ)*(2*z.1-1)^t.2.1*(2*z.2-1)^t.2.2).sum
def μ : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1))
def mm (i : ℕ) : ℚ := if i%2 = 0 then 1/((i:ℚ)+1) else 0
def dot (p q : Poly) : ℚ :=
  (p.map fun t => (q.map fun u => t.1*u.1*mm (t.2.1+u.2.1)*mm (t.2.2+u.2.2)).sum).sum

def dx (p : Poly) : Poly := p.map fun (a,i,j) => (2*i*a,i-1,j)
def dy (p : Poly) : Poly := p.map fun (a,i,j) => (2*j*a,i,j-1)
def one : Poly := [(1,0,0)]
def base : Poly := [(-1/2,1,0)]
def zeroTrace (p : Poly) : Prop :=
  ∀ z : ℝ × ℝ, z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 → ev p z = 0
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared
