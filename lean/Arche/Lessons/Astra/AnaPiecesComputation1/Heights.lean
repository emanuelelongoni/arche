import Arche.Lessons.Astra.AnaPiecesComputation1.Mesh

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Heights
open MeasureTheory Set Filter Arche.Lessons.Astra.AnaPiecesComputation1.Shared
open scoped RealInnerProductSpace Topology ContDiff NNReal
noncomputable section

open Arche.Lessons.Astra.AnaPiecesComputation1.Geometry Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.Astra.AnaPiecesComputation1.Local

variable {h σ : ℝ} {Ω : Set P} {ι : Type} [Fintype ι]

def size (Ω : Set P) (f : P → ℝ) := Real.sqrt (∫ x in Ω, (f x)^2)

/-- Choose the continuous representative of the weak solution for each L² load.
The norm of its weak Hessian is bounded by B times the norm of the load. -/
structure Solver (Ω : Set P) (B : ℝ) where
  u : (P → ℝ) → P → ℝ
  g : (P → ℝ) → P → P
  H : (P → ℝ) → Fin 2 → P → P
  solves : ∀ f, MemLp f 2 (volume.restrict Ω) → Mesh.Solution Ω f (u f) (g f) (H f)
  regular : ∀ f, MemLp f 2 (volume.restrict Ω) → Real.sqrt (mass Ω (H f)) ≤ B * size Ω f

/-- Use the nodal interpolant as the free test w in the dual identity. This is
the same approximation that supplies the mesh bound for a Galerkin solution. -/
theorem certificate (M : Mesh ι Ω h σ) (hh : 0 < h) {B : ℝ} (S : Solver Ω B)
    {f v : P → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) (hv : Gal M f v) :
    size Ω (S.u f - v) ≤ (13*B*h/σ)^2 * size Ω f := by
  let e := S.u f - v
  have hu := S.solves f hf
  obtain ⟨X,_,hx,_⟩ := conform M hv.1
  have he : MemLp e 2 (volume.restrict Ω) :=
    hu.grad.fun_mem.sub ((Lp.memLp X.1).ae_eq hx)
  have z := S.solves e he
  obtain ⟨w,hw,hb⟩ := approximation M z.toRegular
  have hs := M.pos
  have kn : 0 ≤ 13*h/σ := by positivity
  have primal := (Mesh.certificate M hh hf hu hv).trans
    (mul_le_mul_of_nonneg_left (S.regular f hf) kn)
  have adjoint := (Mesh.root kn hb).trans (mul_le_mul_of_nonneg_left (S.regular e he) kn)
  have d := dual M hu.rep hu.eqn hv hw z.eqn z.grad.grad_mem
  have l : size Ω e ^ 2 ≤ (13*B*h/σ)^2 * size Ω f * size Ω e := by
    rw [show size Ω e ^ 2 = ∫ x in Ω, (S.u f x - v x)^2 from
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact (d.trans (mul_le_mul primal adjoint (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans primal))).trans_eq (by ring)
  change size Ω e ≤ _
  rcases (Real.sqrt_nonneg (∫ x in Ω, (e x)^2)).eq_or_lt with h0 | hp
  · change 0 = size Ω e at h0
    rw [← h0]
    exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  · rw [sq] at l
    exact le_of_mul_le_mul_right l hp

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Heights
