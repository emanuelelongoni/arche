import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Difference
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {n : ℕ} {u v U V : Field n} {c t r a : ℝ} {x : E n}

def minus (u U : Field n) : Field n := fun x t => u x t - U x t

theorem minusX (s : PDE c u v) (p : PDE c U V) (ht : 0 ≤ t) (i : Fin n) (x : E n) :
    dx i (minus u U) x t = dx i u x t - dx i U x t :=
  congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((s.space t ht).differentiable (by decide) x).hasFDerivAt.sub
      ((p.space t ht).differentiable (by decide) x).hasFDerivAt).fderiv)

theorem speedX (s : PDE c u v) (p : PDE c U V) (ht : 0 ≤ t) (i : Fin n) (x : E n) :
    dx i (minus v V) x t = dx i v x t - dx i V x t :=
  congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((s.speed t ht).differentiable one_ne_zero x).hasFDerivAt.sub
      ((p.speed t ht).differentiable one_ne_zero x).hasFDerivAt).fderiv)

theorem spaceX (s : PDE c u v) (ht : 0 ≤ t) (i : Fin n) :
    ContDiff ℝ 1 (fun x => dx i u x t) :=
  ((s.space t ht).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

theorem minusXX (s : PDE c u v) (p : PDE c U V) (ht : 0 ≤ t) (i j : Fin n) (x : E n) :
    dx i (dx j (minus u U)) x t = dx i (dx j u) x t - dx i (dx j U) x t := by
  change fderiv ℝ (fun y => dx j (minus u U) y t) x (b n i) = _
  simp only [minusX s p ht]
  exact congrArg (fun L : E n →L[ℝ] ℝ => L (b n i))
    ((((spaceX s ht j).differentiable one_ne_zero x).hasFDerivAt.sub
      ((spaceX p ht j).differentiable one_ne_zero x).hasFDerivAt).fderiv)

theorem difference (s : PDE c u v) (p : PDE c U V) :
    PDE c (minus u U) (minus v V) where
  cu := s.cu.sub p.cu
  cv := s.cv.sub p.cv
  cx i := ((s.cx i).sub (p.cx i)).congr (by
    rintro ⟨x,t⟩ h; exact minusX s p h.2 i x)
  cxx i j := ((s.cxx i j).sub (p.cxx i j)).congr (by
    rintro ⟨x,t⟩ h; exact minusXX s p h.2 i j x)
  cxv i := ((s.cxv i).sub (p.cxv i)).congr (by
    rintro ⟨x,t⟩ h; exact speedX s p h.2 i x)
  space t ht := (s.space t ht).sub (p.space t ht)
  speed t ht := (s.speed t ht).sub (p.speed t ht)
  time x t ht := (s.time x t ht).sub (p.time x t ht)
  mixed i x t ht := by
    rw [speedX s p ht i]
    exact ((s.mixed i x t ht).sub (p.mixed i x t ht)).congr
      (fun r hr => minusX s p hr i x) (minusX s p ht i x)
  eqn x t ht := by
    simp only [lap,minusXX s p ht,Finset.sum_sub_distrib,mul_sub]
    exact (s.eqn x t ht).sub (p.eqn x t ht)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Difference

