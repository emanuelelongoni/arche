import Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Shared
open Real MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Tracks
abbrev Space := EuclideanSpace ℝ (Fin 3)
def straight (y : ℝ) : Space := !₂[2*π*y, 0, y]
def helix (y : ℝ) : Space := !₂[cos (2*π*y)-1, sin (2*π*y), y]
def ground (v : Space) : EuclideanSpace ℝ (Fin 2) := !₂[v 0,v 1]
def length (p : ℝ → Space) (h : ℝ) := ∫ y in (0:ℝ)..h, ‖deriv p y‖
def time (p : ℝ → Space) (g h : ℝ) :=
  (∫ y in Ioo 0 h, deriv (length p) y / √(h-y)) / √(2*g)

lemma smoothS : ContDiff ℝ ∞ straight := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [straight] <;> fun_prop

lemma smoothH : ContDiff ℝ ∞ helix := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [helix] <;> fun_prop

lemma coord {p : ℝ → Space} (hp : ContDiff ℝ ∞ p) (x : ℝ) (i : Fin 3) :
    deriv p x i = deriv (fun y => p y i) x :=
  (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt x
    ((hp.differentiable (by simp)) x).hasDerivAt).deriv.symm

lemma speedS (x : ℝ) : ‖deriv straight x‖ = √((2*π)^2+1) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [coord smoothS]
  simp [straight,Real.norm_eq_abs]

lemma speedH (x : ℝ) : ‖deriv helix x‖ = √((2*π)^2+1) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp only [coord smoothH]
  simp [helix,Real.norm_eq_abs]
  have d := (hasDerivAt_id' x).const_mul (2*π)
  rw [d.cos.deriv,d.sin.deriv]
  congr 1
  linear_combination (2*π)^2 * sin_sq_add_cos_sq (2*π*x)

def speed := √((2*π)^2+1)

lemma arc {p : ℝ → Space} (d : ∀ x, ‖deriv p x‖ = speed) :
    length p = fun h => h * speed := by
  funext h
  simp [length,d]

lemma travel {p : ℝ → Space} (d : ∀ x, ‖deriv p x‖ = speed) (g h : ℝ) (hp : 0 < h) :
    time p g h = speed * (2 * √h) / √(2*g) := by
  unfold time
  rw [arc d, ← Shared.kernel hp,← integral_const_mul]
  simp [div_eq_mul_inv]

def Example : Prop := ∃ p q : ℝ → Space,
  ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧
  (∀ y, p y 2 = y ∧ q y 2 = y) ∧
  (∀ y, ‖deriv p y‖ = ‖deriv q y‖) ∧
  (∀ y, length p y = length q y) ∧
  (∀ g : ℝ, 0 < g → ∀ h ∈ Ioc (0:ℝ) 1, time p g h = time q g h ∧ 0 < time p g h) ∧
  dist (ground (p 0)) (ground (p 1)) ≠ dist (ground (q 0)) (ground (q 1)) ∧
  dist (p 0) (p 1) ≠ dist (q 0) (q 1)

lemma exampleTracks : Example := by
  refine ⟨straight,helix,smoothS,smoothH,fun y => ⟨rfl,rfl⟩,
    fun y => (speedS y).trans (speedH y).symm,fun y => ?_,fun g hg h hh => ?_,?_,?_⟩
  · rw [arc speedS,arc speedH]
  · rw [travel speedS g h hh.1,travel speedH g h hh.1]
    have := hh.1
    unfold speed
    exact ⟨rfl, by positivity⟩
  · simp [EuclideanSpace.dist_eq,ground,straight,helix,Fin.sum_univ_two,Real.dist_eq]
    exact (show 0 < √((2 * π)^2) by positivity).ne'
  · simp [EuclideanSpace.dist_eq,straight,helix,Fin.sum_univ_three,Real.dist_eq]

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Tracks
