import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.ChangedLaw
import Mathlib

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Complex (I)

/-- A state x + i v represents the real pair (x,v), with Euclidean norm.
All matrices act by real-linear maps, in the basis (1,i). -/
abbrev Mat := ℂ →L[ℝ] ℂ

def trace (M : Mat) : ℝ := (M 1).re + (M I).im
def det (M : Mat) : ℝ := (M 1).re*(M I).im - (M 1).im*(M I).re
def cols (x y : ℂ) : Mat := Complex.reCLM.smulRight x + Complex.imCLM.smulRight y

@[simp] lemma mat_apply (M N : Mat) (v : ℂ) : (M*N) v = M (N v) := rfl
@[simp] lemma unit_apply (v : ℂ) : (1:Mat) v = v := rfl
@[simp] lemma cols_apply (x y z : ℂ) : cols x y z = z.re • x + z.im • y := rfl
@[simp] lemma col_one (x y : ℂ) : cols x y 1 = x := by simp
@[simp] lemma col_I (x y : ℂ) : cols x y I = y := by simp

lemma split (z : ℂ) : z = z.re • (1:ℂ) + z.im • I := by
  simp only [Complex.real_smul,mul_one,Complex.re_add_im]
lemma expansion (M : Mat) (z : ℂ) : M z = z.re • M 1 + z.im • M I := by
  calc M z = M (z.re • (1:ℂ) + z.im • I) := congrArg M (split z)
       _ = _ := by rw [map_add,map_smul,map_smul]

lemma mat_ext {M N : Mat} (u : M 1 = N 1) (v : M I = N I) : M = N := by
  apply ContinuousLinearMap.ext
  intro z
  rw [expansion M,expansion N,u,v]

lemma apply_re (M : Mat) (z : ℂ) :
    (M z).re = z.re*(M 1).re + z.im*(M I).re := by
  rw [expansion M]
  simp
lemma apply_im (M : Mat) (z : ℂ) :
    (M z).im = z.re*(M 1).im + z.im*(M I).im := by
  rw [expansion M]
  simp

@[fun_prop] lemma trace_cont : Continuous trace := by unfold trace; fun_prop
@[fun_prop] lemma det_cont : Continuous det := by unfold det; fun_prop

def B : Mat := Complex.reCLM.smulRight (-I)
def A (r : ℝ) : Mat := Complex.imCLM.smulRight 1 + r • B
def law (q : ℝ → ℝ) (t : ℝ) := A (q t)
def R (t : ℝ) : Mat := cos t • (1 : Mat) + sin t • A 1
def pump (ε t : ℝ) := 1 + ε*cos (2*t)
def N (t : ℝ) := R (-t)*B*R t
def K (t : ℝ) := cos (2*t) • N t

/-- Global scalar solutions, with genuine first and second derivatives. -/
def Solution (q x : ℝ → ℝ) :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
  ∀ t : ℝ, deriv (deriv x) t + q t*x t = 0

def state (x : ℝ → ℝ) (t : ℝ) : ℂ := (x t : ℂ) + deriv x t • I
def System (C : ℝ → Mat) (z : ℝ → ℂ) := ∀ t, HasDerivAt z (C t (z t)) t
def MatrixSolution (C X : ℝ → Mat) :=
  X 0 = 1 ∧ ∀ t, HasDerivAt X (C t * X t) t

def Bounded (f : ℝ → ℝ) := ∃ k : ℝ, ∀ t : ℝ, |f t| ≤ k

@[simp] lemma B_apply (z : ℂ) : B z = z.re • (-I) := rfl
@[simp] lemma A_re (u : ℝ) (z : ℂ) : (A u z).re = z.im := by simp [A,B]
@[simp] lemma A_im (u : ℝ) (z : ℂ) : (A u z).im = -(u*z.re) := by simp [A,B]
@[simp] lemma state_re (x : ℝ → ℝ) (t : ℝ) : (state x t).re = x t := by simp [state]
@[simp] lemma state_im (x : ℝ → ℝ) (t : ℝ) : (state x t).im = deriv x t := by simp [state]
@[fun_prop] lemma A_cont : Continuous A := by unfold A; fun_prop
@[fun_prop] lemma law_cont {q : ℝ → ℝ} (h : Continuous q) : Continuous (law q) := A_cont.comp h
@[fun_prop] lemma R_cont : Continuous R := by unfold R; fun_prop
@[fun_prop] lemma pump_cont (ε : ℝ) : Continuous (pump ε) := by unfold pump; fun_prop
@[fun_prop] lemma N_cont : Continuous N := by unfold N; fun_prop
@[fun_prop] lemma K_cont : Continuous K := by unfold K; fun_prop

lemma re_d {z : ℝ → ℂ} {w : ℂ} {t : ℝ} (d : HasDerivAt z w t) :
    HasDerivAt (fun s => (z s).re) w.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ d
lemma im_d {z : ℝ → ℂ} {w : ℂ} {t : ℝ} (d : HasDerivAt z w t) :
    HasDerivAt (fun s => (z s).im) w.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ d

lemma to_system {q x : ℝ → ℝ} (h : Solution q x) : System (law q) (state x) := by
  intro t
  have a := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t).hasDerivAt
  have b := ((h.2.1 t).hasDerivAt).smul_const I
  refine (a.add b).congr_deriv ?_
  apply Complex.ext <;> simp [law]
  linarith [h.2.2 t]

lemma to_solution {q : ℝ → ℝ} {z : ℝ → ℂ} (h : System (law q) z) :
    Solution q (fun t => (z t).re) ∧ state (fun t => (z t).re) = z := by
  have d (t) : HasDerivAt (fun s => (z s).re) (z t).im t := by
    simpa [law] using re_d (h t)
  have e := funext (fun t => (d t).deriv)
  refine ⟨⟨fun t => (d t).differentiableAt,?_,?_⟩,?_⟩
  · rw [e]
    exact fun t => (im_d (h t)).differentiableAt
  · intro t
    rw [e,(im_d (h t)).deriv]
    simp [law]
  · funext t
    apply Complex.ext <;> simp [e]

lemma MatrixSolution.cont {C X : ℝ → Mat} (h : MatrixSolution C X) :
    Continuous X := continuous_iff_continuousAt.mpr fun t => (h.2 t).continuousAt

lemma MatrixSolution.apply {C X : ℝ → Mat} (h : MatrixSolution C X) (v : ℂ) :
    System C (fun t => X t v) := by
  intro t
  simpa using (h.2 t).clm_apply (hasDerivAt_const t v)

lemma MatrixSolution.fundamental {C X : ℝ → Mat} (h : MatrixSolution C X) (T : ℝ) :
    Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow.Fundamental C 0 T X :=
  ⟨h.1,fun t _ => (h.2 t).hasDerivWithinAt⟩

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
