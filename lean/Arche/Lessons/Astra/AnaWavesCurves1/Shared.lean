import Arche.Lessons.FourierPointwise.Shared

namespace Arche.Lessons.Astra.AnaWavesCurves1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.FourierPointwise.Shared

variable {f : ℝ → ℂ}

/-- Only the restriction to [0,1] enters the data. -/
def shape (f : ℝ → ℂ) := MemLp f 2 (volume.restrict (Icc 0 1))

def sine (n : ℕ) (x : ℝ) : ℂ := ↑(Real.sin (n*π*x))
def c (f : ℝ → ℂ) (n : ℕ) : ℂ := 2 * ∫ x in (0:ℝ)..1, f x * sine n x
def s (f : ℝ → ℂ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range k, c f (j+1) * sine (j+1) x
def means (f : ℝ → ℂ) (N : ℕ) (x : ℝ) :=
  (∑ k ∈ Finset.range N, s f k x) / N
def weight (N : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (N:ℝ)/2 else 1/(2*N) * (Real.sin (N*π*t/2) / Real.sin (π*t/2))^2

@[fun_prop] lemma sine_cont (n : ℕ) : Continuous (sine n) := by unfold sine; fun_prop
@[simp] lemma sine_zero (n : ℕ) : sine n 0 = 0 := by simp [sine]
@[simp] lemma sine_one (n : ℕ) : sine n 1 = 0 := by simp [sine,Real.sin_nat_mul_pi]
@[simp] lemma first (f : ℝ → ℂ) : c f 0 = 0 := by simp [c,sine]
@[simp] lemma empty (f : ℝ → ℂ) (x) : s f 0 x = 0 := by simp [s]

lemma shape.io (h : shape f) : MemLp f 2 (volume.restrict (Ioc 0 1)) := by
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma shape.int (h : shape f) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h.io.integrable one_le_two)

lemma shape.sq (h : shape f) : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((memLp_two_iff_integrable_sq_norm h.io.aestronglyMeasurable).mp h.io)

lemma cont_shape (h : ContinuousOn f (Icc 0 1)) : shape f :=
  (memLp_two_iff_integrable_sq_norm
    (h.integrableOn_compact isCompact_Icc).aestronglyMeasurable).mpr
    ((h.norm.pow 2).integrableOn_compact isCompact_Icc)

scoped instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def raw (f : ℝ → ℂ) (x : ℝ) :=
  if x ∈ Ioo (0:ℝ) 1 then f x else if -x ∈ Ioo (0:ℝ) 1 then -f (-x) else 0

def F (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  AddCircle.liftIco 2 (-1) (raw f) (x : AddCircle (2:ℝ))
def g (f : ℝ → ℂ) (y : ℝ) := F f (2*y)

lemma period (f : ℝ → ℂ) : Function.Periodic (F f) 2 := by
  intro x
  simp only [F,AddCircle.coe_add_period]

lemma g_period (f : ℝ → ℂ) : Function.Periodic (g f) 1 := fun y => by
  rw [g,g,mul_add,mul_one,period]

lemma base {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : F f x = raw f x := by
  rcases h.2.eq_or_lt with rfl|e
  · have u : F f (-1) = raw f (-1) :=
      AddCircle.liftIco_coe_apply (by norm_num)
    rw [show (1:ℝ) = -1+2 by norm_num, period,u]
    norm_num [raw]
  exact AddCircle.liftIco_coe_apply ⟨h.1,by linarith⟩

lemma inside {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) : F f x = f x := by
  rw [base ⟨by linarith [h.1],h.2.le⟩,raw,ite_eq_left h]

lemma pinned (h0 : f 0 = 0) (h1 : f 1 = 0) : EqOn (F f) f (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|e
  · rw [← e,base (by norm_num),h0]; norm_num [raw]
  rcases hx.2.eq_or_lt with l|l
  · rw [l,base (by norm_num),h1]; norm_num [raw]
  exact inside ⟨e,l⟩

lemma odd (f : ℝ → ℂ) (x : ℝ) : F f (-x) = - F f x := by
  let z := AddCircle.equivIco 2 (-1) (x : AddCircle (2:ℝ))
  have hz : ((z.val:ℝ) : AddCircle (2:ℝ)) = x := AddCircle.coe_equivIco
  have b : z.val ∈ Icc (-1:ℝ) 1 := ⟨z.property.1,by linarith [z.property.2]⟩
  have e : F f x = F f z.val := by rw [F,F,hz]
  have v : F f (-x) = F f (-z.val) := by rw [F,F,AddCircle.coe_neg,AddCircle.coe_neg,hz]
  rw [e,v,base b,base ⟨by linarith [b.2],by linarith [b.1]⟩]
  simp only [raw,neg_neg,mem_Ioo]
  split_ifs <;> grind

lemma integer (f : ℝ → ℂ) (n : ℤ) : F f n = 0 := by
  have h := (period f).int_mul n (-(n:ℝ))
  rw [show -(n:ℝ) + n * 2 = n by ring,odd] at h
  linear_combination h / 2
end
end Arche.Lessons.Astra.AnaWavesCurves1.Shared

