import Mathlib

open Filter Topology Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Pairs

def eqs (x y z : ℝ) := x+y+z = 6 ∧ x*y*z = 4

def graph (F : ℝ → ℝ → ℝ → Prop) (a b c : ℝ) :=
  ∃ u v : ℝ → ℝ, u a = b ∧ v a = c ∧ ∃ U ∈ 𝓝 b, ∃ V ∈ 𝓝 c,
    ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
      u t ∈ U ∧ v t ∈ V ∧ ∀ x ∈ U, ∀ y ∈ V, F t x y ↔ x = u t ∧ y = v t

def D (t : ℝ) := (6-t)^2 - 16/t
def lo (t : ℝ) := (6-t-√(D t))/2
def hi (t : ℝ) := (6-t+√(D t))/2

private theorem positive : graph eqs 1 1 4 := by
  have hs : √(D 1) = 3 := by norm_num [D]
  have hl : lo 1 = 1 := by norm_num [lo, hs]
  have hh : hi 1 = 4 := by norm_num [hi, hs]
  have diff (t : ℝ) (ht : t ≠ 0) (hd : 0 < D t) :
      DifferentiableAt ℝ lo t ∧ DifferentiableAt ℝ hi t := by
    have ds : DifferentiableAt ℝ (fun s => √(D s)) t :=
      (show DifferentiableAt ℝ D t by unfold D; fun_prop).sqrt hd.ne'
    unfold lo hi
    constructor <;> fun_prop
  have h1 := diff 1 one_ne_zero (by norm_num [D])
  refine ⟨lo,hi,hl,hh,Iio 2,Iio_mem_nhds (by norm_num),Ioi 2,Ioi_mem_nhds (by norm_num),?_⟩
  have cd : ContinuousAt D 1 := by unfold D; fun_prop (disch := norm_num)
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0),
    cd.eventually (lt_mem_nhds (show 0 < D 1 by norm_num [D])),
    h1.1.continuousAt.eventually (gt_mem_nhds (show lo 1 < 2 by linarith)),
    h1.2.continuousAt.eventually (lt_mem_nhds (show 2 < hi 1 by linarith))] with t ht hd hl' hh'
  refine ⟨(diff t ht hd).1,(diff t ht hd).2,hl',hh',?_⟩
  intro x hx y hy
  change x < 2 at hx
  change 2 < y at hy
  constructor
  · rintro ⟨s,p⟩
    have ei : D t = (y-x)^2 := by
      unfold D
      rw [show 6-t = x+y by linarith, show 16/t = 4*x*y from
        (div_eq_iff ht).mpr (by linarith)]
      ring
    unfold lo hi
    rw [ei, Real.sqrt_sq (by linarith)]
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    have hsq := Real.sq_sqrt (show 0 ≤ D t from le_of_lt hd)
    have hmul : t * (√(D t))^2 = t*(6-t)^2 - 16 := by
      rw [hsq, D, mul_sub, mul_div_cancel₀ _ ht]
    unfold eqs lo hi
    constructor
    · ring
    · linear_combination -hmul/4

private theorem impossible (z : ℝ) (hz : 4 < z) (hz' : z < 5) (x y : ℝ) : ¬eqs x y z := by
  rintro ⟨s,p⟩
  have h : 16 ≤ z*(6-z)^2 := by
    rw [show 6-z = x+y by linarith]
    nlinarith [mul_nonneg (show 0 ≤ z by linarith) (sq_nonneg (x-y))]
  nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < (z-4)*(8-z) + 12 by
    have : 0 < 8-z := by linarith
    have : 0 < z-4 := by linarith
    positivity)]

theorem pairs :
    (¬graph (fun z x y => eqs x y z) 4 1 1) ∧
    graph (fun y x z => eqs x y z) 1 1 4 ∧ graph eqs 1 1 4 := by
  refine ⟨?_, ?_, positive⟩
  · rintro ⟨u,v,_,_,U,_,V,_,he⟩
    obtain ⟨z,hz,h5,h4⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi (4:ℝ)))).and
      (((gt_mem_nhds (show (4:ℝ) < 5 by norm_num) : ∀ᶠ x : ℝ in 𝓝 4, x < 5).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact impossible z h4 h5 _ _ ((hz.2.2.2.2 _ hz.2.2.1 _ hz.2.2.2.1).mpr ⟨rfl,rfl⟩)
  · simpa only [eqs, add_comm, mul_comm, add_left_comm, mul_left_comm, add_assoc, mul_assoc] using
      (show graph (fun x y z => eqs x y z) 1 1 4 from positive)

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross2.Pairs
