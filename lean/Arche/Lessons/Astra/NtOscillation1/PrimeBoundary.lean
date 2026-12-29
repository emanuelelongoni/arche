import Arche.Lessons.Astra.NtOscillation1.Extend
import Arche.Lessons.Astra.NtOscillation1.LogGrowth
import Arche.Lessons.Astra.NtOscillation1.Boundary

namespace Arche.Lessons.Astra.NtOscillation1.PrimeBoundary
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Transform Arche.Lessons.Astra.NtOscillation1.Count Landau Regular Continuation Extend
open Arche.Lessons.ExplicitFormula.Zeros
open Arche.Lessons.ExplicitFormula.FormulaShift (res)
open Link

def path (x d : ℝ) : ℂ := d + I*x
def residue (x : ℝ) : ℂ := res 1 (point x) - if x = 0 then 1 else 0

lemma right (x : ℝ) {d : ℝ} (hd : 0 < d) : 0 < (path x d).re := by simp [path, hd]

lemma dt : Tendsto (fun d : ℝ => (d:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma arrive (x : ℝ) : Tendsto (path x) (𝓝[>] 0) (𝓝 (I*x)) := by
  simpa using! dt.add_const (I*x)

lemma approach (x : ℝ) : Tendsto (fun d => shift (path x d)) (𝓝[>] 0) (𝓝 (point x)) := by
  have he : shift (I*x) = point x := by unfold shift point; push_cast; ring
  rw [← he]
  exact ((ds _).continuousAt.tendsto.comp (arrive x))

lemma pole (x : ℝ) :
    Tendsto (fun d : ℝ => (d:ℂ) * (1/path x d)) (𝓝[>] 0)
      (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · subst x
    simp only [ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    simp [path, hd.ne']
  · simpa [hx, path] using dt.mul ((tendsto_const_nhds (x := (1:ℂ))).div (arrive x)
      (by simp [hx]))

lemma qlim (hn : ∀ z : ℂ, 0 < z.re → R (shift z) ≠ 0) (x : ℝ) :
    Tendsto (fun d : ℝ => (d:ℂ)*Q (path x d)) (𝓝[>] 0) (𝓝 (residue x)) := by
  have hs := dt.mul ((smooth_diff (z := I*x) (by simp)).continuousAt.tendsto.comp (arrive x))
  rw [zero_mul] at hs
  have hr := ((Boundary.Hlim x hn).add hs).sub (pole x)
  rw [add_zero] at hr
  refine hr.congr' ?_
  filter_upwards with d
  simp only [Q, Transform.C, path, shift, smooth, Function.comp_apply]
  ring

variable (hc : ∀ z : ℂ, 0 < z.re → Conv k z)
include hc

lemma radial (x : ℝ) :
    Tendsto (fun d : ℝ => (d:ℂ)*F (path x d)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hn, he⟩ := Extend.exclude hc
  let f (z : ℂ) := -(shift z) * Q z
  have hf (z : ℂ) (hz : 0 < z.re) : HasDerivAt F (f z) z := by
    have e : f z = laplace b z - shift z * laplace k z := by
      have hh := snz hz
      rw [show f z = -(shift z) * Q z from rfl, ← he z hz]
      field_simp
      ring
    rw [e]
    exact derivative (fun w h => obtain_b (hc w h)) hz
  apply LogGrowth.vanish (df := fun d => f (path x d)) (L := -point x * residue x)
  · intro d hd
    have h := (hf (path x d) (right x hd)).comp (h := fun w : ℂ => w + I*x) (d:ℂ) ((hasDerivAt_id' (d:ℂ)).add_const (I*x))
    rw [mul_one] at h
    exact h.comp_ofReal
  · intro d hd
    have h := right x hd
    have dd : DifferentiableAt ℂ f (path x d) :=
      (ds _).differentiableAt.neg.mul (q_diff h (hn _ h))
    exact dd.continuousAt.comp (f := path x) (by unfold path; fun_prop)
  · refine ((approach x).neg.mul (qlim hn x)).congr' ?_
    filter_upwards with d
    unfold f
    ring

lemma limit (x : ℝ) :
    Tendsto (fun d : ℝ => (d:ℂ)*laplace k (path x d)) (𝓝[>] 0) (𝓝 (residue x)) := by
  obtain ⟨hn, he⟩ := Extend.exclude hc
  have h0 : point x ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [point] at h'
  have a := (radial hc x).div ((approach x).pow 2) (pow_ne_zero _ h0)
  rw [zero_div] at a
  have w := (qlim hn x).add a
  rw [add_zero] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have hz := right x hd
  have h := snz hz
  change (d:ℂ) * Q (path x d) + (d:ℂ) * F (path x d) / shift (path x d)^2 = _
  rw [← he _ hz, F]
  field_simp
  ring
omit hc in
/-- At frequency zero the prime squares contribute −1, and at every other
frequency the coefficient is minus the order divided by the zero itself. -/
theorem boundary (K c : ℝ) (hc : c = 1 ∨ c = -1)
    (hg : ∀ᶠ u in atTop, 0 ≤ K + c * scaled (Real.exp u)) :
    (∀ z ∈ strip, z.re = 1/2) ∧ Mean.Data (fun u => K + c*k u) (spec (K-c) c) := by
  have pos : ∀ᶠ u in atTop, 0 ≤ K + c*k u := by
    filter_upwards [hg, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu he
    rwa [eq_scaled he]
  have conv := converge K c (by rcases hc with rfl | rfl <;> norm_num) pos
  refine ⟨critical (Extend.exclude conv).1, bounded K c, eventually_atTop.mp pos,
    fun d hd x => (affine K c k (right x hd) (conv _ (right x hd))).1, fun x => ?_⟩
  have h := ((pole x).const_mul (K:ℂ)).add ((limit conv x).const_mul (c:ℂ))
  have eq : (K:ℂ) * (if x = 0 then (1:ℂ) else 0) + c * residue x = spec (K-c) c x := by
    by_cases hx : x = 0
    · simp [hx, spec, residue, point, Boundary.rZero, -one_div, sub_eq_add_neg]
    · have h0 : point x ≠ 0 := by
        intro he
        have := congrArg Complex.re he
        norm_num [point] at this
      have h1 : point x ≠ 1 := by
        intro he
        have := congrArg Complex.re he
        norm_num [point] at this
      simp [spec, residue, hx, res, h1, h0]
      ring
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  change _ = (d:ℂ) * laplace (fun u => K + c*k u) (path x d)
  rw [(affine K c k (right x hd) (conv _ (right x hd))).2]
  ring

end
end Arche.Lessons.Astra.NtOscillation1.PrimeBoundary
