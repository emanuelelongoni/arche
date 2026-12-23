import Mathlib
import Arche.Lessons.Pde.Harnack
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.LiouvilleHarnack
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.Harnack

/-- ana.pde.liouville.proof-by-harnack. Shift by a lower bound, then let both
sharp Harnack factors converge to one at a fixed distance. -/
theorem liouville {n : ℕ} (hn : 2 ≤ n) {u : E n → ℝ} (hu : harmonic u)
    (hb : BddBelow (range u)) : ∀ x a, u x = u a := by
  obtain ⟨c,hc⟩ := hb
  let v := fun z => u z - c
  have hv : harmonic v := shift hu c
  have pos (z) : 0 ≤ v z := sub_nonneg.mpr (hc (mem_range_self z))
  intro x a
  let r := dist x a
  have bounds : ∀ᶠ R : ℝ in atTop,
      lo n (r/R)*v a ≤ v x ∧ v x ≤ hi n (r/R)*v a := by
    filter_upwards [eventually_gt_atTop r] with R hR
    exact normalized (a := a) hn (fun z _ => ⟨hv.1.contDiffAt,hv.2 z⟩)
      (fun z _ => pos z) hR
  have lim : Tendsto (fun R : ℝ => r/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lower : Tendsto (fun R : ℝ => lo n (r/R) * v a) atTop (𝓝 (v a)) := by
    have cl : ContinuousAt (fun s => lo n s * v a) 0 := by
      unfold lo
      fun_prop (disch := norm_num)
    simpa [Function.comp_def,lo] using cl.tendsto.comp lim
  have upper : Tendsto (fun R : ℝ => hi n (r/R) * v a) atTop (𝓝 (v a)) := by
    have ch : ContinuousAt (fun s => hi n s * v a) 0 := by
      unfold hi
      fun_prop (disch := norm_num)
    simpa [Function.comp_def,hi] using ch.tendsto.comp lim
  exact sub_left_inj.mp (le_antisymm (ge_of_tendsto upper (bounds.mono fun _ h => h.2))
    (le_of_tendsto lower (bounds.mono fun _ h => h.1)))

end Arche.Lessons.Pde.LiouvilleHarnack
