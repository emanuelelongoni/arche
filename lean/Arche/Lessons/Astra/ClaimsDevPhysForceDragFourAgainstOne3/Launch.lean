import Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Velocity
import Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Distance

open Set Real Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Launch

theorem certificate {m g k : ℝ} (hm : 0 < m) (hg : 0 < g) (hk : 0 < k)
    (v u : ℝ → ℝ)
    (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v ((m*g-k*v t^2)/m) (Ici 0) t)
    (hu : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt u ((m*g-k*u t^2)/m) (Ici 0) t)
    (h0 : v 0 = 0) (h1 : √(m*g/k) < u 0) :
    let W := √(m*g/k)
    (∀ t ∈ Ici (0:ℝ), v t < W ∧ W < u t) ∧
    Tendsto v atTop (𝓝 W) ∧ Tendsto u atTop (𝓝 W) ∧
    StrictMonoOn (fun t => Distance.way u t - Distance.way v t) (Ici 0) ∧
    Tendsto (fun t => Distance.way u t - Distance.way v t) atTop
      (𝓝 (m/k * log (1 + u 0/W))) := by
  intro W
  have hw : 0 < W := by unfold W; positivity
  have hl : 0 < m/k := by positivity
  have eq (z : ℝ) : (m*g-k*z^2)/m = (W^2-z^2)/(m/k) := by
    unfold W
    rw [sq_sqrt (by positivity)]
    field_simp
  simp only [eq] at hv hu
  obtain ⟨av, lv⟩ := Velocity.speed hw hl v hv h0.ge
  obtain ⟨au, lu⟩ := Velocity.speed hw hl u hu (hw.trans h1).le
  have sep (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : v t < W ∧ W < u t :=
    ⟨(av t ht).2.1.mpr (h0.trans_lt hw), (au t ht).2.2.mpr h1⟩
  exact ⟨sep, lv, lu, Distance.gap hw hl v u hv hu h0
    (fun t ht => ⟨(av t ht).1, (sep t ht).1.trans (sep t ht).2⟩) lv lu⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Launch
