import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Band
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Fifteen

/-! The two halves of claim m7 in one statement. Both proofs are by GPT-6.3 Astra; Opus 5.6 only joined them. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Loads

open Real Set Filter
open scoped Topology

theorem certificate :
    (∀ (m g d κ R : ℝ) (F : ℝ → ℝ), 0 < m → 0 < g → 0 < d → 0 < κ → 0 < R →
      ContDiffOn ℝ 1 F (Ioo (d-R) (d+R)) → F d = m*g → deriv F d = κ →
      (∃ s, Band.Branch F m g d s) ∧
      (∀ s, Band.Branch F m g d s → Tendsto (fun w => s w / w) (𝓝[≠] 0) (𝓝 (1/κ))) ∧
      Band.Periods F m g d (2*π*√(m/κ)) ∧
      (2*π*√(d/g) < 2*π*√(m/κ) ↔ d/(m*g) < 1/κ)) ∧
    ∀ g l : ℝ, 0 < g → 0 < l →
      (∃ p v, Fifteen.release g l p v) ∧
      ∃ r : ℝ, 1.004 < r ∧ r < 1.005 ∧ ∀ p v, Fifteen.release g l p v →
        IsLeast {T : ℝ | 0 < T ∧ Function.Periodic p T} (r * (2 * π * √(l/g))) :=
  ⟨fun m g d κ R F hm hg hd hk hr hf eq der => Band.certificate m g d κ R F hm hg hd hk hr hf eq der,
    fun g l hg hl => Fifteen.certificate g l hg hl⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Loads
