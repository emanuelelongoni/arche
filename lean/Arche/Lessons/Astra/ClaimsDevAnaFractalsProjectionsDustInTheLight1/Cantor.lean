import Arche.Lessons.Next.N5GoodFractions.CantorSums

open Set Arche.Lessons.Next.N5GoodFractions.CantorSums
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Cantor

theorem sum (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
    ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, z = a + b := by
  obtain ⟨_, c, d, _, digits, add⟩ := by_digits hz
  exact ⟨_, digits_mem fun n => (digits n).1, _, digits_mem fun n => (digits n).2.1, add⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Cantor
