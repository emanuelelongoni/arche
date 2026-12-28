import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.First
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Frequencies

open Real Travel

theorem certificate :
    tau = 2 * (√(8/7) - √(1/7)) ∧
    1.3821 < tau ∧ tau < 1.3823 ∧ 2.272 < π / tau ∧ π / tau < 2.274 ∧
    ∃ a b c d : ℝ, First.first a b c d ∧
      2.243 < √a ∧ √a < 2.245 ∧ 2.269 < √c / 3 ∧ √c / 3 < 2.270 := by
  obtain ⟨a,b,c,d,h,ha,_,hc,_⟩ := First.certificate
  obtain ⟨eq,lo,hi,pl,ph⟩ := travel
  obtain ⟨al,au⟩ := abs_lt.mp ha
  obtain ⟨cl,cu⟩ := abs_lt.mp hc
  exact ⟨eq,lo,hi,pl,ph,a,b,c,d,h,frequencies ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Frequencies
