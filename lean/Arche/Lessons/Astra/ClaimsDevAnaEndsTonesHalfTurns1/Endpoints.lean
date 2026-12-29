import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Scaled
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Signs
import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Continuity
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Endpoints
open Scaled Signs
set_option maxHeartbeats 2000000

theorem e1 : 0 < Continuity.det 5.034617 := by
  have u := data 5034617 (40020896093) (-54325521776) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 40276936 (-24119009956) (7662779598) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (5.034617:ℝ)/7 = 5034617/7000000 by norm_num, show 8*(5.034617:ℝ)/7 = 40276936/7000000 by norm_num]
  exact sign1 u.1 u.2 v.1 v.2

theorem e2 : Continuity.det 5.034619 < 0 := by
  have u := data 5034619 (40020876636) (-54325537045) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 40276952 (-24118981556) (7662848136) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (5.034619:ℝ)/7 = 5034619/7000000 by norm_num, show 8*(5.034619:ℝ)/7 = 40276952/7000000 by norm_num]
  exact sign2 u.1 u.2 v.1 v.2

theorem e3 : Continuity.det 20.518650 < 0 := by
  have u := data 20518650 (-36850565375) (-75626107740) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 164149200 (-22002162078) (-68029768463) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (20.518650:ℝ)/7 = 20518650/7000000 by norm_num, show 8*(20.518650:ℝ)/7 = 164149200/7000000 by norm_num]
  exact sign3 u.1 u.2 v.1 v.2

theorem e4 : 0 < Continuity.det 20.518652 := by
  have u := data 20518652 (-36850568198) (-75626102103) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 164149216 (-22002167748) (-68029764917) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (20.518652:ℝ)/7 = 20518652/7000000 by norm_num, show 8*(20.518652:ℝ)/7 = 164149216/7000000 by norm_num]
  exact sign4 u.1 u.2 v.1 v.2

theorem e5 : 0 < Continuity.det 46.346248 := by
  have u := data 46346248 (-12867646462) (31696317133) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 370769984 (7666036926) (-10912870556) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (46.346248:ℝ)/7 = 46346248/7000000 by norm_num, show 8*(46.346248:ℝ)/7 = 370769984/7000000 by norm_num]
  exact sign5 u.1 u.2 v.1 v.2

theorem e6 : Continuity.det 46.346250 < 0 := by
  have u := data 46346250 (-12867642683) (31696324315) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 370770000 (7666030731) (-10912889718) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_neg,Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (46.346250:ℝ)/7 = 46346250/7000000 by norm_num, show 8*(46.346250:ℝ)/7 = 370770000/7000000 by norm_num]
  exact sign6 u.1 u.2 v.1 v.2

theorem e7 : Continuity.det 82.508964 < 0 := by
  have u := data 82508964 (29675989222) (64166575630) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 660071712 (17665207718) (56563283915) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (82.508964:ℝ)/7 = 82508964/7000000 by norm_num, show 8*(82.508964:ℝ)/7 = 660071712/7000000 by norm_num]
  exact sign7 u.1 u.2 v.1 v.2

theorem e8 : 0 < Continuity.det 82.508966 := by
  have u := data 82508966 (29675989597) (64166572717) (by decide) (by decide +kernel) (by decide +kernel)
  have v := data 660071728 (17665208542) (56563279906) (by decide) (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat] at u v
  unfold Continuity.det
  rw [show (82.508966:ℝ)/7 = 82508966/7000000 by norm_num, show 8*(82.508966:ℝ)/7 = 660071728/7000000 by norm_num]
  exact sign8 u.1 u.2 v.1 v.2

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Endpoints
