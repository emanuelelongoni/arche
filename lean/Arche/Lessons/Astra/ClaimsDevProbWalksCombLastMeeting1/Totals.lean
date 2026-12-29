import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.CombChecks
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Moments

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Totals
noncomputable section

open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Shared Moments CombChecks

def sums (s : List ((Nat × Nat) × (Nat × Nat × Nat))) (M W : Nat) : Prop :=
  (s.map (fun p => p.2.1)).sum = 0 ∧
  (s.map (fun p => p.1.2 * p.2.2.1)).sum = M ∧
  (s.map (fun p => p.1.2 * p.2.2.2)).sum = W

def Total (n M W : Nat) : Prop :=
  sums (nodes.map (fun p => (p, sample p.1 n))) M W

set_option maxHeartbeats 600000

theorem t10 : Total 10 3778902410466625542211974392467361 3584321781847365055162878856652567 := by
  simp only [Total,nodes,List.map_cons,List.map_nil,
    s0_10, s1_10, s2_10, s3_10, s4_10, s5_10, s6_10, s7_10,
    s8_10, s9_10, s10_10, s11_10, s12_10, s13_10, s14_10, s15_10]
  unfold sums
  decide +kernel

theorem t100 : Total 100 6154187695043100079794722326281131 4913007491953118171432829911732884 := by
  simp only [Total,nodes,List.map_cons,List.map_nil,
    s0_100, s1_100, s2_100, s3_100, s4_100, s5_100, s6_100, s7_100,
    s8_100, s9_100, s10_100, s11_100, s12_100, s13_100, s14_100, s15_100]
  unfold sums
  decide +kernel

theorem t1000 : Total 1000 9936807527574152260271903265965041 5888056044907480573885865253737612 := by
  simp only [Total,nodes,List.map_cons,List.map_nil,
    s0_1000, s1_1000, s2_1000, s3_1000, s4_1000, s5_1000, s6_1000, s7_1000,
    s8_1000, s9_1000, s10_1000, s11_1000, s12_1000, s13_1000, s14_1000, s15_1000]
  unfold sums
  decide +kernel

theorem t10000 : Total 10000 16373279244384076804874837001011740 6548438130999478858063176999232108 := by
  simp only [Total,nodes,List.map_cons,List.map_nil,
    s0_10000, s1_10000, s2_10000, s3_10000, s4_10000, s5_10000, s6_10000, s7_10000,
    s8_10000, s9_10000, s10_10000, s11_10000, s12_10000, s13_10000, s14_10000, s15_10000]
  unfold sums
  decide +kernel

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Totals
