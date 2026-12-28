import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Certified
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slopes

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Cusp
open Check Bisect
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def entry (n : ℕ) (l u : ℤ) : Prop :=
  ∃ v, IsGreatest (Set.range (fun x => |Even.f x - Slope.wave n Even.f x|)) v ∧
      (l : ℝ)/S < v ∧ v < (u:ℝ)/S

lemma join {f : ℕ → ℕ → Bool} {n p d : ℕ}
    (a : test f n (2*p) (2*d) = true)
    (b : test f n (2*p+1) (2*d) = true) : test f (n+1) p d = true := by
  rw [test, a, b]
  simp

theorem piece4_0 : test (ok 4 (2650*10^28)) 14 0 1 = true := by decide +kernel

theorem result4 : entry 4 (2550*10^28) (2650*10^28) :=
  Certified.certified 4 14 (2550*10^28) (2650*10^28) (by decide +kernel) piece4_0

theorem piece8_0 : test (ok 8 (1350*10^28)) 14 0 1 = true := by decide +kernel

theorem result8 : entry 8 (1250*10^28) (1350*10^28) :=
  Certified.certified 8 14 (1250*10^28) (1350*10^28) (by decide +kernel) piece8_0

theorem piece16_0 : test (ok 16 (635*10^28)) 13 0 2 = true := by decide +kernel

theorem piece16_1 : test (ok 16 (635*10^28)) 13 1 2 = true := by decide +kernel

theorem result16 : entry 16 (625*10^28) (635*10^28) :=
  Certified.certified 16 14 (625*10^28) (635*10^28) (by decide +kernel) (join (p := 0) (d := 1) piece16_0 piece16_1)

theorem piece32_0 : test (ok 32 (325*10^28)) 12 0 4 = true := by decide +kernel

theorem piece32_1 : test (ok 32 (325*10^28)) 12 1 4 = true := by decide +kernel

theorem piece32_2 : test (ok 32 (325*10^28)) 12 2 4 = true := by decide +kernel

theorem piece32_3 : test (ok 32 (325*10^28)) 12 3 4 = true := by decide +kernel

theorem result32 : entry 32 (315*10^28) (325*10^28) :=
  Certified.certified 32 14 (315*10^28) (325*10^28) (by decide +kernel) (join (p := 0) (d := 1) (join (p := 0) (d := 2) piece32_0 piece32_1) (join (p := 1) (d := 2) piece32_2 piece32_3))

/-- Rounded error brackets, expressed in units of 10⁻³². -/
theorem certificate :
    entry 4 (2550*10^28) (2650*10^28) ∧
    entry 8 (1250*10^28) (1350*10^28) ∧
    entry 16 (625*10^28) (635*10^28) ∧
    entry 32 (315*10^28) (325*10^28) :=
  ⟨result4,result8,result16,result32⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Cusp

