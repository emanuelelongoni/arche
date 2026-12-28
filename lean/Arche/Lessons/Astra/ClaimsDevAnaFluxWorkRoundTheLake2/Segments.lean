import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Segments
noncomputable section
open intervalIntegral

abbrev Pt := ℝ × ℝ
def work (F : Pt → Pt) (a b : Pt) :=
  ∫ t in (0:ℝ)..1,
    let p := (a.1 + t*(b.1-a.1), a.2 + t*(b.2-a.2))
    (F p).1 * (b.1-a.1) + (F p).2 * (b.2-a.2)

def hill (p : Pt) := p.1^2 + 3*p.2
def slope (p : Pt) : Pt := (2*p.1,3)
def wind (p : Pt) : Pt := (0,p.1)

lemma linear (a b : ℝ) : (∫ t in (0:ℝ)..1, a + t*b) = a + b/2 := by
  rw [integral_add intervalIntegrable_const ((show Continuous (fun t : ℝ => t*b) by fun_prop).intervalIntegrable _ _),
    integral_const,integral_mul_const,integral_id]
  simp
  ring

lemma change (a b : Pt) : work slope a b = hill b - hill a := by
  calc
    _ = ∫ t in (0:ℝ)..1, (2*a.1*(b.1-a.1) + 3*(b.2-a.2)) + t*(2*(b.1-a.1)^2) := by
      unfold work
      apply integral_congr
      intro t _
      dsimp [slope]
      ring
    _ = _ := by rw [linear]; unfold hill; ring

theorem ways :
    work slope (0,0) (2,1) = 7 ∧
    work slope (0,0) (2,0) + work slope (2,0) (2,1) = 7 ∧
    work slope (0,0) (1,0) + work slope (1,0) (1,1) +
    work slope (1,1) (0,1) + work slope (0,1) (0,0) = 0 := by
  norm_num [change,hill]

lemma side (a b : Pt) : work wind a b = (a.1 + b.1)/2 * (b.2-a.2) := by
  calc
    _ = ∫ t in (0:ℝ)..1, a.1*(b.2-a.2) + t*((b.1-a.1)*(b.2-a.2)) := by
      unfold work
      apply integral_congr
      intro t _
      dsimp [wind]
      ring
    _ = _ := by rw [linear]; ring

theorem triangle :
    work wind (0,0) (2,0) = 0 ∧
    work wind (2,0) (2,3) = 6 ∧
    work wind (2,3) (0,0) = -3 ∧
    work wind (0,0) (2,0) + work wind (2,0) (2,3) + work wind (2,3) (0,0) = 3 := by
  norm_num [side]
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Segments
