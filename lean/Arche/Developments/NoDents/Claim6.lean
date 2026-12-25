import Arche.Lessons.First.W5Near.Hexagon
import Arche.Lessons.First.W5Near.UnitBall

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.near.unit-ball.no-dents`, stated in the pause
"How long is a circle?": the edges of the diamond and of the hexagon, each measured with its own
length.

`UnitBall.one (x, y)` is `|x| + |y|`, and `Hexagon.h (x, y)` is the largest of `|x|`, `|y|` and
`|x - y|`.
-/

open Arche.Lessons.First.W5Near
open NormMetric (IsNorm)
open UnitBall (one ball)
open Hexagon (h)

/-- The corners of the diamond, in their order. -/
def diamond : Fin 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The corners of the hexagon, in their order. -/
def hexagon : Fin 6 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]

/-- For a norm and a vector of length `1`, the largest distance of two vectors of the ball is `2`. -/
theorem diameter {N : ℝ × ℝ → ℝ} (hN : IsNorm ℝ N) {e : ℝ × ℝ} (he : N e = 1) :
    IsGreatest {r | ∃ v ∈ ball N, ∃ w ∈ ball N, r = N (w - v)} 2 := by
  refine ⟨⟨-e, ?_, e, he.le, ?_⟩, ?_⟩
  · change N (-e) ≤ 1
    rw [hN.neg, he]
  · rw [sub_neg_eq_add, ← two_smul ℝ e, hN.smul, he]
    norm_num
  · rintro r ⟨v, hv, w, hw, rfl⟩
    have := hN.add_le w (-v)
    rw [hN.neg, ← sub_eq_add_neg] at this
    have a : N v ≤ 1 := hv
    have b : N w ≤ 1 := hw
    linarith

/-- The claim `m6`, with the diameters and the two numbers in the place of `π`. -/
theorem certificate :
    -- the diamond is the unit ball of `|x| + |y|`, and each of its four sides has the length `2`
    (IsNorm ℝ one ∧ ball one = convexHull ℝ (Set.range diamond) ∧
      (∀ i, one (diamond (i + 1) - diamond i) = 2) ∧
      IsGreatest {r | ∃ v ∈ ball one, ∃ w ∈ ball one, r = one (w - v)} 2 ∧
      (∑ i, one (diamond (i + 1) - diamond i)) / 2 = 4) ∧
    -- the hexagon is the unit ball of `h`, and each of its six sides has the length `1`
    ((∀ x y : ℝ, h (x, y) = max (max |x| |y|) |x - y|) ∧
      IsNorm ℝ h ∧ ball h = convexHull ℝ (Set.range hexagon) ∧
      (∀ i, h (hexagon (i + 1) - hexagon i) = 1) ∧
      IsGreatest {r | ∃ v ∈ ball h, ∃ w ∈ ball h, r = h (w - v)} 2 ∧
      (∑ i, h (hexagon (i + 1) - hexagon i)) / 2 = 3) := by
  have d : ∀ i, one (diamond (i + 1) - diamond i) = 2 := by
    intro i
    fin_cases i <;> norm_num [one, diamond]
  have e : ∀ i, h (hexagon (i + 1) - hexagon i) = 1 := by
    intro i
    fin_cases i <;> norm_num [h, hexagon, Fin.add_def]
  have rd : Set.range diamond = {((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1), (0, -1)} := by
    ext v
    simp only [diamond, Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    simp [eq_comm]
    tauto
  have rh : Set.range hexagon = Hexagon.corners := by
    ext v
    simp only [hexagon, Hexagon.corners, Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    simp [eq_comm]
  refine ⟨⟨UnitBall.one_isNorm, by rw [rd, UnitBall.ball_one], d,
      diameter UnitBall.one_isNorm (e := (1, 0)) (by simp [one]), ?_⟩,
    fun _ _ => rfl, Hexagon.h_isNorm, by rw [rh, ← Hexagon.ball_eq]; rfl, e,
      diameter Hexagon.h_isNorm (e := (1, 0)) (by simp [h]), ?_⟩
  · simp only [d]; norm_num
  · simp only [e]; norm_num

end Arche.Developments.NoDents.Claim6
