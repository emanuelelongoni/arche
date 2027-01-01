import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Examples

def quarter (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

def squareLength (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

def combination (v : ℤ × ℤ) (k l : ℤ) : ℤ × ℤ :=
  (k * v.1 + l * (quarter v).1, k * v.2 + l * (quarter v).2)

def reached (v w : ℤ × ℤ) : Prop :=
  ∃ k l : ℤ, combination v k l = w

def generates (v : ℤ × ℤ) : Prop := ∀ w : ℤ × ℤ, reached v w

private theorem unit_coordinates (a : ℤ) (bound : a ^ 2 ≤ 1) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  by_contra! h
  have far : a ≤ -2 ∨ 2 ≤ a := by omega
  rcases far with below | above
  · nlinarith [mul_nonneg (show 0 ≤ -a - 2 by omega) (show 0 ≤ -a + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)]

private theorem shortest (v : ℤ × ℤ) (nonzero : v ≠ 0) : 1 ≤ squareLength v := by
  rcases v with ⟨x, y⟩
  change 1 ≤ x ^ 2 + y ^ 2
  by_contra! short
  have zeroSum : x ^ 2 + y ^ 2 = 0 := by
    have := sq_nonneg x
    have := sq_nonneg y
    omega
  have hx : x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)
  have hy : y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y)
  have x0 : x = 0 := by nlinarith [hx]
  have y0 : y = 0 := by nlinarith [hy]
  exact nonzero (Prod.ext x0 y0)

private theorem shortest_exact (v : ℤ × ℤ) :
    squareLength v = 1 ↔ v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) := by
  rcases v with ⟨x, y⟩
  change x ^ 2 + y ^ 2 = 1 ↔ _
  constructor
  · intro hs
    have hx := unit_coordinates x (by linarith [sq_nonneg y, hs])
    have hy := unit_coordinates y (by linarith [sq_nonneg x, hs])
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at *
  · rintro (h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num

private theorem twoOne (x y : ℤ) : reached (2, 1) (x, y) ↔ 5 ∣ 2 * x + y := by
  constructor
  · rintro ⟨k, l, h⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    simp [quarter] at hx hy
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, 2 * k - x, Prod.ext ?_ ?_⟩ <;>
      simp [combination, quarter] <;> omega

theorem basisFromAShortestShift :
    (∀ v : ℤ × ℤ, v ≠ 0 → 1 ≤ squareLength v) ∧
    (∀ v : ℤ × ℤ, squareLength v = 1 ↔ v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) ∧
    (∀ v : ℤ × ℤ, squareLength v = 1 → generates v) ∧
    generates (1, 0) ∧ ¬ generates (1, 1) ∧ generates (0, -1) ∧ ¬ generates (2, 1) ∧
    (∀ w, reached (1, 1) w → Even (w.1 + w.2)) ∧
    (∀ x y, reached (2, 1) (x, y) ↔ 5 ∣ 2 * x + y) ∧
    (∀ r : ℤ, 0 ≤ r → r < 5 → ∃ w : ℤ × ℤ, (2 * w.1 + w.2) % 5 = r) := by
  have g10 : generates (1, 0) := by
    rintro ⟨x, y⟩
    exact ⟨x, y, by simp [combination, quarter]⟩
  have g0n1 : generates (0, -1) := by
    rintro ⟨x, y⟩
    exact ⟨-y, x, by simp [combination, quarter]⟩
  have evenSum (w) (h : reached (1, 1) w) : Even (w.1 + w.2) := by
    obtain ⟨k, l, rfl⟩ := h
    exact ⟨k, by simp [combination, quarter]; omega⟩
  have ng11 : ¬ generates (1, 1) := by
    intro g
    obtain ⟨k, hk⟩ := evenSum (1, 0) (g (1, 0))
    norm_num at hk
    omega
  have ng21 : ¬ generates (2, 1) := fun g => by
    have h := (twoOne 1 0).1 (g (1, 0))
    norm_num at h
  refine ⟨shortest, shortest_exact, ?_, g10, ng11, g0n1, ng21, evenSum, twoOne, ?_⟩
  · intro v hv
    rcases (shortest_exact v).1 hv with rfl | rfl | rfl | rfl
    · exact g10
    · rintro ⟨x, y⟩
      exact ⟨-x, -y, by simp [combination, quarter]⟩
    · rintro ⟨x, y⟩
      exact ⟨y, -x, by simp [combination, quarter]⟩
    · exact g0n1
  · intro r hr0 hr5
    exact ⟨(0, r), by simpa using Int.emod_eq_of_lt hr0 hr5⟩

noncomputable def glide (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 3 / 2, 4 - p.2)

theorem squareOfAGlide :
    (∀ x y : ℝ, glide (glide (x, y)) = (x + 3, y)) ∧
    (∀ x : ℝ, glide (x, 2) = (x + 3 / 2, 2)) ∧
    (∀ x y : ℝ, (glide (x, y)).2 = y ↔ y = 2) := by
  constructor
  · intro x y
    apply Prod.ext <;> dsimp [glide] <;> ring
  · constructor
    · intro x
      simp [glide]
      norm_num
    · intro x y
      change 4 - y = y ↔ y = 2
      constructor <;> intro hy <;> linarith

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Examples
