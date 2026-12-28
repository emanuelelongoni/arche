import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Rounded

def roundTenth (x : ℤ) : ℤ :=
  let q := x / 10
  let r := x % 10
  if r < 5 ∨ (r = 5 ∧ q % 2 = 0) then q else q + 1

theorem nearest (x y : ℤ) :
    |x - 10 * roundTenth x| ≤ |x - 10 * y| ∧
    (|x - 10 * roundTenth x| = |x - 10 * y| → y ≠ roundTenth x →
      Even (roundTenth x) ∧ ¬Even y) := by
  simp only [roundTenth, Int.even_iff, abs_eq_max_neg]
  split <;> omega

abbrev Point := ℤ × ℤ

def step (x : Point) : Point :=
  let p := x.2 - roundTenth x.1
  (x.1 + roundTenth p, p)

def start : Point := (1000, 0)

/-- Check a block including the left endpoint but excluding the right one. -/
def check : ℕ → Point → Point → Bool
  | 0, x, y => x == y
  | n+1, x, y => x != start && check n (step x) y

def Block (n : ℕ) (x y : Point) : Prop :=
  step^[n] x = y ∧ ∀ i < n, step^[i] x ≠ start

theorem checked {n : ℕ} {x y : Point} (h : check n x y = true) : Block n x y := by
  induction n generalizing x with
  | zero => exact ⟨by simpa [check] using h, by simp⟩
  | succ n ih =>
    simp only [check, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨e, a⟩ := ih h.2
    refine ⟨e, ?_⟩
    rintro (_|i) hi
    · exact h.1
    · exact a i (by omega)

theorem Block.append {n m : ℕ} {x y z : Point} (a : Block n x y) (b : Block m y z) :
    Block (n+m) x z := by
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, a.1, b.1], ?_⟩
  intro i hi
  by_cases h : i < n
  · exact a.2 i h
  · rw [show i = (i-n)+n by omega, Function.iterate_add_apply, a.1]
    exact b.2 (i-n) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg0 : Block 97 (990, -100) (-909, 367) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg1 : Block 97 (-909, 367) (759, -607) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg2 : Block 97 (759, -607) (-557, 798) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg3 : Block 97 (-557, 798) (310, -929) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg4 : Block 97 (310, -929) (-39, 999) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg5 : Block 97 (-39, 999) (-237, -985) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg6 : Block 97 (-237, -985) (492, 889) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg7 : Block 97 (492, 889) (-710, -734) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg8 : Block 97 (-710, -734) (872, 525) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg9 : Block 97 (872, 525) (-973, -272) :=
  checked (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem leg10 : Block 97 (-973, -272) (1000, 0) :=
  checked (by decide +kernel)

/-- The rounding rule chooses a nearest integer (distances scaled by 10),
with the even one selected in every tie. Step 1068 is the first return. -/
theorem certificate :
    (∀ x y : ℤ, |x - 10 * roundTenth x| ≤ |x - 10 * y| ∧
      (|x - 10 * roundTenth x| = |x - 10 * y| → y ≠ roundTenth x →
        Even (roundTenth x) ∧ ¬Even y)) ∧
    step^[1068] start = start ∧
    ∀ n : ℕ, 0 < n → n < 1068 → step^[n] start ≠ start := by
  have hs : step start = (990,-100) := by decide +kernel
  have run :=
    leg0.append <| leg1.append <| leg2.append <| leg3.append <| leg4.append <|
    leg5.append <| leg6.append <| leg7.append <| leg8.append <| leg9.append leg10
  have h : Block 1067 (step start) start := by rw [hs]; exact run
  refine ⟨nearest, ?_, ?_⟩
  · rw [show 1068 = 1067 + 1 by rfl, Function.iterate_succ_apply]
    exact h.1
  · rintro (_|n) hn hi
    · omega
    · rw [Function.iterate_succ_apply]
      exact h.2 n (by omega)

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Rounded
