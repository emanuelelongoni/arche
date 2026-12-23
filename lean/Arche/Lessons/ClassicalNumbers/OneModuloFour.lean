import Arche.Lessons.ClassicalNumbers.Shared
import Arche.Lessons.ClassicalNumbers.TwoInvolutions
import Arche.Lessons.SumsOfSquares.Which

/-!
# Twenty-one is one modulo four and not a sum of two squares

The number 21 refutes the claim for all numbers that are one modulo four. For 21 the walk
between the two symmetries of the windmills ends at a second fixed point of `g`.
-/

namespace Arche.Lessons.ClassicalNumbers.OneModuloFour

open Shared TwoInvolutions

/-- If one of two squares with the sum `21` is at most `10`, it is `0`, `1`, `4` or `9`, and the
other one would be `21`, `20`, `17` or `12`. -/
lemma no_small {x y : ℤ} (h : x ^ 2 + y ^ 2 = 21) (hx : x ^ 2 ≤ 10) : False := by
  have hx₁ : x ≤ 3 := by nlinarith
  have hx₂ : -3 ≤ x := by nlinarith
  have small : x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 ∨ x ^ 2 = 9 := by
    interval_cases x <;> norm_num
  have other : y ^ 2 = 21 ∨ y ^ 2 = 20 ∨ y ^ 2 = 17 ∨ y ^ 2 = 12 := by omega
  have hy₁ : y ≤ 4 := by rcases other with e | e | e | e <;> nlinarith
  have hy₂ : -4 ≤ y := by rcases other with e | e | e | e <;> nlinarith
  interval_cases y <;> omega

/-- `21 = 4 · 5 + 1` is not a sum of two squares. -/
theorem not_sum : ¬ ∃ x y : ℤ, (21 : ℤ) = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, h⟩
  rcases le_or_gt (x ^ 2) 10 with hx | hx
  · exact no_small h.symm hx
  · exact no_small (x := y) (y := x) (by linarith) (by omega)

lemma odd21 : Odd (21 : ℤ) := by decide

lemma not_square21 : ¬ IsSquare (21 : ℤ) := by
  rintro ⟨r, h⟩
  have h₁ : r ≤ 4 := by nlinarith
  have h₂ : -4 ≤ r := by nlinarith
  interval_cases r <;> omega

/-- As `n` is odd and not a square, `g` is a symmetry on the set of triples. -/
theorem symmetry {n : ℤ} (hodd : Odd n) (hsq : ¬ IsSquare n) :
    ∀ s ∈ windmills n, g s ∈ windmills n ∧ g (g s) = s := by
  rintro ⟨x, y, z⟩ hs
  have hc := cases_of_mem hodd hsq hs
  obtain ⟨hx, hy, hz, h⟩ := hs
  dsimp only at hx hy hz h
  rcases hc with c | ⟨c₁, c₂⟩ | c
  · rw [g_first c, g_third hz (by omega) (by omega)]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; omega
    · exact hz
    · dsimp only; omega
    · dsimp only; rw [← h]; ring
    · ext <;> dsimp only <;> ring
  · rw [g_second c₁ c₂, g_second (by omega) (by omega)]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; omega
    · exact hy
    · dsimp only; omega
    · dsimp only; rw [← h]; ring
    · ext <;> dsimp only <;> ring
  · rw [g_third hy hz c, g_first (by omega)]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · exact hy
    · dsimp only; rw [← h]; ring
    · ext <;> dsimp only <;> ring

/-- The fixed points of `g` are the triples with `x = y`. -/
theorem fixed_iff {n x y z : ℤ} (hodd : Odd n) (hsq : ¬ IsSquare n)
    (hs : (x, y, z) ∈ windmills n) : g (x, y, z) = (x, y, z) ↔ x = y := by
  have hc := cases_of_mem hodd hsq hs
  obtain ⟨hx, hy, hz, -⟩ := hs
  dsimp only at hx hy hz
  constructor
  · intro e
    rcases hc with c | ⟨c₁, c₂⟩ | c
    · rw [g_first c, Prod.mk.injEq] at e; omega
    · rw [g_second c₁ c₂, Prod.mk.injEq] at e; omega
    · rw [g_third hy hz c, Prod.mk.injEq] at e; omega
  · rintro rfl
    rw [g_second (by omega) (by omega)]
    ext <;> dsimp only <;> ring

/-- The two factorisations `21 = 1 · 21 = 3 · 7`, with the smaller factor in front. -/
lemma factorisations {a b : ℤ} (ha : 0 < a) (hab : a < b) (h : a * b = 21) :
    (a = 1 ∧ b = 21) ∨ (a = 3 ∧ b = 7) := by
  have : a ≤ 4 := by nlinarith
  interval_cases a <;> omega

/-- The fixed points of `g` for `21` are `(1, 1, 5)` and `(3, 3, 1)`: such a triple gives the
factorisation `21 = x(x + 4z)`. -/
theorem fixed_points :
    {s ∈ windmills 21 | g s = s} = {((1, 1, 5) : ℤ × ℤ × ℤ), (3, 3, 1)} := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, e⟩
    obtain rfl := (fixed_iff odd21 not_square21 hs).mp e
    obtain ⟨hx, -, hz, h⟩ := hs
    dsimp only at hx hz h
    have h' : x * (x + 4 * z) = 21 := by rw [← h]; ring
    rcases factorisations hx (by omega) h' with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [windmills, g]

/-- The four triples of positive integers with `x² + 4yz = 21`. -/
theorem triples :
    windmills 21 = {((1, 1, 5) : ℤ × ℤ × ℤ), (1, 5, 1), (3, 1, 3), (3, 3, 1)} := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hz, h⟩
    dsimp only at hx hy hz h
    have hyz : 0 < y * z := mul_pos hy hz
    have hx' : x ≤ 4 := by nlinarith
    have hy' : y ≤ 5 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [windmills]

/-- The number of triples is four, which is even. -/
theorem count : (windmills 21).ncard = 4 := by
  rw [triples, show ({((1, 1, 5) : ℤ × ℤ × ℤ), (1, 5, 1), (3, 1, 3), (3, 3, 1)} : Set _) =
    (({(1, 1, 5), (1, 5, 1), (3, 1, 3), (3, 3, 1)} : Finset (ℤ × ℤ × ℤ)) : Set _) by simp,
    Set.ncard_coe_finset]
  rfl

/-- The exchange of `y` and `z` is a symmetry on the set and has no fixed point there. -/
theorem exchange : ∀ s ∈ windmills 21, f s ∈ windmills 21 ∧ f (f s) = s ∧ f s ≠ s := by
  intro s hs
  rw [triples] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl <;> simp [f]

/-- The walk `(1,1,5) → (1,5,1) → (3,1,3) → (3,3,1)`, with `f`, `g`, `f`; the next step, with
`g`, is the first standstill. -/
theorem walk_twenty_one :
    f (1, 1, 5) = (1, 5, 1) ∧ g (1, 5, 1) = (3, 1, 3) ∧ f (3, 1, 3) = (3, 3, 1) ∧
    walk f g (1, 1, 5) 0 = (1, 1, 5) ∧ walk f g (1, 1, 5) 1 = (1, 5, 1) ∧
    walk f g (1, 1, 5) 2 = (3, 1, 3) ∧ walk f g (1, 1, 5) 3 = (3, 3, 1) ∧
    IsLeast {m | walk f g (1, 1, 5) (m + 1) = walk f g (1, 1, 5) m} 3 ∧
    g (3, 3, 1) = (3, 3, 1) := by
  have w₁ : walk f g (1, 1, 5) 1 = (1, 5, 1) := by decide
  have w₂ : walk f g (1, 1, 5) 2 = (3, 1, 3) := by decide
  have w₃ : walk f g (1, 1, 5) 3 = (3, 3, 1) := by decide
  have w₄ : walk f g (1, 1, 5) 4 = (3, 3, 1) := by decide
  refine ⟨by decide, by decide, by decide, rfl, w₁, w₂, w₃, ⟨w₄.trans w₃.symm, ?_⟩, by decide⟩
  intro m hm
  by_contra! h
  revert hm
  interval_cases m <;> decide

/-- The true criterion, applied to `21`: the primes `3` and `7` are `3` modulo `4` and divide
`21` to the first power. -/
theorem criterion :
    (∀ n : ℕ, 0 < n → ((∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2) ↔
      ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q))) ∧
    21 = 3 * 7 ∧ Nat.Prime 3 ∧ Nat.Prime 7 ∧ 3 % 4 = 3 ∧ 7 % 4 = 3 ∧
    (21 : ℕ).factorization 3 = 1 ∧ (21 : ℕ).factorization 7 = 1 := by
  have p₃ : Nat.Prime 3 := by norm_num
  have p₇ : Nat.Prime 7 := by norm_num
  have e : (21 : ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 7 1 := by
    rw [show 21 = 3 * 7 by rfl, Nat.factorization_mul (by decide) (by decide),
      p₃.factorization, p₇.factorization]
  refine ⟨fun n hn => SumsOfSquares.Which.which hn, rfl, p₃, p₇, rfl, rfl, ?_, ?_⟩ <;>
    rw [e] <;> simp

/-- Certifies nt.second-proofs.false-one-modulo-four.witness. First the refutation: `21` is one
modulo four and not a sum of two squares. Then the place where the proof for primes fails: `g` is
a symmetry on the triples, with exactly two fixed points; there are four triples, and `f` has no
fixed point; the walk ends at the second fixed point of `g`. The last part of the atom is
`criterion`. -/
theorem oneModuloFour :
    ((21 : ℤ) = 4 * 5 + 1 ∧ (¬ ∃ x y : ℤ, (21 : ℤ) = x ^ 2 + y ^ 2) ∧
      ¬ ∀ n : ℤ, 1 ≤ n → n ≡ 1 [ZMOD 4] → ∃ x y : ℤ, n = x ^ 2 + y ^ 2) ∧
    (∀ s ∈ windmills 21, g s ∈ windmills 21 ∧ g (g s) = s) ∧
    {s ∈ windmills 21 | g s = s} = {(1, 1, 5), (3, 3, 1)} ∧
    windmills 21 = {(1, 1, 5), (1, 5, 1), (3, 1, 3), (3, 3, 1)} ∧ (windmills 21).ncard = 4 ∧
    (∀ s ∈ windmills 21, f s ∈ windmills 21 ∧ f (f s) = s ∧ f s ≠ s) ∧
    (walk f g (1, 1, 5) 0 = (1, 1, 5) ∧ walk f g (1, 1, 5) 1 = (1, 5, 1) ∧
      walk f g (1, 1, 5) 2 = (3, 1, 3) ∧ walk f g (1, 1, 5) 3 = (3, 3, 1) ∧
      IsLeast {m | walk f g (1, 1, 5) (m + 1) = walk f g (1, 1, 5) m} 3) := by
  obtain ⟨-, -, -, w₀, w₁, w₂, w₃, w, -⟩ := walk_twenty_one
  exact ⟨⟨by norm_num, not_sum, fun h => not_sum (h 21 (by norm_num) (by decide))⟩,
    symmetry odd21 not_square21, fixed_points, triples, count, exchange, w₀, w₁, w₂, w₃, w⟩

end Arche.Lessons.ClassicalNumbers.OneModuloFour
