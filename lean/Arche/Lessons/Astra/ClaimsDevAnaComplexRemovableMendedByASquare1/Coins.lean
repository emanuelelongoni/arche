import Mathlib

open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Coins

abbrev Pay (n : ℕ) := {p : ℕ × ℕ × ℕ // p.1 + 2 * p.2.1 + 3 * p.2.2 = n}

private def small (n : ℕ) (h : n < 3) : Pay n ≃ Fin (n / 2 + 1) where
  toFun p := ⟨p.val.2.1, by have := p.property; omega⟩
  invFun y := ⟨(n - 2 * y.val, y.val, 0), by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨x,y,z⟩,e⟩
    simp at e ⊢
    omega
  right_inv := by intro y; rfl

-- Separate the payments with no threes from those with at least one.
private def split (n : ℕ) : Pay (n + 3) ≃ Fin ((n + 3) / 2 + 1) ⊕ Pay n where
  toFun p := if h : p.val.2.2 = 0 then
    Sum.inl ⟨p.val.2.1, by have := p.property; omega⟩
    else Sum.inr ⟨(p.val.1, p.val.2.1, p.val.2.2 - 1), by have := p.property; dsimp; omega⟩
  invFun := Sum.elim (fun y => ⟨(n + 3 - 2*y.val,y.val,0), by dsimp; omega⟩)
    (fun p => ⟨(p.val.1,p.val.2.1,p.val.2.2+1), by have := p.property; dsimp; omega⟩)
  left_inv := by
    rintro ⟨⟨x,y,z⟩,e⟩
    cases z <;> simp at e ⊢ <;> omega
  right_inv := by
    rintro (y|⟨⟨x,y,z⟩,e⟩) <;> simp

private theorem finite (n : ℕ) : Finite (Pay n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · exact Finite.of_equiv _ (small n h).symm
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    haveI := ih k (by omega)
    exact Finite.of_equiv _ (split k).symm

private lemma step (n : ℕ) : Nat.card (Pay (n + 3)) =
    (n + 3) / 2 + 1 + Nat.card (Pay n) := by
  haveI := finite n
  rw [Nat.card_congr (split n), Nat.card_sum, Nat.card_fin]

private lemma increment (n : ℕ) :
    (↑((n + 3) / 2 + 1 : ℕ) : ℝ) = n / 2 + 9 / 4 - (-1 : ℝ)^n / 4 := by
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · rw [h, show (k+k+3)/2+1 = k+2 by omega, ← two_mul, pow_mul]
    push_cast
    norm_num
    ring
  · rw [h, show (2*k+1+3)/2+1 = k+3 by omega, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

private lemma formula (n : ℕ) :
    (Nat.card (Pay n) : ℝ) = ((n:ℝ)+3)^2/12 - 7/72 + (-1:ℝ)^n/8 +
       2/9 * cos (2 * π * n / 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · rw [Nat.card_congr (small n h), Nat.card_fin]
      have a : cos (2 * π / 3) = -(1/2) := by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      have b : cos (2 * π * 2 / 3) = -(1/2) := by
        rw [show 2 * π * 2 / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
      interval_cases n <;> norm_num [a,b]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    rw [step, Nat.cast_add, increment, ih k (by omega), Nat.cast_add, Nat.cast_ofNat,
      show 2 * π * ((k:ℝ)+3) / 3 = 2 * π * k / 3 + 2 * π by ring, cos_add_two_pi,
      pow_add]
    ring

theorem certificate (n : ℕ) :
    Finite (Pay n) ∧
    (Nat.card (Pay n) : ℝ) = ((n:ℝ)+3)^2/12 - 7/72 + (-1:ℝ)^n/8 +
       2/9 * cos (2 * π * n / 3) ∧
    |(Nat.card (Pay n) : ℝ) - ((n:ℝ)+3)^2/12| ≤ 4/9 ∧
    round (((n:ℝ)+3)^2/12) = (Nat.card (Pay n) : ℤ) := by
  have b := abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])
  have c := abs_le.mp (abs_cos_le_one (2 * π * n / 3))
  have err : |(Nat.card (Pay n) : ℝ) - ((n:ℝ)+3)^2/12| ≤ 4/9 := by
    rw [formula, abs_le]
    constructor <;> linarith
  refine ⟨finite n, formula n, err, ?_⟩
  rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
  rw [abs_le] at err
  constructor <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Coins
