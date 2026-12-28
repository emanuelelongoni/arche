import Arche.Lessons.CertFour.LinEuclidean.HeisenbergGroup

namespace Arche.Lessons.CertFour.LinEuclidean.CentralCommutator
open HeisenbergGroup
open scoped commutatorElement

section rule
variable {G : Type*} [Group G] {u w d : G}

/-- `w^k u = d^k u w^k` when `d = [w, u]` commutes with `w`. -/
lemma move (hd : d = ⁅w, u⁆) (dw : Commute d w) (k : ℕ) : w ^ k * u = d ^ k * u * w ^ k := by
  have wu : w * u = d * (u * w) := by rw [hd, commutatorElement_def]; group
  induction k with
  | zero => simp
  | succ k ih =>
    calc w ^ (k + 1) * u = w * (w ^ k * u) := by rw [pow_succ', mul_assoc]
      _ = w * d ^ k * u * w ^ k := by rw [ih]; simp only [mul_assoc]
      _ = d ^ k * (w * u) * w ^ k := by rw [← (dw.pow_left k).eq]; simp only [mul_assoc]
      _ = d ^ (k + 1) * u * w ^ (k + 1) := by
        rw [wu, pow_succ, pow_succ' w]; simp only [mul_assoc]

/-- The rule `(u w)^k = u^k w^k d^(k choose 2)` for a commutator `d = [w, u]` that commutes with both. -/
theorem generalRule (hd : d = ⁅w, u⁆) (du : Commute d u) (dw : Commute d w) (k : ℕ) :
    (u * w) ^ k = u ^ k * w ^ k * d ^ k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    have dc : Commute (d ^ k.choose 2) (u * w) := (du.mul_right dw).pow_left _
    calc (u * w) ^ (k + 1) = u ^ k * w ^ k * (d ^ k.choose 2 * (u * w)) := by
          rw [pow_succ, ih, mul_assoc]
      _ = u ^ k * (w ^ k * u) * w * d ^ k.choose 2 := by rw [dc.eq]; simp only [mul_assoc]
      _ = u ^ k * d ^ k * u * w ^ k * w * d ^ k.choose 2 := by
          rw [move hd dw]; simp only [mul_assoc]
      _ = d ^ k * (u ^ k * u) * (w ^ k * w) * d ^ k.choose 2 := by
          rw [← ((du.pow_pow k k)).eq]; simp only [mul_assoc]
      _ = u ^ (k + 1) * w ^ (k + 1) * (d ^ k * d ^ k.choose 2) := by
          rw [← pow_succ, ← pow_succ, mul_assoc (d ^ k),
            (((du.pow_right (k + 1)).mul_right (dw.pow_right (k + 1))).pow_left k).eq, mul_assoc]
      _ = _ := by rw [← pow_add, ch]
end rule

variable {R : Type*} [CommRing R]

/-- Elements `(a, 0, 0)` multiply by adding the first coordinate. -/
lemma pow_first (a : R) (k : ℕ) : el a 0 0 ^ k = el (k * a) 0 0 := by
  induction k with
  | zero => rw [pow_zero, el_one, el_inj]; simp
  | succ k ih => rw [pow_succ, ih, el_mul, el_inj]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Elements `(0, b, e)` multiply by adding the second and third. -/
lemma pow_second (b e : R) (k : ℕ) : el 0 b e ^ k = el 0 (k * b) (k * e) := by
  induction k with
  | zero => rw [pow_zero, el_one, el_inj]; simp
  | succ k ih => rw [pow_succ, ih, el_mul, el_inj]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `k² - k = 2 (k choose 2)`, in any commutative ring. -/
lemma choose_cast (k : ℕ) : ((k : R)) ^ 2 - k = 2 * (k.choose 2 : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

/-- grp.linear.heisenberg-over-prime-fields.proof-split-off-a-central-commutator -/
theorem powerFormula (R : Type*) [CommRing R] (k : ℕ) (a b c : R) :
    el a b c ^ k = el (k * a) (k * b) (k * c + (k.choose 2 : ℕ) * (a * b)) := by
  have split : el a b c = el a 0 0 * el 0 b (c - a * b) := by
    rw [el_mul, el_inj]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have hd : el 0 0 (-(a * b)) = ⁅el 0 b (c - a * b), el a 0 0⁆ := by
    rw [el_comm, el_inj]; refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [split, generalRule hd (el_central _ _ _ _) (el_central _ _ _ _), pow_first, pow_second,
    pow_second, el_mul, el_mul, el_inj]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · linear_combination (a * b) * choose_cast (R := R) k

end Arche.Lessons.CertFour.LinEuclidean.CentralCommutator
