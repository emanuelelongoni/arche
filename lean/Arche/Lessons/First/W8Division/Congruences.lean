import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Cancelling in a congruence, and linear congruences

The modulus is an integer `m ≥ 1`, and `d = gcd(c, m)`. The classes modulo `m` are counted by their
remainders in the interval `0 ≤ r < m`.
-/

namespace Arche.Lessons.First.W8Division.Congruences

/-- For `m ≥ 1` the greatest common divisor is at least `1`, so one can divide by it. -/
theorem gcd_pos {m : ℤ} (hm : 1 ≤ m) (c : ℤ) : (0 : ℤ) < Int.gcd c m := by
  exact_mod_cast Int.gcd_pos_of_ne_zero_right c (by omega)

/-- Step 1 of the rule for cancelling: `c/d` and `m/d` are coprime, by Bézout's identity. -/
theorem quotients_coprime {m : ℤ} (hm : 1 ≤ m) (c : ℤ) :
    IsCoprime (c / (Int.gcd c m : ℤ)) (m / (Int.gcd c m : ℤ)) := by
  have hd := gcd_pos hm c
  have bezout := Int.gcd_eq_gcd_ab c m
  obtain ⟨c', hc⟩ := Int.gcd_dvd_left c m
  obtain ⟨m', hm'⟩ := Int.gcd_dvd_right c m
  generalize Int.gcdA c m = x at bezout
  generalize Int.gcdB c m = y at bezout
  generalize (Int.gcd c m : ℤ) = d at *
  have qc : c / d = c' := by rw [hc, Int.mul_ediv_cancel_left _ hd.ne']
  have qm : m / d = m' := by rw [hm', Int.mul_ediv_cancel_left _ hd.ne']
  rw [qc, qm]
  refine ⟨x, y, ?_⟩
  apply mul_left_cancel₀ hd.ne'
  calc d * (x * c' + y * m') = (d * c') * x + (d * m') * y := by ring
    _ = d * 1 := by rw [← hc, ← hm', ← bezout, mul_one]

/-- Step 2 of the rule for cancelling: `m ∣ c(a-b)` if and only if `m/d ∣ a-b`. -/
theorem divides_iff {m : ℤ} (hm : 1 ≤ m) (a b c : ℤ) :
    m ∣ c * (a - b) ↔ m / (Int.gcd c m : ℤ) ∣ a - b := by
  have hd := gcd_pos hm c
  have hcop := quotients_coprime hm c
  have hc := Int.mul_ediv_cancel' (Int.gcd_dvd_left c m)
  have hm' := Int.mul_ediv_cancel' (Int.gcd_dvd_right c m)
  generalize (Int.gcd c m : ℤ) = d at *
  -- Division by `d`.
  have divide : m ∣ c * (a - b) ↔ m / d ∣ c / d * (a - b) := by
    conv_lhs => rw [← hm', ← hc, mul_assoc]
    exact mul_dvd_mul_iff_left hd.ne'
  rw [divide]
  exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => h.mul_left _⟩

/-- `nt.division.cancel.proof`: `ca ≡ cb (mod m)` if and only if `a ≡ b (mod m/d)`, and a factor that
is coprime to the modulus may be cancelled. -/
theorem cancel {m : ℤ} (hm : 1 ≤ m) (a b c : ℤ) :
    (c * a ≡ c * b [ZMOD m] ↔ a ≡ b [ZMOD m / (Int.gcd c m : ℤ)]) ∧
      (IsCoprime c m → (c * a ≡ c * b [ZMOD m] ↔ a ≡ b [ZMOD m])) := by
  have main : c * a ≡ c * b [ZMOD m] ↔ a ≡ b [ZMOD m / (Int.gcd c m : ℤ)] := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.modEq_comm, Int.modEq_iff_dvd, ← mul_sub]
    exact divides_iff hm a b c
  refine ⟨main, fun h => ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one.mp h] at main
  simpa using main

/-- The example of the statement: `6a ≡ 6b (mod 15)` means `a ≡ b (mod 5)`. -/
theorem cancel_example (a b : ℤ) : 6 * a ≡ 6 * b [ZMOD 15] ↔ a ≡ b [ZMOD 5] := by
  have h := (cancel (m := 15) (by norm_num) a b 6).1
  have g : (15 : ℤ) / (Int.gcd 6 15 : ℤ) = 5 := by decide
  rwa [g] at h

/-- The cited part of `nt.division.linear-equation`: `cx + my = b` can be solved exactly if
`gcd(c, m) ∣ b`. -/
theorem linear_equation (c m b : ℤ) :
    (∃ x y : ℤ, c * x + m * y = b) ↔ (Int.gcd c m : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add ((Int.gcd_dvd_left c m).mul_right x) ((Int.gcd_dvd_right c m).mul_right y)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA c m * k, Int.gcdB c m * k, ?_⟩
    rw [Int.gcd_eq_gcd_ab c m]
    ring

/-- Step 1 for linear congruences: a solution of the congruence is a solution of an equation with
one more unknown. -/
theorem solvable_iff (m b c : ℤ) :
    (∃ x : ℤ, c * x ≡ b [ZMOD m]) ↔ (Int.gcd c m : ℤ) ∣ b := by
  rw [← linear_equation]
  refine exists_congr fun x => ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, by linarith⟩, fun ⟨y, hy⟩ => ⟨y, by linarith⟩⟩

/-- Step 2, the solutions: they are the integers `x ≡ x₀ (mod m/d)`. -/
theorem solutions_iff {m : ℤ} (hm : 1 ≤ m) {b c x₀ : ℤ} (h₀ : c * x₀ ≡ b [ZMOD m]) (x : ℤ) :
    c * x ≡ b [ZMOD m] ↔ x ≡ x₀ [ZMOD m / (Int.gcd c m : ℤ)] := by
  rw [← (cancel hm x x₀ c).1]
  exact ⟨fun h => h.trans h₀.symm, fun h => h.trans h₀⟩

/-- Step 2, two solutions: `x₀ + k m/d` and `x₀ + k' m/d` are congruent modulo `m` exactly if
`d ∣ k - k'`. -/
theorem same_class_iff {m : ℤ} (hm : 1 ≤ m) (c x₀ k k' : ℤ) :
    x₀ + k * (m / (Int.gcd c m : ℤ)) ≡ x₀ + k' * (m / (Int.gcd c m : ℤ)) [ZMOD m] ↔
      (Int.gcd c m : ℤ) ∣ k - k' := by
  have hm' := Int.mul_ediv_cancel' (Int.gcd_dvd_right c m)
  generalize (Int.gcd c m : ℤ) = d at *
  have hq : m / d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm'
    omega
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have e : x₀ + k * (m / d) - (x₀ + k' * (m / d)) = (k - k') * (m / d) := by ring
  rw [e]
  conv_lhs => arg 1; rw [← hm']
  exact mul_dvd_mul_iff_right hq

/-- Step 2, the count: every solution is congruent modulo `m` to `x₀ + k m/d` for exactly one `k`
among `0, 1, …, d-1`. -/
theorem unique_index {m : ℤ} (hm : 1 ≤ m) {b c x₀ : ℤ} (h₀ : c * x₀ ≡ b [ZMOD m]) {x : ℤ}
    (hx : c * x ≡ b [ZMOD m]) :
    ∃! k : Fin (Int.gcd c m), x ≡ x₀ + (k : ℤ) * (m / (Int.gcd c m : ℤ)) [ZMOD m] := by
  have hd := gcd_pos hm c
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp ((solutions_iff hm h₀ x).mp hx).symm)
  have hxk : x = x₀ + k * (m / (Int.gcd c m : ℤ)) := by linarith [mul_comm k (m / (Int.gcd c m : ℤ))]
  have lo := Int.emod_nonneg k hd.ne'
  have hi := Int.emod_lt_of_pos k hd
  refine ⟨⟨(k % (Int.gcd c m : ℤ)).toNat, by omega⟩, ?_, ?_⟩
  · change x ≡ x₀ + (((k % (Int.gcd c m : ℤ)).toNat : ℕ) : ℤ) * _ [ZMOD m]
    rw [Int.toNat_of_nonneg lo, hxk]
    exact (same_class_iff hm c x₀ _ _).mpr (Int.dvd_self_sub_emod)
  · intro j hj
    rw [hxk] at hj
    have hdiv := (same_class_iff hm c x₀ _ _).mp hj
    have hjk : k % (Int.gcd c m : ℤ) = (j : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)
    apply Fin.ext
    simp only
    omega

/-- Step 2, the count as a number: exactly `d` remainders modulo `m` are solutions. -/
theorem count {m : ℤ} (hm : 1 ≤ m) {b c x₀ : ℤ} (h₀ : c * x₀ ≡ b [ZMOD m]) :
    ((Finset.Ico 0 m).filter fun r => c * r ≡ b [ZMOD m]).card = Int.gcd c m := by
  have hm0 : 0 < m := by omega
  rw [← Finset.card_fin (Int.gcd c m)]
  symm
  refine Finset.card_bij
    (fun k _ => (x₀ + ((k : ℕ) : ℤ) * (m / (Int.gcd c m : ℤ))) % m) ?_ ?_ ?_
  · intro k _
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩, ?_⟩
    refine ((Int.mod_modEq _ m).mul_left c).trans ((solutions_iff hm h₀ _).mpr ?_)
    exact (Int.modEq_iff_dvd.mpr ⟨(k : ℤ), by ring⟩).symm
  · intro k _ k' _ h
    have hs : c * (x₀ + ((k : ℕ) : ℤ) * (m / (Int.gcd c m : ℤ))) ≡ b [ZMOD m] :=
      (solutions_iff hm h₀ _).mpr (Int.modEq_iff_dvd.mpr ⟨(k : ℤ), by ring⟩).symm
    exact (unique_index hm h₀ hs).unique (Int.ModEq.refl _) h
  · intro r hr
    obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hr
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hr
    obtain ⟨k, hk, -⟩ := unique_index hm h₀ hs
    exact ⟨k, Finset.mem_univ _, Eq.trans hk.symm (Int.emod_eq_of_lt lo hi)⟩

/-- `nt.division.linear-congruence.proof`, with the parts (a), (b) and (c). -/
theorem linear_congruence {m : ℤ} (hm : 1 ≤ m) (b c : ℤ) :
    ((∃ x : ℤ, c * x ≡ b [ZMOD m]) ↔ (Int.gcd c m : ℤ) ∣ b) ∧
    (∀ x₀ : ℤ, c * x₀ ≡ b [ZMOD m] →
      (∀ x : ℤ, c * x ≡ b [ZMOD m] ↔ x ≡ x₀ [ZMOD m / (Int.gcd c m : ℤ)]) ∧
      ((Finset.Ico 0 m).filter fun r => c * r ≡ b [ZMOD m]).card = Int.gcd c m) ∧
    ((∃ x : ℤ, c * x ≡ 1 [ZMOD m]) ↔ IsCoprime c m) ∧
    (∀ x₀ : ℤ, c * x₀ ≡ 1 [ZMOD m] → ∀ x : ℤ, c * x ≡ 1 [ZMOD m] ↔ x ≡ x₀ [ZMOD m]) := by
  -- Step 3: the condition `d ∣ 1` means `d = 1`.
  have one : (∃ x : ℤ, c * x ≡ 1 [ZMOD m]) ↔ Int.gcd c m = 1 := by
    rw [solvable_iff]
    exact ⟨fun h => Nat.dvd_one.mp (by exact_mod_cast h), fun h => by simp [h]⟩
  refine ⟨solvable_iff m b c, fun x₀ h₀ => ⟨solutions_iff hm h₀, count hm h₀⟩,
    one.trans Int.isCoprime_iff_gcd_eq_one.symm, fun x₀ h₀ x => ?_⟩
  have h := solutions_iff hm h₀ x
  rw [one.mp ⟨x₀, h₀⟩] at h
  simpa using h

/-- The example of the statement: `6x ≡ b (mod 15)` can be solved exactly if `3 ∣ b`, then there are
three classes, and for `b = 9` they are the classes of `4`, `9` and `14`. -/
theorem linear_congruence_example :
    (∀ b : ℤ, (∃ x : ℤ, 6 * x ≡ b [ZMOD 15]) ↔ 3 ∣ b) ∧
    (∀ b : ℤ, 3 ∣ b → ((Finset.Ico 0 15).filter fun r : ℤ => 6 * r ≡ b [ZMOD 15]).card = 3) ∧
    ((Finset.Ico 0 15).filter fun r : ℤ => 6 * r ≡ 9 [ZMOD 15]) = {4, 9, 14} := by
  have g : Int.gcd 6 15 = 3 := by decide
  have solvable : ∀ b : ℤ, (∃ x : ℤ, 6 * x ≡ b [ZMOD 15]) ↔ 3 ∣ b := fun b => by
    simpa [g] using solvable_iff 15 b 6
  refine ⟨solvable, fun b hb => ?_, by decide⟩
  obtain ⟨x₀, h₀⟩ := (solvable b).mpr hb
  exact (count (by norm_num) h₀).trans g

end Arche.Lessons.First.W8Division.Congruences
