import Mathlib.Data.Int.Interval
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! The equation `x² - 2y² = 7` and its two chains of solutions (`nt.equations.eg-two-families`). -/

namespace Arche.Lessons.Next.N5Equations.TwoFamilies

/-- The step up. -/
def U (p : ℤ × ℤ) : ℤ × ℤ := (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

/-- The step down. -/
def D (p : ℤ × ℤ) : ℤ × ℤ := (3 * p.1 - 4 * p.2, 3 * p.2 - 2 * p.1)

/-- A solution in integers. -/
def Sol (p : ℤ × ℤ) : Prop := p.1 ^ 2 - 2 * p.2 ^ 2 = 7

/-- A solution in positive integers. -/
def PosSol (p : ℤ × ℤ) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ Sol p

lemma U_form (p : ℤ × ℤ) : (U p).1 ^ 2 - 2 * (U p).2 ^ 2 = p.1 ^ 2 - 2 * p.2 ^ 2 := by
  simp only [U]; ring

lemma D_form (p : ℤ × ℤ) : (D p).1 ^ 2 - 2 * (D p).2 ^ 2 = p.1 ^ 2 - 2 * p.2 ^ 2 := by
  simp only [D]; ring

lemma D_U (p : ℤ × ℤ) : D (U p) = p := by
  ext <;> simp only [U, D] <;> ring

lemma U_D (p : ℤ × ℤ) : U (D p) = p := by
  ext <;> simp only [U, D] <;> ring

/-- The step up makes positive solutions larger. -/
lemma U_pos {p : ℤ × ℤ} (h : PosSol p) : PosSol (U p) ∧ p.1 < (U p).1 ∧ p.2 < (U p).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_, (U_form p).trans h3⟩, ?_, ?_⟩ <;> simp only [U] <;> linarith

lemma chain_pos {p : ℤ × ℤ} (h : PosSol p) (n : ℕ) : PosSol (U^[n] p) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact (U_pos ih).1

/-- The step down from `y ≥ 6` gives a positive solution with a smaller second number. -/
lemma D_pos {p : ℤ × ℤ} (h : PosSol p) (h6 : 6 ≤ p.2) : PosSol (D p) ∧ (D p).2 < p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : p.1 ^ 2 = 2 * p.2 ^ 2 + 7 := by unfold Sol at h3; linarith
  have a1 : 4 * p.2 < 3 * p.1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    calc (4 * p.2) ^ 2 = 16 * p.2 ^ 2 := by ring
      _ < 18 * p.2 ^ 2 + 63 := by linarith [sq_nonneg p.2]
      _ = (3 * p.1) ^ 2 := by rw [mul_pow, e]; ring
  have a2 : 2 * p.1 < 3 * p.2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    have : 36 ≤ p.2 ^ 2 := by nlinarith
    calc (2 * p.1) ^ 2 = 8 * p.2 ^ 2 + 28 := by rw [mul_pow, e]; ring
      _ < 9 * p.2 ^ 2 := by linarith
      _ = (3 * p.2) ^ 2 := by ring
  have a3 : p.2 < p.1 :=
    lt_of_pow_lt_pow_left₀ 2 h1.le (by linarith [sq_nonneg p.2])
  exact ⟨⟨by simp only [D]; linarith, by simp only [D]; linarith, (D_form p).trans h3⟩,
    by simp only [D]; linarith⟩

/-- Below `6` there are only `(3, 1)` and `(5, 3)`: `2y² + 7` is `9, 15, 25, 39, 57`. -/
lemma low {p : ℤ × ℤ} (h : PosSol p) (h5 : p.2 ≤ 5) : p = (3, 1) ∨ p = (5, 3) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Sol] at h1 h2 h3 h5
  have hx : x < 8 := by nlinarith
  interval_cases y <;> interval_cases x <;> simp_all

/-- Every solution lies on one of the two chains: go down until `y ≤ 5`. -/
lemma all {p : ℤ × ℤ} (h : PosSol p) : ∃ n : ℕ, p = U^[n] (3, 1) ∨ p = U^[n] (5, 3) := by
  induction hk : p.2.toNat using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    rcases le_or_gt p.2 5 with h5 | h5
    · exact ⟨0, low h h5⟩
    · obtain ⟨dp, dl⟩ := D_pos h (by omega)
      obtain ⟨n, hn⟩ := ih _ (by have := dp.2.1; omega) dp rfl
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← U_D p]
      exact hn.imp (congrArg U) (congrArg U)

lemma start : PosSol (3, 1) ∧ PosSol (5, 3) := by norm_num [PosSol, Sol]

/-- On a chain that starts in a positive solution the second number is at least `n + 1`. -/
lemma climbs {p : ℤ × ℤ} (h : PosSol p) (n : ℕ) : (n : ℤ) + 1 ≤ (U^[n] p).2 := by
  induction n with
  | zero => have := h.2.1; simp; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := (U_pos (chain_pos h n)).2.2
    push_cast; omega

/-- The chain of `(3, 1)` never meets `(5, 3)`. -/
lemma never (n : ℕ) : U^[n] (3, 1) ≠ (5, 3) := by
  intro h
  cases n with
  | zero => simp at h
  | succ n =>
    rw [Function.iterate_succ_apply'] at h
    have := congrArg D h
    rw [D_U] at this
    have q := (chain_pos start.1 n).2.1
    rw [this] at q
    norm_num [D] at q

/-- `nt.equations.eg-two-families`. -/
theorem twoFamilies :
    -- the first solutions
    (∀ p : ℤ × ℤ, (PosSol p ∧ p.2 ≤ 53) ↔
      p ∈ ({(3, 1), (5, 3), (13, 9), (27, 19), (75, 53)} : Finset (ℤ × ℤ))) ∧
    -- the two steps keep the value of the form, undo each other, and `U` makes solutions larger
    (∀ p, (U p).1 ^ 2 - 2 * (U p).2 ^ 2 = p.1 ^ 2 - 2 * p.2 ^ 2 ∧
      (D p).1 ^ 2 - 2 * (D p).2 ^ 2 = p.1 ^ 2 - 2 * p.2 ^ 2 ∧ D (U p) = p ∧ U (D p) = p) ∧
    (∀ p, PosSol p → PosSol (U p) ∧ p.1 < (U p).1 ∧ p.2 < (U p).2) ∧
    (U (3, 1) = (13, 9) ∧ U (13, 9) = (75, 53) ∧ ∀ n : ℕ, U^[n] (3, 1) ≠ (5, 3)) ∧
    -- the step down, and the two chains
    (∀ p, PosSol p → 6 ≤ p.2 → PosSol (D p) ∧ (D p).2 < p.2) ∧
    (∀ p, PosSol p ↔ ∃ n : ℕ, p = U^[n] (3, 1) ∨ p = U^[n] (5, 3)) ∧
    {p | PosSol p}.Infinite ∧
    (D (5, 3) = (3, -1) ∧ U (3, -1) = (5, 3)) := by
  have iff (p) : PosSol p ↔ ∃ n : ℕ, p = U^[n] (3, 1) ∨ p = U^[n] (5, 3) := by
    refine ⟨all, ?_⟩
    rintro ⟨n, rfl | rfl⟩
    exacts [chain_pos start.1 n, chain_pos start.2 n]
  refine ⟨fun p => ⟨?_, ?_⟩, fun p => ⟨U_form p, D_form p, D_U p, U_D p⟩, fun p => U_pos,
    ⟨by norm_num [U], by norm_num [U], never⟩, fun p => D_pos, iff, ?_, by norm_num [D],
    by norm_num [U]⟩
  · rintro ⟨h, h53⟩
    obtain ⟨n, hn⟩ := all h
    -- the third step up leads beyond `53` on both chains
    have grow {q : ℤ × ℤ} (hq : PosSol q) (b : 53 < (U^[3] q).2 ∨ 53 < (U^[2] q).2)
        (e : p = U^[n] q) : n < 3 := by
      by_contra! l
      have mono : ∀ i j : ℕ, (U^[i] q).2 ≤ (U^[i + j] q).2 := by
        intro i j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← add_assoc, Function.iterate_succ_apply']
          exact ih.trans (U_pos (chain_pos hq _)).2.2.le
      have m3 := mono 3 (n - 3)
      have m2 := mono 2 (n - 2)
      rw [show 3 + (n - 3) = n by omega, ← e] at m3
      rw [show 2 + (n - 2) = n by omega, ← e] at m2
      omega
    rcases hn with e | e
    · have := grow start.1 (by simp [U]) e
      interval_cases n <;> simp [U] at e <;> simp [e]
    · have := grow start.2 (by simp [U]) e
      interval_cases n <;> simp [U] at e
      · simp [e]
      · simp [e]
      · rw [e] at h53; norm_num at h53
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num [PosSol, Sol]
  · intro fin
    obtain ⟨M, hM⟩ := (fin.image Prod.snd).bddAbove
    have a := hM ⟨_, chain_pos start.1 M.toNat, rfl⟩
    have b := climbs start.1 M.toNat
    omega

end Arche.Lessons.Next.N5Equations.TwoFamilies
