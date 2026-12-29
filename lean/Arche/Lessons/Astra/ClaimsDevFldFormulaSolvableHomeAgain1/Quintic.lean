import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared

/-! The four critical values, the meeting on the real axis, and the first commutator. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Quintic

open Polynomial Set Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm cyc)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Complex (I)

lemma fourth (w : ℂ) : w^4 = 1 ↔ w = 1 ∨ w = I ∨ w = -1 ∨ w = -I := by
  have E : w^4 - 1 = (w-1)*(w-I)*(w-(-1))*(w-(-I)) := by
    linear_combination (w^2 - 1) * Complex.I_sq
  rw [← sub_eq_zero, E]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

lemma critical (t : ℂ) :
    (∃ x, (fam 5 t).IsRoot x ∧ (derivative (fam 5 t)).IsRoot x) ↔
      t = 4 ∨ t = 4*I ∨ t = -4 ∨ t = -4*I := by
  simp_rw [multiple_iff (n := 5) (by decide)]
  norm_num only [Nat.cast_ofNat, show 5 - 1 = (4 : ℂ) by norm_num,
    show (5 : ℕ) - 1 = 4 by decide]
  simp_rw [fourth]
  simp [or_and_right, exists_or]

lemma meeting :
    ∃ a b : ℝ → ℝ, ContinuousOn a (Icc 0 4) ∧ ContinuousOn b (Icc 0 4) ∧
      a 0 = 0 ∧ b 0 = rad 5 ∧ a 4 = 1 ∧ b 4 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 4, (fam 5 t).IsRoot (a t : ℂ) ∧ (fam 5 t).IsRoot (b t : ℂ)) ∧
      ∀ t ∈ Ico (0 : ℝ) 4, a t < b t := by
  obtain ⟨a, b, ⟨ca, a0, ha⟩, cb, b0, hb⟩ := branches (n := 5) (by decide)
  rw [show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num] at ca ha cb hb
  have e : g 5 1 = 4 := by norm_num [g]
  have h4 : (4 : ℝ) ∈ Icc 0 4 := by norm_num
  have a4 := (g_mono (n := 5) (by decide)).injOn (ha 4 h4).1 (by simp : (1:ℝ) ∈ Icc 0 1)
    ((ha 4 h4).2.trans e.symm)
  have b4 := (g_anti (n := 5) (by decide)).injOn
    (show b 4 ∈ Ici 1 from (hb 4 h4).1.1) (by simp : (1:ℝ) ∈ Ici 1)
    ((hb 4 h4).2.trans e.symm)
  refine ⟨a, b, ca, cb, a0, b0, a4, b4, fun t ht =>
    ⟨g_root (ha t ht).2, g_root (hb t ht).2⟩, fun t ht => ?_⟩
  have ht' : t ∈ Icc (0 : ℝ) 4 := ⟨ht.1, ht.2.le⟩
  refine lt_of_lt_of_le (lt_of_le_of_ne (ha t ht').1.2 ?_) (hb t ht').1.1
  intro h
  have he := (ha t ht').2
  rw [h, e] at he
  exact ht.2.ne he.symm

lemma i_four (k : ℤ) : (I^k)^4 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (fourth I).2 (by simp), one_zpow]

/-- The parameter paths are the explicit straight segment, positive circle and reverse
segment of Star.loop. Their endpoints on the root cover are unique by Acts.dest. -/
theorem pull :
    (∀ t : ℂ, (∃ x, (fam 5 t).IsRoot x ∧ (derivative (fam 5 t)).IsRoot x) ↔
      t = 4 ∨ t = 4*I ∨ t = -4 ∨ t = -4*I) ∧
    (0 < rad 5 ∧ rad 5 ^ 4 = 5) ∧
    (∃ a b : ℝ → ℝ, ContinuousOn a (Icc 0 4) ∧ ContinuousOn b (Icc 0 4) ∧
      a 0 = 0 ∧ b 0 = rad 5 ∧ a 4 = 1 ∧ b 4 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 4, (fam 5 t).IsRoot (a t : ℂ) ∧ (fam 5 t).IsRoot (b t : ℂ)) ∧
      ∀ t ∈ Ico (0 : ℝ) 4, a t < b t) ∧
    ∃ d > 0, ∀ ε : ℝ, 0 < ε → ε < d → ∀ k : ℤ,
      Acts (loop 5 (I^k) ε) (Equiv.swap 0 (I^k * rad 5)) := by
  obtain ⟨d, hd, h⟩ := exchanges
  refine ⟨critical, ⟨zero_lt_one.trans (one_lt_rad (by decide)), ?_⟩, meeting, d, hd,
    fun ε he he' k => h ε he he' _ (i_four k)⟩
  simpa using rad_pow (n := 5) (by decide)

/-- The order is chronological. This works for *any* choices of the two loops
implementing the specified exchanges, even with different radii. -/
theorem fourPieces (α β : Path (0 : ℂ) 0)
    (hα : Acts α (Equiv.swap 0 (rad 5 : ℂ)))
    (hβ : Acts β (Equiv.swap 0 (I * rad 5))) :
    Acts (comm α β) (cyc 0 (I * rad 5) (rad 5 : ℂ)) := by
  refine swap_comm rad_ne (mul_ne_zero Complex.I_ne_zero rad_ne) ?_ hα hβ
  intro h
  have E := mul_right_cancel₀ rad_ne ((one_mul (rad 5 : ℂ)).trans h)
  simpa using congrArg Complex.re E

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Quintic
