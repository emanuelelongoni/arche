import Arche.Lessons.ContinuousFunctions.Discontinuities

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.High

open Set Arche.Lessons.ContinuousFunctions.Discontinuities

private def marks : Finset ℚ := {1/2,1/3,2/3,1/4,3/4,1/5,2/5,3/5,4/5}

private lemma height (q : ℚ) : popcorn q = 1 / (q.den : ℝ) := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q,rfl⟩
  rw [popcorn, dite_eq_left h, show h.choose = q from Rat.cast_injective h.choose_spec]

private lemma high {x : ℝ} {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) ≤ popcorn x ↔ ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ n := by
  have rat (q : ℚ) : 1 / (n : ℝ) ≤ popcorn q ↔ q.den ≤ n := by
    have := q.den_pos
    rw [height, one_div_le_one_div (by positivity) (by positivity)]
    norm_cast
  constructor
  · intro h
    by_cases e : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q,rfl⟩ := e
      exact ⟨q,rfl,(rat q).mp h⟩
    · rw [popcorn, dite_eq_right e] at h
      exact absurd h (not_le.mpr (by positivity))
  · rintro ⟨q,rfl,hq⟩
    exact (rat q).mpr hq

private lemma bounds {q : ℚ} (lo : 0 < q) (hi : q < 1) :
    0 < q.num ∧ q.num < q.den := by
  have h := (Rat.num_div_den q).trans_lt hi
  rw [div_lt_iff₀ (by exact_mod_cast q.den_pos), one_mul] at h
  exact ⟨Rat.num_pos.mpr lo, by exact_mod_cast h⟩

private lemma members (q : ℚ) : q ∈ marks ↔ 0 < q ∧ q < 1 ∧ q.den ≤ 5 := by
  constructor
  · exact (show ∀ r ∈ marks, 0 < r ∧ r < 1 ∧ r.den ≤ 5 by decide +kernel) q
  · rintro ⟨lo,hi,hd⟩
    obtain ⟨a,b⟩ := bounds lo hi
    have table : ∀ i : Fin 5, ∀ j : Fin 6, 0 < i.val → i.val < j.val →
        (i.val : ℚ) / j.val ∈ marks := by decide +kernel
    have h := table ⟨q.num.toNat,by omega⟩ ⟨q.den,by omega⟩ (by simp; omega) (by simp; omega)
    have num : (q.num.toNat : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg a.le
    simpa only [num, Rat.num_div_den] using h

/-- Count actual points on the ruler and maximize over all positive integer cutoffs. -/
theorem certificate :
    {x : ℝ | 0 < x ∧ x < 1 ∧ 1/5 ≤ popcorn x}.ncard = 9 ∧
    IsGreatest {n : ℕ | 0 < n ∧ ∀ x : ℝ, 1/3 < x → x < 1/2 → popcorn x < 1 / (n : ℝ)} 4 := by
  constructor
  · have eq : {x : ℝ | 0 < x ∧ x < 1 ∧ 1/5 ≤ popcorn x} =
        ((↑) : ℚ → ℝ) '' (marks : Set ℚ) := by
      ext x
      have h := high (x := x) (show 0 < 5 by decide)
      norm_num only [Nat.cast_ofNat] at h
      simp only [mem_ofPred_eq, h, mem_image, Finset.mem_coe, members]
      constructor
      · rintro ⟨l,u,q,rfl,d⟩
        exact ⟨q,⟨by exact_mod_cast l, by exact_mod_cast u,d⟩,rfl⟩
      · rintro ⟨q,⟨l,u,d⟩,rfl⟩
        exact ⟨by exact_mod_cast l, by exact_mod_cast u,q,rfl,d⟩
    rw [eq, ncard_image_of_injective _ Rat.cast_injective, ncard_coe_finset]
    decide +kernel
  · constructor
    · refine ⟨by decide, ?_⟩
      intro x hx hy
      by_contra! h
      obtain ⟨q,rfl,d⟩ := (high (by decide : 0 < 4)).mp h
      have l : (1:ℚ)/3 < q := by apply (Rat.cast_lt (K := ℝ)).mp; norm_num; exact hx
      have u : q < (1:ℚ)/2 := by apply (Rat.cast_lt (K := ℝ)).mp; norm_num; exact hy
      have m := (members q).mpr ⟨by linarith, by linarith, by omega⟩
      exact (show ∀ r ∈ marks, 1/3 < r → r < 1/2 → 4 < r.den by decide +kernel) q m l u |>.not_ge d
    · rintro n ⟨hn,h⟩
      by_contra! hgt
      have e : ((2/5 : ℚ) : ℝ) = 2/5 := by norm_num
      exact (h (2/5) (by norm_num) (by norm_num)).not_ge
        ((high hn).mpr ⟨2/5, e, le_trans (by decide +kernel : (2/5 : ℚ).den ≤ 5) hgt⟩)

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.High
