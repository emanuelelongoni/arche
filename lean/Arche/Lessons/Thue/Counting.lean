import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Gaps between very good approximations

A reduced fraction `p / q` with `q ≥ 1` is a rational number `r` with `q = r.den`.
-/

namespace Arche.Lessons.Thue.Counting

open Real

/-- The reduced fraction `r = p / q` satisfies `|θ - p / q| < 1 / (2 q ^ κ)`. -/
def Close (θ κ : ℝ) (r : ℚ) : Prop := |θ - r| < 1 / (2 * (r.den : ℝ) ^ κ)

/-- Two different fractions differ by at least one over the product of their denominators. -/
lemma distance {r s : ℚ} (h : r ≠ s) : 1 / ((r.den : ℝ) * s.den) ≤ |(r : ℝ) - s| := by
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have key : ((r.num * s.den - s.num * r.den : ℤ) : ℝ) = (r - s) * (r.den * s.den) := by
    have h1 : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
    have h2 : (s : ℝ) * s.den = s.num := by exact_mod_cast s.mul_den_eq_num
    push_cast
    rw [← h1, ← h2]; ring
  have hne : r.num * s.den - s.num * r.den ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at key
    rcases mul_eq_zero.mp key.symm with h1 | h1
    · exact h (by exact_mod_cast sub_eq_zero.mp h1)
    · exact (mul_pos hr hs).ne' h1
  rw [div_le_iff₀ (by positivity), ← abs_of_pos (mul_pos hr hs), ← abs_mul, ← key]
  exact_mod_cast Int.one_le_abs hne

/-- Part (a). -/
theorem gap {θ κ : ℝ} (hκ : 2 < κ) {r s : ℚ} (hr : Close θ κ r) (hs : Close θ κ s) (hne : r ≠ s)
    (hle : r.den ≤ s.den) : (r.den : ℝ) ^ (κ - 1) < s.den := by
  have hr0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs0 : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hpow : (r.den : ℝ) ^ κ ≤ (s.den : ℝ) ^ κ :=
    rpow_le_rpow hr0.le (by exact_mod_cast hle) (by linarith)
  have hp : 0 < (r.den : ℝ) ^ κ := rpow_pos_of_pos hr0 _
  have h1 : |(r : ℝ) - s| < 1 / (r.den : ℝ) ^ κ := by
    have h2 : |(r : ℝ) - s| ≤ |θ - r| + |θ - s| := by
      have := abs_sub (θ - s) (θ - r)
      rwa [show θ - s - (θ - r) = (r : ℝ) - s by ring, add_comm] at this
    have h3 : 1 / (2 * (s.den : ℝ) ^ κ) ≤ 1 / (2 * (r.den : ℝ) ^ κ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : 1 / (2 * (r.den : ℝ) ^ κ) + 1 / (2 * (r.den : ℝ) ^ κ) = 1 / (r.den : ℝ) ^ κ := by
      field_simp; norm_num
    unfold Close at hr hs
    linarith
  have h2 := (distance hne).trans_lt h1
  rw [div_lt_div_iff₀ (by positivity) hp, one_mul, one_mul] at h2
  rw [rpow_sub_one hr0.ne', div_lt_iff₀ hr0]
  linarith

/-- The chain of the prose: among `n + 1` different fractions with denominators at least `Y`, the
largest denominator `q` satisfies `log q ≥ (κ - 1) ^ n log Y`. -/
lemma chain {θ κ Y : ℝ} (hκ : 2 < κ) (hY : 2 ≤ Y) (n : ℕ) : ∀ t : Finset ℚ, t.card = n + 1 →
    (∀ r ∈ t, Close θ κ r ∧ Y ≤ r.den) →
    ∃ r ∈ t, (∀ s ∈ t, s.den ≤ r.den) ∧ (κ - 1) ^ n * log Y ≤ log r.den := by
  induction n with
  | zero =>
    intro t ht h
    obtain ⟨r, hr, hmax⟩ := t.exists_max_image (fun r => r.den) (Finset.card_pos.mp (by omega))
    exact ⟨r, hr, hmax, by simpa using log_le_log (by linarith) (h r hr).2⟩
  | succ n ih =>
    intro t ht h
    obtain ⟨r, hr, hmax⟩ := t.exists_max_image (fun r => r.den) (Finset.card_pos.mp (by omega))
    obtain ⟨s, hs, -, hlog⟩ := ih (t.erase r) (by rw [Finset.card_erase_of_mem hr, ht]; rfl)
      fun s hs => h s (Finset.mem_of_mem_erase hs)
    have hst := Finset.mem_of_mem_erase hs
    have hs0 : (0 : ℝ) < s.den := by exact_mod_cast s.pos
    have hgap := gap hκ (h s hst).1 (h r hr).1 (Finset.ne_of_mem_erase hs) (hmax s hst)
    have := log_lt_log (rpow_pos_of_pos hs0 _) hgap
    rw [log_rpow hs0] at this
    refine ⟨r, hr, hmax, ?_⟩
    rw [pow_succ']
    nlinarith

/-- The fractions counted in part (b). -/
def closeBetween (θ κ Y X : ℝ) : Set ℚ := {r | Close θ κ r ∧ Y ≤ r.den ∧ (r.den : ℝ) ≤ X}

lemma card_le {θ κ Y X : ℝ} (hκ : 2 < κ) (hY : 2 ≤ Y) (hYX : Y ≤ X) (t : Finset ℚ)
    (ht : (t : Set ℚ) ⊆ closeBetween θ κ Y X) :
    (t.card : ℝ) ≤ 1 + 1 / log (κ - 1) * log (log X / log Y) := by
  have hlY : 0 < log Y := log_pos (by linarith)
  have hlX : log Y ≤ log X := log_le_log (by linarith) hYX
  have hlκ : 0 < log (κ - 1) := log_pos (by linarith)
  rcases hc : t.card with _ | n
  · have : 0 ≤ log (log X / log Y) := log_nonneg ((one_le_div hlY).mpr hlX)
    push_cast; positivity
  · obtain ⟨r, hr, -, hlog⟩ := chain hκ hY n t hc fun r hr => ⟨(ht hr).1, (ht hr).2.1⟩
    have hr0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have h1 : (κ - 1) ^ n ≤ log X / log Y :=
      (le_div_iff₀ hlY).mpr (hlog.trans (log_le_log hr0 (ht hr).2.2))
    have h2 := log_le_log (pow_pos (by linarith) n) h1
    rw [log_pow] at h2
    have h3 : (n : ℝ) ≤ 1 / log (κ - 1) * log (log X / log Y) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlκ]; exact h2
    push_cast; linarith

/-- Part (b). The set is finite, and its number of elements has the bound of the atom. -/
theorem count {θ κ Y X : ℝ} (hκ : 2 < κ) (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    (closeBetween θ κ Y X).Finite ∧
      ((closeBetween θ κ Y X).ncard : ℝ) ≤ 1 + 1 / log (κ - 1) * log (log X / log Y) := by
  have hfin : (closeBetween θ κ Y X).Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (1 + 1 / log (κ - 1) * log (log X / log Y))
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have := card_le hκ hY hYX t ht
    rw [hcard] at this
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le (θ := θ) hκ hY hYX _ (by simp)

/-- nt.thue.counting.proof. Both parts, for every real `θ` and every real `κ > 2`. -/
theorem counting (θ : ℝ) {κ : ℝ} (hκ : 2 < κ) :
    (∀ r s : ℚ, Close θ κ r → Close θ κ s → r ≠ s → r.den ≤ s.den →
      (r.den : ℝ) ^ (κ - 1) < s.den) ∧
    ∀ Y X : ℝ, 2 ≤ Y → Y ≤ X → (closeBetween θ κ Y X).Finite ∧
      ((closeBetween θ κ Y X).ncard : ℝ) ≤ 1 + 1 / log (κ - 1) * log (log X / log Y) :=
  ⟨fun _ _ hr hs => gap hκ hr hs, fun _ _ => count hκ⟩

end Arche.Lessons.Thue.Counting
