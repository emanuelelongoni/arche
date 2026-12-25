import Arche.Developments.NowhereToMeet.Claim1
import Arche.Developments.NowhereToMeet.Claim7

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.near.nested.nowhere-to-meet`, stated in the section
"Same limits, other gaps". The evenings are those of `Claim1`.
-/

namespace Arche.Developments.NowhereToMeet.Claim6

open Set
open Arche.Developments.NowhereToMeet.Claim1

/-- The `n`th evening as a point of the space of the continuous functions on `[0,1]`. -/
noncomputable def point (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun x := evening n x
  continuous_toFun := by unfold evening; fun_prop

/-- The claim `m6`. -/
theorem certificate :
    -- the distance is the largest gap
    (∀ m n, IsGreatest (range fun x : Icc (0 : ℝ) 1 => |evening m x - evening n x|)
      (dist (point m) (point n))) ∧
    (∀ n m : ℕ, 1 ≤ n → 2 * (n + 1) ≤ m + 1 →
      -- at the moment at which the `n`th evening has the light 1/2, the `m`th has the light 1
      (∃ x : Icc (0 : ℝ) 1, evening n x = 1 / 2 ∧ evening m x = 1) ∧
      -- so the largest gap is at least 1/2
      1 / 2 ≤ dist (point m) (point n)) ∧
    -- and the evenings are no Cauchy sequence
    ¬ CauchySeq point := by
  have moment : ∀ n m : ℕ, 1 ≤ n → 2 * (n + 1) ≤ m + 1 →
      ∃ x : Icc (0 : ℝ) 1, evening n x = 1 / 2 ∧ evening m x = 1 := fun n m hn hm => by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : 2 * ((n : ℝ) + 1) ≤ m + 1 := by exact_mod_cast hm
    have h0 : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    refine ⟨⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)), by linarith, by linarith⟩, ?_, ?_⟩
    · have e : ((n : ℝ) + 1) * (1 / 2 + 1 / (2 * ((n : ℝ) + 1)) - 1 / 2) = 1 / 2 := by
        field_simp
        ring
      simp only [evening, Nat.cast_add, Nat.cast_one, e]
      norm_num
    · have e : 1 ≤ ((m : ℝ) + 1) * (1 / 2 + 1 / (2 * ((n : ℝ) + 1)) - 1 / 2) := by
        rw [add_sub_cancel_left, mul_one_div, one_le_div (by positivity)]
        exact hm'
      simp only [evening, Nat.cast_add, Nat.cast_one, min_eq_left e]
      norm_num
  have gap : ∀ n m : ℕ, 1 ≤ n → 2 * (n + 1) ≤ m + 1 → 1 / 2 ≤ dist (point m) (point n) :=
    fun n m hn hm => by
      obtain ⟨x, h1, h2⟩ := moment n m hn hm
      have h := (Claim7.largest_gap (point m) (point n)).2 ⟨x, rfl⟩
      change |evening m x - evening n x| ≤ _ at h
      rw [h1, h2] at h
      norm_num at h ⊢
      exact h
  refine ⟨fun m n => Claim7.largest_gap (point m) (point n),
    fun n m hn hm => ⟨moment n m hn hm, gap n m hn hm⟩, fun h => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h (1 / 2) (by norm_num)
  exact absurd (hN (2 * (N + 1) + 1) (by omega) (N + 1) (by omega))
    (not_lt.2 (gap (N + 1) _ (by omega) (by omega)))

end Arche.Developments.NowhereToMeet.Claim6
