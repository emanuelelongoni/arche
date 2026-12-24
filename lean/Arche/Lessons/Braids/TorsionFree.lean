import Arche.Lessons.Braids.Garside

/-! # Braid groups have no torsion -/

namespace Arche.Lessons.Braids.TorsionFree

open Garside

variable {n : ℕ}

/-- Any finite number of elements has a least upper bound. -/
lemma lub_range (f : ℕ → Braid n) (m : ℕ) :
    ∃ u, (∀ i ≤ m, Le (f i) u) ∧ ∀ h, (∀ i ≤ m, Le (f i) h) → Le u h := by
  induction m with
  | zero => exact ⟨f 0, fun i hi => by obtain rfl : i = 0 := by omega
                                       exact le_refl' _, fun h hh => hh 0 le_rfl⟩
  | succ m ih =>
    obtain ⟨u, h1, h2⟩ := ih
    obtain ⟨w, k1, k2, k3⟩ := exists_lub u (f (m + 1))
    refine ⟨w, fun i hi => ?_, fun h hh => k3 h (h2 h fun i hi => hh i (by omega)) (hh _ le_rfl)⟩
    rcases Nat.lt_or_ge i (m + 1) with c | c
    · exact le_trans' (h1 i (by omega)) k1
    · obtain rfl : i = m + 1 := by omega
      exact k2

/-- `grp.braids.torsion-free.proof`: a braid with `b ^ m = 1` for some `m ≥ 1` is trivial. -/
theorem torsionFree (n : ℕ) (b : Braid n) (m : ℕ) (hm : 1 ≤ m) (h : b ^ m = 1) : b = 1 := by
  -- Step 1: the least upper bound `u` of `1, b, …, b^(m-1)` satisfies `bu = u`.
  obtain ⟨u, up, least⟩ := lub_range (fun i => b ^ i) (m - 1)
  have hb : b * b ^ (m - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hm, h]
  have h1 : Le u (b * u) := by
    refine least _ fun i hi => ?_
    cases i with
    | zero => rw [pow_zero, ← hb]; exact (le_mul b).2 (up _ le_rfl)
    | succ i => rw [pow_succ']; exact (le_mul b).2 (up i (by omega))
  have h2 : Le (b * u) u := by
    have : Le u (b⁻¹ * u) := by
      refine least _ fun i hi => ?_
      rw [← le_mul b, mul_inv_cancel_left]
      rcases Nat.lt_or_ge i (m - 1) with c | c
      · rw [← pow_succ']; exact up (i + 1) (by omega)
      · obtain rfl : i = m - 1 := by omega
        rw [hb, ← pow_zero b]; exact up 0 (by omega)
    rwa [← le_mul b, mul_inv_cancel_left] at this
  have fixed : b * u = u := le_antisymm' h2 h1
  exact mul_eq_right.1 fixed

end Arche.Lessons.Braids.TorsionFree
