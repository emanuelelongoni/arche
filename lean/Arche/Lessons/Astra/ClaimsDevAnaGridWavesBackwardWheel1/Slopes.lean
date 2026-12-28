import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Grid
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slopes
open Grid Slope
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rows (n u v : ℕ) (cl ch wl wh : ℤ) : ℕ → Bool
| 0 => true
| i+1 => test n i (if i = u then cl else 0) ch (if i = v then wl else 0) wh &&
    rows n u v cl ch wl wh i

theorem valid {n u v : ℕ} {cl ch wl wh : ℤ} {k : ℕ}
    (h : rows n u v cl ch wl wh k = true) :
    ∀ i < k, test n i (if i = u then cl else 0) ch (if i = v then wl else 0) wh = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rows, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 i hlt

theorem check4 : rows 4 3 1 (275*10^29) (285*10^29) (45*10^28) (55*10^28) 9 = true := by decide +kernel

theorem check8 : rows 8 6 1 (85*10^29) (95*10^29) (15*10^24) (25*10^24) 17 = true := by decide +kernel

theorem check16 : rows 16 5 1 (235*10^28) (245*10^28) (-(10^18)) (10^18) 33 = true := by decide +kernel

/-- All thresholds below are in units of 10⁻³². -/
theorem certificate :
    (Bracket 4 (C 4) (275*10^29) (285*10^29) ∧ Bracket 4 (W 4) (45*10^28) (55*10^28)) ∧
    (Bracket 8 (C 8) (85*10^29) (95*10^29) ∧ Bracket 8 (W 8) (15*10^24) (25*10^24)) ∧
    (Bracket 16 (C 16) (235*10^28) (245*10^28) ∧ Bracket 16 (W 16) (-(10^18)) (10^18)) :=
  ⟨row 4 3 1 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (valid check4),
   row 8 6 1 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (valid check8),
   row 16 5 1 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (valid check16)⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slopes

