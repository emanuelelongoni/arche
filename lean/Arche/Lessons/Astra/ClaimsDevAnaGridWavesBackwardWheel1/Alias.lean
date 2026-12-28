import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Alias
open Complex
open scoped Real
noncomputable section

def wave (i : ℤ) (x : ℝ) : ℂ := cexp (x * (i * I))
def point (N l : ℕ) : ℝ := 2 * π * l / N
def agrees (N : ℕ) (i j : ℤ) : Prop :=
  ∀ l : ℕ, l < N → wave i (point N l) = wave j (point N l)

lemma sample (N : ℕ) (hN : 0 < N) (i j : ℤ) :
    agrees N i j ↔ (N : ℤ) ∣ i - j := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · intro h
    by_cases h1 : N = 1
    · simp [h1]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 1 (by omega))
    refine ⟨k, ?_⟩
    change (↑(point N 1) : ℂ) * (i * I) = ↑(point N 1) * (j * I) + k * (2 * π * I) at hk
    unfold point at hk
    push_cast at hk
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hn, hp, I_ne_zero] at hk
    have t : (i : ℂ) - j = N * (k : ℂ) := by linear_combination hk
    exact_mod_cast t
  · rintro ⟨k,hk⟩ l _
    have t : (i : ℂ) - j = N * (k : ℂ) := by exact_mod_cast hk
    unfold wave point
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k * l, ?_⟩
    push_cast
    rw [show (i : ℂ) = j + N * (k : ℂ) by linear_combination t]
    field_simp [hn]
    ring

theorem certificate (n : ℕ) (i : ℤ) :
    (∃! j : ℤ, |j| ≤ n ∧ agrees (2*n+1) i j) ∧
      ∀ j : ℤ, agrees (2*n+1) i j ↔ (↑(2*n+1 : ℕ) : ℤ) ∣ i - j := by
  let N := 2*n+1
  have hN : 0 < N := by unfold N; omega
  refine ⟨?_, sample N hN i⟩
  let j := (i + n) % (N : ℤ) - n
  have hj : |j| ≤ n := by
    have h := Int.emod_nonneg (i + n) (show (N : ℤ) ≠ 0 by omega)
    have h' := Int.emod_lt_of_pos (i + n) (show (0 : ℤ) < N by omega)
    rw [abs_le]
    unfold j
    omega
  have hd : (N : ℤ) ∣ i - j := by
    refine ⟨(i + n) / (N : ℤ), ?_⟩
    unfold j
    linear_combination -Int.emod_add_mul_ediv (i + n) (N : ℤ)
  refine ⟨j, ⟨hj, (sample N hN i j).mpr hd⟩, ?_⟩
  rintro k ⟨hk, h⟩
  have t := dvd_sub hd ((sample N hN i k).mp h)
  rw [abs_le] at hj hk
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs t (by omega)
  omega

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Alias
