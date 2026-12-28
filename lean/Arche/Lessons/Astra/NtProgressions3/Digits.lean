import Mathlib

namespace Arche.Lessons.Astra.NtProgressions3.Digits

open Filter

/-- Lean lists decimal digits starting with the units digit. -/
def Matches (k p : ℕ) := p.Prime ∧ ∃ l : List ℕ, Nat.digits 10 p = 7 :: (l ++ Nat.digits 10 k)

private lemma decimal {k p r : ℕ} (hk : 1 ≤ k) (hp : p / 10^r = k) :
    ∃ l : List ℕ, l.length = r ∧ Nat.digits 10 p = l ++ Nat.digits 10 k := by
  induction r generalizing p with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hp
    exact ⟨[],rfl,by simp [hp]⟩
  | succ r ih =>
    have h0 : p ≠ 0 := by rintro rfl; simp at hp; omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hp
    obtain ⟨l,hl,eq⟩ := ih hp
    refine ⟨p%10 :: l,by simp [hl],?_⟩
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h0,eq,List.cons_append]

theorem digits (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧
    p % 10 = 7 ∧ x < p ∧ (p:ℝ) ≤ (1+ε)*x) (k : ℕ) (hk : 1 ≤ k) :
    {p : ℕ | Matches k p}.Infinite := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have grow : Tendsto (fun r : ℕ => (k:ℝ) * 10^r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hp
  apply Set.infinite_of_not_bddAbove
  refine not_bddAbove_iff.mpr fun N => ?_
  obtain ⟨r,hr,hN,p,hprime,h7,hl,hu⟩ := ((eventually_gt_atTop 0).and
    ((grow.eventually (eventually_gt_atTop (N:ℝ))).and
      (grow.eventually (h (1/k) (by positivity))))).exists
  have hnp : N < p := by exact_mod_cast hN.trans hl
  have eq : (1 + 1/(k:ℝ)) * ((k:ℝ) * 10^r) = (k+1) * 10^r := by field_simp
  rw [eq] at hu
  have lo : k * 10^r < p := by exact_mod_cast hl
  have hi : p ≤ (k+1) * 10^r := by exact_mod_cast hu
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have lt : p < (k+1) * 10^(r+1) := by
    refine lt_of_le_of_ne hi ?_
    intro he
    rw [he,pow_succ,← mul_assoc,Nat.mul_mod_left] at h7
    contradiction
  have div : p / 10^(r+1) = k := Nat.div_eq_of_lt_le lo.le lt
  rw [pow_succ',← Nat.div_div_eq_div_mul] at div
  obtain ⟨l,_,e⟩ := decimal hk div
  refine ⟨p,⟨hprime,l,?_⟩,hnp⟩
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hprime.ne_zero,h7,e]

theorem sample : Matches 2026 202627 := by
  refine ⟨by norm_num,[2],?_⟩
  decide

end Arche.Lessons.Astra.NtProgressions3.Digits
