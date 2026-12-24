import Mathlib

open Finset
namespace Arche.Lessons.Modular.LucasCoefficients

variable {p : ℕ} [hp : Fact p.Prime]

private lemma uniqueDigits {a b r s : ℕ} (hr : r < p) (hs : s < p)
    (h : p*a+r = p*b+s) : a = b ∧ r = s := by
  have e := congrArg (· % p) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at e
  subst s
  exact ⟨Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel h), rfl⟩

open Polynomial

/-- nt.modular.lucas.proof-a-power-of-a-sum, part (a). -/
theorem oneDigit (a b : ℕ) {r s : ℕ} (hr : r < p) (hs : s < p) :
    (p*a+r).choose (p*b+s) ≡ a.choose b * r.choose s [MOD p] := by
  have split : (1 + X : (ZMod p)[X])^(p*a+r) =
      expand (ZMod p) p ((1+X)^a) * (1+X)^r := by
    rw [pow_add, pow_mul, add_pow_char, one_pow, map_pow, map_add, map_one, expand_X]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← coeff_one_add_X_pow, split,
    coeff_mul, sum_eq_single_of_mem (p*b,s) (by simp)]
  · rw [coeff_expand_mul' hp.out.pos, coeff_one_add_X_pow, coeff_one_add_X_pow]
  · rintro ⟨i,j⟩ hij hne
    simp only [HasAntidiagonal.mem_antidiagonal] at hij
    simp only [coeff_expand hp.out.pos, coeff_one_add_X_pow]
    by_cases hj : r < j
    · simp [Nat.choose_eq_zero_of_lt hj]
    split_ifs with hi
    · obtain ⟨t,rfl⟩ := hi
      obtain ⟨rfl,rfl⟩ := uniqueDigits (lt_of_le_of_lt (le_of_not_gt hj) hr) hs hij
      exact (hne rfl).elim
    · exact zero_mul _

def value {k : ℕ} (d : Fin k → Fin p) := ∑ i, (d i).val * p^i.val

omit hp in
lemma splitValue {k : ℕ} (d : Fin (k+1) → Fin p) :
    value d = p * value (fun i : Fin k => d i.succ) + (d 0).val := by
  simp only [value, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intros
  ring

/-- nt.modular.lucas.proof-a-power-of-a-sum, part (b), allowing leading zeros. -/
theorem digits {k : ℕ} (m n : Fin k → Fin p) :
    (value m).choose (value n) ≡ ∏ i, (m i).val.choose (n i).val [MOD p] := by
  induction k with
  | zero => simp [value]; rfl
  | succ k ih =>
    rw [splitValue m, splitValue n, Fin.prod_univ_succ, mul_comm ((m 0).val.choose _)]
    exact (oneDigit _ _ (m 0).isLt (n 0).isLt).trans
      ((ih (fun i => m i.succ) (fun i => n i.succ)).mul (Nat.ModEq.refl _))

lemma small {a b : ℕ} (ha : a < p) : ¬p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra! h'
    exact h (by rw [Nat.choose_eq_zero_of_lt h']; exact dvd_zero _)
  · intro h hd
    apply ha.not_ge
    apply hp.out.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

/-- nt.modular.lucas.proof-a-power-of-a-sum, part (c), by testing each factor. -/
theorem criterion {k : ℕ} (m n : Fin k → Fin p) :
    ¬p ∣ (value m).choose (value n) ↔ ∀ i, n i ≤ m i := by
  rw [(digits m n).dvd_iff (dvd_refl p), ← ZMod.natCast_eq_zero_iff, Nat.cast_prod,
    ← ne_eq, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, ne_eq, ZMod.natCast_eq_zero_iff]
  exact forall_congr' fun i => small (m i).isLt

def row (p m : ℕ) := (range (m+1)).filter fun n => ¬p ∣ m.choose n

omit hp in
lemma memRow {m n : ℕ} : n ∈ row p m ↔ ¬p ∣ m.choose n := by
  simp only [row, mem_filter, mem_range, Nat.lt_succ_iff]
  exact and_iff_right_of_imp fun h => le_of_not_gt fun e =>
    h (by rw [Nat.choose_eq_zero_of_lt e]; exact dvd_zero _)

lemma choices (a b : ℕ) {r s : ℕ} (hr : r < p) (hs : s < p) :
    p*b+s ∈ row p (p*a+r) ↔ b ∈ row p a ∧ s ≤ r := by
  rw [memRow, memRow, (oneDigit a b hr hs).dvd_iff (dvd_refl p),
    hp.out.dvd_mul, not_or, small hr]

lemma countStep (a : ℕ) {r : ℕ} (hr : r < p) :
    (row p (p*a+r)).card = (r+1)*(row p a).card := by
  rw [← card_range (r+1), ← card_product]
  symm
  apply card_bij (fun z _ => p*z.2+z.1)
  · rintro ⟨s,b⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have e : s ≤ r := Nat.le_of_lt_succ (mem_range.mp h₁)
    exact (choices a b hr (lt_of_le_of_lt e hr)).mpr ⟨h₂,e⟩
  · rintro ⟨s,b⟩ h ⟨t,c⟩ g he
    have h₁ : s < r+1 := mem_range.mp (mem_product.mp h).1
    have h₂ : t < r+1 := mem_range.mp (mem_product.mp g).1
    obtain ⟨rfl,rfl⟩ := uniqueDigits (show s < p by omega) (show t < p by omega) he
    rfl
  · intro n hn
    have e := (choices a (n/p) hr (Nat.mod_lt n hp.out.pos)).mp
      (by rwa [Nat.div_add_mod])
    exact ⟨(n%p,n/p), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e.2),e.1⟩,
      Nat.div_add_mod n p⟩

/-- x.nt.modular.odd-entries.solution (a). -/
theorem countRow {k : ℕ} (m : Fin k → Fin p) :
    (row p (value m)).card = ∏ i, ((m i).val+1) := by
  induction k with
  | zero => simp [value,row, filter_singleton, hp.out.not_dvd_one]
  | succ k ih => rw [splitValue, countStep _ (m 0).isLt, ih, Fin.prod_univ_succ]

/-- x.nt.modular.odd-entries.solution (b). -/
theorem hundred : (row 2 100).card = 8 := by
  let d : Fin 7 → Fin 2 := ![0,0,1,0,0,1,1]
  have h : value d = 100 := by decide
  rw [← h, countRow]
  decide

private lemma allOnes (k : ℕ) : (row 2 (2^k-1)).card = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < 2^k := by positivity
    rw [show 2^(k+1)-1 = 2*(2^k-1)+1 by rw [pow_succ]; omega,
      countStep _ (by decide : 1 < 2), ih, pow_succ']

private lemma missingBit (m : ℕ) (h : ¬∃ k : ℕ, m = 2^k-1) :
    ∃ i : ℕ, 2^i < m ∧ 2^i ∉ row 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have pos : 0 < m := Nat.pos_of_ne_zero fun e => h ⟨0,e⟩
    by_cases e : m%2 = 0
    · refine ⟨0, by simp; omega, ?_⟩
      simp [memRow, Nat.dvd_iff_mod_eq_zero,e]
    have eq : m = 2*(m/2)+1 := by omega
    have bad : ¬∃ k : ℕ, m/2 = 2^k-1 := by
      rintro ⟨k,hk⟩
      have : 0 < 2^k := by positivity
      exact h ⟨k+1, by rw [pow_succ]; omega⟩
    obtain ⟨i,hi,hn⟩ := ih (m/2) (by omega) bad
    refine ⟨i+1, by rw [pow_succ]; omega, ?_⟩
    rw [eq, pow_succ', ← Nat.add_zero (2*2^i), choices _ _ (by decide) (by decide)]
    exact fun g => hn g.1

/-- x.nt.modular.odd-entries.solution (c), including row zero. -/
theorem oddRows (m : ℕ) : (∀ n ≤ m, Odd (m.choose n)) ↔ ∃ k : ℕ, m = 2^k-1 := by
  simp only [← Nat.not_even_iff_odd, even_iff_two_dvd, ← memRow]
  constructor
  · intro h
    by_contra e
    obtain ⟨i,hi,hn⟩ := missingBit m e
    exact hn (h _ hi.le)
  · rintro ⟨k,rfl⟩ n hn
    have eq : row 2 (2^k-1) = range (2^k-1+1) := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [allOnes, card_range]
      have : 0 < 2^k := by positivity
      omega
    rw [eq, mem_range]
    omega

/-- nt.modular.lucas.proof-a-power-of-a-sum, all three conclusions for any prime and any digit length. -/
theorem lucas (p : ℕ) [Fact p.Prime] :
    (∀ a b r s : ℕ, r < p → s < p →
      (p*a+r).choose (p*b+s) ≡ a.choose b * r.choose s [MOD p]) ∧
    (∀ k : ℕ, ∀ m n : Fin k → Fin p,
      (value m).choose (value n) ≡ ∏ i, (m i).val.choose (n i).val [MOD p]) ∧
    (∀ k : ℕ, ∀ m n : Fin k → Fin p,
      ¬p ∣ (value m).choose (value n) ↔ ∀ i, n i ≤ m i) :=
  ⟨fun a b _ _ => oneDigit a b, fun _ => digits, fun _ => criterion⟩


/-- x.nt.modular.odd-entries.solution, all three answers. -/
theorem oddEntries :
    (∀ p : ℕ, ∀ [Fact p.Prime], ∀ k : ℕ, ∀ m : Fin k → Fin p,
      (row p (value m)).card = ∏ i, ((m i).val+1)) ∧
    (row 2 100).card = 8 ∧
    (∀ m : ℕ, (∀ n ≤ m, Odd (m.choose n)) ↔ ∃ k : ℕ, m = 2^k-1) :=
  ⟨fun _ _ _ => countRow, hundred, oddRows⟩


end Arche.Lessons.Modular.LucasCoefficients
