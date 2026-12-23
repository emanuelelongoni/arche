import Arche.Lessons.PadicAnalysis.Shared

/-! Step 1 of nt.padic-analysis.gamma.proof, and the congruences between the given values. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.GammaValues

section period
variable {p : ℕ} [hp : Fact p.Prime]

/-- Step 1. A unit modulo `p^k` with `u² = 1` is `1` or `-1`, since `p` divides only one of `u-1`
and `u+1`. -/
lemma square_one (odd : p ≠ 2) {k : ℕ} {u : ZMod (p^k)} (h : u*u = 1) : u = 1 ∨ u = -1 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  have dvd : ((p:ℤ)^k) ∣ (a-1)*(a+1) := by
    have : (((a-1)*(a+1) : ℤ) : ZMod (p^k)) = 0 := by
      push_cast
      linear_combination h
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have prime := Nat.prime_iff_prime_int.mp hp.out
  by_cases d : (p:ℤ) ∣ a-1
  · left
    have : ¬ (p:ℤ) ∣ a+1 := fun e => by
      have two : (p:ℤ) ∣ 2 := by have := dvd_sub e d; ring_nf at this; exact this
      have := Nat.le_of_dvd two_pos (by exact_mod_cast two : p ∣ 2)
      exact odd (this.antisymm hp.out.two_le)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-1) (p^k)).mpr
      (by exact_mod_cast prime.pow_dvd_of_dvd_mul_right k this dvd)
    rw [Int.cast_sub, sub_eq_zero] at this
    simpa using this
  · right
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+1) (p^k)).mpr
      (by exact_mod_cast prime.pow_dvd_of_dvd_mul_left k d dvd)
    rw [Int.cast_add, Int.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this

/-- Step 1. The product of all units modulo `p^k` is `-1`: each unit cancels with its inverse, except
for `1` and `-1`. -/
lemma units_prod (odd : p ≠ 2) {k : ℕ} (hk : k ≠ 0) : ∏ u : (ZMod (p^k))ˣ, u = -1 := by
  have large : 2 < p^k := (hp.out.two_le.lt_of_ne odd.symm).trans_le (Nat.le_self_pow hk p)
  have ne : (-1 : (ZMod (p^k))ˣ) ≠ 1 := fun e => by
    have : Fact (2 < p^k) := ⟨large⟩
    exact ZMod.neg_one_ne_one (congrArg Units.val e)
  have rest : ∏ u ∈ (univ.erase (1 : (ZMod (p^k))ˣ)).erase (-1), u = 1 := by
    refine prod_involution (fun u _ => u⁻¹) (fun u _ => mul_inv_cancel u) (fun u hu _ e => ?_)
      (fun u hu => ?_) (fun u _ => inv_inv u)
    · have sq : (u : ZMod (p^k)) * u = 1 := by
        rw [← Units.val_mul]
        nth_rewrite 1 [← e]
        rw [inv_mul_cancel, Units.val_one]
      simp only [mem_erase, mem_univ, and_true] at hu
      rcases square_one odd sq with h | h
      · exact hu.2 (Units.ext h)
      · exact hu.1 (Units.ext h)
    · simp only [mem_erase, mem_univ, and_true] at hu ⊢
      exact ⟨fun e => hu.1 (by rw [← inv_inv u, e, inv_neg_one]), inv_ne_one.mpr hu.2⟩
  rw [← mul_prod_erase univ _ (mem_univ 1), ← mul_prod_erase _ _ (mem_erase.mpr ⟨ne, mem_univ _⟩),
    rest, one_mul, mul_one]

/-- Step 1. The product of `p^k` consecutive integers, without the multiples of `p`, is `-1` modulo
`p^k`, since the factors run through all units once. -/
lemma period (odd : p ≠ 2) (k n : ℕ) :
    ((∏ j ∈ Ico n (n+p^k) with ¬ p ∣ j, (j:ℤ) : ℤ) : ZMod (p^k)) = -1 := by
  by_cases hk : k = 0
  · subst hk
    rw [pow_zero]
    exact Subsingleton.elim _ _
  have pos : 0 < p^k := pow_pos hp.out.pos k
  have : NeZero (p^k) := ⟨pos.ne'⟩
  have cop (j : ℕ) : ¬ p ∣ j ↔ j.Coprime (p^k) := by
    rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk), Nat.coprime_comm,
      hp.out.coprime_iff_not_dvd]
  let i (u : (ZMod (p^k))ˣ) : ℕ := n + ((u : ZMod (p^k)) - n).val
  have back (u) : ((i u : ℕ) : ZMod (p^k)) = u := by simp [i]
  have := congrArg Units.val (units_prod odd hk)
  rw [Units.coe_prod, Units.val_neg, Units.val_one] at this
  rw [← this, Int.cast_prod]
  symm
  refine prod_bij (fun u _ => i u) (fun u _ => ?_) (fun u _ v _ e => ?_) (fun j hj => ?_)
    (fun u _ => by rw [Int.cast_natCast, back])
  · rw [mem_filter, mem_Ico, cop, ← ZMod.isUnit_iff_coprime, back]
    exact ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left (ZMod.val_lt _) n⟩, u.isUnit⟩
  · exact Units.ext (by rw [← back u, ← back v, e])
  · rw [mem_filter, mem_Ico, cop] at hj
    refine ⟨ZMod.unitOfCoprime j hj.2, mem_univ _, ?_⟩
    simp only [i, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_sub hj.1.1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The given values `(-1)^n ∏ j`, where `j` runs through the integers `0 < j < n` prime to `p`. -/
def value (p n : ℕ) : ℤ := (-1)^n * ∏ j ∈ Ioo 0 n with ¬ p ∣ j, (j:ℤ)

omit hp in
lemma value_range (n : ℕ) : value p n = (-1)^n * ∏ j ∈ range n with ¬ p ∣ j, (j:ℤ) := by
  have : (Ioo 0 n).filter (fun j => ¬ p ∣ j) = (range n).filter fun j => ¬ p ∣ j := by
    ext j
    simp only [mem_filter, mem_Ioo, mem_range]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.pos_of_ne_zero fun e => h.2 (e ▸ dvd_zero p), h.1⟩, h.2⟩⟩
  rw [value, this]

omit hp in
lemma value_succ (n : ℕ) : value p (n+1) = (if p ∣ n then -1 else -(n:ℤ)) * value p n := by
  rw [value_range, value_range, range_add_one, filter_insert]
  split_ifs with h
  · ring
  · rw [prod_insert (by simp)]
    ring

/-- Step 2. The values at `n` and at `n + p^k` agree modulo `p^k`. -/
lemma value_shift (odd : p ≠ 2) (k n : ℕ) :
    (value p (n+p^k) : ZMod (p^k)) = value p n := by
  have split : (range (n+p^k)).filter (fun j => ¬ p ∣ j) =
      (range n).filter (fun j => ¬ p ∣ j) ∪ (Ico n (n+p^k)).filter fun j => ¬ p ∣ j := by
    rw [← filter_union]
    congr 1
    ext j
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have disj : Disjoint ((range n).filter fun j => ¬ p ∣ j)
      ((Ico n (n+p^k)).filter fun j => ¬ p ∣ j) := by
    rw [disjoint_left]
    intro j a b
    simp only [mem_filter, mem_range, mem_Ico] at a b
    omega
  rw [value_range, value_range, split, prod_union disj, Int.cast_mul, Int.cast_mul, period odd,
    pow_add, (hp.out.odd_of_ne_two odd).pow.neg_one_pow]
  push_cast
  ring

lemma value_congr (odd : p ≠ 2) {k m n : ℕ} (h : n ≡ m [MOD p^k]) :
    ((p^k : ℕ) : ℤ) ∣ value p m - value p n := by
  have step (n l : ℕ) : (value p (n + l*p^k) : ZMod (p^k)) = value p n := by
    induction l with
    | zero => simp
    | succ l ih => rw [add_one_mul, ← add_assoc, value_shift odd, ih]
  have base (n : ℕ) : (value p n : ZMod (p^k)) = value p (n % p^k) := by
    conv_lhs => rw [← Nat.mod_add_div n (p^k), mul_comm]
    exact step _ _
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, base n, base m, h]

end period

end Arche.Lessons.PadicAnalysis.GammaValues
