import Mathlib

open Finset
namespace Arche.Lessons.Modular.WolstenholmeSquares

variable {p : ℕ} [hp : Fact p.Prime]

private lemma nonzero {i : ℕ} (hi : i < p-1) : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma inverseSquares (h : 5 ≤ p) :
    ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod p)⁻¹)^2 = 0 := by
  have perm (g : ZMod p → ZMod p) :
      ∑ i ∈ range p, g i = ∑ x : ZMod p, g x := by
    apply sum_bij' (fun (i : ℕ) _ => (i : ZMod p)) (fun x _ => x.val)
    · simp
    · exact fun x _ => mem_range.mpr x.val_lt
    · exact fun i hi => ZMod.val_cast_of_lt (mem_range.mp hi)
    · simp
    · simp
  have inv : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^2 = ∑ i ∈ range p, (i : ZMod p)^2 := by
    rw [perm (fun x => x⁻¹^2), perm (fun x => x^2)]
    exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^2)
  have formula (n : ℕ) : 6*(∑ i ∈ range n, (i : ZMod p)^2) =
      ((n : ZMod p)-1)*n*(2*n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have six : (6 : ZMod p) ≠ 0 := by
    have nd : ¬p ∣ 6 := by
      rw [show 6 = 2*3 by decide, hp.out.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
    simpa using mt (ZMod.natCast_eq_zero_iff 6 p).mp nd
  have z := formula p
  rw [ZMod.natCast_self, mul_zero, zero_mul, mul_eq_zero] at z
  rw [z.resolve_left six] at inv
  conv_lhs at inv => arg 1; rw [← Nat.sub_add_cancel hp.out.pos]
  rw [sum_range_succ'] at inv
  simpa using inv

private lemma middle {i : ℕ} (hi : i < p-1) {b : ℕ} (hb : p.choose (i+1) = p*b) :
    (b : ZMod p)^2 = (((i+1 : ℕ) : ZMod p)⁻¹)^2 := by
  have kb : (i+1)*b = (p-1).choose i := by
    have e := Nat.add_one_mul_choose_eq (p-1) i
    rw [Nat.sub_add_cancel hp.out.pos, hb, mul_assoc, mul_comm b] at e
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos e.symm
  have falling : ((i.factorial : ℕ) : ZMod p)*((p-1).choose i : ZMod p) =
      (-1 : ZMod p)^i * i.factorial := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod]
    have c : (∏ _j ∈ range i, (-1 : ZMod p)) = (-1 : ZMod p)^i := by simp
    rw [← c,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub (by omega : j ≤ p-1), Nat.cast_sub hp.out.pos, ZMod.natCast_self]
    push_cast
    ring
  have fac : (i.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  rw [mul_comm ((-1 : ZMod p)^i)] at falling
  have sign := mul_left_cancel₀ fac falling
  rw [← kb, Nat.cast_mul] at sign
  have sq : ((↑(i+1 : ℕ) : ZMod p)*b)^2 = 1 := by
    rw [sign, ← pow_mul, mul_comm i, pow_mul]; simp
  rw [mul_pow] at sq
  apply mul_left_cancel₀ (pow_ne_zero 2 (nonzero hi))
  rw [sq, ← mul_pow, mul_inv_cancel₀ (nonzero hi), one_pow]

/-- nt.modular.wolstenholme.proof-a-sum-of-squares. -/
theorem squares (h : 5 ≤ p) : (2*p-1).choose (p-1) ≡ 1 [MOD p^3] := by
  have heaps : (2*p).choose p = ∑ k ∈ range (p+1), p.choose k ^ 2 := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hi)), sq]
  let b := fun i => p.choose (i+1) / p
  have split (i : ℕ) (hi : i < p-1) : p.choose (i+1) = p*b i :=
    (Nat.mul_div_cancel' (hp.out.dvd_choose_self (by omega) (by omega))).symm
  have mixed : (2*p).choose p = 2+p^2*(∑ i ∈ range (p-1), b i ^ 2) := by
    rw [heaps, sum_range_succ]
    have e : ∑ k ∈ range p, p.choose k ^ 2 = p^2*(∑ i ∈ range (p-1), b i ^ 2)+1 := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.out.pos]
      rw [sum_range_succ', mul_sum, Nat.choose_zero_right, one_pow]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [split i (mem_range.mp hi), mul_pow]
    rw [e, Nat.choose_self, one_pow]
    omega
  have third : p ∣ ∑ i ∈ range (p-1), b i ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ← inverseSquares h]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_pow]
    exact middle (mem_range.mp hi) (split i (mem_range.mp hi))
  obtain ⟨t,ht⟩ := third
  rw [Nat.choose_mul_right hp.out.ne_zero, ht] at mixed
  have co := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 2) (by omega))
  symm
  apply Nat.ModEq.cancel_left_of_coprime (co.pow_left 3)
  rw [mixed, Nat.modEq_iff_dvd]
  refine ⟨t, ?_⟩
  push_cast
  ring

private lemma pairDivides (h : 5 ≤ p) {i : ℕ} (hi : i < p-1) :
    (i+1)*(p-(i+1)) ∣ (p-1).factorial := by
  let j := p-1-1-i
  have hj : j < p-1 := by unfold j; omega
  have ne : i ≠ j := by
    obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
    unfold j
    omega
  have sub : ({i,j} : Finset ℕ) ⊆ range (p-1) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    exact mem_range.mpr (by omega)
  have e := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  rw [prod_insert (by simpa using ne), prod_singleton, prod_range_add_one_eq_factorial,
    show j+1 = p-(i+1) by unfold j; omega] at e
  exact e

/-- x.nt.modular.harmonic-numerator.solution, for the reduced rational numerator. -/
theorem harmonic (h : 5 ≤ p) :
    (p:ℤ)^2 ∣ (∑ i ∈ range (p-1), (1:ℚ) / (↑(i+1 : ℕ))).num := by
  let M := (p-1).factorial
  let S := ∑ i ∈ range (p-1), (1:ℚ) / (↑(i+1 : ℕ))
  let U := ∑ i ∈ range (p-1), M / (i+1)
  have integral : (M : ℚ)*S = U := by
    unfold S U
    rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have d : i+1 ∣ M := Nat.dvd_factorial (by omega) (mem_range.mp hi)
    rw [mul_one_div, Nat.cast_div d (by positivity)]
  let A := fun i => M / ((i+1)*(p-(i+1)))
  have factor (i : ℕ) (hi : i < p-1) : (i+1)*(p-(i+1))*A i = M :=
    Nat.mul_div_cancel' (pairDivides h hi)
  have paired : 2*U = p*(∑ i ∈ range (p-1), A i) := by
    have e : (2:ℚ)*U = p*(∑ i ∈ range (p-1), (A i : ℚ)) := by
      rw [← integral, two_mul, ← mul_add]
      unfold S
      conv_lhs => rhs; rhs; rw [← sum_range_reflect]
      rw [← sum_add_distrib, mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have pos : 0 < p-(i+1) := by omega
      rw [show p-1-1-i+1 = p-(i+1) by omega]
      have eq : (M:ℚ) = (↑(i+1 : ℕ) : ℚ)*↑(p-(i+1))*A i := by
        exact_mod_cast (factor i hi).symm
      rw [eq]
      have add : (↑(i+1 : ℕ) : ℚ)+↑(p-(i+1)) = p := by
        exact_mod_cast Nat.add_sub_of_le (show i+1 ≤ p by omega)
      field_simp
      linear_combination (A i : ℚ) * add
    exact_mod_cast e
  have extra : p ∣ ∑ i ∈ range (p-1), A i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    trans -(M : ZMod p)*(∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod p)⁻¹)^2)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have eq := congrArg (Nat.cast : ℕ → ZMod p) (factor i hi)
      simp only [Nat.cast_mul, Nat.cast_sub (show i+1 ≤ p by omega),
        ZMod.natCast_self, zero_sub] at eq
      rw [← eq]
      have hn := nonzero hi
      field_simp
    · rw [inverseSquares h, mul_zero]
  have du : p^2 ∣ U := by
    have co := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 2) (by omega))
    apply (co.pow_left 2).dvd_of_dvd_mul_left
    rw [paired, sq]
    exact mul_dvd_mul_left _ extra
  have cross : (M : ℤ)*S.num = (S.den : ℤ)*U := by
    have eq : (M : ℚ)*S.num = (S.den : ℚ)*U := by
      rw [← Rat.mul_den_eq_num, ← integral]
      ring
    exact_mod_cast eq
  have co : p.Coprime M := hp.out.coprime_iff_not_dvd.mpr (by
    unfold M; rw [hp.out.dvd_factorial]; omega)
  change (p:ℤ)^2 ∣ S.num
  apply (show IsCoprime ((p:ℤ)^2) M by exact_mod_cast (co.pow_left 2).isCoprime).dvd_of_dvd_mul_left
  rw [cross]
  exact dvd_mul_of_dvd_right (by exact_mod_cast du) _

end Arche.Lessons.Modular.WolstenholmeSquares
