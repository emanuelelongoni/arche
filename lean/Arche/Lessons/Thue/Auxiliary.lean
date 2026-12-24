import Arche.Lessons.Thue.Shared
import Arche.Lessons.Transcendence.Siegel

/-!
# The auxiliary polynomial

The three steps of nt.thue.auxiliary.proof: the powers of `α` in terms of the first `d` powers, the
linear equations for the coefficients, and a small solution by Siegel's lemma.
-/

namespace Arche.Lessons.Thue.Auxiliary

open Polynomial Finset

/-! ### Step 1: powers of the number -/

/-- The integers `c_{n,i}` with `α ^ n = ∑ i < d, c_{n,i} α ^ i`. -/
noncomputable def powerCoeff (f : ℤ[X]) : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, 0 => -(powerCoeff f n (f.natDegree - 1) * f.coeff 0)
  | n + 1, i + 1 => powerCoeff f n i - powerCoeff f n (f.natDegree - 1) * f.coeff (i + 1)

/-- The largest absolute value of a coefficient. -/
noncomputable def height (f : ℤ[X]) : ℕ := (range (f.natDegree + 1)).sup fun i => (f.coeff i).natAbs

lemma abs_coeff_le (f : ℤ[X]) (i : ℕ) : |f.coeff i| ≤ (height f : ℤ) := by
  rcases lt_or_ge f.natDegree i with h | h
  · simp [coeff_eq_zero_of_natDegree_lt h]
  · have := le_sup (f := fun i => (f.coeff i).natAbs) (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

/-- In each step the bound grows at most by the factor `1 + H`. -/
lemma abs_powerCoeff_le (f : ℤ[X]) (n i : ℕ) :
    |powerCoeff f n i| ≤ (1 + (height f : ℤ)) ^ n := by
  induction n generalizing i with
  | zero => rw [powerCoeff]; split_ifs <;> simp
  | succ n ih =>
    have h1 := abs_coeff_le f i
    have h2 : |powerCoeff f n (f.natDegree - 1) * f.coeff i| ≤
        (1 + (height f : ℤ)) ^ n * height f := by
      rw [abs_mul]; exact mul_le_mul (ih _) h1 (abs_nonneg _) (by positivity)
    have h3 : (0 : ℤ) ≤ (1 + (height f : ℤ)) ^ n := by positivity
    cases i with
    | zero => rw [powerCoeff, abs_neg, pow_succ]; linarith
    | succ i =>
      rw [powerCoeff, pow_succ]
      linarith [abs_sub (powerCoeff f n i) (powerCoeff f n (f.natDegree - 1) * f.coeff (i + 1)), ih i]

variable {α : ℝ} {f : ℤ[X]}

lemma power_eq (h : IntegralPoint α f) (n : ℕ) :
    α ^ n = ∑ i ∈ range f.natDegree, (powerCoeff f n i : ℝ) * α ^ i := by
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e + 1 := ⟨f.natDegree - 1, by have := h.two_le; omega⟩
  have hroot : α ^ (e + 1) = -∑ i ∈ range (e + 1), (f.coeff i : ℝ) * α ^ i := by
    have := h.root
    rw [aeval_eq_sum_range, he, sum_range_succ, ← he, h.monic.coeff_natDegree] at this
    simp only [zsmul_eq_mul, Int.cast_one, one_mul] at this
    rw [he] at this
    linarith
  induction n with
  | zero => rw [he, sum_range_succ']; simp [powerCoeff]
  | succ n ih =>
    rw [pow_succ, ih, he, sum_range_succ, add_mul, sum_mul]
    rw [mul_assoc, ← pow_succ, hroot, sum_range_succ', sum_range_succ']
    simp only [powerCoeff, he, Nat.add_sub_cancel]
    push_cast
    simp only [sub_mul, sum_sub_distrib, mul_add, mul_neg, mul_sum]
    rw [sub_add_eq_add_sub, add_sub_assoc, neg_add, ← sub_eq_add_neg]
    have h1 : ∑ i ∈ range e, (powerCoeff f n i : ℝ) * α ^ i * α =
        ∑ i ∈ range e, (powerCoeff f n i : ℝ) * α ^ (i + 1) :=
      sum_congr rfl fun i _ => by ring
    have h2 : ∑ i ∈ range e, (powerCoeff f n e : ℝ) * ((f.coeff (i + 1) : ℝ) * α ^ (i + 1)) =
        ∑ i ∈ range e, (powerCoeff f n e : ℝ) * (f.coeff (i + 1) : ℝ) * α ^ (i + 1) :=
      sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    ring

/-! ### Step 2: the equations -/

/-- The polynomial with given coefficients up to the exponent `m`. -/
noncomputable def poly {m : ℕ} (a : Fin (m + 1) → ℤ) : ℤ[X] := 
  ∑ n : Fin (m + 1), monomial (n : ℕ) (a n)

lemma coeff_poly {m : ℕ} (a : Fin (m + 1) → ℤ) (n : Fin (m + 1)) : (poly a).coeff n = a n := by
  rw [poly, finsetSum_coeff, sum_eq_single n]
  · rw [coeff_monomial, Finsupp.single_eq_same]
  · intro i _ hi
    rw [coeff_monomial, Finsupp.single_eq_of_ne (Fin.val_ne_of_ne hi.symm)]
  · simp

lemma natDegree_poly {m : ℕ} (a : Fin (m + 1) → ℤ) : (poly a).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun n _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ n.isLt)

lemma abs_coeff_poly {m : ℕ} (a : Fin (m + 1) → ℤ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ n, |(a n : ℝ)| ≤ D) (n : ℕ) : |((poly a).coeff n : ℝ)| ≤ D := by
  rcases lt_or_ge n (m + 1) with hn | hn
  · have := coeff_poly a ⟨n, hn⟩
    simp only at this
    rw [this]; exact h _
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_poly a).trans_lt hn)]; simpa using hD

/-- The value of `P_j` at `(α, α)` as a sum over the coefficients. -/
lemma value_poly {m : ℕ} (a b : Fin (m + 1) → ℤ) (j : ℕ) (α : ℝ) :
    value (poly a) (poly b) j α α = ∑ n : Fin (m + 1), ((n : ℕ).choose j : ℝ) *
      (a n * α ^ ((n : ℕ) - j) + b n * α ^ ((n : ℕ) - j + 1)) := by
  have h (a : Fin (m + 1) → ℤ) : aeval α (hasseDeriv j (poly a)) =
      ∑ n : Fin (m + 1), ((n : ℕ).choose j : ℝ) * a n * α ^ ((n : ℕ) - j) := by
    simp [poly, map_sum, hasseDeriv_monomial, aeval_monomial]
  rw [value, h, h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- The entry of the matrix for the condition `j`, the power `i` and the unknown `a_n` or `b_n`. -/
noncomputable def entry (f : ℤ[X]) (m j i : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → ℤ
  | .inl n => (n : ℕ).choose j * powerCoeff f (n - j) i
  | .inr n => (n : ℕ).choose j * powerCoeff f (n - j + 1) i

/-- If all inner sums are zero, the condition holds. -/
lemma value_eq_zero (h : IntegralPoint α f) {m : ℕ} (x : Fin (m + 1) ⊕ Fin (m + 1) → ℤ) (j : ℕ)
    (hx : ∀ i < f.natDegree, ∑ u, entry f m j i u * x u = 0) :
    value (poly fun n => x (.inl n)) (poly fun n => x (.inr n)) j α α = 0 := by
  have key : value (poly fun n => x (.inl n)) (poly fun n => x (.inr n)) j α α =
      ∑ i ∈ range f.natDegree, ((∑ u, entry f m j i u * x u : ℤ) : ℝ) * α ^ i := by
    rw [value_poly]
    simp only [Fintype.sum_sum_type, entry]
    push_cast
    simp only [← sum_add_distrib, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [power_eq h (n - j), power_eq h (n - j + 1), mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [key]
  exact sum_eq_zero fun i hi => by rw [hx i (mem_range.mp hi)]; simp

/-- The coefficients of the equations are at most `2^m (1+H)^(m+1)`. -/
lemma abs_entry_le (f : ℤ[X]) (m j i : ℕ) (u : Fin (m + 1) ⊕ Fin (m + 1)) :
    |entry f m j i u| ≤ ((2 ^ m * (1 + height f) ^ (m + 1) : ℕ) : ℤ) := by
  have hH : (1 : ℤ) ≤ 1 + (height f : ℤ) := by omega
  have main (n : Fin (m + 1)) (l : ℕ) (hl : l ≤ m + 1) :
      |((n : ℕ).choose j : ℤ) * powerCoeff f l i| ≤ 2 ^ m * (1 + (height f : ℤ)) ^ (m + 1) := by
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul ?_ ((abs_powerCoeff_le f l i).trans (pow_le_pow_right₀ hH hl))
      (abs_nonneg _) (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ n.isLt))
  push_cast
  rcases u with n | n
  · exact main n _ (by omega)
  · exact main n _ (by omega)

/-! ### Step 3: a small solution -/

/-- nt.thue.auxiliary.proof. For each `k` there is a nonzero polynomial `A + Y B` with integer
coefficients of absolute value at most `C ^ k`, of degree at most `(1 + δ) d k / 2` in `X`, whose
first `k` derivatives vanish at `(α, α)`. -/
theorem auxiliary : AuxiliaryStatement := by
  intro α f h δ hδ hδ1
  set d := f.natDegree with hd
  have hd2 : 2 ≤ d := h.two_le
  set E : ℝ := 8 * (1 + (height f : ℝ)) ^ 2 with hE
  have hH1 : (1 : ℝ) ≤ 1 + (height f : ℝ) := by linarith [(height f).cast_nonneg (α := ℝ)]
  have hE1 : 1 ≤ E := by nlinarith
  refine ⟨E ^ ((d : ℝ) / δ), Real.one_le_rpow hE1 (by positivity), fun k hk => ?_⟩
  set m := degreeBound δ d k with hm
  have hdk : 1 ≤ d * k := Nat.mul_pos (by omega) hk
  have hdkR : (1 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hdk
  -- the choice of `m`
  have hm1 : (1 + δ) * (d * k) < 2 * ((m : ℝ) + 1) := by
    have := Nat.lt_floor_add_one ((1 + δ) * d * k / 2)
    rw [hm, degreeBound]; linarith
  have hm2 : m < d * k := by
    have h1 : (m : ℝ) ≤ (1 + δ) * d * k / 2 := Nat.floor_le (by positivity)
    have : (m : ℝ) < d * k := by nlinarith
    exact_mod_cast this
  have hMN : k * d < (m + 1) + (m + 1) := by
    have : (k : ℝ) * d < (m + 1) + (m + 1) := by nlinarith
    exact_mod_cast this
  let r := (finProdFinEquiv (m := k) (n := d)).symm
  let u := (finSumFinEquiv (m := m + 1) (n := m + 1)).symm
  obtain ⟨x, hx0, hx, hxb⟩ := Transcendence.Siegel.siegel (by rw [mul_comm]; exact hdk) hMN
    (2 ^ m * (1 + height f) ^ (m + 1)) (Nat.succ_le_of_lt (by positivity))
    (fun s t => entry f m (r s).1 (r s).2 (u t)) (fun s t => abs_entry_le f m _ _ _)
  -- the bound of Siegel's lemma is at most `C ^ k`
  have hbound : (((m + 1 + (m + 1) : ℕ) : ℝ) * ((2 ^ m * (1 + height f) ^ (m + 1) : ℕ) : ℝ)) ^
      (((k * d : ℕ) : ℝ) / ((m + 1 + (m + 1) - k * d : ℕ) : ℝ)) ≤ (E ^ ((d : ℝ) / δ)) ^ k := by
    have hbase : ((m + 1 + (m + 1) : ℕ) : ℝ) * ((2 ^ m * (1 + height f) ^ (m + 1) : ℕ) : ℝ) ≤
        E ^ (d * k) := by
      have h1 : m + 1 + (m + 1) ≤ 4 ^ (d * k) := by
        have h2 : d * k < 2 ^ (d * k) := Nat.lt_two_pow_self
        have h3 : 2 ≤ 2 ^ (d * k) := Nat.le_self_pow (by omega) 2
        calc m + 1 + (m + 1) ≤ 2 * (d * k) := by omega
          _ ≤ 2 ^ (d * k) * 2 ^ (d * k) := Nat.mul_le_mul h3 h2.le
          _ = 4 ^ (d * k) := by rw [← mul_pow]; norm_num
      have h1' : ((m + 1 + (m + 1) : ℕ) : ℝ) ≤ 4 ^ (d * k) := by exact_mod_cast h1
      have h4 : (2 : ℝ) ^ m ≤ 2 ^ (d * k) := pow_le_pow_right₀ (by norm_num) hm2.le
      have h5 : (1 + (height f : ℝ)) ^ (m + 1) ≤ (1 + (height f : ℝ)) ^ (2 * (d * k)) :=
        pow_le_pow_right₀ hH1 (by omega)
      have h6 : E ^ (d * k) = 4 ^ (d * k) * (2 ^ (d * k) * (1 + (height f : ℝ)) ^ (2 * (d * k))) := by
        rw [hE, pow_mul (1 + (height f : ℝ)), ← mul_pow, ← mul_pow]; congr 1; ring
      rw [h6]
      push_cast at h1' ⊢
      exact mul_le_mul h1' (mul_le_mul h4 h5 (by positivity) (by positivity)) (by positivity)
        (by positivity)
    have hbase1 : 1 ≤ ((m + 1 + (m + 1) : ℕ) : ℝ) * ((2 ^ m * (1 + height f) ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (by positivity)
    have hexp : ((k * d : ℕ) : ℝ) / ((m + 1 + (m + 1) - k * d : ℕ) : ℝ) ≤ 1 / δ := by
      rw [Nat.cast_sub hMN.le]
      have hpos : (0 : ℝ) < ((m + 1 + (m + 1) : ℕ) : ℝ) - ((k * d : ℕ) : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hMN)
      rw [div_le_div_iff₀ hpos hδ]
      push_cast
      nlinarith
    calc _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase1 hexp
      _ ≤ (E ^ (d * k)) ^ (1 / δ) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (E ^ ((d : ℝ) / δ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
  let y : Fin (m + 1) ⊕ Fin (m + 1) → ℤ := fun v => x (finSumFinEquiv v)
  have hy (v) : |(y v : ℝ)| ≤ (E ^ ((d : ℝ) / δ)) ^ k := by
    have := hxb (finSumFinEquiv v)
    rw [Int.cast_abs] at this
    exact this.trans hbound
  refine ⟨poly fun n => y (.inl n), poly fun n => y (.inr n), ?_,
    abs_coeff_poly _ (by positivity) fun n => hy _, abs_coeff_poly _ (by positivity) fun n => hy _,
    natDegree_poly _, natDegree_poly _, fun j hj => value_eq_zero h y j fun i hi => ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hx0
    funext t
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective t
    rcases v with n | n
    · have := coeff_poly (fun n => y (.inl n)) n
      rw [hcon.1, coeff_zero] at this; exact this.symm
    · have := coeff_poly (fun n => y (.inr n)) n
      rw [hcon.2, coeff_zero] at this; exact this.symm
  · have := hx (finProdFinEquiv (⟨j, hj⟩, ⟨i, hi⟩))
    simp only [r, Equiv.symm_apply_apply] at this
    rw [← this]
    exact Fintype.sum_equiv finSumFinEquiv _ _ fun v => by simp [y, u]

end Arche.Lessons.Thue.Auxiliary
