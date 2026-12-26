import Arche.Lessons.Approximation.Liouville
import Arche.Lessons.Next.N4Most.Baire
import Arche.Lessons.Next.N4Most.Cover

/-! Numbers that are too close to fractions: most numbers, of length zero, and all transcendental. -/

open Set Filter Topology Polynomial
open scoped nonZeroDivisors

namespace Arche.Lessons.Next.N4Most.Liouville

open Baire Cover

/-- The set `L`. -/
def L : Set ℝ :=
  {x | ∀ n : ℕ, 1 ≤ n → ∃ p q : ℤ, 2 ≤ q ∧ 0 < |x - p / (q : ℝ)| ∧ |x - p / (q : ℝ)| < 1 / (q : ℝ) ^ n}

/-- The set `V_n` of Step 1. -/
def V (n : ℕ) : Set ℝ :=
  {x | ∃ p q : ℤ, 2 ≤ q ∧ 0 < |x - p / (q : ℝ)| ∧ |x - p / (q : ℝ)| < 1 / (q : ℝ) ^ n}

/-- Step 1: `V_n` is a union of open sets. -/
lemma isOpen_V (n : ℕ) : IsOpen (V n) := by
  have : V n = ⋃ p : ℤ, ⋃ q : ℤ, ⋃ _ : 2 ≤ q,
      {x : ℝ | 0 < |x - p / (q : ℝ)|} ∩ {x : ℝ | |x - p / (q : ℝ)| < 1 / (q : ℝ) ^ n} := by
    ext x; simp [V, and_left_comm]
  rw [this]
  refine isOpen_iUnion fun p => isOpen_iUnion fun q => isOpen_iUnion fun _ => ?_
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

/-- Step 1: the fractions with a denominator `q ≥ 2` are dense. -/
lemma exists_fraction {a b : ℝ} (hab : a < b) : ∃ p q : ℤ, 2 ≤ q ∧ a < p / (q : ℝ) ∧ p / (q : ℝ) < b := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hab
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have e : ((2 * r.num : ℤ) : ℝ) / ((2 * r.den : ℤ) : ℝ) = r := by
    rw [Rat.cast_def]; push_cast; field_simp
  have := r.den_pos
  exact ⟨2 * r.num, 2 * r.den, by omega, by rwa [e], by rwa [e]⟩

/-- Step 1: `V_n` is dense, because it has points as close as one likes to each of these fractions. -/
lemma dense_V (n : ℕ) : Dense (V n) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨p, q, hq, h1, h2⟩ := exists_fraction hab
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < min (b - p / (q : ℝ)) (1 / (q : ℝ) ^ n) := lt_min (by linarith) (by positivity)
  have l1 := min_le_left (b - p / (q : ℝ)) (1 / (q : ℝ) ^ n)
  have l2 := min_le_right (b - p / (q : ℝ)) (1 / (q : ℝ) ^ n)
  refine ⟨p / (q : ℝ) + min (b - p / (q : ℝ)) (1 / (q : ℝ) ^ n) / 2, ⟨p, q, hq, ?_, ?_⟩, by linarith,
    by linarith⟩ <;> rw [add_sub_cancel_left, abs_of_pos (by linarith)] <;> linarith

/-- Step 1, part (a). -/
theorem most : MostPoints fun x => x ∈ L := by
  refine Meagre.mono (B := ⋃ n, (V (n + 1))ᶜ) ⟨_, fun n => ?_, rfl⟩ fun x hx => ?_
  · refine (nowhereDense_closed_iff (isOpen_V _).isClosed_compl).2 ?_
    rw [compl_compl]
    exact dense_V _
  · by_contra hno
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hno
    refine hx fun n hn => ?_
    have := hno (n - 1)
    rwa [Nat.sub_add_cancel hn] at this

/-! Step 2. The denominator `q ≥ 2` is `j + 2`. -/

/-- The sum of `1/q²` over `q ≥ 2` converges and is at most `1`. -/
lemma sum_squares : Summable (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2) ∧ ∑' j : ℕ, 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 := by
  have h0 (j : ℕ) : 0 ≤ 1 / ((j : ℝ) + 2) ^ 2 := by positivity
  have h (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      push_cast
      linarith
  have h1 (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 :=
    (h n).trans (by linarith [(by positivity : 0 ≤ 1 / ((n : ℝ) + 1))])
  exact ⟨summable_of_sum_range_le h0 h1, Real.tsum_le_of_sum_range_le h0 h1⟩

/-- The lengths of the intervals with the denominator `q = j + 2` have a sum of at most
`4 q^(1-n) ≤ 4 / 2^(n-3) · 1/q²`; here `n = i + 3`. -/
lemma row_le (i j : ℕ) : ((j : ℝ) + 3) * (2 / ((j : ℝ) + 2) ^ (i + 3)) ≤
    4 / 2 ^ i * (1 / ((j : ℝ) + 2) ^ 2) := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h1 : (2 : ℝ) ^ i ≤ ((j : ℝ) + 2) ^ i := pow_le_pow_left₀ (by norm_num) (by linarith) i
  calc ((j : ℝ) + 3) * (2 / ((j : ℝ) + 2) ^ (i + 3))
      ≤ (2 * ((j : ℝ) + 2)) * (2 / ((j : ℝ) + 2) ^ (i + 3)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 / ((j : ℝ) + 2) ^ i * (1 / ((j : ℝ) + 2) ^ 2) := by
        rw [pow_add]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1) (by positivity)

/-- Step 2: a point of `L ∩ [0, 1]` lies within `q⁻ⁿ` of some `p/q` with `q ≥ 2` and `0 ≤ p ≤ q`. -/
lemma exists_numerator {x : ℝ} (hx : x ∈ L ∩ Icc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (j : ℕ) (p : Fin (j + 3)), |x - (p : ℕ) / ((j : ℝ) + 2)| < 1 / ((j : ℝ) + 2) ^ n := by
  obtain ⟨p, q, hq, -, h⟩ := hx.1 n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = j + 2 := ⟨(q - 2).toNat, by omega⟩
  push_cast at h
  have hq0 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h1 : 1 / ((j : ℝ) + 2) ^ n ≤ 1 / ((j : ℝ) + 2) := by
    refine div_le_div_of_nonneg_left zero_le_one hq0 ?_
    calc (j : ℝ) + 2 = ((j : ℝ) + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) hn
  have h2 := abs_lt.1 (h.trans_le h1)
  have e : (p : ℝ) / ((j : ℝ) + 2) * ((j : ℝ) + 2) = p := div_mul_cancel₀ _ hq0.ne'
  have e1 : 1 / ((j : ℝ) + 2) * ((j : ℝ) + 2) = 1 := div_mul_cancel₀ _ hq0.ne'
  -- `-1 < p < q + 1`
  have low : (-1 : ℝ) < p := by
    have : -(1 / ((j : ℝ) + 2)) < p / ((j : ℝ) + 2) := by linarith [h2.2, hx.2.1]
    have := mul_lt_mul_of_pos_right this hq0
    linarith
  have high : (p : ℝ) < j + 3 := by
    have : p / ((j : ℝ) + 2) < 1 + 1 / ((j : ℝ) + 2) := by linarith [h2.1, hx.2.2]
    have := mul_lt_mul_of_pos_right this hq0
    linarith
  have low' : -1 < p := by exact_mod_cast low
  have high' : p < j + 3 := by exact_mod_cast high
  refine ⟨j, ⟨p.toNat, by omega⟩, ?_⟩
  have : ((p.toNat : ℕ) : ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ p)
  simpa only [this] using h

/-- Step 2, part (b). -/
theorem short {ε : ℝ} (hε : 0 < ε) : CoveredBelow (L ∩ Icc 0 1) ε := by
  -- `n = i + 3` with `4 / 2^(n-3) < ε`
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
  have hi' : 4 / (2 : ℝ) ^ i < ε := by
    rw [one_div, inv_pow] at hi
    rw [div_eq_mul_inv]; linarith
  let u : (Σ j : ℕ, Fin (j + 3)) → ℝ := fun s => (s.2 : ℕ) / ((s.1 : ℝ) + 2) - 1 / ((s.1 : ℝ) + 2) ^ (i + 3)
  let v : (Σ j : ℕ, Fin (j + 3)) → ℝ := fun s => (s.2 : ℕ) / ((s.1 : ℝ) + 2) + 1 / ((s.1 : ℝ) + 2) ^ (i + 3)
  have len (s : Σ j : ℕ, Fin (j + 3)) : v s - u s = 2 / ((s.1 : ℝ) + 2) ^ (i + 3) := by
    simp only [u, v]; ring
  have len0 (s : Σ j : ℕ, Fin (j + 3)) : 0 < v s - u s := by rw [len]; positivity
  have row (j : ℕ) : ∑' p : Fin (j + 3), (v ⟨j, p⟩ - u ⟨j, p⟩) =
      ((j : ℝ) + 3) * (2 / ((j : ℝ) + 2) ^ (i + 3)) := by
    simp only [len, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have rows : Summable fun j : ℕ => ∑' p : Fin (j + 3), (v ⟨j, p⟩ - u ⟨j, p⟩) := by
    simp only [row]
    exact (sum_squares.1.mul_left (4 / 2 ^ i)).of_nonneg_of_le (fun j => by positivity) (row_le i)
  have sum : Summable fun s => v s - u s :=
    (summable_sigma_of_nonneg fun s => (len0 s).le).2 ⟨fun j => (hasSum_fintype _).summable, rows⟩
  refine ⟨Σ j : ℕ, Fin (j + 3), inferInstance, u, v, fun s => sub_pos.1 (len0 s), fun x hx => ?_, sum, ?_⟩
  · obtain ⟨j, p, h⟩ := exists_numerator hx (n := i + 3) (by omega)
    rw [abs_lt] at h
    exact mem_iUnion.2 ⟨⟨j, p⟩, by simp only [u]; linarith [h.1], by simp only [v]; linarith [h.2]⟩
  · refine lt_of_le_of_lt ?_ hi'
    rw [sum.tsum_sigma' fun j => (hasSum_fintype _).summable]
    simp only [row]
    calc ∑' j : ℕ, ((j : ℝ) + 3) * (2 / ((j : ℝ) + 2) ^ (i + 3))
        ≤ ∑' j : ℕ, 4 / 2 ^ i * (1 / ((j : ℝ) + 2) ^ 2) := by
          refine Summable.tsum_le_tsum (row_le i) ?_ (sum_squares.1.mul_left _)
          simpa only [row] using rows
      _ = 4 / 2 ^ i * ∑' j : ℕ, 1 / ((j : ℝ) + 2) ^ 2 := tsum_mul_left
      _ ≤ 4 / 2 ^ i := mul_le_of_le_one_right (by positivity) sum_squares.2

/-- Step 3: a number of `L` is not rational. -/
lemma irrational {x : ℝ} (hx : x ∈ L) : Irrational x := by
  rintro ⟨r, rfl⟩
  have hb0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r.den : ℝ) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, q, hq, h0, h⟩ := hx (k + 1) (by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- `|a/b - p/q| = |a q - b p| / (b q) ≥ 1 / (b q)`
  have e : (r : ℝ) - p / (q : ℝ) = ((r.num * q - r.den * p : ℤ) : ℝ) / (r.den * q) := by
    rw [Rat.cast_def]; push_cast
    field_simp
  have hz : r.num * q - r.den * p ≠ 0 := by
    intro hz
    rw [e, hz] at h0
    simp at h0
  have lower : 1 / ((r.den : ℝ) * q) ≤ |(r : ℝ) - p / (q : ℝ)| := by
    rw [e, abs_div, abs_of_pos (mul_pos hb0 hq0)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Int.one_le_abs hz
  have upper : 1 / (q : ℝ) ^ (k + 1) ≤ 1 / ((r.den : ℝ) * q) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ (by norm_num) hq2 k)) hq0.le
  linarith

/-- Step 3: an irrational root of a polynomial with integer coefficients is a root of one without rational
roots: divide by the factors of the rational roots and clear the denominators. -/
lemma exists_without_rational_root {x : ℝ} (hx : Irrational x) {P : ℤ[X]} (hP : P ≠ 0) (h : aeval x P = 0) :
    ∃ f : ℤ[X], 1 ≤ f.natDegree ∧ (∀ r : ℚ, aeval r f ≠ 0) ∧ aeval x f = 0 := by
  let P' : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hP' : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hP
  obtain ⟨Q, hQ, -, hroots⟩ := exists_prod_multiset_X_sub_C_mul P'
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP' hQ.symm
  have hxP : aeval x P' = 0 := by rw [aeval_map_algebraMap]; exact h
  -- `x` is not a root of the factors that were divided out
  have hxQ : aeval x Q = 0 := by
    rw [← hQ, map_mul, mul_eq_zero] at hxP
    refine hxP.resolve_left fun h0 => ?_
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨F, hF, hF0⟩ := h0
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hF
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hF0
    exact hx ⟨a, hF0.symm⟩
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ Q
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hfx : aeval x (IsLocalization.integerNormalization ℤ⁰ Q) = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ hxQ
  have hrat : ∀ r : ℚ, aeval r (IsLocalization.integerNormalization ℤ⁰ Q) ≠ 0 := by
    intro r
    rw [← aeval_map_algebraMap ℚ, he]
    change eval r (b • Q) ≠ 0
    rw [eval_smul]
    refine smul_ne_zero hb' fun hr => ?_
    have : r ∈ Q.roots := (mem_roots hQ0).2 hr
    rw [hroots] at this
    exact Multiset.notMem_zero r this
  refine ⟨_, Nat.one_le_iff_ne_zero.2 fun hd => ?_, hrat, hfx⟩
  -- a constant with the root `x` is `0`, and then every rational number is a root
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at hfx
  refine hrat 0 ?_
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C]
  have : (IsLocalization.integerNormalization ℤ⁰ Q).coeff 0 = 0 := by simpa using hfx
  rw [this, map_zero]

/-- Step 3, part (c). -/
theorem no_root {x : ℝ} (hx : x ∈ L) (P : ℤ[X]) (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h
  obtain ⟨f, hd, hr, hf⟩ := exists_without_rational_root (irrational hx) hP h
  -- Liouville's inequality
  obtain ⟨c, hc, hb⟩ := Approximation.Liouville.inequality f x hd hr hf
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / c) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, q, hq, -, hlt⟩ := hx (f.natDegree + k) (by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have lower := hb p q (by omega)
  have h1 : 1 / c < (q : ℝ) ^ k := hk.trans_le (pow_le_pow_left₀ (by norm_num) hq2 k)
  have upper : 1 / (q : ℝ) ^ (f.natDegree + k) < c / (q : ℝ) ^ f.natDegree := by
    rw [pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 < (q : ℝ) ^ k * c := (div_lt_iff₀ hc).1 h1
    have h3 : (0 : ℝ) < (q : ℝ) ^ f.natDegree := by positivity
    nlinarith [mul_lt_mul_of_pos_left h2 h3]
  linarith

/-- Certifies `x.top.most.liouville.solution`. (a) Most real numbers belong to `L`. (b) For every `ε > 0`
countably many open intervals whose lengths have a sum less than `ε` cover `L ∩ [0, 1]`. (c) No member of `L` is a
root of a nonzero polynomial with integer coefficients. -/
theorem liouville :
    (MostPoints fun x : ℝ => x ∈ L) ∧ (∀ ε > 0, CoveredBelow (L ∩ Icc 0 1) ε) ∧
      ∀ x ∈ L, ∀ P : ℤ[X], P ≠ 0 → aeval x P ≠ 0 :=
  ⟨most, fun _ hε => short hε, fun _ hx => no_root hx⟩

end Arche.Lessons.Next.N4Most.Liouville
