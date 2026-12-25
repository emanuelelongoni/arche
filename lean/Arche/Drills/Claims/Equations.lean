import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import Arche.Lessons.Linear.TwoByTwoNormalForm

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/annihilate.yaml` assert or presuppose. -/

namespace Arche.Drills.Claims.Equations

open Polynomial Finset

/-! ### Which rule makes this list? -/

section Rules

variable {K : Type*} [Field K]

/-- The list `x` follows a rule of length `k`: each entry from the place `k` on is the same combination of the
`k` entries before it. The number `c i` stands at the entry `x (m + i)`, so it is `c_{k - i}` in the text. For
`k = 0` this says that all entries are zero. -/
def Follows (k : ℕ) (x : ℕ → K) : Prop :=
  ∃ c : ℕ → K, ∀ m, x (m + k) = ∑ i ∈ range k, c i * x (m + i)

/-- The shift, which moves a list one place to the left. -/
def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ

theorem shift_pow (i : ℕ) (x : ℕ → K) (m : ℕ) : (shift ^ i) x m = x (m + i) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ i) x (m + 1) = _
    rw [ih]
    congr 1
    omega

/-- A polynomial in the shift, applied to a list. -/
theorem aeval_shift (p : K[X]) {n : ℕ} (h : p.natDegree < n) (x : ℕ → K) (m : ℕ) :
    aeval shift p x m = ∑ i ∈ range n, p.coeff i * x (m + i) := by
  rw [aeval_eq_sum_range' h]
  simp [LinearMap.sum_apply, shift_pow]

/-- A rule of length `k` is a monic polynomial of degree `k` that is zero at the list. -/
theorem follows_iff {k : ℕ} {x : ℕ → K} :
    Follows k x ↔ ∃ p : K[X], p.Monic ∧ p.natDegree = k ∧ aeval shift p x = 0 := by
  constructor
  · rintro ⟨c, h⟩
    have hd := degree_sum_fin_lt (n := k) fun i => c i
    have hm := monic_X_pow_sub hd
    have hn : (X ^ k - ∑ i : Fin k, C (c i) * X ^ (i : ℕ)).natDegree = k := by
      refine natDegree_eq_of_degree_eq_some ?_
      rw [degree_sub_eq_left_of_degree_lt] <;> simp [hd]
    refine ⟨_, hm, hn, ?_⟩
    ext m
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, LinearMap.sub_apply,
      LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift_pow, Pi.zero_apply]
    rw [h m, Fin.sum_univ_eq_sum_range (fun i => c i * x (m + i)), sub_self]
  · rintro ⟨p, hp, rfl, h⟩
    refine ⟨fun i => -p.coeff i, fun m => ?_⟩
    have := congrFun h m
    rw [aeval_shift p (Nat.lt_succ_self _), sum_range_succ, hp.coeff_natDegree, Pi.zero_apply] at this
    simp only [neg_mul, sum_neg_distrib]
    linear_combination this

/-- A list that follows a rule follows also every longer length. So "none of length two" means "none of length at
most two". -/
theorem Follows.mono {k l : ℕ} {x : ℕ → K} (h : Follows k x) (hkl : k ≤ l) : Follows l x := by
  obtain ⟨p, hp, rfl, hz⟩ := follows_iff.1 h
  refine follows_iff.2 ⟨X ^ (l - p.natDegree) * p, (monic_X_pow _).mul hp, ?_, ?_⟩
  · rw [(monic_X_pow _).natDegree_mul hp, natDegree_X_pow]
    omega
  · rw [map_mul, mul_apply_eq_comp, hz, map_zero]

/-- A list that follows a rule of length `k` and begins with `k` zeros is zero. -/
theorem Follows.eq_zero {k : ℕ} {x : ℕ → K} (h : Follows k x) (h0 : ∀ m < k, x m = 0) (m : ℕ) :
    x m = 0 := by
  obtain ⟨c, h⟩ := h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < k
    · exact h0 m hm
    · rw [← Nat.sub_add_cancel (not_lt.1 hm), h]
      refine sum_eq_zero fun i hi => ?_
      rw [ih _ (by have := mem_range.1 hi; omega), mul_zero]

/-- Assignment `which-rule-makes-this-list`, part 3, sums and differences. If `x` and `y` follow rules of the
lengths `k` and `l`, then `a x + b y` follows one of length `k + l`. -/
theorem Follows.combination {k l : ℕ} {x y : ℕ → K} (hx : Follows k x) (hy : Follows l y) (a b : K) :
    Follows (k + l) (a • x + b • y) := by
  obtain ⟨p, hp, rfl, hx0⟩ := follows_iff.1 hx
  obtain ⟨q, hq, rfl, hy0⟩ := follows_iff.1 hy
  refine follows_iff.2 ⟨p * q, hp.mul hq, hp.natDegree_mul hq, ?_⟩
  rw [map_add, map_smul, map_smul]
  nth_rw 1 [mul_comm p q]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx0, hy0]
  simp

/-- Assignment `which-rule-makes-this-list`, part 2. If two lists each follow some rule of length at most `k`,
possibly different ones, and agree in the first `2 k` places, then they are equal. -/
theorem eq_of_agree {k : ℕ} {x y : ℕ → K} (hx : ∃ i ≤ k, Follows i x) (hy : ∃ j ≤ k, Follows j y)
    (h : ∀ m < 2 * k, x m = y m) : x = y := by
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨j, hj, hy⟩ := hy
  have := (hx.mono hi).combination (hy.mono hj) 1 (-1)
  ext m
  have := this.eq_zero (fun m hm => by simp [h m (by omega)]) m
  simpa [add_neg_eq_zero] using this

/-- Assignment `which-rule-makes-this-list`, part 2. For every `k ≥ 1` the first `2 k - 1` places are not enough:
two real lists that both follow a rule of length `k` agree there and differ in the next place. -/
theorem fewer_not_enough {k : ℕ} (hk : 1 ≤ k) : ∃ x y : ℕ → ℝ, Follows k x ∧ Follows k y ∧
    (∀ m < 2 * k - 1, x m = y m) ∧ x (2 * k - 1) ≠ y (2 * k - 1) := by
  have key : ∀ a : ℝ, Follows k fun m => if m % k = k - 1 then a ^ (m / k) else 0 := by
    intro a
    refine ⟨fun i => if i = 0 then a else 0, fun m => ?_⟩
    rw [sum_eq_single 0 (by intro i _ hi; simp [hi]) (by intro h; simp at h; omega)]
    simp only [Nat.add_mod_right, Nat.add_div_right m hk, add_zero, ite_true]
    split_ifs <;> ring
  refine ⟨_, _, key 1, key 2, fun m hm => ?_, ?_⟩
  · by_cases h : m % k = k - 1
    · have : m / k = 0 := by
        have h1 := Nat.div_add_mod m k
        by_contra h2
        have : k * 1 ≤ k * (m / k) := Nat.mul_le_mul_left k (Nat.pos_of_ne_zero h2)
        omega
      simp [this]
    · simp [h]
  · have e : 2 * k - 1 = k - 1 + k := by omega
    have h1 : (2 * k - 1) % k = k - 1 := by
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 * k - 1) / k = 1 := by
      rw [e, Nat.add_div_right _ hk, Nat.div_eq_of_lt (by omega)]
    simp [h1, h2]

/-- Assignment `which-rule-makes-this-list`, part 2 and its note, `k = 2`: four numbers are enough, and three are
not. -/
theorem four_for_two : (∀ x y : ℕ → ℝ, (∃ i ≤ 2, Follows i x) → (∃ j ≤ 2, Follows j y) →
      (∀ m < 4, x m = y m) → x = y) ∧
    ∃ x y : ℕ → ℝ, Follows 2 x ∧ Follows 2 y ∧ (∀ m < 3, x m = y m) ∧ x ≠ y := by
  refine ⟨fun x y hx hy h => eq_of_agree hx hy h, ?_⟩
  obtain ⟨x, y, hx, hy, h, h'⟩ := fewer_not_enough (k := 2) (by norm_num)
  exact ⟨x, y, hx, hy, h, fun e => h' (congrFun e _)⟩

/-! #### The lists of part 1 -/

/-- Assignment `which-rule-makes-this-list`, part 1 and its note. The squares follow a rule of length three,
`x (m + 3) = 3 x (m + 2) - 3 x (m + 1) + x m`, and none of length at most two. -/
theorem squares : Follows 3 (fun m : ℕ => (m : ℝ) ^ 2) ∧
    ∀ k ≤ 2, ¬Follows k (fun m : ℕ => (m : ℝ) ^ 2) := by
  constructor
  · refine ⟨fun i => if i = 0 then 1 else if i = 1 then -3 else 3, fun m => ?_⟩
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    norm_num
    ring
  · intro k hk h
    obtain ⟨c, h⟩ := h.mono hk
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [sum_range_succ, sum_range_zero] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith

/-- Assignment `which-rule-makes-this-list`, part 1. The cubes follow a rule of length four, and none of length at
most three. -/
theorem cubes : Follows 4 (fun m : ℕ => (m : ℝ) ^ 3) ∧
    ∀ k ≤ 3, ¬Follows k (fun m : ℕ => (m : ℝ) ^ 3) := by
  constructor
  · refine ⟨fun i => if i = 0 then -1 else if i = 1 then 4 else if i = 2 then -6 else 4, fun m => ?_⟩
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    norm_num
    ring
  · intro k hk h
    obtain ⟨c, h⟩ := h.mono hk
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [sum_range_succ, sum_range_zero] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    linarith

/-- Assignment `which-rule-makes-this-list`, part 1. The list `m 2 ^ m` follows a rule of length two, and none of
length at most one. -/
theorem m_two_pow : Follows 2 (fun m : ℕ => (m : ℝ) * 2 ^ m) ∧
    ∀ k ≤ 1, ¬Follows k (fun m : ℕ => (m : ℝ) * 2 ^ m) := by
  constructor
  · refine ⟨fun i => if i = 0 then -4 else 4, fun m => ?_⟩
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    norm_num
    ring
  · intro k hk h
    obtain ⟨c, h⟩ := h.mono hk
    have h0 := h 0
    simp at h0

/-! #### The space of the shifts -/

/-- The space that a list and all its shifts span. -/
def orbitSpan (x : ℕ → K) : Submodule K (ℕ → K) := Submodule.span K (Set.range fun i => (shift ^ i) x)

theorem aeval_mem_span (p : K[X]) {n : ℕ} (hn : p.natDegree < n) (x : ℕ → K) :
    aeval shift p x ∈ Submodule.span K (Set.range fun i : Fin n => (shift ^ (i : ℕ)) x) := by
  rw [aeval_eq_sum_range' hn, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, mem_range.1 hi⟩, rfl⟩)

/-- If a list follows a rule of length `k`, then the list and its first `k - 1` shifts span all shifts. -/
theorem Follows.orbitSpan_eq {k : ℕ} {x : ℕ → K} (h : Follows k x) :
    orbitSpan x = Submodule.span K (Set.range fun i : Fin k => (shift ^ (i : ℕ)) x) := by
  apply le_antisymm
  · obtain ⟨p, hp, rfl, hz⟩ := follows_iff.1 h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have e : (shift ^ i) x = aeval shift (X ^ i %ₘ p) x := by
      have := congrArg (fun q => aeval shift q x) (modByMonic_add_div (X ^ i) p)
      simp only [map_add, LinearMap.add_apply, mul_comm p, map_mul, mul_apply_eq_comp, hz, map_zero,
        add_zero, map_pow, aeval_X] at this
      exact this.symm
    simp only [e]
    by_cases h1 : p = 1
    · subst h1
      simp
    · exact aeval_mem_span _ (natDegree_modByMonic_lt _ hp h1) x
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- If all shifts of a list lie in the span of `n` lists, then the list follows a rule of length `n`. -/
theorem follows_of_span {n : ℕ} {x : ℕ → K} (f : Fin n → ℕ → K)
    (h : orbitSpan x ≤ Submodule.span K (Set.range f)) : Follows n x := by
  have : ¬LinearIndependent K fun i : Fin (n + 1) => (shift ^ (i : ℕ)) x := by
    intro hi
    have h1 := finrank_span_eq_card hi
    have h2 : Submodule.span K (Set.range fun i : Fin (n + 1) => (shift ^ (i : ℕ)) x) ≤
        Submodule.span K (Set.range f) := by
      refine le_trans (Submodule.span_mono ?_) h
      rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    have := FiniteDimensional.span_of_finite K (Set.finite_range f)
    have h3 := (Submodule.finrank_mono h2).trans (finrank_range_le_card f)
    simp only [h1, Fintype.card_fin] at h3
    omega
  rw [Fintype.linearIndependent_iff] at this
  push Not at this
  obtain ⟨g, hg, j, hj⟩ := this
  let p : K[X] := ∑ i : Fin (n + 1), C (g i) * X ^ (i : ℕ)
  have hc : p.coeff j = g j := by
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Fin.val_injective.ne hij.symm]
    · simp
  have hp : p ≠ 0 := fun h0 => hj (by rw [← hc, h0, coeff_zero])
  have hd : p.natDegree ≤ n :=
    Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hp).2 (degree_sum_fin_lt g))
  have h0 : aeval shift p x = 0 := by
    rw [← hg]
    simp [p, LinearMap.sum_apply]
  refine Follows.mono (follows_iff.2 ⟨C p.leadingCoeff⁻¹ * p, ?_, rfl, ?_⟩) ?_
  · rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hp
  · rw [map_mul, mul_apply_eq_comp, h0, map_zero]
  · rwa [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hp))]

/-- Assignment `which-rule-makes-this-list`, part 4 and the margin note. A list follows some rule exactly if the list
and all its shifts span a space of finite dimension. -/
theorem follows_iff_finiteDimensional (x : ℕ → K) :
    (∃ k, Follows k x) ↔ FiniteDimensional K (orbitSpan x) := by
  constructor
  · rintro ⟨k, h⟩
    rw [h.orbitSpan_eq]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  · intro h
    let b := Module.finBasis K (orbitSpan x)
    refine ⟨_, follows_of_span (fun i => (b i : ℕ → K)) ?_⟩
    have := congrArg (Submodule.map (orbitSpan x).subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    exact this.ge

/-- Assignment `which-rule-makes-this-list`, part 3, products. If `x` and `y` follow rules of the lengths `k` and
`l`, then the list `x m * y m` follows one of length `k l`. -/
theorem Follows.mul {k l : ℕ} {x y : ℕ → K} (hx : Follows k x) (hy : Follows l y) :
    Follows (k * l) (x * y) := by
  let f : Fin (k * l) → ℕ → K := fun i =>
    (shift ^ ((finProdFinEquiv.symm i).1 : ℕ)) x * (shift ^ ((finProdFinEquiv.symm i).2 : ℕ)) y
  refine follows_of_span f (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  have e : (shift ^ i) (x * y) = (shift ^ i) x * (shift ^ i) y := by
    ext m
    simp [shift_pow]
  have h1 : (shift ^ i) x ∈ orbitSpan x := Submodule.subset_span ⟨i, rfl⟩
  have h2 : (shift ^ i) y ∈ orbitSpan y := Submodule.subset_span ⟨i, rfl⟩
  rw [hx.orbitSpan_eq] at h1
  rw [hy.orbitSpan_eq] at h2
  have h3 := Submodule.mul_mem_mul h1 h2
  rw [Submodule.span_mul_span] at h3
  simp only [e, SetLike.mem_coe]
  refine Submodule.span_mono ?_ h3
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨finProdFinEquiv (a, b), by simp only [f, Equiv.symm_apply_apply]⟩

/-- Assignment `which-rule-makes-this-list`, the note: two real lists with rules of length two have a product list
with a rule of length four. -/
theorem product_four {x y : ℕ → ℝ} (hx : Follows 2 x) (hy : Follows 2 y) :
    Follows 4 fun m => x m * y m :=
  hx.mul hy

/-! #### Lists without a rule -/

/-- A list of positive numbers in which the quotients of neighbours grow beyond every bound follows no rule. -/
theorem no_rule_of_growth {x : ℕ → ℝ} (h0 : ∀ m, 0 < x m)
    (h : ∀ C : ℝ, ∃ N, ∀ m ≥ N, C * x m ≤ x (m + 1)) (k : ℕ) : ¬Follows k x := by
  rintro hk
  obtain ⟨c, hc⟩ := hk.mono (Nat.le_succ k)
  obtain ⟨N, hN⟩ := h (∑ i ∈ range (k + 1), |c i| + 1)
  have hs : 0 ≤ ∑ i ∈ range (k + 1), |c i| := sum_nonneg fun _ _ => abs_nonneg _
  have mono : ∀ j, ∀ m ≥ N, x m ≤ x (m + j) := by
    intro j m hm
    induction j with
    | zero => rfl
    | succ j ih =>
      have := hN (m + j) (by omega)
      have := mul_nonneg hs (h0 (m + j)).le
      rw [← add_assoc]
      linarith
  have h1 : x (N + (k + 1)) ≤ (∑ i ∈ range (k + 1), |c i|) * x (N + k) := by
    rw [hc, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have h2 := mono (k - i) (N + i) (by omega)
    rw [show N + i + (k - i) = N + k by omega] at h2
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (h0 _).le).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have h2 := hN (N + k) (by omega)
  have := h0 (N + k)
  rw [← add_assoc] at h1
  linarith

/-- Assignment `which-rule-makes-this-list`, part 4. The factorials follow no rule. -/
theorem factorials (k : ℕ) : ¬Follows k fun m : ℕ => (m.factorial : ℝ) := by
  refine no_rule_of_growth (fun m => by positivity) (fun C => ?_) k
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun m hm => ?_⟩
  rw [Nat.factorial_succ]
  push_cast
  have : (N : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Assignment `which-rule-makes-this-list`, part 4. The list `2 ^ (m ^ 2)` follows no rule. -/
theorem two_pow_square (k : ℕ) : ¬Follows k fun m : ℕ => (2 : ℝ) ^ (m ^ 2) := by
  refine no_rule_of_growth (fun m => by positivity) (fun C => ?_) k
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun m hm => ?_⟩
  have h1 : (N : ℝ) ≤ 2 ^ (2 * m + 1) := by
    have : N ≤ 2 ^ (2 * m + 1) := (show N ≤ 2 * m + 1 by omega).trans Nat.lt_two_pow_self.le
    exact_mod_cast this
  rw [show (m + 1) ^ 2 = (2 * m + 1) + m ^ 2 by ring, pow_add]
  exact mul_le_mul_of_nonneg_right (hN.trans h1) (by positivity)

/-- Assignment `which-rule-makes-this-list`, part 4. The list with `1` in the places `0, 1, 4, 9, …` and `0`
elsewhere follows no rule: it has gaps of every length, and after each gap it is not zero. -/
theorem square_places (k : ℕ) : ¬Follows k fun m : ℕ => if IsSquare m then (1 : ℝ) else 0 := by
  rintro ⟨c, h⟩
  have := h (k ^ 2 + k + 1)
  dsimp only at this
  have hq : IsSquare (k ^ 2 + k + 1 + k) := ⟨k + 1, by ring⟩
  rw [ite_eq_left hq, sum_eq_zero] at this
  · exact one_ne_zero this
  · intro i hi
    have hi := mem_range.1 hi
    rw [ite_eq_right, mul_zero]
    rintro ⟨r, hr⟩
    have h1 : k < r := by by_contra hh; have := not_lt.1 hh; nlinarith
    have h2 : r < k + 1 := by by_contra hh; have := not_lt.1 hh; nlinarith
    omega

/-- Assignment `which-rule-makes-this-list`, part 5. For entries in a finite field, such as the remainders modulo a
prime: a list follows a rule exactly if it repeats from some place `n` on, with some period `t ≥ 1`. -/
theorem follows_iff_periodic [Finite K] (x : ℕ → K) :
    (∃ k, Follows k x) ↔ ∃ n t, 1 ≤ t ∧ ∀ m, x (m + n + t) = x (m + n) := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite
      fun (a : ℕ) (i : Fin k) => x (a + i)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm e.symm (by omega)
    refine ⟨a, b - a, by omega, fun m => ?_⟩
    obtain ⟨c, h⟩ := h
    have : Follows k fun m => x (m + a) - x (m + b) := by
      refine ⟨c, fun m => ?_⟩
      have h1 := h (m + a)
      have h2 := h (m + b)
      rw [add_right_comm] at h1 h2
      simp only [h1, h2, mul_sub, sum_sub_distrib, add_right_comm]
    have := this.eq_zero (fun m hm => by
      simpa [sub_eq_zero, add_comm] using congrFun e ⟨m, hm⟩) m
    rw [show m + a + (b - a) = m + b by omega]
    exact (sub_eq_zero.1 this).symm
  · rintro ⟨n, t, ht, h⟩
    refine ⟨n + t, fun i => if i = n then 1 else 0, fun m => ?_⟩
    rw [sum_eq_single n (by intro i _ hi; simp [hi]) (by intro hh; simp at hh; omega), ← add_assoc, h]
    simp

end Rules

/-! ### How far from commuting? -/

section Commutators

open Matrix

/-- Assignment `how-far-from-commuting`, the introduction: the trace of `X Y - Y X` is `0`, in every size and over
every commutative ring. -/
theorem trace_commutator {n R : Type*} [Fintype n] [CommRing R] (X Y : Matrix n n R) :
    (X * Y - Y * X).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

/-- Over a field in which `2` is not zero every 2 by 2 matrix with trace `0` is some `X Y - Y X`. -/
theorem commutator_of_trace_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F)
    (h : A.trace = 0) : ∃ X Y : Matrix (Fin 2) (Fin 2) F, X * Y - Y * X = A := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two A⟩
  obtain rfl : d = -a := by
    simp [trace_fin_two] at h
    linear_combination h
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · subst hb hc
      refine ⟨!![0, 1; 1, 0], !![0, -a / 2; a / 2, 0], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · subst hb
      refine ⟨!![a / (2 * c), -a ^ 2 / c ^ 2; 1 / 2, -a / (2 * c)], !![c, -2 * a; 0, -c], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · refine ⟨!![b, 0; -2 * a, -b],
      !![a / (2 * b), 1 / 2; (-2 * a ^ 2 - b * c) / (2 * b ^ 2), -a / (2 * b)], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Assignment `how-far-from-commuting`, parts 1 and 2. A real matrix of size two is some `X Y - Y X` exactly if
its trace is `0`. -/
theorem commutator_iff_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y - Y * X = A) ↔ A.trace = 0 :=
  ⟨by rintro ⟨X, Y, rfl⟩; exact trace_commutator X Y, commutator_of_trace_zero two_ne_zero A⟩

/-- Assignment `how-far-from-commuting`, the first check in the note, modulo `2`. -/
theorem check_modulo_two : (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] :
    Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
  decide

/-- Assignment `how-far-from-commuting`, the second check in the note, for real matrices. It is also the example with
`Y ≠ 0` that is asked for. -/
theorem check_real : (!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0] :
    Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 0, 0] ∧ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    simpa using congrFun (congrFun h 0) 1

/-- Assignment `how-far-from-commuting`, part 4. Modulo `p` the identity matrix of size `p` has the trace `0`, and it
is some `X Y - Y X`. The rows and columns are numbered by the remainders. -/
theorem identity_modulo_p (p : ℕ) [NeZero p] : (1 : Matrix (ZMod p) (ZMod p) (ZMod p)).trace = 0 ∧
    ∃ X Y : Matrix (ZMod p) (ZMod p) (ZMod p), X * Y - Y * X = 1 := by
  constructor
  · simp [trace_one]
  · refine ⟨of fun i j => if j = i + 1 then j else 0, of fun i j => if j = i - 1 then 1 else 0, ?_⟩
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (i + 1) (by intro l _ hl; simp [hl]) (by simp),
      Finset.sum_eq_single (i - 1) (by intro l _ hl; simp [hl]) (by simp), Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · have h' : j ≠ i := fun e => h e.symm
      simp [h, h']

/-- Assignment `how-far-from-commuting`, part 5: `Y` sends an eigenvector of `X` to `0` or to an eigenvector whose
eigenvalue is larger by `1`. -/
theorem eigenvector_step {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) (h : X * Y - Y * X = Y)
    (v : n → ℂ) (a : ℂ) (hv : X *ᵥ v = a • v) : X *ᵥ (Y *ᵥ v) = (a + 1) • (Y *ᵥ v) := by
  have e : X * Y = Y * X + Y := by rw [← sub_eq_iff_eq_add', h]
  rw [mulVec_mulVec, e, add_mulVec, ← mulVec_mulVec, hv, mulVec_smul, add_smul, one_smul]

/-- Assignment `how-far-from-commuting`, part 5: if `X Y - Y X = Y` for complex matrices, then some power of `Y` is
`0`. -/
theorem nilpotent_of_commutator {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ)
    (h : X * Y - Y * X = Y) : IsNilpotent Y := by
  by_contra hn
  have hn : ∀ k, Y ^ k ≠ 0 := fun k hk => hn ⟨k, hk⟩
  let L : Module.End ℂ (Matrix n n ℂ) := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X
  have hL : ∀ k : ℕ, X * Y ^ k - Y ^ k * X = (k : ℂ) • Y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : X * Y ^ (k + 1) - Y ^ (k + 1) * X =
          (X * Y ^ k - Y ^ k * X) * Y + Y ^ k * (X * Y - Y * X) := by
        rw [pow_succ]
        noncomm_ring
      rw [e, ih, h, smul_mul_assoc, ← pow_succ, Nat.cast_succ, add_smul, one_smul]
  have hi := Module.End.eigenvectors_linearIndependent' L (fun k : ℕ => (k : ℂ)) Nat.cast_injective
    (fun k => Y ^ k) fun k => ⟨Module.End.mem_eigenspace_iff.2 (hL k), hn k⟩
  exact not_finite_iff_infinite.2 inferInstance hi.finite

end Commutators

/-! ### All matrices modulo p -/

section Counting

open Matrix

variable {F : Type*} [Field F]

/-- `A` and `B` are similar if `B = P A P⁻¹` for an invertible `P`. -/
def similar (F : Type*) [Field F] : Setoid (Matrix (Fin 2) (Fin 2) F) where
  r A B := ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ, B = P.val * A * P⁻¹.val
  iseqv := by
    refine ⟨fun A => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro A _ ⟨P, rfl⟩
      exact ⟨P⁻¹, by simp [mul_assoc]⟩
    · rintro A _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
      exact ⟨Q * P, by simp [mul_assoc]⟩

open Classical in
/-- What a family is known by: the number `a` for the matrix `a I`, and trace and determinant for all others. -/
noncomputable def label (A : Matrix (Fin 2) (Fin 2) F) : F ⊕ F × F :=
  if ∃ a : F, A = a • 1 then .inl (A 0 0) else .inr (A.trace, A.det)

theorem label_scalar (a : F) : label (a • 1) = .inl a := by
  rw [label, ite_eq_left ⟨a, rfl⟩]
  simp

theorem label_other {A : Matrix (Fin 2) (Fin 2) F} (h : ¬∃ a : F, A = a • 1) :
    label A = .inr (A.trace, A.det) := by
  rw [label, ite_eq_right h]

/-- Assignment `all-matrices-modulo-p`, parts 2 and 4: two matrices are similar exactly if they have the same
label. The matrices `a I` are alone in their families, and all others are sorted by trace and determinant, that is,
by the characteristic polynomial. -/
theorem similar_iff (A B : Matrix (Fin 2) (Fin 2) F) : similar F A B ↔ label A = label B := by
  constructor
  · rintro ⟨P, rfl⟩
    by_cases h : ∃ a : F, A = a • 1
    · obtain ⟨a, rfl⟩ := h
      simp
    · have h' : ¬∃ a : F, P.val * A * P⁻¹.val = a • 1 := by
        rintro ⟨a, ha⟩
        refine h ⟨a, ?_⟩
        have := congrArg (fun Z => P⁻¹.val * Z * P.val) ha
        simpa [mul_assoc] using this
      rw [label_other h, label_other h', det_units_conj, trace_units_conj]
  · intro e
    by_cases hA : ∃ a : F, A = a • 1 <;> by_cases hB : ∃ b : F, B = b • 1
    · obtain ⟨a, rfl⟩ := hA
      obtain ⟨b, rfl⟩ := hB
      rw [label_scalar, label_scalar] at e
      rw [Sum.inl.inj e]
    · obtain ⟨a, rfl⟩ := hA
      rw [label_scalar, label_other hB] at e
      cases e
    · obtain ⟨b, rfl⟩ := hB
      rw [label_scalar, label_other hA] at e
      cases e
    · rw [label_other hA, label_other hB, Sum.inr.injEq, Prod.mk.injEq] at e
      obtain ⟨P, hP⟩ := Lessons.Linear.TwoByTwoNormalForm.companion A (not_exists.1 hA)
      obtain ⟨Q, hQ⟩ := Lessons.Linear.TwoByTwoNormalForm.companion B (not_exists.1 hB)
      rw [e.1, e.2] at hP
      refine ⟨Q * P⁻¹, ?_⟩
      have h1 : B = Q.val * !![0, -B.det; 1, B.trace] * Q⁻¹.val := by rw [← hQ]; simp [mul_assoc]
      have h2 : !![0, -B.det; 1, B.trace] = P⁻¹.val * A * P.val := by
        rw [mul_assoc, hP, ← mul_assoc]
        simp
      rw [h1, h2]
      simp [mul_assoc]

theorem label_surjective : Function.Surjective (label (F := F)) := by
  rintro (a | ⟨t, d⟩)
  · exact ⟨_, label_scalar a⟩
  · refine ⟨!![0, -d; 1, t], ?_⟩
    rw [label_other, trace_fin_two, det_fin_two]
    · simp
    · rintro ⟨a, h⟩
      simpa using congrFun (congrFun h 1) 0

/-- Assignment `all-matrices-modulo-p`, part 4. Over a field with `q` elements there are `q ^ 2 + q` families of
similar matrices of size two. -/
theorem card_families [Finite F] : Nat.card (Quotient (similar F)) = Nat.card F ^ 2 + Nat.card F := by
  have : similar F = Setoid.ker label := Setoid.ext fun A B => similar_iff A B
  rw [this, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ label_surjective), Nat.card_sum,
    Nat.card_prod]
  ring

/-- Assignment `all-matrices-modulo-p`, the note: `6` families for `p = 2` and `12` for `p = 3`. -/
theorem families_two_three :
    Nat.card (Quotient (similar (ZMod 2))) = 6 ∧ Nat.card (Quotient (similar (ZMod 3))) = 12 := by
  constructor <;> simp [card_families]

/-- A matrix of size two is nilpotent exactly if its trace and its determinant are `0`. -/
theorem nilpotent_two_iff (A : Matrix (Fin 2) (Fin 2) F) : IsNilpotent A ↔ A.trace = 0 ∧ A.det = 0 := by
  constructor
  · intro h
    refine ⟨(isNilpotent_trace_of_isNilpotent h).eq_zero, ?_⟩
    obtain ⟨n, hn⟩ := h
    have : A.det ^ n = 0 := by
      rw [← det_pow, hn, det_zero]
    exact eq_zero_of_pow_eq_zero this
  · rintro ⟨h1, h2⟩
    refine ⟨2, ?_⟩
    rw [trace_fin_two] at h1
    rw [det_fin_two] at h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]
    · linear_combination A 0 0 * h1 - h2
    · linear_combination A 0 1 * h1
    · linear_combination A 1 0 * h1
    · linear_combination A 1 1 * h1 - h2

/-- Assignment `all-matrices-modulo-p`, part 5. Over a field with `q` elements, `q ^ 2` matrices of size two are
nilpotent. -/
theorem card_nilpotent_two [Finite F] :
    Nat.card {A : Matrix (Fin 2) (Fin 2) F // IsNilpotent A} = Nat.card F ^ 2 := by
  classical
  -- a nilpotent matrix `(a, b; c, -a)` is known by `(b, a)` if `b` is not zero, and by `(0, c)` if `b = 0`
  let e : {A : Matrix (Fin 2) (Fin 2) F // IsNilpotent A} ≃ F × F :=
    Equiv.ofBijective (fun A => (A.1 0 1, if A.1 0 1 = 0 then A.1 1 0 else A.1 0 0)) (by
      constructor
      · rintro ⟨A, hA⟩ ⟨B, hB⟩ h
        rw [nilpotent_two_iff, trace_fin_two, det_fin_two] at hA hB
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hA1 : A 1 1 = -A 0 0 := by linear_combination hA.1
        have hB1 : B 1 1 = -B 0 0 := by linear_combination hB.1
        have hA2 : A 0 0 ^ 2 + A 0 1 * A 1 0 = 0 := by linear_combination A 0 0 * hA.1 - hA.2
        have hB2 : B 0 0 ^ 2 + B 0 1 * B 1 0 = 0 := by linear_combination B 0 0 * hB.1 - hB.2
        have key : A 0 0 = B 0 0 ∧ A 1 0 = B 1 0 := by
          by_cases hb : B 0 1 = 0
          · rw [h1] at h2 hA2
            simp only [hb, ite_true, zero_mul, add_zero] at h2 hA2 hB2
            exact ⟨(eq_zero_of_pow_eq_zero hA2).trans (eq_zero_of_pow_eq_zero hB2).symm, h2⟩
          · rw [h1] at h2 hA2
            simp only [hb, ite_false] at h2
            refine ⟨h2, mul_left_cancel₀ hb ?_⟩
            rw [h2] at hA2
            linear_combination hA2 - hB2
        refine Subtype.ext ?_
        ext i j
        fin_cases i <;> fin_cases j
        · exact key.1
        · exact h1
        · exact key.2
        · exact hA1.trans ((congrArg _ key.1).trans hB1.symm)
      · rintro ⟨b, a⟩
        by_cases hb : b = 0
        · exact ⟨⟨!![0, 0; a, 0], by simp [nilpotent_two_iff, trace_fin_two, det_fin_two]⟩, by simp [hb]⟩
        · refine ⟨⟨!![a, b; -a ^ 2 / b, -a], ?_⟩, by simp [hb]⟩
          rw [nilpotent_two_iff, trace_fin_two, det_fin_two]
          constructor
          · simp
          · simp
            field_simp
            ring)
  rw [Nat.card_congr e, Nat.card_prod, sq]

/-- A matrix of size `n` over a field is nilpotent exactly if its power with the exponent `n` is `0`. -/
theorem nilpotent_iff_pow (n : ℕ) (A : Matrix (Fin n) (Fin n) F) : IsNilpotent A ↔ A ^ n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨n, h⟩⟩
  have h1 := (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have h2 := aeval_self_charpoly A
  rw [sub_eq_zero.1 h1] at h2
  simpa using h2

/-- Assignment `all-matrices-modulo-p`, the note: modulo `2` there are `64` nilpotent matrices of size three. -/
theorem card_nilpotent_three : Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // IsNilpotent A} = 64 := by
  have h : ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), IsNilpotent A ↔ A * A * A = 0 := fun A => by
    rw [nilpotent_iff_pow, pow_succ, sq]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide +kernel

/-- Assignment `all-matrices-modulo-p`, part 5: `4` nilpotent matrices of size two modulo `2`, and `9` modulo `3`. -/
theorem nilpotent_two_three : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // IsNilpotent A} = 4 ∧
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 3) // IsNilpotent A} = 9 := by
  constructor <;> simp [card_nilpotent_two]

end Counting

end Arche.Drills.Claims.Equations
