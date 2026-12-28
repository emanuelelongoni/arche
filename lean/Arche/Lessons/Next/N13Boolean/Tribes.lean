import Arche.Lessons.YesNoFunctions.Shared
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Groups in which all must agree: the probability of a no and the influence of one voter. -/
namespace Arche.Lessons.Next.N13Boolean.Tribes
open Finset hiding inf
open YesNoFunctions.Shared

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The group `j` is unanimous for `1`. Here `g i` is the group of the voter `i`. -/
def Unanimous {ι : Type*} (g : ι → Fin m) (j : Fin m) (x : Cube ι) : Prop :=
  ∀ i, g i = j → x i = 1

open Classical in
/-- The rule: `1` if there is a group in which all coordinates are `1`, and `-1` otherwise. -/
noncomputable def tribes {ι : Type*} (g : ι → Fin m) (x : Cube ι) : ℝ :=
  if ∃ j, Unanimous g j x then 1 else -1

omit [Fintype ι] [DecidableEq ι] in
lemma tribes_yesNo (g : ι → Fin m) : YesNo (tribes g) := fun x => by
  unfold tribes; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- The value is `-1` exactly if no group is unanimous for `1`. -/
lemma tribes_no (g : ι → Fin m) (x : Cube ι) :
    tribes g x = -1 ↔ ∀ j, ¬ Unanimous g j x := by
  unfold tribes
  split_ifs with h
  · simp only [not_exists.symm, h]; norm_num
  · simpa using h

/-! ### Independence of the groups -/

/-- The coordinates of the group `j`. -/
abbrev Group {ι : Type*} (g : ι → Fin m) (j : Fin m) := {i // g i = j}

/-- The part of the point `x` in the group `j`. -/
def part {ι : Type*} (g : ι → Fin m) (j : Fin m) (x : Cube ι) : Cube (Group g j) := fun i => x i

/-- A point is the same as its parts. -/
def split {ι : Type*} (g : ι → Fin m) : Cube ι ≃ ∀ j, Cube (Group g j) where
  toFun x j := part g j x
  invFun y i := y (g i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j ⟨i, hi⟩
    subst hi; rfl

/-- The groups have no coordinate in common: the mean of a product of functions of the single
groups is the product of the means. -/
lemma independent (g : ι → Fin m) (F : ∀ j, Cube (Group g j) → ℝ) :
    mean (fun x => ∏ j, F j (part g j x)) = ∏ j, mean (F j) := by
  have size : ∑ j, Fintype.card (Group g j) = Fintype.card ι := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  simp only [mean, prod_div_distrib, prod_pow_eq_pow_sum, size]
  rw [Fintype.prod_sum, ← (split g).sum_comp]
  rfl

/-- All coordinates are `1` with probability `2^{-w}`. -/
lemma all_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    prob (fun y : Cube κ => ∀ k, y k = 1) = 1 / 2 ^ Fintype.card κ := by
  have : ({y : Cube κ | ∀ k, y k = 1} : Finset (Cube κ)) = {1} := by
    ext y; simp [funext_iff]
  rw [prob, this]; simp

/-- All coordinates except perhaps the one at `i` are `1` with probability `2^{-(w-1)}`. -/
lemma others_one {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    prob (fun y : Cube κ => ∀ k, k ≠ i → y k = 1) = 1 / 2 ^ (Fintype.card κ - 1) := by
  have : ({y : Cube κ | ∀ k, k ≠ i → y k = 1} : Finset (Cube κ)) = {1, flip i 1} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      rcases Int.units_eq_one_or (y i) with c | c
      · left; funext k
        by_cases e : k = i
        · rw [e, c]; rfl
        · exact h k e
      · right; funext k
        by_cases e : k = i
        · rw [e, c, flip_self]; rfl
        · rw [h k e, flip_ne e]; rfl
    · rintro (rfl | rfl) k e
      · rfl
      · rw [flip_ne e]; rfl
  have pos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [prob, this, card_pair (flip_ne_self i 1).symm]
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card κ = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
  rw [ht, pow_succ, Nat.add_sub_cancel]
  field_simp; norm_num

/-- The opposite event has the probability `1 - p`. -/
lemma prob_not {κ : Type*} [Fintype κ] [DecidableEq κ] (p : Cube κ → Prop) [DecidablePred p] :
    mean (fun y => if p y then 0 else 1) = 1 - prob p := by
  rw [prob_eq_mean, ← mean_const (ι := κ) 1, ← mean_sub]
  congr 1; funext y; split_ifs <;> simp

section
variable {w : ℕ} {g : ι → Fin m}

/-- One group is unanimous for `1` with probability `2^{-w}`. -/
lemma one_group (hg : ∀ j, #{i | g i = j} = w) (j : Fin m) :
    mean (fun y : Cube (Group g j) => if ∀ k, y k = 1 then 0 else 1) = 1 - 1 / 2 ^ w := by
  rw [prob_not, all_one, Fintype.card_subtype, hg]

open Classical in
/-- Step 1: the probability of a no. -/
lemma prob_no (hg : ∀ j, #{i | g i = j} = w) :
    prob (fun x => tribes g x = -1) = (1 - 1 / 2 ^ w) ^ m := by
  have h (x : Cube ι) : (if tribes g x = -1 then (1 : ℝ) else 0)
      = ∏ j, if ∀ k, part g j x k = 1 then 0 else 1 := by
    simp only [tribes_no, Unanimous, part, Subtype.forall]
    split_ifs with c
    · exact (prod_eq_one fun j _ => ite_eq_right (c j)).symm
    · push Not at c
      obtain ⟨j, hj⟩ := c
      refine (prod_eq_zero (mem_univ j) ?_).symm
      exact ite_eq_left fun k hk => hj k hk
  rw [prob_eq_mean]
  simp only [h]
  rw [independent g fun j y => if ∀ k, y k = 1 then 0 else 1]
  simp only [one_group hg, prod_const, card_univ, Fintype.card_fin]

/-- Step 2: the bounds for an even number `m ≥ 2`. -/
lemma bounds {k : ℕ} (hk : 1 ≤ k) (hm : m = 2 * k) :
    1 / 4 ≤ (1 - 1 / (m : ℝ)) ^ m ∧ (1 - 1 / (m : ℝ)) ^ m ≤ 1 / Real.exp 1 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have mk : (m : ℝ) = 2 * k := by exact_mod_cast hm
  have le1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  constructor
  · have bern := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith) k
    have half : 1 + (k : ℝ) * -(1 / (m : ℝ)) = 1 / 2 := by rw [mk]; field_simp; norm_num
    rw [half, ← sub_eq_add_neg] at bern
    calc (1 : ℝ) / 4 = (1 / 2) ^ 2 := by norm_num
      _ ≤ ((1 - 1 / (m : ℝ)) ^ k) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, hm, mul_comm k 2]
  · have t := Real.add_one_le_exp (-(1 / (m : ℝ)))
    calc (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-(1 / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = Real.exp (-1) := by
          rw [← Real.exp_natCast_mul]; congr 1
          have : (m : ℝ) ≠ 0 := by linarith
          field_simp
      _ = _ := by rw [Real.exp_neg, one_div]

/-! ### Step 3: the influence -/

/-- The voter `i` decides: the others of the group say `1`, and no other group is unanimous. -/
def Decisive {ι : Type*} (g : ι → Fin m) (i : ι) (x : Cube ι) : Prop :=
  (∀ k, g k = g i → k ≠ i → x k = 1) ∧ ∀ j, j ≠ g i → ¬ Unanimous g j x

omit [Fintype ι] in
/-- The coordinate `i` has no part in the other groups. -/
lemma unanimous_flip {i : ι} {j : Fin m} (hj : j ≠ g i) (x : Cube ι) :
    Unanimous g j (flip i x) ↔ Unanimous g j x := by
  refine forall₂_congr fun k hk => ?_
  rw [flip_ne (fun e => hj (by rw [← hk, e]))]

omit [Fintype ι] in
/-- First case: if another group is unanimous, then the value is `1`. -/
lemma case_other {i : ι} {x : Cube ι} (h : ∃ j, j ≠ g i ∧ Unanimous g j x) :
    tribes g x = 1 ∧ tribes g (flip i x) = 1 := by
  obtain ⟨j, hj, u⟩ := h
  exact ⟨ite_eq_left ⟨j, u⟩, ite_eq_left ⟨j, (unanimous_flip hj x).mpr u⟩⟩

omit [Fintype ι] in
/-- Second case: if no other group is unanimous and some other coordinate of the group of `i` is
`-1`, then the value is `-1`. -/
lemma case_none {i : ι} {x : Cube ι} (h : ∀ j, j ≠ g i → ¬ Unanimous g j x)
    (h' : ∃ k, g k = g i ∧ k ≠ i ∧ x k = -1) :
    tribes g x = -1 ∧ tribes g (flip i x) = -1 := by
  obtain ⟨k, hk, ne, v⟩ := h'
  constructor <;> rw [tribes_no] <;> intro j u <;> by_cases e : j = g i
  · have := u k (hk.trans e.symm)
    rw [v] at this; exact absurd this (by decide)
  · exact h j e u
  · have := u k (hk.trans e.symm)
    rw [flip_ne ne, v] at this; exact absurd this (by decide)
  · exact h j e ((unanimous_flip e x).mp u)

omit [Fintype ι] [DecidableEq ι] in
/-- Third case: the value is `x_i`. -/
lemma case_decisive {i : ι} {x : Cube ι} (h : Decisive g i x) : tribes g x = sgn (x i) := by
  rcases Int.units_eq_one_or (x i) with c | c
  · rw [c, sgn_one]
    refine ite_eq_left ⟨g i, fun k hk => ?_⟩
    by_cases e : k = i
    · rw [e, c]
    · exact h.1 k hk e
  · rw [c, sgn_neg, sgn_one, tribes_no]
    intro j u
    by_cases e : j = g i
    · have := u i e.symm
      rw [c] at this; exact absurd this (by decide)
    · exact h.2 j e u

omit [Fintype ι] in
lemma decisive_flip {i : ι} {x : Cube ι} (h : Decisive g i x) : Decisive g i (flip i x) :=
  ⟨fun k hk ne => by rw [flip_ne ne]; exact h.1 k hk ne,
    fun j hj u => h.2 j hj ((unanimous_flip hj x).mp u)⟩

omit [Fintype ι] in
/-- A change of the coordinate `i` changes the value exactly if `i` is decisive. -/
lemma changes_iff (i : ι) (x : Cube ι) :
    tribes g x ≠ tribes g (flip i x) ↔ Decisive g i x := by
  constructor
  · intro ne
    by_contra no
    by_cases o : ∃ j, j ≠ g i ∧ Unanimous g j x
    · have := case_other o
      exact ne (this.1.trans this.2.symm)
    · push Not at o
      have : ∃ k, g k = g i ∧ k ≠ i ∧ x k = -1 := by
        by_contra! c
        exact no ⟨fun k hk e => (Int.units_eq_one_or (x k)).resolve_right (c k hk e), o⟩
      have := case_none o this
      exact ne (this.1.trans this.2.symm)
  · intro h
    rw [case_decisive h, case_decisive (decisive_flip h), flip_self, sgn_neg]
    rcases sgn_eq (x i) with c | c <;> rw [c] <;> norm_num

open Classical in
/-- Step 3: the influence as a product of the probabilities for the groups. -/
lemma influence (hg : ∀ j, #{i | g i = j} = w) (i : ι) :
    inf i (tribes g) = 1 / 2 ^ (w - 1) * (1 - 1 / 2 ^ w) ^ (m - 1) := by
  let F (j : Fin m) (y : Cube (Group g j)) : ℝ :=
    if j = g i then (if ∀ k : Group g j, k.1 ≠ i → y k = 1 then 1 else 0)
    else if ∀ k, y k = 1 then 0 else 1
  have h (x : Cube ι) : diff i (tribes g) x ^ 2 = ∏ j, F j (part g j x) := by
    have d : diff i (tribes g) x ^ 2 = if Decisive g i x then 1 else 0 := by
      rw [← changes_iff, diff]
      rcases tribes_yesNo g x with a | a <;> rcases tribes_yesNo g (flip i x) with b | b <;>
        rw [a, b] <;> norm_num
    rw [d]
    split_ifs with c
    · refine (prod_eq_one fun j _ => ?_).symm
      by_cases e : j = g i
      · simp only [F, ite_eq_left e]
        exact ite_eq_left fun (k : Group g j) hk => c.1 k (k.2.trans e) hk
      · simp only [F, ite_eq_right e]
        exact ite_eq_right fun u => c.2 j e fun k hk => u ⟨k, hk⟩
    · by_cases c1 : ∀ k, g k = g i → k ≠ i → x k = 1
      · have c2 : ∃ j, j ≠ g i ∧ Unanimous g j x := by
          by_contra! o; exact c ⟨c1, o⟩
        obtain ⟨j, e, u⟩ := c2
        refine (prod_eq_zero (mem_univ j) ?_).symm
        simp only [F, ite_eq_right e]
        exact ite_eq_left fun k : Group g j => u k k.2
      · refine (prod_eq_zero (mem_univ (g i)) ?_).symm
        simp only [F, ite_true]
        exact ite_eq_right fun u => c1 fun k hk e => u ⟨k, hk⟩ e
  have own : mean (F (g i)) = 1 / 2 ^ (w - 1) := by
    have := others_one (⟨i, rfl⟩ : Group g (g i))
    rw [Fintype.card_subtype, hg, prob_eq_mean] at this
    rw [← this]
    simp only [F, ite_true, ne_eq, Subtype.ext_iff]
  have other (j) (hj : j ∈ univ.erase (g i)) : mean (F j) = 1 - 1 / 2 ^ w := by
    rw [← one_group hg j]
    simp only [F, ite_eq_right (ne_of_mem_erase hj)]
  simp only [inf, h]
  rw [independent, ← mul_prod_erase _ _ (mem_univ (g i)), own, prod_congr rfl other, prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end

/-- Step 4: `2/m · p ≤ 2 log₂ n / n` for `p ≤ 1`. -/
lemma upper {w n : ℕ} (hw : 1 ≤ w) (hm : m = 2 ^ w) (hn : n = w * m) :
    2 / (m : ℝ) * (1 - 1 / m) ^ (m - 1) ≤ 2 * Real.logb 2 n / n := by
  have m1 : 1 ≤ m := hm ▸ Nat.one_le_two_pow
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  have nR : (n : ℝ) = w * m := by exact_mod_cast hn
  have le1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact mR
  have pos : 0 ≤ 1 / (m : ℝ) := by positivity
  have power : (1 - 1 / (m : ℝ)) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have log : (w : ℝ) = Real.logb 2 m := by rw [hm]; push_cast; rw [Real.logb_pow]; simp
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_left m hw
  have wn : (w : ℝ) ≤ Real.logb 2 n := by
    rw [log]; exact Real.logb_le_logb_of_le (by norm_num) (by linarith) mn
  calc 2 / (m : ℝ) * (1 - 1 / m) ^ (m - 1) ≤ 2 / m * 1 := by gcongr
    _ = 2 * w / n := by rw [nR]; field_simp
    _ ≤ _ := by gcongr

open Classical in
/-- Certifies `comb.boolean.tribes` and `comb.boolean.tribes.proof`: parts (a) and (b) for every
division of `n = wm` coordinates into `m = 2^w` groups of `w` coordinates. -/
theorem tribes_theorem {w m n : ℕ} (hw : 1 ≤ w) (hm : m = 2 ^ w) (hn : n = w * m)
    (g : Fin n → Fin m) (hg : ∀ j, #{i | g i = j} = w) :
    (prob (fun x => tribes g x = -1) = (1 - 1 / (m : ℝ)) ^ m ∧
      1 / 4 ≤ (1 - 1 / (m : ℝ)) ^ m ∧ (1 - 1 / (m : ℝ)) ^ m ≤ 1 / Real.exp 1) ∧
    ∀ i, inf i (tribes g) = 2 / m * (1 - 1 / (m : ℝ)) ^ (m - 1) ∧
      2 / m * (1 - 1 / (m : ℝ)) ^ (m - 1) ≤ 2 * Real.logb 2 n / n := by
  have mR : (2 : ℝ) ^ w = m := by rw [hm]; push_cast; rfl
  obtain ⟨t, rfl⟩ : ∃ t, w = t + 1 := ⟨w - 1, by omega⟩
  refine ⟨⟨by rw [prob_no hg, mR],
    bounds (k := 2 ^ t) Nat.one_le_two_pow (by rw [hm, pow_succ, mul_comm])⟩,
    fun i => ⟨?_, upper hw hm hn⟩⟩
  rw [influence hg, mR, ← mR, pow_succ, Nat.add_sub_cancel]
  congr 1
  field_simp

/-- Such a division exists. -/
theorem division_exists (w m : ℕ) : ∃ g : Fin (w * m) → Fin m, ∀ j, #{i | g i = j} = w := by
  refine ⟨fun i => (finProdFinEquiv.symm i).2, fun j => ?_⟩
  have : #{i : Fin (w * m) | (finProdFinEquiv.symm i).2 = j}
      = #((univ : Finset (Fin w)) ×ˢ ({j} : Finset (Fin m))) := by
    refine card_equiv finProdFinEquiv.symm fun i => ?_
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [this, card_product]; simp

/-! ### The remarks -/

open Classical in
/-- The variance of a yes-no function is `4q(1-q)`, where `q` is the probability of a no. -/
lemma var_eq {f : Cube ι → ℝ} (hf : YesNo f) :
    var f = 4 * prob (fun x => f x = -1) * (1 - prob fun x => f x = -1) := by
  have h : mean f = 1 - 2 * prob (fun x => f x = -1) := by
    rw [prob_eq_mean, ← mean_const_mul, ← mean_const (ι := ι) 1, ← mean_sub]
    congr 1; funext x
    rcases hf x with a | a <;> rw [a] <;> norm_num
  rw [var, hf.mean_sq, h]; ring

open Classical in
/-- The remarks of `comb.boolean.tribes.proof`: the variance is `4q(1-q) ≥ 3/4`; the lower bound of
`comb.boolean.kkl` is at least `ln n / (12 n)`, and each influence is less than `35` times this
number; a no is less likely than a yes. -/
theorem tribes_remarks {w m n : ℕ} (hw : 1 ≤ w) (hm : m = 2 ^ w) (hn : n = w * m)
    (g : Fin n → Fin m) (hg : ∀ j, #{i | g i = j} = w) :
    var (tribes g) = 4 * (1 - 1 / (m : ℝ)) ^ m * (1 - (1 - 1 / (m : ℝ)) ^ m) ∧
    3 / 4 ≤ var (tribes g) ∧
    Real.log n / (12 * n) ≤ Real.log n / (9 * n) * var (tribes g) ∧
    (∀ i, inf i (tribes g) < 35 * (Real.log n / (12 * n))) ∧
    prob (fun x => tribes g x = -1) < 1 / 2 := by
  obtain ⟨⟨q, lo, up⟩, I⟩ := tribes_theorem hw hm hn g hg
  have e2 : 1 / Real.exp 1 < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have v := var_eq (tribes_yesNo g)
  rw [q] at v
  have v34 : 3 / 4 ≤ var (tribes g) := by rw [v]; nlinarith
  have m2 : 2 ≤ m := hm ▸ (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 1 ≤ 2 ^ w)
  have mn : m ≤ n := hn ▸ Nat.le_mul_of_pos_left m hw
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have l0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine ⟨v, v34, ?_, fun i => ?_, by rw [q]; linarith⟩
  · calc Real.log n / (12 * n) = Real.log n / (9 * n) * (3 / 4) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  · refine ((I i).1.trans_le (I i).2).trans_lt ?_
    have l2 := Real.log_two_gt_d9
    have : Real.logb 2 n < 35 / 24 * Real.log n := by
      rw [Real.logb, div_lt_iff₀ (by linarith)]
      nlinarith
    calc 2 * Real.logb 2 n / n < 2 * (35 / 24 * Real.log n) / n := by gcongr
      _ = _ := by field_simp; norm_num

/-- The remark on `w = 2`: eight voters in four groups, and the influence `27/128`. -/
theorem four_pairs (g : Fin 8 → Fin 4) (hg : ∀ j, #{i | g i = j} = 2) (i : Fin 8) :
    inf i (tribes g) = 27 / 128 := by
  rw [((tribes_theorem (w := 2) (by norm_num) (by norm_num) (by norm_num) g hg).2 i).1]
  norm_num

/-- The remark on large `m`: the probability of a no tends to `1/e`. -/
theorem limit : Filter.Tendsto (fun w : ℕ => (1 - 1 / ((2 ^ w : ℕ) : ℝ)) ^ (2 ^ w)) Filter.atTop
    (nhds (1 / Real.exp 1)) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num : 1 < 2))
  rw [one_div, ← Real.exp_neg]
  refine h.congr fun w => ?_
  simp only [Function.comp_apply, neg_div, sub_eq_add_neg]

end Arche.Lessons.Next.N13Boolean.Tribes
