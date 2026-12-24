import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# When a random map returns to an old value

Certifies `nt.computation.collision.proof`.
-/

namespace Arche.Lessons.Computation.Collision

open Finset MeasureTheory

variable {S : Type*}

/-- The sequence `x₀, f x₀, f (f x₀), …`. -/
def path (f : S → S) (x₀ : S) (i : ℕ) : S := f^[i] x₀

lemma path_zero (f : S → S) (x₀ : S) : path f x₀ 0 = x₀ := rfl

lemma path_succ (f : S → S) (x₀ : S) (i : ℕ) : path f x₀ (i + 1) = f (path f x₀ i) :=
  Function.iterate_succ_apply' f i x₀

/-- The number `R` of different elements of the sequence. -/
noncomputable def R (f : S → S) (x₀ : S) : ℕ := (Set.range (path f x₀)).ncard

/-! ### Step 1: the first return -/

/-- Step 1. The first index `j` at which an old element comes back is `R`. -/
lemma firstReturn [Finite S] (f : S → S) (x₀ : S) :
    (∀ i < R f x₀, ∀ j < R f x₀, path f x₀ i = path f x₀ j → i = j) ∧
      ∃ i < R f x₀, path f x₀ (R f x₀) = path f x₀ i := by
  classical
  -- some value is repeated
  have hrep : ∃ j, ∃ i < j, path f x₀ j = path f x₀ i := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (path f x₀)
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact ⟨b, a, h', h.symm⟩
    · exact ⟨a, b, h', h⟩
  -- `j` is the least index of a repetition
  obtain ⟨j, ⟨i, hij, hji⟩, hmin⟩ :
      ∃ j, (∃ i < j, path f x₀ j = path f x₀ i) ∧
        ∀ k < j, ¬ ∃ i < k, path f x₀ k = path f x₀ i :=
    ⟨Nat.find hrep, Nat.find_spec hrep, fun k hk => Nat.find_min hrep hk⟩
  have hinj : ∀ a < j, ∀ b < j, path f x₀ a = path f x₀ b → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact (hmin b hb ⟨a, h, hab.symm⟩).elim
    · exact h
    · exact (hmin a ha ⟨b, h, hab⟩).elim
  -- every later element is one of the first `j`
  have hold : ∀ m, ∃ a < j, path f x₀ m = path f x₀ a := by
    intro m
    induction m with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ m ih =>
      obtain ⟨a, ha, h⟩ := ih
      rw [path_succ, h, ← path_succ f x₀ a]
      rcases Nat.lt_or_ge (a + 1) j with h' | h'
      · exact ⟨a + 1, h', rfl⟩
      · exact ⟨i, hij, by rw [show a + 1 = j by omega, hji]⟩
  have hR : R f x₀ = j := by
    have hrange : Set.range (path f x₀) = ((range j).image (path f x₀) : Finset S) := by
      ext y
      simp only [Set.mem_range, coe_image, Set.mem_image, coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨m, rfl⟩
        obtain ⟨a, ha, h⟩ := hold m
        exact ⟨a, ha, h.symm⟩
      · rintro ⟨a, _, h⟩
        exact ⟨a, h⟩
    rw [R, hrange, Set.ncard_coe_finset, card_image_of_injOn, card_range]
    intro a ha b hb hab
    exact hinj a (by simpa using ha) b (by simpa using hb) hab
  rw [hR]
  exact ⟨hinj, i, hij, hji⟩

/-- By the first step, `k < R` means that `x₀, …, x_k` are different. -/
lemma lt_R_iff [Finite S] (f : S → S) (x₀ : S) (k : ℕ) :
    k < R f x₀ ↔ Function.Injective fun i : Fin (k + 1) => path f x₀ i := by
  classical
  constructor
  · intro h i j hij
    exact Fin.ext ((firstReturn f x₀).1 i (by omega) j (by omega) hij)
  · intro h
    have hsub : ((univ.image fun i : Fin (k + 1) => path f x₀ i : Finset S) : Set S) ⊆
        Set.range (path f x₀) := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨i, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card_image_of_injective _ h, card_univ, Fintype.card_fin] at this
    exact this

lemma R_le [Fintype S] (f : S → S) (x₀ : S) : R f x₀ ≤ Fintype.card S := by
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-! ### The uniform probability on the maps -/

section Finite

variable [Fintype S]

/-- The probability of an event for a map chosen uniformly among all `n ^ n` maps. -/
noncomputable def prob (A : (S → S) → Prop) : ℝ := by
  classical
  exact (#{f : S → S | A f} : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card S

lemma prob_eq [DecidableEq S] (A : (S → S) → Prop) [DecidablePred A] :
    prob A = (#{f : S → S | A f} : ℝ) / (Fintype.card S : ℝ) ^ Fintype.card S := by
  unfold prob
  congr!

/-- The expectation of a random variable: its average over all `n ^ n` maps. -/
noncomputable def expect (X : (S → S) → ℝ) : ℝ := by
  classical
  exact (∑ f : S → S, X f) / (Fintype.card S : ℝ) ^ Fintype.card S

/-! ### Step 2: the probability of a long path -/

open Classical in
/-- The lists `x₀, x₁, …, x_k` of different elements that begin with `x₀`. -/
noncomputable def lists (x₀ : S) (k : ℕ) : Finset (Fin (k + 1) → S) :=
  {l | Function.Injective l ∧ l 0 = x₀}

/-- There are `(n - 1)(n - 2) ⋯ (n - k)` such lists. -/
lemma card_lists (x₀ : S) (k : ℕ) :
    #(lists x₀ k) = (Fintype.card S - 1).descFactorial k := by
  classical
  have hcard : Fintype.card {y : S // y ≠ x₀} = Fintype.card S - 1 := by
    simp [Fintype.card_subtype_compl]
  have hemb := Fintype.card_embedding_eq (α := Fin k) (β := {y : S // y ≠ x₀})
  rw [hcard, Fintype.card_fin] at hemb
  rw [← hemb, ← card_univ]
  symm
  refine card_bij (fun e _ => Fin.cons x₀ fun i => (e i : S)) ?_ ?_ ?_
  · intro e _
    refine mem_filter.2 ⟨mem_univ _, Fin.cons_injective_iff.2 ⟨?_, ?_⟩, rfl⟩
    · rintro ⟨i, hi⟩
      exact (e i).2 hi
    · exact Subtype.val_injective.comp e.injective
  · intro e _ e' _ h
    have h' := (Fin.cons_inj.1 h).2
    ext i
    exact congrFun h' i
  · intro l hl
    obtain ⟨hinj, h0⟩ := (mem_filter.1 hl).2
    refine ⟨⟨fun i => ⟨l i.succ, fun h => ?_⟩, fun i j h => ?_⟩, mem_univ _, ?_⟩
    · exact Fin.succ_ne_zero i (hinj (h.trans h0.symm))
    · exact Fin.succ_injective _ (hinj (congrArg Subtype.val h))
    · subst h0
      exact Fin.cons_self_tail l

open Classical in
/-- A list fixes the values of `f` at `k` different points and leaves the other values free. -/
lemma card_fibre {k : ℕ} (l : Fin (k + 1) → S) (hl : Function.Injective l) :
    #{f : S → S | ∀ i : Fin k, f (l i.castSucc) = l i.succ} =
      Fintype.card S ^ (Fintype.card S - k) := by
  -- the `k` points at which the value is fixed
  let T : Finset S := univ.image fun i : Fin k => l i.castSucc
  have hinj : Function.Injective fun i : Fin k => l i.castSucc :=
    hl.comp (Fin.castSucc_injective k)
  have hT : #T = k := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  -- the values that are allowed at `s`
  let V : S → Finset S := fun s => {y | ∀ i : Fin k, l i.castSucc = s → y = l i.succ}
  have hset : ({f : S → S | ∀ i : Fin k, f (l i.castSucc) = l i.succ} : Finset (S → S)) =
      Fintype.piFinset V := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, V]
    constructor
    · rintro h s i rfl
      exact h i
    · intro h i
      exact h _ i rfl
  have hV : ∀ s, #(V s) = if s ∈ T then 1 else Fintype.card S := by
    intro s
    split_ifs with hs
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hs
      rw [card_eq_one]
      refine ⟨l i.succ, ?_⟩
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton, V]
      constructor
      · intro h
        exact h i rfl
      · rintro rfl j hj
        rw [hinj hj]
    · rw [← card_univ]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, iff_true, V]
      intro i hi
      exact (hs (mem_image.2 ⟨i, mem_univ _, hi⟩)).elim
  rw [hset, Fintype.card_piFinset, prod_congr rfl fun s _ => hV s, prod_ite, prod_const_one,
    one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, hT]

open Classical in
/-- The number of maps with `R > k`: one summand for each list. -/
lemma card_long (x₀ : S) (k : ℕ) :
    #{f : S → S | k < R f x₀} =
      (Fintype.card S - 1).descFactorial k * Fintype.card S ^ (Fintype.card S - k) := by
  let F : (S → S) → Fin (k + 1) → S := fun f i => path f x₀ i
  have hF : ∀ f ∈ ({f : S → S | k < R f x₀} : Finset (S → S)), F f ∈ lists x₀ k := by
    intro f hf
    exact mem_filter.2 ⟨mem_univ _, (lt_R_iff f x₀ k).1 (mem_filter.1 hf).2, rfl⟩
  rw [card_eq_sum_card_fiberwise hF, ← card_lists x₀ k, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hinj, h0⟩ := (mem_filter.1 hl).2
  rw [← card_fibre l hinj]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl⟩ i
    exact (path_succ f x₀ i).symm
  · intro h
    have hFl : F f = l := by
      funext i
      induction i using Fin.induction with
      | zero => exact h0.symm
      | succ i ih =>
        have ih' : path f x₀ i = l i.castSucc := ih
        change path f x₀ (i + 1) = _
        rw [path_succ, ih', h]
    refine ⟨(lt_R_iff f x₀ k).2 ?_, hFl⟩
    change Function.Injective (F f)
    rwa [hFl]

/-- Step 2, part (b) of the statement. -/
lemma probLong (x₀ : S) (k : ℕ) :
    prob (fun f : S → S => k < R f x₀) =
      ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / Fintype.card S) := by
  classical
  have hn : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨x₀⟩
  have hn' : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases Nat.lt_or_ge k (Fintype.card S) with hk | hk
  · have hprod : ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / Fintype.card S) =
        ((Fintype.card S - 1).descFactorial k : ℝ) / (Fintype.card S : ℝ) ^ k := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← card_range k, ← prod_const,
        card_range, ← prod_div_distrib, ← Finset.Ico_add_one_right_eq_Icc,
        prod_Ico_eq_prod_range]
      refine prod_congr (by simp) fun i hi => ?_
      have hi' : i < k := by simpa using hi
      rw [show Fintype.card S - 1 - i = Fintype.card S - (1 + i) by omega,
        Nat.cast_sub (by omega), sub_div, div_self hn']
    have hpow : (Fintype.card S : ℝ) ^ Fintype.card S =
        (Fintype.card S : ℝ) ^ (Fintype.card S - k) * (Fintype.card S : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.le]
    have hcount := card_long x₀ k
    rw [prob_eq, hprod, hpow]
    rw [show (#{f : S → S | k < R f x₀} : ℝ) =
      ((Fintype.card S - 1).descFactorial k : ℝ) *
        (Fintype.card S : ℝ) ^ (Fintype.card S - k) by exact_mod_cast hcount]
    have h1 := pow_ne_zero (Fintype.card S - k) hn'
    have h2 := pow_ne_zero k hn'
    field_simp
  · -- `R > k` is impossible, and the product contains the factor `0`
    have hempty : ({f : S → S | k < R f x₀} : Finset (S → S)) = ∅ := by
      refine filter_eq_empty_iff.2 fun f _ h => ?_
      have := R_le f x₀
      omega
    rw [prob_eq, hempty, prod_eq_zero (mem_Icc.2 ⟨hn, hk⟩) (by rw [div_self hn', sub_self])]
    simp

/-! ### Step 3: the expectation as a sum -/

/-- Step 3. `R` is the number of `k ≥ 0` with `k < R`; take averages. -/
lemma expectation (x₀ : S) :
    expect (fun f : S → S => (R f x₀ : ℝ)) =
      ∑ k ∈ range (Fintype.card S), prob fun f : S → S => k < R f x₀ := by
  classical
  have hcount : ∀ f : S → S, (R f x₀ : ℝ) =
      ∑ k ∈ range (Fintype.card S), if k < R f x₀ then (1 : ℝ) else 0 := by
    intro f
    rw [sum_boole]
    congr 1
    have : ({k ∈ range (Fintype.card S) | k < R f x₀} : Finset ℕ) = range (R f x₀) := by
      ext k
      have := R_le f x₀
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
  rw [sum_congr rfl fun k _ => prob_eq fun f : S → S => k < R f x₀]
  unfold expect
  rw [← sum_div, sum_congr rfl fun f _ => hcount f, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sum_boole]

end Finite

/-! ### Step 4: the bound -/

/-- `1 - x ≤ exp (-x)` in each factor: the product is at most `exp (-k² / 2n)`. -/
lemma prod_le_exp {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / n) ≤ Real.exp (-(1 / (2 * n)) * (k : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∀ k : ℕ, ∑ i ∈ Icc 1 k, (i : ℝ) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  calc ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / n)
      ≤ ∏ i ∈ Icc 1 k, Real.exp (-((i : ℝ) / n)) := by
        refine prod_le_prod₀ (fun i hi => ?_) fun i _ => Real.one_sub_le_exp_neg _
        have hin : (i : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hi).2.trans hk.le
        exact sub_nonneg.2 ((div_le_one hn').2 hin)
    _ = Real.exp (-((k : ℝ) * (k + 1) / 2 / n)) := by
        rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, hsum]
    _ ≤ Real.exp (-(1 / (2 * n)) * (k : ℝ) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have : -(1 / (2 * (n : ℝ))) * (k : ℝ) ^ 2 - -((k : ℝ) * (k + 1) / 2 / n) = k / (2 * n) := by
          field_simp
          ring
        have h0 : (0 : ℝ) ≤ k / (2 * n) := by positivity
        linarith

/-- The function decreases for `x ≥ 0`, so its value at `k + 1` is at most its integral from `k`
to `k + 1`. -/
lemma exp_le_integral {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * x ^ 2) := by
  have hcont : Continuous fun x : ℝ => Real.exp (-b * x ^ 2) := by fun_prop
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) =
      Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_const]
    simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (hcont.intervalIntegrable _ _) fun x hx => Real.exp_le_exp.2 ?_
  have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hx.1
  have : x ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
  nlinarith

/-- Step 4: the sum of the products is at most `1 + √(π n / 2)`. -/
lemma sumBound {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range n, ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / n) ≤ 1 + √(Real.pi * n / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 1 / (2 * n) := by positivity
  have hcont : Continuous fun x : ℝ => Real.exp (-(1 / (2 * n)) * x ^ 2) := by fun_prop
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  have hzero : ∏ i ∈ Icc (1 : ℕ) 0, (1 - (i : ℝ) / ((N + 1 : ℕ) : ℝ)) = 1 := by simp
  rw [hzero, add_comm]
  gcongr
  calc ∑ k ∈ range N, ∏ i ∈ Icc 1 (k + 1), (1 - (i : ℝ) / ((N + 1 : ℕ) : ℝ))
      ≤ ∑ k ∈ range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          Real.exp (-(1 / (2 * ((N + 1 : ℕ) : ℝ))) * x ^ 2) := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k < N := by simpa using hk
        exact (prod_le_exp hn (by omega)).trans (exp_le_integral hb k)
    _ = ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-(1 / (2 * ((N + 1 : ℕ) : ℝ))) * x ^ 2) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          fun k _ => hcont.intervalIntegrable _ _]
        simp
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * ((N + 1 : ℕ) : ℝ))) * x ^ 2) := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun x hx => hx.1)
    _ = √(Real.pi * ((N + 1 : ℕ) : ℝ) / 2) := by
        -- the Gaussian integral
        rw [integral_gaussian_Ioi, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
        rw [show Real.pi / (1 / (2 * ((N + 1 : ℕ) : ℝ))) =
          Real.pi * ((N + 1 : ℕ) : ℝ) / 2 * 2 ^ 2 by field_simp]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Certifies `nt.computation.collision.proof`: parts (a), (b) and (c). The probability is the
uniform one on all `n ^ n` maps, and the expectation is the average over them. -/
theorem collision [Fintype S] (x₀ : S) (n : ℕ) (hn : Fintype.card S = n) :
    (∀ f : S → S, (∀ i < R f x₀, ∀ j < R f x₀, path f x₀ i = path f x₀ j → i = j) ∧
      ∃ i < R f x₀, path f x₀ (R f x₀) = path f x₀ i) ∧
    (∀ k : ℕ, prob (fun f : S → S => k < R f x₀) = ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / n)) ∧
    expect (fun f : S → S => (R f x₀ : ℝ)) =
      ∑ k ∈ range n, ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / n) ∧
    expect (fun f : S → S => (R f x₀ : ℝ)) ≤ 1 + √(Real.pi * n / 2) := by
  subst hn
  have hE : expect (fun f : S → S => (R f x₀ : ℝ)) =
      ∑ k ∈ range (Fintype.card S), ∏ i ∈ Icc 1 k, (1 - (i : ℝ) / Fintype.card S) := by
    rw [expectation]
    exact sum_congr rfl fun k _ => probLong x₀ k
  refine ⟨fun f => firstReturn f x₀, probLong x₀, hE, ?_⟩
  rw [hE]
  exact sumBound (Fintype.card_pos_iff.2 ⟨x₀⟩)

end Arche.Lessons.Computation.Collision
