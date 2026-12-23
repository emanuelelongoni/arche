import Mathlib
import Arche.Lessons.RandomGraphs.CliqueSizes
import Arche.Lessons.RandomGraphs.Moments
import Arche.Lessons.RandomGraphs.Pairs

/-! Auxiliary for `Clique`, Steps 2 and 3: the pairs of sets of `k` joined vertices with `i` common
vertices, and the variance of the number of these sets. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.CliquePairs
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Moments
open Arche.Lessons.RandomGraphs.Pairs Arche.Lessons.RandomGraphs.CliqueSizes
open Arche.Lessons.RandomGraphs.Logs

/-- The bound for the pairs with `i` common vertices. -/
def g (n k i : ℕ) : ℝ := k.choose i * (n - k).choose (k - i) / n.choose k * 2 ^ i.choose 2

section
variable {V : Type} [Fintype V]

/-- The sets of `k` vertices. -/
abbrev Sets (V : Type) [Fintype V] (k : ℕ) := {S : Finset V // #S = k}

/-- `X`, the number of the sets of `k` vertices that are all joined. -/
def X (k : ℕ) : SimpleGraph V → ℕ := patterns fun S : Sets V k => inside S.1

lemma X_eq (k : ℕ) (G : SimpleGraph V) :
    X k G = #(univ.filter fun S : Sets V k => G.IsClique (S.1 : Set V)) := by
  simp only [X, patterns, Pairs.isClique_iff]

lemma card_sets (k : ℕ) : Fintype.card (Sets V k) = (Fintype.card V).choose k :=
  Fintype.card_finset_len k

lemma mean_X (k : ℕ) : mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ)) =
    f (Fintype.card V) k := by
  unfold X
  rw [mean_patterns fun S => not_isDiag_of_mem_inside]
  rw [sum_congr rfl fun S _ => by rw [card_inside, S.2], sum_const, card_univ, card_sets,
    nsmul_eq_mul, f]

omit [Fintype V] in
lemma inside_inter (S T : Finset V) : inside S ∩ inside T = inside (S ∩ T) := by
  ext e
  induction e with
  | _ u v => simp only [mem_inter, mem_inside]; tauto

/-- For `i` common vertices the probability that both sets are joined. -/
lemma card_union_inside {k : ℕ} (S T : Sets V k) :
    #(inside S.1 ∪ inside T.1) + (#(S.1 ∩ T.1)).choose 2 = 2 * k.choose 2 := by
  have := card_union_add_card_inter (inside S.1) (inside T.1)
  rw [inside_inter, card_inside, card_inside, card_inside, S.2, T.2] at this
  omega

/-- The number of the sets with `i` vertices in common with `S`. -/
lemma card_common {k : ℕ} (S : Sets V k) (i : ℕ) :
    #(univ.filter fun T : Sets V k => #(S.1 ∩ T.1) = i) ≤
      k.choose i * (Fintype.card V - k).choose (k - i) := by
  have h : #(S.1.powersetCard i ×ˢ (S.1ᶜ).powersetCard (k - i)) =
      k.choose i * (Fintype.card V - k).choose (k - i) := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, S.2]
  rw [← h]
  refine card_le_card_of_injOn (fun T => (S.1 ∩ T.1, S.1ᶜ ∩ T.1)) ?_ ?_
  · intro T hT
    have hT := (mem_filter.mp hT).2
    have c : #(S.1 ∩ T.1) + #(S.1ᶜ ∩ T.1) = k := by
      refine Eq.trans ?_ T.2
      rw [inter_comm, inter_comm S.1ᶜ, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_left, hT⟩, inter_subset_left, by omega⟩
  · intro T _ T' _ e
    obtain ⟨a, b⟩ := Prod.ext_iff.mp e
    refine Subtype.ext ?_
    ext v
    have a := Finset.ext_iff.mp a v
    have b := Finset.ext_iff.mp b v
    simp only [mem_inter, mem_compl] at a b
    tauto

/-- `Var(X) / E(X) ^ 2 ≤ ∑ g(i)`. -/
lemma variance (k : ℕ) (hk : k ≤ Fintype.card V) :
    (mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ) ^ 2) -
      mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ)) ^ 2) /
        mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ)) ^ 2 ≤
      ∑ i ∈ Icc 2 k, g (Fintype.card V) k i := by
  set n := Fintype.card V with hn
  have cpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have fpos : 0 < f n k := by unfold f; positivity
  have v := variance_le (V := V) (S := fun S : Sets V k => inside S.1)
    (fun S => not_isDiag_of_mem_inside) (p := 1 / 2) (by norm_num)
  change mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ) ^ 2) -
    mean (1 / 2) (fun G : SimpleGraph V => (X k G : ℝ)) ^ 2 ≤ _ at v
  -- the pairs with a given first set `S`
  have row : ∀ S : Sets V k, (∑ T : Sets V k, if (inside S.1 ∩ inside T.1).Nonempty then
      ((1 : ℝ) / 2) ^ #(inside S.1 ∪ inside T.1) else 0) ≤
      ∑ i ∈ Icc 2 k, (k.choose i * (n - k).choose (k - i) : ℝ) *
        ((1 / 2) ^ (2 * k.choose 2) * 2 ^ i.choose 2) := by
    intro S
    have term : ∀ T : Sets V k, (if (inside S.1 ∩ inside T.1).Nonempty then
        ((1 : ℝ) / 2) ^ #(inside S.1 ∪ inside T.1) else 0) ≤
        ∑ i ∈ Icc 2 k, if #(S.1 ∩ T.1) = i then
          ((1 : ℝ) / 2) ^ (2 * k.choose 2) * 2 ^ i.choose 2 else 0 := by
      intro T
      rw [Finset.sum_ite_eq]
      by_cases h : (inside S.1 ∩ inside T.1).Nonempty
      · have two : 2 ≤ #(S.1 ∩ T.1) := by
          rw [inside_inter, ← card_pos, card_inside] at h
          by_contra! l
          exact h.ne' (Nat.choose_eq_zero_of_lt l)
        have le : #(S.1 ∩ T.1) ≤ k := (card_le_card inter_subset_left).trans_eq S.2
        rw [ite_eq_left h, ite_eq_left (mem_Icc.mpr ⟨two, le⟩), ← card_union_inside S T, pow_add,
          mul_assoc, ← mul_pow]
        norm_num
      · rw [ite_eq_right h]
        split_ifs <;> positivity
    refine (sum_le_sum fun T _ => term T).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_common S i
  have v := v.trans (sum_le_sum fun S _ => row S)
  rw [sum_const, card_univ, card_sets, nsmul_eq_mul] at v
  rw [mean_X, ← hn] at v ⊢
  rw [div_le_iff₀ (pow_pos fpos 2)]
  refine v.trans (le_of_eq ?_)
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [g, f, mul_pow, ← pow_mul, mul_comm (k.choose 2) 2]
  field_simp

end

/-! ### The numbers `g i` -/

/-- The root of `2`, as `2 ^ ((i - 1) / 2) = r ^ (i - 1)`. -/
lemma root_pow (i : ℕ) : (√2 ^ (i - 1)) ^ i = (2 : ℝ) ^ i.choose 2 := by
  have h : (i - 1) * i = 2 * i.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd, mul_comm]
  rw [← pow_mul, h, pow_mul, Real.sq_sqrt two_pos.le]

/-- Step 2: `g(i) ≤ (k ^ 2 / n * 2 ^ ((i - 1) / 2)) ^ i`. -/
lemma g_le_small {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ k) (hn : 1 ≤ n) :
    g n k i ≤ ((k : ℝ) ^ 2 / n * √2 ^ (i - 1)) ^ i := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have a : ((n - k).choose (k - i) : ℝ) / n.choose k ≤ (k / n) ^ i := by
    rw [div_pow, div_le_div_iff₀ cpos (by positivity)]
    refine le_trans ?_ (show ((n - i).choose (k - i) * n ^ i : ℝ) ≤ _ by
      exact_mod_cast given hk i hi)
    gcongr
  have b : (k.choose i : ℝ) ≤ k ^ i := by exact_mod_cast Nat.choose_le_pow k i
  calc g n k i = k.choose i * ((n - k).choose (k - i) / n.choose k) * 2 ^ i.choose 2 := by
        rw [g, mul_div_assoc]
    _ ≤ k ^ i * (k / n) ^ i * 2 ^ i.choose 2 := by gcongr
    _ = _ := by rw [← root_pow i, ← mul_pow, ← mul_pow]; congr 2; ring

/-- `(k choose 2) - (i choose 2) = j (k + i - 1) / 2` for `j = k - i`. -/
lemma choose_two_sub {k i : ℕ} (hi : i ≤ k) (h1 : 1 ≤ i) :
    2 * k.choose 2 = 2 * i.choose 2 + (k - i) * (k + i - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have e : ∀ x : ℕ, 2 * (x + 1).choose 2 = (x + 1) * x := fun x => by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
      Nat.add_sub_cancel]
  rw [show m + 1 + j = m + j + 1 by ring, e, e, show m + j + 1 - (m + 1) = j by omega,
    show m + j + 1 + (m + 1) - 1 = 2 * m + j + 1 by omega]
  ring

/-- Step 3: `g(i) ≤ (k n 2 ^ (-(k + i - 1) / 2)) ^ j / f(k)` for `j = k - i`. -/
lemma g_le_large {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ k) (h1 : 1 ≤ i) :
    g n k i ≤ 1 / f n k * (k * n * (√2)⁻¹ ^ (k + i - 1)) ^ (k - i) := by
  have cpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have a : (k.choose i : ℝ) ≤ k ^ (k - i) := by
    rw [← Nat.choose_symm hi]; exact_mod_cast Nat.choose_le_pow _ _
  have b : ((n - k).choose (k - i) : ℝ) ≤ n ^ (k - i) := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have s : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  have c : ((1 : ℝ) / 2) ^ k.choose 2 =
      (1 / 2) ^ i.choose 2 * ((√2)⁻¹ ^ (k + i - 1)) ^ (k - i) := by
    rw [← s, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, choose_two_sub hi h1,
      mul_comm (k + i - 1)]
  have d : (2 : ℝ) ^ i.choose 2 = ((√2)⁻¹ ^ (k + i - 1)) ^ (k - i) / (1 / 2) ^ k.choose 2 := by
    have : ((√2)⁻¹ ^ (k + i - 1)) ^ (k - i) ≠ 0 := by positivity
    rw [c]; field_simp; rw [← mul_pow]; norm_num
  rw [g, d, f, mul_pow, mul_pow]
  calc _ = 1 / (n.choose k * (1 / 2) ^ k.choose 2) * (k.choose i * (n - k).choose (k - i) *
        ((√2)⁻¹ ^ (k + i - 1)) ^ (k - i)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The sum -/

/-- `k(n) ^ 2 n ^ (-1/4) → 0`. -/
lemma top_sq : Tendsto (fun n => (top n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul ((3 / Real.log 2) ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
  filter_upwards [upper one_pos, eventually_ge_atTop 1] with n h hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (top n : ℝ) ^ 2 ≤ (3 * L n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  simp only [Function.comp_apply, Real.rpow_two]
  rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (this.trans_eq ?_) (by positivity)
  rw [L, Real.logb]; ring

/-- Step 2: for `i ≤ 3/2 L` the number in brackets is at most `k ^ 2 n ^ (-1/4)`. -/
lemma small_bracket {n k i : ℕ} (hn : 1 ≤ n) (hi : (i : ℝ) ≤ 3 / 2 * L n) :
    (k : ℝ) ^ 2 / n * √2 ^ (i - 1) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a : √2 ^ (i - 1) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    refine (pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two) (Nat.sub_le i 1)).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← two_rpow_L hn,
      ← Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have e : (n : ℝ) ^ (-(1 / 4) : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) / n := by
    nth_rw 3 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub n0]; norm_num
  rw [e, div_mul_eq_mul_div, mul_div_assoc]
  gcongr

/-- Step 3: for `i > 3/2 L` the number in brackets is at most `2 k n ^ (-1/2)`. -/
lemma large_bracket {n k i : ℕ} (hn : 1 ≤ n) (hi : 3 / 2 * L n < i)
    (hk : ((1 : ℝ) / 2) ^ k ≤ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ))
    (small : (k : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / 16) (h1 : 1 ≤ i) :
    k * n * (√2)⁻¹ ^ (k + i - 1) ≤ 1 / 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have s : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  have a : ((1 : ℝ) / 2) ^ i ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    rw [← two_rpow_L hn, ← Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have e : (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) = (n : ℝ)⁻¹ ^ 3 := by
    rw [← Real.rpow_add n0, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg n0.le]; norm_num
  have q : ((√2)⁻¹ ^ (k + i - 1)) ^ 2 = 2 * ((1 / 2) ^ k * (1 / 2) ^ i) := by
    rw [← pow_mul, mul_comm, pow_mul, s, ← pow_add]
    obtain ⟨m, hm⟩ : ∃ m, k + i = m + 1 := ⟨k + i - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]; ring
  have m : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  refine le_of_sq_le_sq ?_ (by norm_num)
  calc (k * n * (√2)⁻¹ ^ (k + i - 1) : ℝ) ^ 2 =
        k ^ 2 * n ^ 2 * (2 * ((1 / 2) ^ k * (1 / 2) ^ i)) := by rw [mul_pow, mul_pow, q]
    _ ≤ k ^ 2 * n ^ 2 * (2 * (2 * (n : ℝ) ^ (-(3 / 2) : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ))) := by
        gcongr
    _ = 4 * (k ^ 2 * (n : ℝ)⁻¹) := by rw [mul_assoc 2, e]; field_simp; ring
    _ ≤ 4 * (k ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) := by gcongr
    _ ≤ (1 / 2) ^ 2 := by linarith

/-- Steps 2 and 3: the sum over all `i` tends to zero. -/
lemma sum_g : Tendsto (fun n => ∑ i ∈ Icc 2 (top n), g n (top n) i) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => 2 * ((top n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ)) +
      2 * (Real.log n)⁻¹) atTop (𝓝 0) := by
    simpa using (top_sq.const_mul 2).add ((tendsto_inv_atTop_zero.comp log_atTop).const_mul 2)
  refine squeeze_zero' (.of_forall fun n => sum_nonneg fun i _ => by unfold g; positivity) ?_ lim
  filter_upwards [top_sq.eventually_le_const (show (0 : ℝ) < 1 / 16 by norm_num), half_top,
    eventually_ge_atTop 2] with n hr hh hn
  set k := top n
  set r := (k : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ)
  have r0 : 0 ≤ r := by positivity
  have hk : k ≤ n := top_le n
  have l0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have flog : 1 / f n k ≤ (Real.log n)⁻¹ := by
    rw [← one_div]; exact one_div_le_one_div_of_le l0 (top_spec (by omega))
  have each : ∀ i ∈ Icc 2 k, g n k i ≤
      r * (1 / 2) ^ (i - 1) + (Real.log n)⁻¹ * (1 / 2) ^ (k - i) := by
    intro i hi
    obtain ⟨h2, hik⟩ := mem_Icc.mp hi
    have p1 : 0 ≤ r * (1 / 2) ^ (i - 1) := by positivity
    have p2 : 0 ≤ (Real.log n)⁻¹ * (1 / 2) ^ (k - i) := by positivity
    rcases le_or_gt (i : ℝ) (3 / 2 * L n) with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right p2)
      refine (g_le_small hk hik (by omega)).trans ((pow_le_pow_left₀ (by positivity)
        (small_bracket (by omega) h) i).trans ?_)
      change r ^ i ≤ _
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ', Nat.add_sub_cancel]
      gcongr
      linarith
    · refine le_trans ?_ (le_add_of_nonneg_left p1)
      refine (g_le_large hk hik (by omega)).trans (mul_le_mul flog (pow_le_pow_left₀ (by positivity)
        (large_bracket (by omega) h hh hr (by omega)) _) (by positivity) (by positivity))
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 : ∑ i ∈ Icc 2 k, ((1 : ℝ) / 2) ^ (i - 1) ≤ 2 := by
    refine le_trans ?_ (sum_geometric_two_le (k + 1))
    rw [← sum_image (s := Icc 2 k) (g := fun i => i - 1) (f := fun i => ((1 : ℝ) / 2) ^ i)]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp hi
      exact mem_range.mpr (by omega)
    · intro a ha b hb e
      have := mem_Icc.mp ha
      have := mem_Icc.mp hb
      simp only at e; omega
  have s2 : ∑ i ∈ Icc 2 k, ((1 : ℝ) / 2) ^ (k - i) ≤ 2 := by
    refine le_trans ?_ (sum_geometric_two_le (k + 1))
    rw [← sum_image (s := Icc 2 k) (g := fun i => k - i) (f := fun i => ((1 : ℝ) / 2) ^ i)]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (by omega)
    · intro a ha b hb e
      have := mem_Icc.mp ha
      have := mem_Icc.mp hb
      simp only at e; omega
  have := mul_le_mul_of_nonneg_left s1 r0
  have := mul_le_mul_of_nonneg_left s2 (inv_nonneg.mpr l0.le)
  linarith

end Arche.Lessons.RandomGraphs.CliquePairs
