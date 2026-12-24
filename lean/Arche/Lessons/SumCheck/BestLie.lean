import Arche.Lessons.SumCheck.Protocol

/-!
# The best way to lie

A prover who is accepted with probability exactly `1 - (1 - d/q)^n` in the protocol for a false sum.
-/

namespace Arche.Lessons.SumCheck.BestLie

open Polynomial Finset
open Arche.Lessons.RandomBits.Shared (chance chance_eq chance_not)
open Protocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

/-- Step 1. A polynomial of degree `d` with `d` different zeros and `h(0) + h(1) = 1`. -/
theorem many_zeros (h₁ : 1 ≤ d) (h₂ : d ≤ Fintype.card F - 1) :
    ∃ h : F[X], h.natDegree = d ∧ #{x : F | h.eval x = 0} = d ∧ h.eval 0 + h.eval 1 = 1 := by
  obtain ⟨B, hB, cB⟩ : ∃ B ⊆ (univ \ {0, 1} : Finset F), #B = d - 1 := by
    refine exists_subset_card_eq ?_
    rw [card_sdiff_of_subset (subset_univ _), card_pair zero_ne_one, card_univ]
    omega
  have not₀ : (0 : F) ∉ B := fun h => by simpa using hB h
  have not₁ : (1 : F) ∉ B := fun h => by simpa using hB h
  let k : F[X] := ∏ b ∈ insert 0 B, (X - C b)
  have zero (x : F) : k.eval x = 0 ↔ x ∈ insert 0 B := by
    simp only [k, eval_prod, prod_eq_zero_iff, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun h => ⟨x, h, rfl⟩⟩
  have card : #(insert 0 B) = d := by rw [card_insert_of_notMem not₀, cB]; omega
  have one : k.eval 1 ≠ 0 := fun h => by
    rw [zero, mem_insert] at h
    exact h.elim one_ne_zero not₁
  refine ⟨C (k.eval 1)⁻¹ * k, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero one), natDegree_finsetProd_X_sub_C_eq_card, card]
  · simp only [eval_mul, eval_C, mul_eq_zero, inv_eq_zero, one, false_or, zero]
    rw [filter_mem_eq_inter, univ_inter, card]
  · have : k.eval 0 = 0 := (zero 0).mpr (mem_insert_self _ _)
    simp [this, one]

section strategy
variable (g : MvPolynomial (Fin n) F) (c : F) (h : F[X])

/-- The error `e_i` of the claim before round `i`. -/
noncomputable def error {i : ℕ} (q : Fin i → F) : F := (c - total g) * ∏ j, h.eval (q j)

/-- The prover sends the coefficients of `g_i + e_i h`. -/
noncomputable def liar (d : ℕ) : Prover F n d :=
  fun i q k => (honestPoly g i q + C (error g c h q) * h).coeff k

variable {g c h}

omit [Fintype F] in
lemma sent_liar (hg : ∀ i, g.degreeOf i ≤ d) (hd : h.natDegree ≤ d) (r : Fin n → F) (i : Fin n) :
    sent (liar g c h d) r i = honestPoly g i (before r i) + C (error g c h (before r i)) * h :=
  toPoly_coeff ((natDegree_add_le _ _).trans
    (max_le (honestPoly_degree g hg i _) ((natDegree_C_mul_le _ _).trans hd)))

omit [Fintype F] in
/-- The error is `c_{i-1} - (g_i(0) + g_i(1))`, and it is multiplied by `h(r_i)` in round `i`. -/
theorem claim_liar (hg : ∀ i, g.degreeOf i ≤ d) (hd : h.natDegree ≤ d) (r : Fin n → F)
    (k : ℕ) (hk : k ≤ n) : claim c (liar g c h d) r ⟨k, by omega⟩ - rest g r k =
      error g c h fun j : Fin k => r ⟨j, by omega⟩ := by
  cases k with
  | zero => simp [error, rest_zero, claim]
  | succ k =>
    have e : claim c (liar g c h d) r ⟨k + 1, by omega⟩ =
      (sent (liar g c h d) r ⟨k, by omega⟩).eval (r ⟨k, by omega⟩) := rfl
    have e' := honest_eval g r ⟨k, by omega⟩
    simp only at e'
    rw [e, sent_liar hg hd, eval_add, e', add_sub_cancel_left, eval_mul, eval_C, error, error,
      Fin.prod_univ_castSucc, mul_assoc]
    rfl

omit [Fintype F] in
/-- Step 2. The verifier accepts exactly if some `r_i` is a zero of `h`. -/
theorem accepts_liar (hg : ∀ i, g.degreeOf i ≤ d) (hd : h.natDegree ≤ d)
    (h₁ : h.eval 0 + h.eval 1 = 1) (hc : c ≠ total g) (r : Fin n → F) :
    Accepts g c (liar g c h d) r ↔ ∃ i, h.eval (r i) = 0 := by
  have test (i : Fin n) : (sent (liar g c h d) r i).eval 0 + (sent (liar g c h d) r i).eval 1 =
      claim c (liar g c h d) r i.castSucc := by
    have e := claim_liar (c := c) hg hd r i i.2.le
    have e' : error g c h (before r i) = error g c h fun j : Fin i.val => r ⟨j, by omega⟩ := rfl
    rw [← e', sub_eq_iff_eq_add, ← honest_sum] at e
    have e : claim c (liar g c h d) r i.castSucc = _ := e
    rw [sent_liar hg hd, e]
    simp only [eval_add, eval_mul, eval_C]
    linear_combination error g c h (before r i) * h₁
  have last := claim_liar (c := c) hg hd r n le_rfl
  rw [rest_last] at last
  have hl : claim c (liar g c h d) r (Fin.last n) - MvPolynomial.eval r g =
      (c - total g) * ∏ j, h.eval (r j) := last
  rw [Accepts, and_iff_right test, eq_comm, ← sub_eq_zero, hl, mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr hc), prod_eq_zero_iff]
  simp
end strategy

/-! ### Step 3: the probability -/

omit [Field F] [DecidableEq F] in
/-- Independent uniform values: the probabilities are multiplied. -/
lemma chance_all [Nonempty F] (T : Fin n → Finset F) :
    (chance fun r : Fin n → F => ∀ i, r i ∈ T i) = ∏ i, (#(T i) : ℝ) / Fintype.card F := by
  classical
  have : (univ.filter fun r : Fin n → F => ∀ i, r i ∈ T i) = Fintype.piFinset T := by
    ext; simp
  rw [chance_eq, this, Fintype.card_piFinset, prod_div_distrib]
  simp

omit [Field F] in
theorem some_zero [Nonempty F] (Z : Finset F) (hZ : #Z = d) :
    (chance fun r : Fin n → F => ∃ i, r i ∈ Z) = 1 - (1 - (d : ℝ) / Fintype.card F) ^ n := by
  have h := chance_not fun r : Fin n → F => ∀ i, r i ∈ Zᶜ
  have e : (fun r : Fin n → F => ¬ ∀ i, r i ∈ Zᶜ) = fun r => ∃ i, r i ∈ Z := by simp
  have h₀ : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [e, chance_all, prod_const, card_univ, Fintype.card_fin, card_compl, hZ,
    Nat.cast_sub (hZ ▸ card_le_univ Z), sub_div, div_self h₀] at h
  exact h

/-! ### Step 4: the comparison -/

omit [Field F] in
/-- For `n ≥ 2` the events for `r_1` and `r_2` occur together with a positive probability, so the
probability of the union is smaller than the sum. -/
theorem union_lt [Nonempty F] (Z : Finset F) (hZ : #Z = d) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (chance fun r : Fin n → F => ∃ i, r i ∈ Z) < n * d / Fintype.card F := by
  have h₀ : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have one (i : Fin n) : (chance fun r : Fin n → F => r i ∈ Z) = d / Fintype.card F := by
    have h := chance_all (F := F) fun j : Fin n => if j = i then Z else univ
    have e : (fun r : Fin n → F => ∀ j, r j ∈ if j = i then Z else univ) = fun r => r i ∈ Z := by
      funext r
      refine propext ⟨fun h => by simpa using h i, fun h j => ?_⟩
      split
      · next e => exact e ▸ h
      · exact mem_univ _
    rw [e] at h
    rw [h, prod_eq_single i]
    · simp [hZ]
    · intro j _ hj; simp [hj]
    · simp
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have both : (chance fun r : Fin n → F => r a ∈ Z ∧ r b ∈ Z) =
      (d : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 := by
    have h := chance_all (F := F) fun j : Fin n => if j = a ∨ j = b then Z else univ
    have e : (fun r : Fin n → F => ∀ j, r j ∈ if j = a ∨ j = b then Z else univ) =
        fun r => r a ∈ Z ∧ r b ∈ Z := by
      funext r
      refine propext ⟨fun h => ⟨by simpa using h a, by simpa using h b⟩, fun h j => ?_⟩
      split
      · next e => rcases e with rfl | rfl; exacts [h.1, h.2]
      · exact mem_univ _
    rw [e] at h
    rw [h, prod_eq_mul a b ab]
    · simp [hZ]; ring
    · intro j _ hj; simp [hj.1, hj.2]
    · simp
    · simp
  have sum : (chance fun r : Fin n → F => ∃ i, r i ∈ Z) +
      (chance fun r : Fin n → F => r a ∈ Z ∧ r b ∈ Z) ≤
        ∑ i, chance fun r : Fin n → F => r i ∈ Z := by
    simp only [chance_eq, ← add_div, ← sum_div]
    gcongr
    simp only [card_filter]
    push_cast
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have nonneg (i : Fin n) : (0 : ℝ) ≤ if r i ∈ Z then 1 else 0 := by split <;> norm_num
    by_cases h : r a ∈ Z ∧ r b ∈ Z
    · have := sum_le_sum_of_subset_of_nonneg (subset_univ {a, b}) fun i _ _ => nonneg i
      rw [sum_pair ab] at this
      simp only [h.1, h.2, ite_true] at this
      have ex : ∃ i, r i ∈ Z := ⟨a, h.1⟩
      simpa only [h, ex, and_self, ite_true] using this
    · by_cases ex : ∃ i, r i ∈ Z
      · obtain ⟨i, hi⟩ := id ex
        have := single_le_sum (fun i _ => nonneg i) (mem_univ i)
        simp only [hi, ite_true] at this
        simpa only [h, ex, ite_true, ite_false, add_zero] using this
      · simpa only [h, ex, ite_false, add_zero] using sum_nonneg fun i _ => nonneg i
  simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have pos : (0 : ℝ) < (d : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [both, ← mul_div_assoc] at sum
  linarith

/-- x.logic.interactive.best-lie.solution. If `1 ≤ d ≤ q - 1` and the claim is false, then some
prover makes the verifier accept with probability exactly `1 - (1 - d/q)^n`. This number is the
bound `nd/q` for `n = 1` and smaller for `n ≥ 2`. -/
theorem best_lie (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (hn : 1 ≤ n)
    (h₁ : 1 ≤ d) (h₂ : d ≤ Fintype.card F - 1) (g : MvPolynomial (Fin n) F)
    (hg : ∀ i, g.degreeOf i ≤ d) (c : F) (hc : c ≠ total g) :
    (∃ P : Prover F n d, chance (Accepts g c P) = 1 - (1 - (d : ℝ) / Fintype.card F) ^ n) ∧
    (n = 1 → 1 - (1 - (d : ℝ) / Fintype.card F) ^ n = n * d / Fintype.card F) ∧
    (2 ≤ n → 1 - (1 - (d : ℝ) / Fintype.card F) ^ n < n * d / Fintype.card F) := by
  obtain ⟨h, hd, hz, h01⟩ := many_zeros (F := F) h₁ h₂
  refine ⟨⟨liar g c h d, ?_⟩, ?_, fun hn => ?_⟩
  · rw [← some_zero _ hz]
    congr 1
    funext r
    simp [accepts_liar hg hd.le h01 hc]
  · rintro rfl; simp
  · rw [← some_zero _ hz]
    exact union_lt _ hz h₁ hn

end Arche.Lessons.SumCheck.BestLie
