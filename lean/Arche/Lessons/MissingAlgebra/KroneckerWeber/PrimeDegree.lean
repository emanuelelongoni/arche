import Arche.Lessons.MissingAlgebra.KroneckerWeber.Total
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.Algebra.Polynomial.Lifts

/-! # Steps 2 to 4 of `nt.kronecker-weber.prime-degree.proof`

In degree `p` every `σ ≠ 1` moves `π` by an element of order two, and this excludes the group
`(ℤ/p)²`. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.PrimeDegree

open NumberField Ideal IsDedekindDomain WithZero Pointwise Ramification Total Polynomial

variable {K : Type*} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}

/-! ### Polynomials with small coefficients -/

/-- If all `a_i` lie in `πR`, then the coefficients of `∏ (X - a_i)` below the leading one do. -/
theorem prod_coeff {ι : Type*} (s : Finset ι) (a : ι → K) (h : ∀ i ∈ s, Lev w 1 (a i)) (j : ℕ) :
    Lev w 0 ((∏ i ∈ s, (X - C (a i))).coeff j) ∧
      (j < s.card → Lev w 1 ((∏ i ∈ s, (X - C (a i))).coeff j)) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    refine ⟨?_, by simp⟩
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · simp [Lev]
    · exact lev_zero
  | insert b s hb ih =>
    have ih := ih fun i hi => h i (by simp [hi])
    have hab : Lev w 1 (a b) := h b (by simp)
    have h2 (j : ℕ) := (ih j).1.mul0 hab
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, sub_mul]
    cases j with
    | zero =>
      rw [coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, mul_comm]
      exact ⟨((h2 0).mono (by omega)).neg, fun _ => (h2 0).neg⟩
    | succ j =>
      rw [coeff_sub, coeff_X_mul, coeff_C_mul, mul_comm (a b)]
      exact ⟨(ih j).1.sub ((h2 _).mono (by omega)), fun hj => ((ih j).2 (by omega)).sub (h2 _)⟩

/-- A sum of elements with different values has the smallest of the orders as its order. -/
theorem sum_distinct {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → w.valuation K (f i) ≠ w.valuation K (f j)) :
    (∀ i ∈ s, w.valuation K (f i) ≤ w.valuation K (∑ i ∈ s, f i)) ∧
      (∑ i ∈ s, f i = 0 ∨ ∃ i ∈ s, w.valuation K (∑ i ∈ s, f i) = w.valuation K (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi j hj => h i (by simp [hi]) j (by simp [hj])
    rw [Finset.sum_insert hb]
    rcases h2 with h2 | ⟨i, hi, h2⟩
    · rw [h2, add_zero]
      refine ⟨fun i hi => ?_, Or.inr ⟨b, by simp, rfl⟩⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · have := h1 i hi
        rw [h2, map_zero] at this
        exact this.trans zero_le
    · rcases eq_or_ne (f b) 0 with h0 | h0
      · rw [h0, zero_add]
        refine ⟨fun i hi => ?_, Or.inr ⟨i, by simp [hi], h2⟩⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h0, map_zero]; exact zero_le
        · exact h1 i hi
      · have hne : w.valuation K (f b) ≠ w.valuation K (∑ i ∈ s, f i) := by
          rw [h2]
          exact h b (by simp) i (by simp [hi]) (fun e => hb (e ▸ hi)) h0
        rw [Valuation.map_add_of_distinct_val _ hne]
        refine ⟨fun j hj => ?_, Or.inr ?_⟩
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_max_left _ _
          · exact (h1 j hj).trans (le_max_right _ _)
        · rcases max_choice (w.valuation K (f b)) (w.valuation K (∑ i ∈ s, f i)) with e | e
          · exact ⟨b, by simp, e⟩
          · exact ⟨i, by simp [hi], e.trans h2⟩

variable {p : ℕ} [hp : Fact p.Prime]

/-- On `ℚ` the values of `v` are multiples of `n`. -/
theorem Tot.val_rat {n : ℕ} (T : Tot p n w) {r : ℚ} (hr : r ≠ 0) :
    ∃ k : ℤ, w.valuation K (r : K) = exp (n * k) := by
  have h0 : (pr p).valuation ℚ r ≠ 0 := (Valuation.ne_zero_iff _).2 hr
  refine ⟨log ((pr p).valuation ℚ r), ?_⟩
  rw [T.val, ← exp_log h0, ← exp_nsmul, log_exp, nsmul_eq_mul]

/-! ### Step 2 -/

/-- `g'(π) = ∏_{σ ≠ 1} (π - σ(π))` for `g = ∏ (x - σ(π))`. -/
theorem derivative_eval [IsGalois ℚ K] [DecidableEq Gal(K/ℚ)] (x : K) :
    (derivative (∏ σ : Gal(K/ℚ), (X - C (σ x)))).eval x =
      ∏ σ ∈ Finset.univ.erase (1 : Gal(K/ℚ)), (x - σ x) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(K/ℚ))), derivative_mul]
  simp [eval_prod]

/-- **Step 2**: if `[K : ℚ] = p ≥ 3` and only `p` is ramified, then `i(σ) = 2` for all `σ ≠ 1`. -/
theorem step2 [IsGalois ℚ K] (h2 : p ≠ 2) (T : Tot p p w) (hn : Nat.card Gal(K/ℚ) = p) {π : 𝓞 K}
    (hπ : w.valuation K (π : K) = exp (-1)) {σ : Gal(K/ℚ)} (hσ : σ ≠ 1) :
    w.valuation K (σ (π : K) - π) = exp (-2) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hpr : Fact (Nat.card Gal(K/ℚ)).Prime := ⟨hn ▸ hp.out⟩
  have : Nontrivial Gal(K/ℚ) := ⟨σ, 1, hσ⟩
  -- each `V_i` is `1` or `G`, so all `i(σ)` are equal
  obtain ⟨j, hj1, hj, hj'⟩ := last_index (w := w) (H := ⊤) top_ne_bot (a := 1)
    (eq_top_iff.2 fun σ _ => T.V1 σ)
  have hj'' : V w.asIdeal (j + 1) = ⊥ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right hj'.ne
  have hall (τ : Gal(K/ℚ)) (hτ : τ ≠ 1) :
      w.valuation K (τ (π : K) - π) = exp (-((j + 1 : ℕ) : ℤ)) :=
    val_move hπ (hj ▸ Subgroup.mem_top τ) (by rw [hj'']; exact hτ)
  set i := j + 1 with hi
  suffices i = 2 by rw [hall σ hσ, this]; rfl
  -- the polynomial `g`
  set g : K[X] := ∏ σ : Gal(K/ℚ), (X - C (σ (π : K))) with hg
  have hcardG : (Finset.univ : Finset Gal(K/ℚ)).card = p := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hn]
  have hgmonic : g.Monic := monic_prod_X_sub_C _ _
  have hgdeg : g.natDegree = p := by rw [hg, natDegree_finsetProd_X_sub_C_eq_card, hcardG]
  have hπ1 : Lev w 1 (π : K) := by simp [Lev, hπ]
  have hπ0 : (π : K) ≠ 0 := ne_zero_of_val w hπ
  have hc1 (m : ℕ) (hm : m < p) : Lev w 1 (g.coeff m) :=
    (prod_coeff Finset.univ _ (fun τ _ => (lev_smul (T.inD τ)).2 hπ1) m).2 (by rwa [hcardG])
  -- its coefficients are rational
  have hrat (m : ℕ) : ∃ r : ℚ, (r : K) = g.coeff m := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (g.coeff m)).2 fun τ => ?_
    have h3 : g.map (τ : K →+* K) = g := by
      rw [hg, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
    conv_rhs => rw [← h3]
    rw [coeff_map]; rfl
  -- so below the leading one they have values that are multiples of `p`, at least `p`
  have hcp (m : ℕ) (hm : m < p) (h0 : g.coeff m ≠ 0) :
      ∃ k : ℤ, k ≤ -1 ∧ w.valuation K (g.coeff m) = exp ((p : ℤ) * k) := by
    obtain ⟨r, hr⟩ := hrat m
    have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simpa using hr.symm)
    obtain ⟨k, hk⟩ := Tot.val_rat T hr0
    rw [hr] at hk
    refine ⟨k, ?_, hk⟩
    have h3 := hc1 m hm
    rw [Lev, hk, exp_le_exp] at h3
    push_cast at h3
    by_contra hk1
    have : 0 ≤ (p : ℤ) * k := mul_nonneg (by positivity) (by omega)
    omega
  -- the summands of `g'(π)`
  set f : ℕ → K := fun m => g.coeff (m + 1) * ((m : K) + 1) * (π : K) ^ m with hf
  have hsum : (derivative g).eval (π : K) = ∑ m ∈ Finset.range p, f m := by
    rw [eval_eq_sum_range' (n := p) (by rw [← hgdeg]; exact natDegree_derivative_lt (by omega))]
    simp only [coeff_derivative, hf]
  have hval : ∀ m ∈ Finset.range p, f m ≠ 0 →
      ∃ k : ℤ, k ≤ -1 ∧ w.valuation K (f m) = exp ((p : ℤ) * k - m) := by
    intro m hm h0
    rw [Finset.mem_range] at hm
    rcases Nat.lt_or_ge (m + 1) p with hm1 | hm1
    · have hg0 : g.coeff (m + 1) ≠ 0 := by
        intro h; exact h0 (by simp [hf, h])
      obtain ⟨k, hk, hkv⟩ := hcp (m + 1) hm1 hg0
      refine ⟨k, hk, ?_⟩
      have h3 : w.valuation K ((m : K) + 1) = 1 := by
        have h4 := T.val ((m + 1 : ℕ) : ℤ)
        rw [val_int (by
          intro hd
          have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hd)
          omega), one_pow] at h4
        simpa using h4
      rw [hf, map_mul, map_mul, hkv, h3, mul_one, val_pow w hπ, ← exp_add]
      rfl
    · have hmp : m + 1 = p := by omega
      refine ⟨-1, le_rfl, ?_⟩
      have h3 : w.valuation K ((m : K) + 1) = exp ((p : ℤ) * -1) := by
        have h4 := T.val p
        rw [val_p, ← exp_nsmul] at h4
        have h5 : ((m : K) + 1) = ((p : ℚ) : K) := by rw [← hmp]; push_cast; ring
        rw [h5, h4, nsmul_eq_mul]
      have h6 : g.coeff (m + 1) = 1 := by rw [hmp, ← hgdeg]; exact hgmonic
      rw [hf, map_mul, map_mul, h6, map_one, one_mul, h3, val_pow w hπ, ← exp_add]
      rfl
  -- they are different, since they are different modulo `p`
  have hdist := sum_distinct (w := w) (Finset.range p) f (by
    intro a ha b hb hab h0 heq
    have hb0 : f b ≠ 0 := by
      intro h; rw [h, map_zero, Valuation.zero_iff] at heq; exact h0 heq
    obtain ⟨k, -, hk⟩ := hval a ha h0
    obtain ⟨l, -, hl⟩ := hval b hb hb0
    rw [hk, hl, exp_inj] at heq
    rw [Finset.mem_range] at ha hb
    have h3 : ((p : ℤ)) ∣ (a : ℤ) - b := ⟨k - l, by linear_combination -heq⟩
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
    omega)
  -- the left side has the value `(p - 1) i`
  have hleft : w.valuation K (∑ m ∈ Finset.range p, f m) = exp (-(((p - 1) * i : ℕ) : ℤ)) := by
    rw [← hsum, hg, derivative_eval, map_prod, Finset.prod_congr rfl fun τ hτ => by
      rw [Valuation.map_sub_swap, hall τ (Finset.ne_of_mem_erase hτ)], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), hcardG, ← exp_nsmul]
    congr 1
  -- `(p - 1) i ≤ 2p - 1`, by the first summand
  have hup : (p - 1) * i ≤ 2 * p - 1 := by
    have hmem : p - 1 ∈ Finset.range p := by rw [Finset.mem_range]; omega
    have hne : f (p - 1) ≠ 0 := by
      have h6 : g.coeff (p - 1 + 1) = 1 := by
        rw [Nat.sub_add_cancel (by omega), ← hgdeg]; exact hgmonic
      have h7 : (((p - 1 : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p - 1)
      simp only [hf, h6, one_mul]
      exact mul_ne_zero h7 (pow_ne_zero _ hπ0)
    have h6 : w.valuation K (f (p - 1)) = exp ((p : ℤ) * -1 - ((p - 1 : ℕ) : ℤ)) := by
      have h8 : f (p - 1) = ((p : ℚ) : K) * (π : K) ^ (p - 1) := by
        have h9 : g.coeff (p - 1 + 1) = 1 := by
          rw [Nat.sub_add_cancel (by omega), ← hgdeg]; exact hgmonic
        simp only [hf, h9, one_mul]
        congr 1
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]; simp
      rw [h8, map_mul, T.val, val_p, ← exp_nsmul, val_pow w hπ, ← exp_add, nsmul_eq_mul]
      rfl
    have h7 := hdist.1 _ hmem
    rw [h6, hleft, exp_le_exp] at h7
    omega
  -- `p ≤ (p - 1) i`
  have hlow : p ≤ (p - 1) * i := by
    have h6 : Lev w p (∑ m ∈ Finset.range p, f m) := by
      refine lev_sum _ _ fun m hm => ?_
      rcases eq_or_ne (f m) 0 with h0 | h0
      · rw [h0]; exact lev_zero
      · obtain ⟨k, hk, hkv⟩ := hval m hm h0
        rw [Lev, hkv, exp_le_exp]
        have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left hk (by positivity)
        omega
    rw [Lev, hleft, exp_le_exp] at h6
    omega
  -- the only multiple of `p - 1` in this range is `2 (p - 1)`
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hup hlow
  have h7 : ¬ i ≤ 1 := fun h => by
    have := Nat.mul_le_mul_left q h; omega
  have h8 : ¬ 3 ≤ i := fun h => by
    have := Nat.mul_le_mul_left q h; omega
  omega

end Arche.Lessons.MissingAlgebra.KroneckerWeber.PrimeDegree
