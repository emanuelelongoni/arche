import Arche.Lessons.Counting.Binomial
import Arche.Lessons.Counting.Derangements

namespace Arche.Lessons.Next.N7Moves.Differences
open Finset Arche.Lessons.Counting

section Table
variable {A : Type*} [AddCommGroup A]

/-- The sequence of the differences `f (n + 1) - f n`. -/
def Δ (f : ℕ → A) : ℕ → A := fun n => f (n + 1) - f n

/-- `E` forgets the first term. It is an element of the ring of additive maps from the group of
all sequences to itself. -/
def E : AddMonoid.End (ℕ → A) where
  toFun f n := f (n + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma E_pow (f : ℕ → A) (j n : ℕ) : (E ^ j) f n = f (n + j) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    change (E ^ j) f (n + 1) = _
    rw [ih]; congr 1; omega

/-- `Δ = E - 1`, for all powers. -/
lemma Δ_pow (f : ℕ → A) (k : ℕ) : ((E - 1 : AddMonoid.End (ℕ → A)) ^ k) f = Δ^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, pow_succ']; rfl

/-- Applying a map to `f` and taking the term with the number `0`. -/
def ev (f : ℕ → A) : AddMonoid.End (ℕ → A) →+ A where
  toFun T := T f 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Step 1. The binomial theorem in the ring of additive maps, for `E = Δ + 1` and
`Δ = E + (-1)`, read at the term with the number `0`. -/
lemma step1 (f : ℕ → A) (n k : ℕ) :
    f n = ∑ k ∈ range (n + 1), n.choose k • (Δ^[k] f) 0 ∧
    (Δ^[k] f) 0 = ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * k.choose j) • f j := by
  constructor
  · have h := Binomial.choosing (Commute.one_right (E - 1 : AddMonoid.End (ℕ → A))) n
    rw [sub_add_cancel] at h
    have h := congrArg (ev f) h
    have l : ev f (E ^ n) = f n := (E_pow f n 0).trans (by rw [zero_add])
    rw [l, map_sum] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul, map_nsmul, ← Δ_pow]; rfl
  · have h := Binomial.choosing (Commute.neg_one_right (E : AddMonoid.End (ℕ → A))) k
    rw [← sub_eq_add_neg] at h
    have h := congrArg (ev f) h
    have l : ev f ((E - 1) ^ k) = (Δ^[k] f) 0 := congrFun (Δ_pow f k) 0
    rw [l, map_sum] at h
    rw [h]
    refine sum_congr rfl fun j _ => ?_
    have c : (k.choose j : AddMonoid.End (ℕ → A)) * (E ^ j * (-1) ^ (k - j)) =
        ((-1 : ℤ) ^ (k - j) * k.choose j) • E ^ j := by
      rw [zsmul_eq_mul]
      push_cast
      rw [((Commute.neg_one_right (E : AddMonoid.End (ℕ → A))).pow_pow j (k - j)).eq, ← mul_assoc,
        (Nat.cast_commute (k.choose j) _).eq]
    rw [c, map_zsmul]
    exact congrArg _ ((E_pow f j 0).trans (by rw [zero_add]))

/-- comb.moves.differences.proof. -/
theorem differences (f g : ℕ → A) :
    ((∀ n, f n = ∑ k ∈ range (n + 1), n.choose k • g k) ↔
      ∀ k, g k = ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * k.choose j) • f j) ∧
    ((∀ n, f n = ∑ k ∈ range (n + 1), n.choose k • g k) →
      (∀ k, g k = (Δ^[k] f) 0) ∧
      ∀ n, ∑ i ∈ range n, f i = ∑ k ∈ range n, n.choose (k + 1) • g k) := by
  -- Step 3: `g n` is determined by `f n` and the earlier terms.
  have step3 (h : ∀ n, f n = ∑ k ∈ range (n + 1), n.choose k • g k) (k : ℕ) :
      g k = (Δ^[k] f) 0 := by
    induction k using Nat.strong_induction_on with
    | _ n ih =>
      have a := h n
      have b := (step1 f n 0).1
      rw [sum_range_succ, Nat.choose_self, one_smul] at a b
      rw [sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)], b] at a
      exact (add_left_cancel a).symm
  refine ⟨⟨fun h k => ?_, fun h n => ?_⟩, fun h => ⟨step3 h, fun n => ?_⟩⟩
  · rw [step3 h k, (step1 f 0 k).2]
  · -- Step 2
    have e (k) : g k = (Δ^[k] f) 0 := by rw [h k, (step1 f 0 k).2]
    simp only [e]
    exact (step1 f n 0).1
  · -- Step 4: exchange the sums and use part (c) of Pascal's triangle.
    have wide (j) (hj : j ∈ range n) : f j = ∑ k ∈ range n, j.choose k • g k := by
      rw [h j]
      have := mem_range.mp hj
      refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul]
    rw [sum_congr rfl wide, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_smul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := mem_range.mp hk; omega⟩
    exact (Binomial.pascal m k).2.2

end Table

section Derangements
open Equiv Derangements

/-- The permutations that move exactly the elements of `M` are the permutations of `M` without a
fixed point. -/
lemma moved (n : ℕ) (M : Finset (Fin n)) :
    #{σ : Perm (Fin n) | σ.supportFinset = M} = D #M := by
  classical
  have stable (σ : {σ : Perm (Fin n) // σ.supportFinset = M}) (x : Fin n) :
      σ.1 x ∈ M ↔ x ∈ M := by
    have a : σ.1 x ∈ σ.1.supportFinset ↔ x ∈ σ.1.supportFinset := by
      simp only [Perm.mem_supportFinset_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rwa [σ.2] at a
  let e : {σ : Perm (Fin n) // σ.supportFinset = M} ≃ derangements M :=
    { toFun σ := ⟨σ.1.subtypePerm (stable σ), fun x hx => by
          have a : x.1 ∈ σ.1.supportFinset := by rw [σ.2]; exact x.2
          exact Perm.mem_supportFinset_iff.mp a (congrArg Subtype.val hx)⟩
      invFun τ := ⟨Perm.ofSubtype τ.1, by
          ext x
          rw [Perm.mem_supportFinset_iff]
          by_cases h : x ∈ M
          · rw [Perm.ofSubtype_apply_of_mem _ h]
            exact ⟨fun _ => h, fun _ k => τ.2 ⟨x, h⟩ (Subtype.ext k)⟩
          · rw [Perm.ofSubtype_apply_of_not_mem _ h]
            exact ⟨fun k => (k rfl).elim, fun k => (h k).elim⟩⟩
      left_inv σ := by
        apply Subtype.ext
        refine Perm.ofSubtype_subtypePerm (stable σ) fun x hx => ?_
        rw [← σ.2]; exact Perm.mem_supportFinset_iff.mpr hx
      right_inv τ := by
        apply Subtype.ext
        ext x
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, D]
  exact Fintype.card_congr (Equiv.derangementsCongr M.equivFin)

/-- Step 1. Sort all permutations by the set of the elements that they move. -/
lemma all (n : ℕ) : n.factorial = ∑ k ∈ range (n + 1), n.choose k * D k := by
  have h : #(univ : Finset (Perm (Fin n))) = ∑ M ∈ (univ : Finset (Fin n)).powerset, D #M := by
    rw [card_eq_sum_card_fiberwise (f := Perm.supportFinset) (t := (univ : Finset (Fin n)).powerset)
      (fun σ _ => by simp)]
    exact sum_congr rfl fun M _ => moved n M
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_powerset_apply_card] at h
  simpa using h

/-- comb.count.derangements.proof-by-differences. The last part is the remark on the table. -/
theorem derangements_formula :
    (∀ n, (D n : ℚ) = n.factorial * ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k / k.factorial) ∧
    D 0 = 1 ∧
    ∀ k, (D k : ℚ) = (Δ^[k] fun n => (n.factorial : ℚ)) 0 := by
  have a := differences (fun n => (n.factorial : ℚ)) (fun k => (D k : ℚ))
  have h : ∀ n, (n.factorial : ℚ) = ∑ k ∈ range (n + 1), n.choose k • (D k : ℚ) := by
    intro n
    simp only [nsmul_eq_mul]
    exact_mod_cast all n
  refine ⟨fun n => ?_, initial.1, (a.2 h).1⟩
  -- Step 2
  rw [a.1.mp h n, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hk, zsmul_eq_mul,
    Nat.choose_symm hk]
  have c := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at c ⊢
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← c]; ring

end Derangements

section NextNumber
open Polynomial

/-- The squares. -/
def sq : ℕ → ℤ := fun n => (n : ℤ) ^ 2

/-- The binomial coefficient `X(X-1)⋯(X-k+1)/k!` as a polynomial. -/
noncomputable def binom (k : ℕ) : ℝ[X] :=
  C (1 / (k.factorial : ℝ)) * ∏ i ∈ range k, (X - C (i : ℝ))

lemma binom_eval (k n : ℕ) : (binom k).eval (n : ℝ) = n.choose k := by
  have h : ∏ i ∈ range k, ((n : ℝ) - i) = (n.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    by_cases hk : k ≤ n
    · exact prod_congr rfl fun i hi => by
        rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
    · rw [prod_eq_zero (mem_range.mpr (by omega : n < k)) (sub_self _),
        prod_eq_zero (mem_range.mpr (by omega : n < k)) (by simp)]
  rw [binom, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [h, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

lemma binom_degree (k : ℕ) : (binom k).natDegree ≤ k := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i ∈ range k, (X - C (i : ℝ)).natDegree = ∑ _i ∈ range k, 1 :=
        sum_congr rfl fun i _ => natDegree_X_sub_C (i : ℝ)
    _ ≤ k := by simp

/-- `P = ∑_{k ≤ 4} binom k`. -/
noncomputable def P : ℝ[X] := ∑ k ∈ range 5, binom k

/-- x.comb.moves.next-number.solution. -/
theorem nextNumber :
    -- (a) the left edge `0, 1, 2, 0, 0, …`, the first formula and the sum
    ((Δ^[0] sq) 0 = 0 ∧ (Δ^[1] sq) 0 = 1 ∧ (Δ^[2] sq) 0 = 2 ∧ (∀ k, 3 ≤ k → (Δ^[k] sq) 0 = 0) ∧
      (∀ n : ℕ, (n : ℤ) ^ 2 = n.choose 1 + 2 * n.choose 2) ∧
      ∀ n : ℕ, (∑ i ∈ Icc 1 n, (i : ℚ) ^ 2 = (n + 1).choose 2 + 2 * (n + 1).choose 3) ∧
        ∑ i ∈ Icc 1 n, (i : ℚ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6) ∧
    -- (b)
    (P.natDegree ≤ 4 ∧ P.eval 0 = 1 ∧ P.eval 1 = 2 ∧ P.eval 2 = 4 ∧ P.eval 3 = 8 ∧
      P.eval 4 = 16 ∧ P.eval 5 = 31 ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ 4 → Q.eval 0 = 1 → Q.eval 1 = 2 → Q.eval 2 = 4 → Q.eval 3 = 8 →
        Q.eval 4 = 16 → Q = P) ∧
    -- (c)
    ∀ c : ℝ, ∃ Q : ℝ[X], Q = P + C (c - 31) * binom 5 ∧ Q.eval 0 = 1 ∧ Q.eval 1 = 2 ∧
      Q.eval 2 = 4 ∧ Q.eval 3 = 8 ∧ Q.eval 4 = 16 ∧ Q.eval 5 = c := by
  -- Step 1
  have d1 : Δ sq = fun n : ℕ => 2 * (n : ℤ) + 1 := by
    funext n; simp only [Δ, sq]; push_cast; ring
  have d2 : Δ^[2] sq = fun _ => 2 := by
    change Δ (Δ sq) = _
    rw [d1]; funext n; simp only [Δ]; push_cast; ring
  have d3 (k : ℕ) : Δ^[k + 3] sq = fun _ => 0 := by
    induction k with
    | zero => rw [zero_add, Function.iterate_succ_apply', d2]; funext n; simp [Δ]
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Function.iterate_succ_apply', ih]
      funext n; simp [Δ]
  let g : ℕ → ℤ := fun k => (Δ^[k] sq) 0
  have g0 : g 0 = 0 := rfl
  have g1 : g 1 = 1 := rfl
  have g2 : g 2 = 2 := by simp only [g, d2]
  have g3 (k) (hk : 3 ≤ k) : g k = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [g, d3]
  have t := differences sq g
  have hg : ∀ n, sq n = ∑ k ∈ range (n + 1), n.choose k • g k :=
    t.1.mpr fun k => (step1 sq 0 k).2
  -- only the terms with the numbers 1 and 2 are left
  have three (n : ℕ) (a : ℕ → ℕ) (ha : ∀ k, n ≤ k → a k = 0) :
      ∑ k ∈ range n, a k • g k = a 1 + 2 * a 2 := by
    have : ∑ k ∈ range n, a k • g k = ∑ k ∈ range (n + 3), a k • g k :=
      sum_subset (range_mono (by omega)) fun k _ hk => by
        rw [ha k (by simpa using hk), zero_smul]
    rw [this, add_comm n 3, sum_range_add, sum_eq_zero (s := range n) fun k _ => by
      rw [g3 _ (by omega), smul_zero]]
    simp [sum_range_succ, g0, g1, g2, mul_comm]
  have first (n : ℕ) : (n : ℤ) ^ 2 = n.choose 1 + 2 * n.choose 2 := by
    rw [← three (n + 1) (fun k => n.choose k) fun k hk => Nat.choose_eq_zero_of_lt hk]
    exact hg n
  have second (n : ℕ) : ∑ i ∈ Icc 1 n, (i : ℤ) ^ 2 = (n + 1).choose 2 + 2 * (n + 1).choose 3 := by
    rw [← three (n + 1) (fun k => (n + 1).choose (k + 1)) fun k hk =>
      Nat.choose_eq_zero_of_lt (by omega), ← (t.2 hg).2 (n + 1), sum_range_succ']
    rw [show sq 0 = 0 from rfl, add_zero, range_eq_Ico, sum_Ico_add' sq 0 n 1]
    rfl
  have binoms (n : ℕ) : ((n + 1).choose 2 : ℚ) + 2 * (n + 1).choose 3 =
      n * (n + 1) * (2 * n + 1) / 6 := by
    have a : ((n + 1).choose 2 : ℚ) = (n + 1) * n / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    have b : ((n + 1).choose 3 : ℚ) = (n + 1) * n * (n - 1) / 6 := by
      induction n with
      | zero => simp [Nat.choose]
      | succ n ih =>
        rw [Nat.choose_succ_succ' (n + 1) 2, Nat.cast_add, ih (by
          rw [Nat.cast_choose_two]; push_cast; ring), Nat.cast_choose_two]
        push_cast; ring
    rw [a, b]; ring
  -- Step 2: a whole row of Pascal's triangle
  have row (n : ℕ) : P.eval (n : ℝ) = ∑ k ∈ range 5, (n.choose k : ℝ) := by
    rw [P, eval_finsetSum]; exact sum_congr rfl fun k _ => binom_eval k n
  have low (n : ℕ) (hn : n ≤ 4) : P.eval (n : ℝ) = 2 ^ n := by
    rw [row]
    have h : ∑ k ∈ range 5, n.choose k = 2 ^ n := by
      rw [← Nat.sum_range_choose]
      exact (sum_subset (range_mono (by omega)) fun k _ hk =>
        Nat.choose_eq_zero_of_lt (by simpa using hk)).symm
    exact_mod_cast h
  have five : P.eval 5 = 31 := by
    have := row 5
    have h : ∑ k ∈ range 5, Nat.choose 5 k = 2 ^ 5 - Nat.choose 5 5 := by
      rw [← Nat.sum_range_choose, sum_range_succ _ 5]; omega
    rw [← Nat.cast_sum, h] at this
    norm_num at this
    exact this
  have p0 : P.eval 0 = 1 := by simpa using low 0 (by omega)
  have p1 : P.eval 1 = 2 := by simpa using low 1 (by omega)
  have p2 : P.eval 2 = 4 := by have := low 2 (by omega); norm_num at this; exact this
  have p3 : P.eval 3 = 8 := by have := low 3 (by omega); norm_num at this; exact this
  have p4 : P.eval 4 = 16 := by have := low 4 (by omega); norm_num at this; exact this
  have degP : P.natDegree ≤ 4 := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (binom_degree k).trans (Nat.le_of_lt_succ (mem_range.mp hk))
  refine ⟨⟨g0, g1, g2, g3, first, fun n => ?_⟩, ⟨degP, p0, p1, p2, p3, p4, five, ?_⟩, fun c => ?_⟩
  · have := congrArg (Int.cast (R := ℚ)) (second n)
    push_cast at this
    exact ⟨this, this.trans (binoms n)⟩
  · intro Q hQ q0 q1 q2 q3 q4
    refine eq_of_degree_sub_lt_of_eval_finset_eq ({0, 1, 2, 3, 4} : Finset ℝ) ?_ ?_
    · have card : #({0, 1, 2, 3, 4} : Finset ℝ) = 5 := by norm_num [card_insert_of_notMem]
      rw [card]
      exact (degree_sub_le _ _).trans_lt (max_lt
        ((degree_le_natDegree.trans (by exact_mod_cast hQ)).trans_lt (by norm_num : (4 : WithBot ℕ) < 5))
        ((degree_le_natDegree.trans (by exact_mod_cast degP)).trans_lt (by norm_num : (4 : WithBot ℕ) < 5)))
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only [p0, p1, p2, p3, p4, q0, q1, q2, q3, q4]
  · -- Step 3
    have b (n : ℕ) := binom_eval 5 n
    have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5
    norm_num [Nat.choose] at b0 b1 b2 b3 b4 b5
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [eval_add, eval_mul, eval_C, b0, b1, b2, b3, b4, b5, p0, p1, p2, p3, p4, five] <;>
      ring

end NextNumber

end Arche.Lessons.Next.N7Moves.Differences
