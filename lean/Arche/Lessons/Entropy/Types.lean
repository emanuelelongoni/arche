import Mathlib
import Arche.Lessons.CodesAndInformation.Divergence
import Arche.Lessons.Entropy.Product

noncomputable section
namespace Arche.Lessons.Entropy.Types
open FiniteChance.Space CodesAndInformation.Divergence Product Finset Real
open scoped Classical Nat
variable {S : Type} [Fintype S] {n : ℕ}

/-- How often each value occurs in `x`. -/
def cnt (x : Fin n → S) (a : S) : ℕ := #(univ.filter fun i => x i = a)

/-- The table of frequencies `p_x`. -/
def freq (x : Fin n → S) (a : S) : ℝ := cnt x a / n

/-- The set `𝒫_n` of all tables. -/
def tables (S : Type) [Fintype S] (n : ℕ) : Finset (S → ℝ) :=
  univ.image (freq : (Fin n → S) → S → ℝ)

lemma cntSum (x : Fin n → S) : ∑ a, cnt x a = n := by
  have := card_eq_sum_card_fiberwise (f := x) (s := univ) (t := univ) (by simp)
  simpa [cnt] using this.symm

lemma collect {M : Type} [CommMonoid M] (f : S → M) (x : Fin n → S) :
    ∏ i, f (x i) = ∏ a, f a ^ cnt x a := by
  rw [← prod_fiberwise' univ x f]
  simp only [prod_const, cnt]

/-- prob.entropy.types.proof, step 1. -/
theorem few : #(tables S n) ≤ (n + 1) ^ Fintype.card S := by
  have sub : tables S n ⊆ (univ : Finset (S → Fin (n + 1))).image
      (fun l a => ((l a : ℕ) : ℝ) / n) := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨fun a => ⟨cnt x a, Nat.lt_succ_of_le ?_⟩, mem_univ _, rfl⟩
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq (cntSum x)
  refine (card_le_card sub).trans (card_image_le.trans_eq ?_)
  simp

/-- The number of sequences with given numbers, times the factorials, is `n!`. -/
lemma count (l : S → ℕ) (hl : ∑ a, l a = n) :
    #(univ.filter fun x : Fin n → S => cnt x = l) * ∏ a, (l a)! = n ! := by
  have expand : (∑ a, MvPolynomial.X a : MvPolynomial S ℕ) ^ n =
      ∑ x : Fin n → S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (cnt x)) 1 := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset S))
      (fun _ a => (MvPolynomial.X a : MvPolynomial S ℕ))
    simp only [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
    rw [h]
    refine sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_one, one_mul]
    exact collect MvPolynomial.X x
  have c := congrArg (fun q : MvPolynomial S ℕ => q.coeff (Finsupp.equivFunOnFinite.symm l)) expand
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype, MvPolynomial.coeff_sum,
    Finsupp.sum_fintype _ _ fun _ => rfl] at c
  simp only [Finsupp.coe_equivFunOnFinite_symm, hl, ite_true, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq, ← Finsupp.multinomial_of_support_subset (subset_univ _)] at c
  have s := Nat.multinomial_spec (univ : Finset S) l
  rw [hl] at s
  rw [← s, mul_comm]
  congr 1
  simpa [eq_comm] using c.symm

/-- Every list of numbers with the sum `n` occurs. -/
lemma realize (l : S → ℕ) (hl : ∑ a, l a = n) : ∃ x : Fin n → S, cnt x = l := by
  by_contra! h
  have c := count l hl
  rw [filter_eq_empty_iff.mpr fun x _ => h x, card_empty, zero_mul] at c
  exact n.factorial_ne_zero c.symm

/-- The probability of `x` depends only on its table. -/
lemma weight (w : Law S) (x : Fin n → S) : (prod w n).w x = ∏ a, w.w a ^ cnt x a :=
  collect w.w x

lemma probTable (w : Law S) (l : S → ℕ) :
    P (prod w n) (fun x => cnt x = l) =
      #(univ.filter fun x : Fin n → S => cnt x = l) * ∏ a, w.w a ^ l a := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, P, E]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : cnt x = l
  · simp [h, weight]
  · simp [h]

/-- `m!/l! ≥ l^(m-l)`, without quotients. -/
lemma factorials (l m : ℕ) : l ! * l ^ m ≤ m ! * l ^ l := by
  rcases le_total l m with h|h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have a : l ! * l ^ k ≤ (l + k)! :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le_succ k)).trans
        Nat.factorial_mul_pow_le_factorial
    calc l ! * l ^ (l + k) = l ! * l ^ k * l ^ l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have a := Nat.factorial_mul_descFactorial (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at a
    rw [← a, pow_add (m + k) m k]
    calc m ! * (m + k).descFactorial k * (m + k) ^ m
        ≤ m ! * (m + k) ^ k * (m + k) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
      _ = _ := by ring

/-- A table as a distribution. -/
def tableLaw (hn : 0 < n) (x : Fin n → S) : Law S where
  w := freq x
  pos a := by unfold freq; positivity
  total := by
    unfold freq
    rw [← sum_div, ← Nat.cast_sum, cntSum, div_self (by positivity)]

/-- prob.entropy.types.proof, step 2: the own table is the most likely one. -/
theorem likeliest (hn : 0 < n) (x y : Fin n → S) :
    P (prod (tableLaw hn x) n) (fun z => cnt z = cnt y) ≤
      P (prod (tableLaw hn x) n) (fun z => cnt z = cnt x) := by
  let l := cnt x
  let m := cnt y
  let A := #(univ.filter fun z : Fin n → S => cnt z = l)
  let B := #(univ.filter fun z : Fin n → S => cnt z = m)
  have ca : A * ∏ a, (l a)! = n ! := count l (cntSum x)
  have cb : B * ∏ a, (m a)! = n ! := count m (cntSum y)
  have core : B * ∏ a, l a ^ m a ≤ A * ∏ a, l a ^ l a := by
    have f : (∏ a, (l a)!) * ∏ a, l a ^ m a ≤ (∏ a, (m a)!) * ∏ a, l a ^ l a := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_le_prod fun a _ => factorials (l a) (m a)
    refine Nat.le_of_mul_le_mul_left (c := (∏ a, (l a)!) * ∏ a, (m a)!) ?_
      (Nat.mul_pos (prod_pos fun a _ => Nat.factorial_pos _)
        (prod_pos fun a _ => Nat.factorial_pos _))
    calc (∏ a, (l a)!) * (∏ a, (m a)!) * (B * ∏ a, l a ^ m a)
        = (B * ∏ a, (m a)!) * ((∏ a, (l a)!) * ∏ a, l a ^ m a) := by ring
      _ ≤ (B * ∏ a, (m a)!) * ((∏ a, (m a)!) * ∏ a, l a ^ l a) := Nat.mul_le_mul_left _ f
      _ = (A * ∏ a, (l a)!) * ((∏ a, (m a)!) * ∏ a, l a ^ l a) := by rw [ca, cb]
      _ = _ := by ring
  have pw (k : S → ℕ) (hk : ∑ a, k a = n) :
      ∏ a, (tableLaw hn x).w a ^ k a = ((∏ a, l a ^ k a : ℕ) : ℝ) / n ^ n := by
    simp only [tableLaw, freq, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hk]
    push_cast
    rfl
  rw [probTable, probTable, pw _ (cntSum x), pw _ (cntSum y), ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast core) (by positivity)

omit [Fintype S] in
lemma freqEq (hn : 0 < n) (x y : Fin n → S) : freq x = freq y ↔ cnt x = cnt y := by
  have r : (n:ℝ) ≠ 0 := by positivity
  simp [funext_iff, freq, div_left_inj₀ r]

/-- The own table has at least an average share. -/
lemma share (hn : 0 < n) (x : Fin n → S) :
    (((n:ℝ) + 1) ^ Fintype.card S)⁻¹ ≤ P (prod (tableLaw hn x) n) (fun z => cnt z = cnt x) := by
  let Q := P (prod (tableLaw hn x) n) (fun z => cnt z = cnt x)
  have total : (1:ℝ) ≤ #(tables S n) * Q := by
    rw [← nsmul_eq_mul, ← sum_const, ← const (prod (tableLaw hn x) n) 1]
    calc E (prod (tableLaw hn x) n) (fun _ => 1)
        = ∑ p ∈ tables S n, P (prod (tableLaw hn x) n) (fun z => freq z = p) := by
          simp only [P]
          rw [← sums]
          refine sum_congr rfl fun z _ => ?_
          have t : freq z ∈ tables S n := mem_image_of_mem _ (mem_univ z)
          refine congrArg (· * (prod (tableLaw hn x) n).w z) (Eq.symm ?_)
          exact (sum_eq_single (freq z) (fun p _ h => ite_eq_right h.symm)
            (fun h => absurd t h)).trans (ite_eq_left rfl)
      _ ≤ _ := sum_le_sum fun p hp => by
          obtain ⟨y, -, rfl⟩ := mem_image.mp hp
          simp only [freqEq hn]
          exact likeliest hn x y
  have card : (#(tables S n) : ℝ) ≤ ((n:ℝ) + 1) ^ Fintype.card S := by exact_mod_cast few
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact total.trans (mul_le_mul_of_nonneg_right card (probNonneg _ _))

/-- Change of the distribution from the table to `q`. -/
lemma change (q : Law S) (hq : ∀ a, 0 < q.w a) (hn : 0 < n) (x : Fin n → S) :
    ∏ a, q.w a ^ cnt x a =
      exp (-(n * D univ (freq x) q.w)) * ∏ a, (tableLaw hn x).w a ^ cnt x a := by
  have r : (0:ℝ) < n := by positivity
  rw [D, mul_sum, ← sum_neg_distrib, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rcases Nat.eq_zero_or_pos (cnt x a) with z|z
  · simp [freq, z]
  have f : 0 < freq x a := div_pos (by exact_mod_cast z) r
  have e : -(n * (freq x a * log (freq x a / q.w a))) =
      cnt x a * log (q.w a / freq x a) := by
    rw [← inv_div (q.w a), log_inv, freq]
    field_simp
  rw [e, exp_natCast_mul, exp_log (div_pos (hq a) f), ← mul_pow]
  congr 1
  exact (div_mul_cancel₀ _ f.ne').symm

/-- prob.entropy.types.proof: parts (a) and (b). -/
theorem certify (q : Law S) (hq : ∀ a, 0 < q.w a) (n : ℕ) (hn : 1 ≤ n) :
    #(tables S n) ≤ (n + 1) ^ Fintype.card S ∧
    ∀ p ∈ tables S n,
      (((n:ℝ) + 1) ^ Fintype.card S)⁻¹ * exp (-(n * D univ p q.w)) ≤
        P (prod q n) (fun x => freq x = p) ∧
      P (prod q n) (fun x => freq x = p) ≤ exp (-(n * D univ p q.w)) := by
  refine ⟨few, fun p hp => ?_⟩
  obtain ⟨x, -, rfl⟩ := mem_image.mp hp
  have e : P (prod q n) (fun z => freq z = freq x) = exp (-(n * D univ (freq x) q.w)) *
      P (prod (tableLaw hn x) n) (fun z => cnt z = cnt x) := by
    simp only [freqEq hn]
    rw [probTable, probTable, change q hq hn x]
    ring
  have one : P (prod (tableLaw hn x) n) (fun z => cnt z = cnt x) ≤ 1 :=
    (mono _ fun z => by dsimp only; split <;> norm_num).trans_eq (const _ 1)
  rw [e]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (share hn x) (exp_pos _).le
  · exact mul_le_of_le_one_right (exp_pos _).le one

end Arche.Lessons.Entropy.Types
