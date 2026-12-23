import Arche.Lessons.CodesAndInformation.Divergence

/-! Auxiliary lemmas for the files Projection, SanovConvex and Gibbs: relative entropy on a finite
set, the frequencies of a sequence, and the method of types (number and probability of the types,
the two bounds of Sanov). They certify no atom. -/

namespace Arche.Lessons.LargeDeviations.Types
open Finset Real Filter Topology MeasureTheory ProbabilityTheory
open scoped Nat
noncomputable section
-- Mathlib is replacing the set `stdSimplex ℝ S` by a structure; the set is what is needed here.
set_option linter.deprecated false
set_option linter.unusedSectionVars false
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The sum of `p a * log (p a / q a)`; summands with `p a = 0` vanish. -/
abbrev kl (p q : S → ℝ) : ℝ := CodesAndInformation.Divergence.D univ p q

/-- The relative entropy with the value `∞` if `p a > 0 = r a` for some `a`. -/
def D (p r : S → ℝ) : EReal :=
  open Classical in if ∃ a, 0 < p a ∧ r a = 0 then ⊤ else (kl p r : EReal)

omit [DecidableEq S] in
theorem D_eq {p r : S → ℝ} (h : ∀ a, 0 < p a → r a ≠ 0) : D p r = (kl p r : EReal) := by
  rw [D, if_neg]
  rintro ⟨a, h1, h2⟩
  exact h a h1 h2

omit [DecidableEq S] in
theorem D_eq_of_pos {p q : S → ℝ} (h : ∀ a, 0 < q a) : D p q = (kl p q : EReal) :=
  D_eq fun a _ => (h a).ne'

omit [DecidableEq S] in
/-- `D(p‖q) = ∑ φ(p a) - ∑ p a ln q a` with `φ x = x ln x`. -/
theorem kl_eq {q : S → ℝ} (hq : ∀ a, 0 < q a) (p : S → ℝ) :
    kl p q = ∑ a, p a * log (p a) - ∑ a, p a * log (q a) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a = 0
  · simp [h]
  rw [log_div h (hq a).ne']; ring

omit [DecidableEq S] in
theorem continuous_kl {q : S → ℝ} (hq : ∀ a, 0 < q a) : Continuous fun p : S → ℝ => kl p q := by
  simp_rw [kl_eq hq]
  exact (continuous_finsetSum _ fun a _ => continuous_mul_log.comp (continuous_apply a)).sub
    (continuous_finsetSum _ fun a _ => (continuous_apply a).mul_const _)

/-! ### Sequences and their frequencies -/

/-- The number of places at which `x` has the value `a`. -/
def count {n : ℕ} (x : Fin n → S) (a : S) : ℕ := ∑ i, if x i = a then 1 else 0

/-- The observed frequencies. -/
def freq {n : ℕ} (x : Fin n → S) (a : S) : ℝ := (count x a : ℝ) / n

/-- The probability of the sequence `x`. -/
def weight (q : S → ℝ) {n : ℕ} (x : Fin n → S) : ℝ := ∏ i, q (x i)

/-- The probability of a set of sequences. -/
def Pr (q : S → ℝ) (n : ℕ) (E : (Fin n → S) → Prop) : ℝ :=
  open Classical in ∑ x, if E x then weight q x else 0

/-- The number of sequences of length `n` with the table `l`. -/
def T (n : ℕ) (l : S → ℕ) : ℕ := ∑ x : Fin n → S, if count x = l then 1 else 0

omit [Fintype S] in
theorem count_le {n : ℕ} (x : Fin n → S) (a : S) : count x a ≤ n := by
  refine (sum_le_sum fun i _ => (by split_ifs <;> simp : _ ≤ 1)).trans (by simp)

theorem sum_count {n : ℕ} (x : Fin n → S) : ∑ a, count x a = n := by
  unfold count
  rw [sum_comm]
  simp

theorem weight_eq (q : S → ℝ) {n : ℕ} (x : Fin n → S) : weight q x = ∏ a, q a ^ count x a := by
  simp_rw [count, ← prod_pow_eq_pow_sum, weight]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => ?_
  simp [pow_ite]

theorem freq_mem {n : ℕ} (hn : n ≠ 0) (x : Fin n → S) : freq x ∈ stdSimplex ℝ S := by
  refine ⟨fun a => by unfold freq; positivity, ?_⟩
  simp only [freq]
  rw [← sum_div, ← Nat.cast_sum, sum_count, div_self (by exact_mod_cast hn)]

omit [Fintype S] in
theorem freq_eq_iff {n : ℕ} (hn : n ≠ 0) (x y : Fin n → S) : freq x = freq y ↔ count x = count y := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [funext_iff, freq, div_left_inj' this, Nat.cast_inj]

omit [DecidableEq S] in
theorem weight_nonneg {q : S → ℝ} (hq : ∀ a, 0 ≤ q a) {n : ℕ} (x : Fin n → S) : 0 ≤ weight q x :=
  prod_nonneg fun _ _ => hq _

theorem Pr_nonneg {q : S → ℝ} (hq : ∀ a, 0 ≤ q a) (n : ℕ) (E : (Fin n → S) → Prop) :
    0 ≤ Pr q n E := by
  refine sum_nonneg fun x _ => ?_
  split_ifs
  exacts [weight_nonneg hq x, le_rfl]

theorem Pr_mono {q : S → ℝ} (hq : ∀ a, 0 ≤ q a) {n : ℕ} {E F : (Fin n → S) → Prop}
    (h : ∀ x, E x → F x) : Pr q n E ≤ Pr q n F := by
  refine sum_le_sum fun x _ => ?_
  by_cases e : E x
  · simp [e, h x e]
  · simp only [e, if_false]
    split_ifs
    exacts [weight_nonneg hq x, le_rfl]

omit [DecidableEq S] in
theorem sum_weight {q : S → ℝ} (hq : ∑ a, q a = 1) (n : ℕ) :
    ∑ x : Fin n → S, weight q x = 1 := by
  have := Fintype.sum_pow q n
  rw [hq, one_pow] at this
  exact this.symm

theorem Pr_le_one {q : S → ℝ} (hq : q ∈ stdSimplex ℝ S) (n : ℕ) (E : (Fin n → S) → Prop) :
    Pr q n E ≤ 1 := by
  rw [← sum_weight hq.2 n]
  refine sum_le_sum fun x _ => ?_
  split_ifs
  exacts [le_rfl, weight_nonneg hq.1 x]

/-- The probability of a set is the sum over the possible tables. -/
theorem Pr_eq_sum (q : S → ℝ) (n : ℕ) (E : (Fin n → S) → Prop) :
    Pr q n E = ∑ c : S → Fin (n + 1), Pr q n fun x => E x ∧ count x = fun a => (c a : ℕ) := by
  classical
  unfold Pr
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun a => (⟨count x a, Nat.lt_succ_of_le (count_le x a)⟩ : Fin (n + 1)))]
  · simp
  · intro c _ hc
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hc (funext fun a => Fin.ext (congrFun h a).symm)
  · simp

/-! ### The number of sequences with a given table -/

omit [Fintype S] in
theorem count_cons {n : ℕ} (b : S) (y : Fin n → S) (a : S) :
    count (Fin.cons b y : Fin (n + 1) → S) a = (if b = a then 1 else 0) + count y a := by
  unfold count
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- There are `n! / ∏ l a !` sequences with the table `l`. -/
theorem T_mul (n : ℕ) (l : S → ℕ) (hl : ∑ a, l a = n) : T n l * ∏ a, (l a)! = n ! := by
  induction n generalizing l with
  | zero =>
    have h0 : l = 0 := funext fun a => (sum_eq_zero_iff.mp hl) a (mem_univ a)
    subst h0
    have : ∀ x : Fin 0 → S, count x = 0 := fun x => funext fun a => by simp [count]
    simp [T, this]
  | succ n ih =>
    have e : T (n + 1) l =
        ∑ b, ∑ y : Fin n → S, if count (Fin.cons b y : Fin (n + 1) → S) = l then 1 else 0 := by
      rw [T, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm
    have key (b : S) : (∑ y : Fin n → S, if count (Fin.cons b y : Fin (n + 1) → S) = l then 1
        else 0) * ∏ a, (l a)! = l b * n ! := by
      by_cases hb : l b = 0
      · rw [hb, zero_mul, sum_eq_zero, zero_mul]
        intro y _
        rw [if_neg]
        intro h
        have := congrFun h b
        rw [count_cons, hb, if_pos rfl] at this
        omega
      let m := Function.update l b (l b - 1)
      have hm : ∀ y : Fin n → S, count (Fin.cons b y : Fin (n + 1) → S) = l ↔ count y = m := by
        intro y
        simp only [funext_iff, count_cons]
        refine forall_congr' fun a => ?_
        by_cases h : b = a
        · subst h; simp only [if_true, m, Function.update_self]; omega
        · simp [h, m, Function.update_of_ne (Ne.symm h)]
      have h1 : ∏ a, (l a)! = l b * ∏ a, (m a)! := by
        rw [← mul_prod_erase univ _ (mem_univ b), ← mul_prod_erase univ (fun a => (m a)!)
          (mem_univ b), ← mul_assoc]
        congr 1
        · simp only [m, Function.update_self]; exact (Nat.mul_factorial_pred hb).symm
        · refine prod_congr rfl fun a ha => ?_
          simp [m, Function.update_of_ne (ne_of_mem_erase ha)]
      have h2 : ∑ a, m a = n := by
        have h3 := add_sum_erase univ l (mem_univ b)
        rw [← add_sum_erase univ m (mem_univ b), sum_congr rfl fun a ha =>
          (Function.update_of_ne (ne_of_mem_erase ha) _ _ : m a = l a)]
        simp only [m, Function.update_self]
        change l b - 1 + ∑ x ∈ univ.erase b, l x = n
        omega
      simp_rw [hm, h1]
      rw [mul_left_comm]
      congr 1
      exact ih m h2
    rw [e, sum_mul, sum_congr rfl fun b _ => key b, ← sum_mul, hl, Nat.factorial_succ]

theorem T_pos {n : ℕ} {l : S → ℕ} (hl : ∑ a, l a = n) : 0 < T n l :=
  Nat.pos_of_ne_zero fun h => n.factorial_ne_zero (by rw [← T_mul n l hl, h, zero_mul])

theorem exists_count {n : ℕ} {l : S → ℕ} (hl : ∑ a, l a = n) : ∃ x : Fin n → S, count x = l := by
  by_contra h
  push Not at h
  exact (T_pos hl).ne' (sum_eq_zero fun x _ => if_neg (h x))

theorem Pr_count (q : S → ℝ) (n : ℕ) (l : S → ℕ) :
    Pr q n (fun x => count x = l) = T n l * ∏ a, q a ^ l a := by
  unfold Pr T
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [weight_eq, h, one_mul]
  · rw [zero_mul]

/-! ### The probability of a type -/

/-- With independent entries of the law `freq x₀` the table of `x₀` is the most likely one. -/
theorem own_table {n : ℕ} (hn : n ≠ 0) (x₀ : Fin n → S) (m : S → ℕ) (hm : ∑ a, m a = n) :
    Pr (freq x₀) n (fun x => count x = m) ≤ Pr (freq x₀) n (fun x => count x = count x₀) := by
  have hn' : (0 : ℝ) < n := by positivity
  set l := count x₀ with hl
  have L := T_mul n l (sum_count x₀)
  have M := T_mul n m hm
  rw [Pr_count, Pr_count]
  have hL : (0 : ℝ) < ∏ a, ((l a)! : ℝ) := prod_pos fun a _ => by positivity
  have hM : (0 : ℝ) < ∏ a, ((m a)! : ℝ) := prod_pos fun a _ => by positivity
  have L' : (T n l : ℝ) = n ! / ∏ a, ((l a)! : ℝ) := by
    rw [eq_div_iff hL.ne']; exact_mod_cast L
  have M' : (T n m : ℝ) = n ! / ∏ a, ((m a)! : ℝ) := by
    rw [eq_div_iff hM.ne']; exact_mod_cast M
  rw [L', M', div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hM hL, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have pw (k : S → ℕ) (hk : ∑ a, k a = n) :
      ∏ a, freq x₀ a ^ k a = (∏ a, (l a : ℝ) ^ k a) / (n : ℝ) ^ n := by
    simp_rw [freq, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hk, ← hl]
  rw [pw m hm, pw l (sum_count x₀), div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
  -- `l ^ m * l! ≤ l ^ l * m!`, for `m ≥ l` and for `m < l`
  have : l a ^ m a * (l a)! ≤ l a ^ l a * (m a)! := by
    rcases le_total (l a) (m a) with h | h
    · calc l a ^ m a * (l a)! = l a ^ l a * ((l a)! * l a ^ (m a - l a)) := by
            have e : l a ^ m a = l a ^ l a * l a ^ (m a - l a) := by
              rw [← pow_add, Nat.add_sub_cancel' h]
            rw [e, mul_assoc, mul_comm ((l a)!)]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.factorial_mul_pow_sub_le_factorial h)
    · calc l a ^ m a * (l a)! ≤ l a ^ m a * ((m a)! * l a ^ (l a - m a)) :=
            Nat.mul_le_mul_left _ (by
              rw [← Nat.factorial_mul_descFactorial (Nat.sub_le (l a) (m a)), Nat.sub_sub_self h]
              exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
        _ = l a ^ l a * (m a)! := by
            have e : l a ^ l a = l a ^ m a * l a ^ (l a - m a) := by
              rw [← pow_add, Nat.add_sub_cancel' h]
            rw [e, mul_assoc, mul_comm ((m a)!)]
  exact_mod_cast this

/-- `P(X = x) = exp(-n D(p‖q)) P(Y = x)` for `x` with the table `p`, where `Y` has the law `p`. -/
theorem weight_change {q : S → ℝ} (hq : ∀ a, 0 < q a) {n : ℕ} (hn : n ≠ 0) (x : Fin n → S) :
    weight q x = exp (-(n * kl (freq x) q)) * weight (freq x) x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : -(n * kl (freq x) q) = ∑ a, -(count x a * log (freq x a / q a)) := by
    rw [kl, CodesAndInformation.Divergence.D, mul_sum, sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc]
    congr 1
    unfold freq; field_simp
  rw [this, exp_sum, weight_eq, weight_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : count x a = 0
  · simp [h]
  have hf : 0 < freq x a := by unfold freq; positivity
  rw [← mul_neg, ← log_inv, exp_nat_mul, exp_log (by have := hq a; positivity), ← mul_pow]
  congr 1
  field_simp

theorem Pr_type_change {q : S → ℝ} (hq : ∀ a, 0 < q a) {n : ℕ} (hn : n ≠ 0) (x₀ : Fin n → S) :
    Pr q n (fun x => count x = count x₀) = exp (-(n * kl (freq x₀) q)) *
      Pr (freq x₀) n (fun x => count x = count x₀) := by
  unfold Pr
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [weight_change hq hn x, (freq_eq_iff hn x x₀).mpr h]
  · rw [mul_zero]

/-- The upper bound for one type. -/
theorem type_le {q : S → ℝ} (hq : ∀ a, 0 < q a) {n : ℕ} (hn : n ≠ 0) (x₀ : Fin n → S) :
    Pr q n (fun x => count x = count x₀) ≤ exp (-(n * kl (freq x₀) q)) := by
  rw [Pr_type_change hq hn]
  exact mul_le_of_le_one_right (exp_pos _).le (Pr_le_one (freq_mem hn x₀) _ _)

/-- The lower bound for one type. -/
theorem le_type {q : S → ℝ} (hq : ∀ a, 0 < q a) {n : ℕ} (hn : n ≠ 0) (x₀ : Fin n → S) :
    ((n + 1 : ℝ) ^ Fintype.card S)⁻¹ * exp (-(n * kl (freq x₀) q)) ≤
      Pr q n (fun x => count x = count x₀) := by
  rw [Pr_type_change hq hn, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card S *
      Pr (freq x₀) n (fun x => count x = count x₀) := by
    have h := Pr_eq_sum (freq x₀) n fun _ => True
    have h0 : Pr (freq x₀) n (fun _ => True) = 1 := by
      simp only [Pr, if_true]; exact sum_weight (freq_mem hn x₀).2 n
    rw [h0] at h
    refine h.le.trans ?_
    refine (sum_le_card_nsmul _ _ (Pr (freq x₀) n (fun x => count x = count x₀))
      fun c _ => ?_).trans (by rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl)
    simp only [true_and]
    by_cases hc : ∑ a, (c a : ℕ) = n
    · exact own_table hn x₀ _ hc
    · refine le_trans (le_of_eq ?_) (Pr_nonneg (freq_mem hn x₀).1 _ _)
      refine sum_eq_zero fun x _ => if_neg fun hx => hc ?_
      have := sum_count x
      rwa [hx] at this
  rwa [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]

/-! ### The two bounds of Sanov -/

theorem sanov_upper {q : S → ℝ} (hq : ∀ a, 0 < q a) {n : ℕ} (hn : n ≠ 0) (G : Set (S → ℝ)) (d : ℝ)
    (hd : ∀ p ∈ G, p ∈ stdSimplex ℝ S → d ≤ kl p q) :
    Pr q n (fun x => freq x ∈ G) ≤ (n + 1 : ℝ) ^ Fintype.card S * exp (-(n * d)) := by
  rw [Pr_eq_sum]
  refine (sum_le_card_nsmul _ _ (exp (-(n * d))) fun c _ => ?_).trans (by simp)
  by_cases h : ∃ x₀ : Fin n → S, freq x₀ ∈ G ∧ count x₀ = fun a => (c a : ℕ)
  · obtain ⟨x₀, h1, h2⟩ := h
    rw [← h2]
    refine ((Pr_mono (fun a => (hq a).le) fun x hx => hx.2).trans (type_le hq hn x₀)).trans ?_
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (hd _ h1 (freq_mem hn x₀)) (Nat.cast_nonneg n)))
  · push Not at h
    refine le_trans (le_of_eq ?_) (exp_pos _).le
    exact sum_eq_zero fun x _ => if_neg fun hx => h x hx.1 hx.2

/-- Every distribution is a limit of possible tables. -/
theorem exists_freq {p : S → ℝ} (hp : p ∈ stdSimplex ℝ S) (n : ℕ) (hn : n ≠ 0) :
    ∃ x : Fin n → S, ∀ a, |freq x a - p a| ≤ Fintype.card S / n := by
  have hn' : (0 : ℝ) < n := by positivity
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hp.2
  obtain ⟨a₀⟩ := hS
  let f : S → ℕ := fun a => ⌊n * p a⌋₊
  have f1 (a) : (f a : ℝ) ≤ n * p a := Nat.floor_le (mul_nonneg hn'.le (hp.1 a))
  have f2 (a) : n * p a < f a + 1 := Nat.lt_floor_add_one _
  have s1 : (∑ a, (f a : ℝ)) ≤ n := by
    calc _ ≤ ∑ a, n * p a := sum_le_sum fun a _ => f1 a
      _ = n := by rw [← mul_sum, hp.2, mul_one]
  have s2 : (n : ℝ) ≤ ∑ a, (f a : ℝ) + Fintype.card S := by
    calc (n : ℝ) = ∑ a, n * p a := by rw [← mul_sum, hp.2, mul_one]
      _ ≤ ∑ a, ((f a : ℝ) + 1) := sum_le_sum fun a _ => (f2 a).le
      _ = _ := by simp [sum_add_distrib]
  have s1' : ∑ a, f a ≤ n := by exact_mod_cast s1
  let r := n - ∑ a, f a
  have hr : (r : ℝ) = n - ∑ a, (f a : ℝ) := by simp only [r]; push_cast [Nat.cast_sub s1']; rfl
  obtain ⟨x, hx⟩ := exists_count (n := n) (l := fun a => f a + if a = a₀ then r else 0) (by
    rw [sum_add_distrib]; simp only [sum_ite_eq', mem_univ, if_true, r]; omega)
  have hc : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  refine ⟨x, fun a => ?_⟩
  have : freq x a - p a = ((f a + if a = a₀ then (r : ℝ) else 0) - n * p a) / n := by
    simp only [freq, hx]; push_cast; field_simp
  rw [this, abs_div, abs_of_pos hn']
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hn'.le
  have h0 : (0 : ℝ) ≤ if a = a₀ then (r : ℝ) else 0 := by positivity
  have h1 : (if a = a₀ then (r : ℝ) else 0) ≤ Fintype.card S := by
    split_ifs <;> linarith
  constructor <;> linarith [f1 a, f2 a]

theorem tendsto_log_div (s : ℕ) : Tendsto (fun n : ℕ => s * log (n + 1) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact this
  have h2 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat (a := (1 : ℝ))
  have h3 := (h1.mul h2).const_mul (s : ℝ)
  simp only [zero_mul, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- The lower bound of Sanov at an interior point, without logarithms. -/
theorem sanov_lower {q : S → ℝ} (hq : ∀ a, 0 < q a) (Γ : Set (stdSimplex ℝ S))
    (p : stdSimplex ℝ S) (hp : p ∈ interior Γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, exp (-(n * (kl p.1 q + η))) ≤
      Pr q n fun x => freq x ∈ Subtype.val '' Γ := by
  choose x hx using fun n : ℕ => exists_freq p.2 (n + 1) n.succ_ne_zero
  let P : ℕ → stdSimplex ℝ S := fun n => ⟨freq (x n), freq_mem n.succ_ne_zero _⟩
  have lim : Tendsto P atTop (𝓝 p) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro a
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).trans_le (hx n a)) ?_
    exact ((tendsto_const_div_atTop_nhds_zero_nat (Fintype.card S : ℝ)).comp (tendsto_add_atTop_nat 1))
  have e1 : ∀ᶠ n in atTop, P n ∈ Γ := lim.eventually (mem_interior_iff_mem_nhds.mp hp)
  have e2 : ∀ᶠ n in atTop, kl (P n).1 q < kl p.1 q + η / 2 :=
    (((continuous_kl hq).comp continuous_subtype_val).continuousAt.tendsto.comp lim).eventually
      (gt_mem_nhds (by simp only [Function.comp]; linarith))
  have e3 := (tendsto_add_atTop_nat 1).eventually
    ((tendsto_log_div (Fintype.card S)).eventually (gt_mem_nhds (half_pos hη)))
  have key : ∀ᶠ n : ℕ in atTop, exp (-((n + 1 : ℕ) * (kl p.1 q + η))) ≤
      Pr q (n + 1) fun x => freq x ∈ Subtype.val '' Γ := by
    filter_upwards [e1, e2, e3] with n h1 h2 h3
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    calc _ ≤ (((n + 1 : ℕ) + 1 : ℝ) ^ Fintype.card S)⁻¹ *
          exp (-((n + 1 : ℕ) * kl (freq (x n)) q)) := by
          rw [← exp_log (show (0 : ℝ) < (((n + 1 : ℕ) + 1 : ℝ) ^ Fintype.card S)⁻¹ by positivity),
            ← exp_add, exp_le_exp, log_inv, log_pow]
          rw [div_lt_iff₀ hn] at h3
          have := mul_le_mul_of_nonneg_left h2.le hn.le
          simp only [P] at this
          nlinarith
      _ ≤ _ := le_type hq n.succ_ne_zero (x n)
      _ ≤ _ := Pr_mono (fun a => (hq a).le) fun y hy =>
          ⟨P n, h1, ((freq_eq_iff n.succ_ne_zero y (x n)).mpr hy).symm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp key
  refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hN m (by omega)

/-! ### Independent observations on a probability space -/

/-- The observed frequencies of the first `n` observations. -/
def emp {Ω : Type*} (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (a : S) : ℝ :=
  (#{i ∈ range n | X i ω = a} : ℝ) / n

omit [Fintype S] in
theorem emp_eq {Ω : Type*} (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    emp X n ω = freq fun i : Fin n => X i ω := by
  funext a
  rw [emp, freq, count, card_filter, Fin.sum_univ_eq_sum_range fun i => if X i ω = a then 1 else 0]

theorem measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace S] [MeasurableSingletonClass S] {X : ℕ → Ω → S} {q : S → ℝ}
    (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i a, μ.real (X i ⁻¹' {a}) = q a) (n : ℕ) (E : (Fin n → S) → Prop) :
    μ.real {ω | E fun i => X i ω} = Pr q n E := by
  classical
  have hY : Measurable fun ω => fun i : Fin n => X i ω := Measurable.of_eval fun i => hX i
  have h1 : {ω | E fun i => X i ω} =
      ⋃ x ∈ (univ.filter E : Finset (Fin n → S)), (fun ω => fun i : Fin n => X i ω) ⁻¹' {x} := by
    ext ω; simp
  rw [h1, measureReal_biUnion_finset (fun x _ y _ h => Disjoint.preimage _ (by simpa using h))
    fun x _ => hY (measurableSet_singleton x), Pr, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  swap
  · rfl
  have ind' : iIndepFun (fun i : Fin n => X i) μ := ind.precomp Fin.val_injective
  have h2 : (fun ω => fun i : Fin n => X i ω) ⁻¹' {x} = ⋂ i ∈ (univ : Finset (Fin n)),
      X i ⁻¹' {x i} := by
    ext ω; simp [funext_iff]
  rw [h2, Measure.real, ind'.measure_inter_preimage_eq_mul univ
    (sets := fun i => {x i}) fun i _ => measurableSet_singleton _, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => law i (x i)

end
end Arche.Lessons.LargeDeviations.Types
