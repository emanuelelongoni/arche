import Arche.Lessons.Mixing.Coupling
import Arche.Lessons.Next.N12Chains.Instructions

/-!
# Shuffle by exchanging two cards

An order of the deck is a permutation `x` of `Fin n`: the card `x p` lies at the place `p`. The
two instructions of the exercise are `atPlaces` (exchange the cards at the places `i` and `j`) and
`cardTo` (exchange the card `c` with the card at the place `p`). Two decks that follow the same
instruction `(c, p)` form the coupling `matrix both`. `D x y` is the number of the places at which
the decks differ.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chains.SwapAnyTwo
open Finset MeasureTheory ProbabilityTheory
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Coupling
open Arche.Lessons.MarkovChains.Steps (paths)
open Arche.Lessons.Next.N12Chains.Instructions
open scoped ENNReal

variable {n : ℕ}

abbrev Deck (n : ℕ) := Equiv.Perm (Fin n)

/-- Exchange the cards at the places `i` and `j`. -/
def atPlaces (x : Deck n) (o : Fin n × Fin n) : Deck n := x * Equiv.swap o.1 o.2

/-- Exchange the card `c`, which lies at the place `x⁻¹ c`, with the card at the place `p`. -/
def cardTo (x : Deck n) (o : Fin n × Fin n) : Deck n := x * Equiv.swap (x⁻¹ o.1) o.2

/-- Two decks follow the same instruction. -/
def both (z : Deck n × Deck n) (o : Fin n × Fin n) : Deck n × Deck n :=
  (cardTo z.1 o, cardTo z.2 o)

/-- The places at which the decks have different cards. -/
def differing (x y : Deck n) : Finset (Fin n) := {p | x p ≠ y p}

/-- `D`, the number of these places. -/
def D (x y : Deck n) : ℕ := #(differing x y)

lemma mem_differing (x y : Deck n) (r : Fin n) : r ∈ differing x y ↔ x r ≠ y r := by
  simp [differing]

lemma at_place (x : Deck n) (c : Fin n) : x (x⁻¹ c) = c := Equiv.apply_symm_apply x c

lemma place_of (x : Deck n) (p : Fin n) : x⁻¹ (x p) = p := Equiv.symm_apply_apply x p

/-! ### Step 1 -/

/-- The place of a uniformly chosen card is a uniformly chosen place, and independent of `p`. -/
lemma same_matrix : matrix (cardTo (n := n)) = matrix (atPlaces (n := n)) := by
  funext x y
  unfold matrix
  congr 2
  refine card_equiv ((x⁻¹ : Deck n).prodCongr (Equiv.refl _)) fun o => ?_
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

/-! ### Step 2: the four cases -/

lemma cardTo_apply (x : Deck n) (o : Fin n × Fin n) (r : Fin n) :
    cardTo x o r = x (Equiv.swap (x⁻¹ o.1) o.2 r) := rfl

/-- After the step the card `c` lies at `p`. -/
lemma named (x : Deck n) (c p : Fin n) : cardTo x (c, p) p = c := by simp [cardTo_apply]

/-- `c` is settled: both decks do the same exchange of places, and `D` does not change. -/
lemma card_settled (x y : Deck n) (c p : Fin n) (h : x⁻¹ c = y⁻¹ c) :
    D (cardTo x (c, p)) (cardTo y (c, p)) = D x y := by
  refine card_equiv (Equiv.swap (x⁻¹ c) p) fun r => ?_
  simp [differing, cardTo_apply, h]

/-- `c` is not settled and `p` is: the same places are in disagreement as before. -/
lemma place_settled (x y : Deck n) (c p : Fin n) (h : x⁻¹ c ≠ y⁻¹ c) (hp : x p = y p) :
    differing (cardTo x (c, p)) (cardTo y (c, p)) = differing x y := by
  have xa : x (x⁻¹ c) = c := by simp
  have yb : y (y⁻¹ c) = c := by simp
  set a := x⁻¹ c
  set b := y⁻¹ c
  have ap : a ≠ p := by
    intro e; apply h; apply y.injective; rw [yb, e, ← hp, ← e, xa]
  have bp : b ≠ p := by
    intro e; apply h; apply x.injective; rw [xa, e, hp, ← e, yb]
  ext r
  rw [mem_differing, mem_differing]
  change x (Equiv.swap a p r) ≠ y (Equiv.swap b p r) ↔ _
  by_cases rp : r = p
  · subst rp; simp [xa, yb, hp]
  by_cases ra : r = a
  · rw [ra, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h ap, hp, xa, ← yb]
    exact iff_of_true (y.injective.ne ap.symm) (y.injective.ne h.symm)
  by_cases rb : r = b
  · rw [rb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.symm bp, ← hp, yb, ← xa]
    exact iff_of_true (x.injective.ne bp) (x.injective.ne h.symm)
  rw [Equiv.swap_apply_of_ne_of_ne ra rp, Equiv.swap_apply_of_ne_of_ne rb rp]

/-- Neither is settled: no settled place is touched, and `p` becomes settled. -/
lemma none_settled (x y : Deck n) (c p : Fin n) (h : x⁻¹ c ≠ y⁻¹ c) (hp : x p ≠ y p) :
    D (cardTo x (c, p)) (cardTo y (c, p)) < D x y := by
  have xa : x (x⁻¹ c) = c := by simp
  have yb : y (y⁻¹ c) = c := by simp
  refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨p, by simpa [differing] using hp, by
    simp [differing, named]⟩)
  intro r hr
  simp only [differing, mem_filter, mem_univ, true_and] at hr ⊢
  by_cases rp : r = p
  · rwa [rp]
  by_cases ra : r = x⁻¹ c
  · rw [ra, xa]; intro e; exact h (y.injective (by rw [yb, ← e]))
  by_cases rb : r = y⁻¹ c
  · rw [rb, yb]; intro e; exact h (x.injective (by rw [xa, e]))
  rwa [cardTo_apply, cardTo_apply, Equiv.swap_apply_of_ne_of_ne ra rp,
    Equiv.swap_apply_of_ne_of_ne rb rp] at hr

/-- `D` never increases. -/
lemma not_more (z : Deck n × Deck n) (o : Fin n × Fin n) :
    D (both z o).1 (both z o).2 ≤ D z.1 z.2 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨c, p⟩ := o
  by_cases h : x⁻¹ c = y⁻¹ c
  · exact (card_settled x y c p h).le
  by_cases hp : x p = y p
  · exact (congrArg card (place_settled x y c p h hp)).le
  · exact (none_settled x y c p h hp).le

/-- The cards that are not settled lie at the other `D` places. -/
lemma cards_unsettled (x y : Deck n) : #{c | x⁻¹ c ≠ y⁻¹ c} = D x y := by
  symm
  refine card_equiv x fun p => ?_
  rw [mem_differing, mem_filter, place_of]
  simp only [mem_univ, true_and]
  refine not_congr ⟨fun e => by rw [e, place_of], fun e => ?_⟩
  conv_rhs => rw [e]
  exact (at_place y (x p)).symm

/-- The last case has the chance `(D/n)²`. -/
lemma many_good (x y : Deck n) :
    D x y ^ 2 ≤ #{o | D (cardTo x o) (cardTo y o) < D x y} := by
  rw [sq]
  nth_rw 1 [← cards_unsettled x y]
  rw [D, ← card_product]
  refine card_le_card fun ⟨c, p⟩ h => ?_
  rw [mem_product, mem_filter, mem_differing] at h
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  exact none_settled x y c p h.1.2 h.2

/-! ### The chains -/

lemma chain (hn : 0 < n) {Q : Type} [Fintype Q] [DecidableEq Q] (f : Q → Fin n × Fin n → Q) :
    Chain (matrix f) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun x y => by unfold matrix; positivity, fun x => ?_⟩
  have := matrix_mean f x fun _ => 1
  simp only [mul_one] at this
  rw [this]
  simp
  field_simp

/-- The two decks are a coupling of the shuffle with itself. -/
lemma coupled (hn : 0 < n) : Coupled (matrix (cardTo (n := n))) (matrix both) where
  chain := chain hn _
  fst x y x' := by
    have k := matrix_mean both (x, y) fun z => if z.1 = x' then 1 else 0
    have l := matrix_mean cardTo x fun z => if z = x' then 1 else 0
    rw [Fintype.sum_prod_type] at k
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at k l
    rw [l]
    refine Eq.trans ?_ k
    rw [sum_comm]
    simp
  snd x y y' := by
    have k := matrix_mean both (x, y) fun z => if z.2 = y' then 1 else 0
    have l := matrix_mean cardTo y fun z => if z = y' then 1 else 0
    rw [Fintype.sum_prod_type] at k
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at k l
    rw [l]
    exact k

/-- Decks that agree stay in agreement. -/
lemma stay (z x' y' : Deck n) (h : x' ≠ y') : matrix both (z, z) (x', y') = 0 := by
  simp only [matrix]
  rw [filter_eq_empty_iff.2]
  · simp
  · rintro o - e
    exact h ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))

/-! ### Step 3: the mean time -/

/-- The chance that the pair of decks has the property `q` after `t` steps from `w`. -/
def after (t : ℕ) (w : Deck n × Deck n) (q : ℕ → Prop) [DecidablePred q] : ℝ :=
  ∑ z, (matrix both ^ t) w z * if q (D z.1 z.2) then 1 else 0

/-- One step from the state `z`: the chance of `D ≥ k` afterwards. As long as `D = k`, the number
`D` becomes smaller with a chance of at least `k²/n²`. -/
lemma one_step (hn : 0 < n) (k : ℕ) (z : Deck n × Deck n) :
    ∑ v, matrix both z v * (if k ≤ D v.1 v.2 then (1 : ℝ) else 0) ≤
      (if k ≤ D z.1 z.2 then 1 else 0) - (k / n : ℝ) ^ 2 * if D z.1 z.2 = k then 1 else 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have N : (Fintype.card (Fin n × Fin n) : ℝ) = n * n := by simp
  rw [matrix_mean, ← mul_sum, sum_boole, N]
  have le : #{o | k ≤ D (both z o).1 (both z o).2} +
      #{o | D (cardTo z.1 o) (cardTo z.2 o) < k} = n * n := by
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
      (fun o => D (cardTo z.1 o) (cardTo z.2 o) < k)
    simp only [not_lt, card_univ, Fintype.card_prod, Fintype.card_fin] at c
    rw [add_comm]; exact c
  have le' : (#{o | k ≤ D (both z o).1 (both z o).2} : ℝ) +
      #{o | D (cardTo z.1 o) (cardTo z.2 o) < k} = n * n := by exact_mod_cast le
  rcases lt_trichotomy (D z.1 z.2) k with h | h | h
  · rw [filter_eq_empty_iff.2 fun o _ => not_le.2 ((not_more z o).trans_lt h)]
    simp [h.ne, h.not_ge]
  · have g : ((k : ℝ)) ^ 2 ≤ #{o | D (cardTo z.1 o) (cardTo z.2 o) < k} := by
      have := many_good z.1 z.2
      rw [h] at this
      exact_mod_cast this
    simp only [h, le_refl, ite_true, mul_one]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have : (n * n : ℝ) * (1 - (k / n) ^ 2) = n * n - k ^ 2 := by field_simp
    rw [this]; linarith
  · simp only [h.le, h.ne', ite_true, ite_false, mul_zero, sub_zero]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ #{o | D (cardTo z.1 o) (cardTo z.2 o) < k} := Nat.cast_nonneg _
    linarith

lemma after_step (hn : 0 < n) (k t : ℕ) (w : Deck n × Deck n) :
    after (t + 1) w (k ≤ ·) ≤ after t w (k ≤ ·) - (k / n : ℝ) ^ 2 * after t w (· = k) := by
  have e : after (t + 1) w (k ≤ ·) = ∑ z, (matrix both ^ t) w z *
      ∑ v, matrix both z v * (if k ≤ D v.1 v.2 then (1 : ℝ) else 0) := by
    simp only [after, pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [e, after, after, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  refine (mul_le_mul_of_nonneg_left (one_step hn k z) ((powers (chain hn _) t).1 _ _)).trans_eq ?_
  ring

lemma after_nonneg (hn : 0 < n) (t : ℕ) (w : Deck n × Deck n) (q : ℕ → Prop) [DecidablePred q] :
    0 ≤ after t w q :=
  sum_nonneg fun _ _ => mul_nonneg ((powers (chain hn _) t).1 _ _) (by split_ifs <;> norm_num)

/-- `D` has the value `k` at `n²/k²` times on average at most. -/
lemma times (hn : 0 < n) {k : ℕ} (hk : 0 < k) (N : ℕ) (w : Deck n × Deck n) :
    ∑ t ∈ range N, after t w (· = k) ≤ (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have tele : (k / n : ℝ) ^ 2 * ∑ t ∈ range N, after t w (· = k) ≤
      after 0 w (k ≤ ·) - after N w (k ≤ ·) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, mul_add]; linarith [after_step hn k N w]
  have one : after 0 w (k ≤ ·) ≤ 1 := by
    simp only [after, pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true]
    split_ifs <;> norm_num
  have := after_nonneg hn N w (k ≤ ·)
  have h : (k / n : ℝ) ^ 2 * ∑ t ∈ range N, after t w (· = k) ≤ 1 := by linarith
  have e : (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = 1 / (k / n : ℝ) ^ 2 := by field_simp
  rw [e, le_div_iff₀' (by positivity)]
  exact h

/-- `D = 1` is impossible: a single card would have only one place left. -/
lemma not_one (x y : Deck n) : D x y ≠ 1 := by
  intro h
  obtain ⟨p, hp⟩ := card_eq_one.1 h
  have m (r : Fin n) : x r ≠ y r ↔ r = p := by
    have := Finset.ext_iff.1 hp r
    simpa [differing] using this
  have q := (m (y⁻¹ (x p))).not
  have ne : y⁻¹ (x p) ≠ p := fun e => (m p).2 rfl (by
    have := at_place y (x p); rw [e] at this; exact this.symm)
  have := not_not.1 (q.2 ne)
  rw [at_place] at this
  exact ne (x.injective this)

lemma D_eq_zero (x y : Deck n) : D x y = 0 ↔ x = y := by
  rw [D, card_eq_zero, differing, filter_eq_empty_iff, Equiv.ext_iff]
  simp

lemma D_le (x y : Deck n) : D x y ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The decks differ after `t` steps if and only if `D` has one of the values `2, …, n`. -/
lemma notMet_eq (t : ℕ) (w : Deck n × Deck n) :
    notMet (matrix both) t w = ∑ k ∈ Icc 2 n, after t w (· = k) := by
  rw [← differ_eq_notMet stay, differ_eq, apart, ← Fintype.sum_prod_type
    (f := fun z : Deck n × Deck n => if z.1 = z.2 then 0 else (matrix both ^ t) w (z.1, z.2))]
  simp only [after]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, sum_ite_eq]
  have h1 := not_one z.1 z.2
  have hn := D_le z.1 z.2
  have h0 := D_eq_zero z.1 z.2
  by_cases h : z.1 = z.2
  · simp [h, (D_eq_zero z.2 z.2).2 rfl]
  · have : D z.1 z.2 ∈ Icc 2 n := by
      have := h0.not.2 h
      rw [mem_Icc]; omega
    simp [h, this]

/-- The sum of the reciprocal squares, by the telescope of the prose. -/
lemma squares (hn : 2 ≤ n) : ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ 2 < 2 / 3 := by
  have tele : ∑ k ∈ Icc 2 n, (1 / ((k : ℝ) - 1 / 2) - 1 / ((k : ℝ) + 1 / 2)) =
      2 / 3 - 1 / ((n : ℝ) + 1 / 2) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have term (k : ℕ) (hk : k ∈ Icc 2 n) :
      1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1 / 2) - 1 / ((k : ℝ) + 1 / 2) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
      (by nlinarith)]
    nlinarith
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := by positivity
  linarith [sum_le_sum term]

/-- The bound for the mean time, for all partial sums. -/
def B (n : ℕ) : ℝ := (n : ℝ) ^ 2 * ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ 2

lemma B_lt (hn : 2 ≤ n) : B n < 2 / 3 * (n : ℝ) ^ 2 := by
  have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [B, mul_comm (2 / 3 : ℝ)]
  exact mul_lt_mul_of_pos_left (squares hn) this

lemma partial_mean (hn : 0 < n) (N : ℕ) (w : Deck n × Deck n) :
    ∑ t ∈ range N, notMet (matrix both) t w ≤ B n := by
  simp_rw [notMet_eq]
  rw [sum_comm, B, mul_sum]
  exact sum_le_sum fun k hk => times hn (by have := (mem_Icc.1 hk).1; omega) N w

/-! ### Step 4: the distance -/

lemma notMet_nonneg (hn : 0 < n) (t : ℕ) (w : Deck n × Deck n) :
    0 ≤ notMet (matrix both) t w := by
  rw [notMet_eq]; exact sum_nonneg fun _ _ => after_nonneg hn _ _ _

/-- `P(T > t)` does not increase with `t`. -/
lemma notMet_antitone (hn : 0 < n) (w : Deck n × Deck n) :
    Antitone fun t => notMet (matrix (both (n := n))) t w := by
  have e (t : ℕ) : notMet (matrix both) t w = after t w (1 ≤ ·) := by
    rw [← differ_eq_notMet stay, differ_eq, apart, ← Fintype.sum_prod_type
      (f := fun z : Deck n × Deck n => if z.1 = z.2 then 0 else (matrix both ^ t) w (z.1, z.2))]
    refine sum_congr rfl fun z _ => ?_
    have h0 := D_eq_zero z.1 z.2
    by_cases h : z.1 = z.2
    · simp [h, (D_eq_zero z.2 z.2).2 rfl]
    · simp [h, Nat.one_le_iff_ne_zero, h0.not.2 h]
  refine antitone_nat_of_succ_le fun t => ?_
  rw [e, e]
  have := after_step hn 1 t w
  have := mul_nonneg (sq_nonneg ((1 : ℕ) / n : ℝ)) (after_nonneg hn t w (· = 1))
  linarith

/-- `(t+1) P(T > t) ≤ E(T) < (2/3) n²`. -/
lemma late (hn : 2 ≤ n) {t : ℕ} (ht : 8 / 3 * (n : ℝ) ^ 2 ≤ t) (w : Deck n × Deck n) :
    notMet (matrix both) t w < 1 / 4 := by
  have h0 : 0 < n := by omega
  have s : ∑ _s ∈ range (t + 1), notMet (matrix both) t w ≤ B n :=
    (sum_le_sum fun s hs => notMet_antitone h0 w (by simpa [Nat.lt_succ_iff] using hs)).trans
      (partial_mean h0 (t + 1) w)
  rw [sum_const, card_range, nsmul_eq_mul] at s
  push_cast at s
  have := B_lt hn
  have n2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  by_contra! c
  nlinarith

def uniform (n : ℕ) : Deck n → ℝ := fun _ => 1 / (n.factorial : ℝ)

lemma uniform_mem : uniform n ∈ simplex (Deck n) := by
  refine ⟨fun _ => by unfold uniform; positivity, ?_⟩
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [uniform, Fintype.card_perm, this]

/-- The exchange of `i` and `j` permutes the orders, so the uniform distribution is stationary. -/
lemma stationary (hn : 0 < n) :
    Matrix.vecMul (uniform n) (matrix (cardTo (n := n))) = uniform n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [same_matrix]
  funext y
  have one (o : Fin n × Fin n) : ∑ x : Deck n, (if atPlaces x o = y then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single (y * Equiv.swap o.1 o.2)]
    · simp [atPlaces, mul_assoc]
    · intro x _ hx
      refine ite_eq_right fun e => hx ?_
      rw [← e]; simp [atPlaces, mul_assoc]
    · simp
  simp only [Matrix.vecMul, dotProduct, uniform, matrix, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [← mul_sum, ← sum_div, sum_comm]
  simp [one]
  field_simp

/-! ### The exercise -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {I : ℕ → Ω → Fin n × Fin n}

/-- The first time at which the decks agree, `∞` if there is none. -/
def T (x y : Deck n) (I : ℕ → Ω → Fin n × Fin n) (ω : Ω) : ℕ∞ :=
  first {t | track cardTo x (fun i => I i ω) t = track cardTo y (fun i => I i ω) t}

omit [MeasurableSpace Ω] in
lemma track_both (x y : Deck n) (u : ℕ → Fin n × Fin n) (t : ℕ) :
    track both (x, y) u t = (track cardTo x u t, track cardTo y u t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [track, ih]; rfl

omit [MeasurableSpace Ω] in
lemma T_event (x y : Deck n) (t : ℕ) :
    {ω | (t : ℕ∞) < T x y I ω} =
      {ω | visited both (x, y) (fun i => I i ω) t ∈ {l | ∀ z ∈ l, z.1 ≠ z.2}} := by
  ext ω
  simp only [T, Set.mem_ofPred_eq, lt_first, visited, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, track_both, Nat.lt_succ_iff, ne_eq]

/-- `P(T > t)` is the weight of the paths of the pair on which the decks do not agree. -/
lemma T_chance (h : Fair μ I) (x y : Deck n) (t : ℕ) :
    μ.real {ω | (t : ℕ∞) < T x y I ω} = notMet (matrix both) t (x, y) := by
  classical
  rw [T_event, law h, notMet]
  congr 1
  funext l
  simp [Set.indicator_apply]

/-- x.prob.mixing.swap-any-two.solution. The instructions `I 0, I 1, …` are independent and
uniform on the pairs, on any probability space. -/
theorem swap_any_two (hn : 2 ≤ n) (h : Fair μ I) :
    -- (a) the same transition matrix, and the same chance for every event about the course
    (matrix (cardTo (n := n)) = matrix atPlaces ∧
      ∀ (x : Deck n) (t : ℕ) (F : Set (List (Deck n))),
        μ.real {ω | visited cardTo x (fun i => I i ω) t ∈ F} =
          μ.real {ω | visited atPlaces x (fun i => I i ω) t ∈ F}) ∧
    -- (b)
    (∀ x y : Deck n,
      (∀ (ω : Ω) (t : ℕ), D (track cardTo x (fun i => I i ω) (t + 1))
          (track cardTo y (fun i => I i ω) (t + 1)) ≤
        D (track cardTo x (fun i => I i ω) t) (track cardTo y (fun i => I i ω) t)) ∧
      ∀ t : ℕ, ((D x y : ℝ) / n) ^ 2 ≤
        μ.real {ω | D (cardTo x (I t ω)) (cardTo y (I t ω)) < D x y}) ∧
    -- (c)
    (∀ x y : Deck n, ∫⁻ ω, (T x y I ω : ℝ≥0∞) ∂μ < ENNReal.ofReal (2 / 3 * (n : ℝ) ^ 2)) ∧
    ∀ t : ℕ, 8 / 3 * (n : ℝ) ^ 2 ≤ t → ∀ (x : Deck n) (A : Finset (Deck n)),
      |μ.real {ω | track atPlaces x (fun i => I i ω) t ∈ A} - #A / (n.factorial : ℝ)| < 1 / 4 := by
  classical
  have h0 : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  refine ⟨⟨same_matrix, fun x t F => by rw [law h, law h, same_matrix]⟩,
    fun x y => ⟨fun ω t => ?_, fun t => ?_⟩, fun x y => ?_, fun t ht x A => ?_⟩
  · exact not_more (track cardTo x _ t, track cardTo y _ t) (I t ω)
  · -- the chance of a set of instructions is its share
    have e : {ω | D (cardTo x (I t ω)) (cardTo y (I t ω)) < D x y} =
        ⋃ o ∈ ({o | D (cardTo x o) (cardTo y o) < D x y} : Finset (Fin n × Fin n)),
          {ω | I t ω = o} := by ext ω; simp
    rw [e, measureReal_biUnion_finset]
    · simp_rw [h.unif]
      rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, div_pow, mul_one_div]
      push_cast
      rw [← sq (n : ℝ)]
      gcongr
      exact_mod_cast many_good x y
    · intro o _ o' _ ne
      exact Set.disjoint_left.2 fun ω a b => ne (a.symm.trans b)
    · intro o _
      exact h.meas t (measurableSet_singleton o)
  · -- the mean is the sum of the chances `P(T > t)`
    have m : ∀ t : ℕ, MeasurableSet {ω | (t : ℕ∞) < T x y I ω} := fun t => by
      rw [T_event]; exact visited_meas h _ _ _ _
    have c (t : ℕ) : μ {ω | (t : ℕ∞) < T x y I ω} =
        ENNReal.ofReal (notMet (matrix both) t (x, y)) := by
      rw [← T_chance h, ofReal_measureReal]
    have s : ∫⁻ ω, (T x y I ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (B n) := by
      refine (mean_first _ m).trans_le ?_
      refine (tsum_congr c).trans_le ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => notMet_nonneg h0 t _]
      exact ENNReal.ofReal_le_ofReal (partial_mean h0 N _)
    exact s.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (B_lt hn))
  · -- the coupling bound
    have P := chain h0 (cardTo (n := n))
    have b := ((coupling P (coupled h0)).2 stay).2 (uniform n) uniform_mem (stationary h0) t
    have l : (univ.sup' univ_nonempty fun p : Deck n × Deck n => notMet (matrix both) t p) <
        1 / 4 := (sup'_lt_iff _).2 fun p _ => late hn ht p
    have r : μ.real {ω | track atPlaces x (fun i => I i ω) t ∈ A} =
        event ((matrix (cardTo (n := n)) ^ t) x) A := by
      have e : {ω | track atPlaces x (fun i => I i ω) t ∈ A} = ⋃ y ∈ A,
          {ω | visited atPlaces x (fun i => I i ω) t ∈ {l | l[t]? = some y}} := by
        ext ω; simp [visited]
      rw [e, measureReal_biUnion_finset]
      · refine sum_congr rfl fun y _ => ?_
        rw [law h, same_matrix, ← MarkovChains.Steps.endpoint]
        congr 1
        funext l
        simp [Set.indicator_apply]
      · intro y _ y' _ ne
        refine Set.disjoint_left.2 fun ω a b => ne ?_
        exact Option.some.inj (Eq.trans (Eq.symm a) b)
      · intro y _
        exact visited_meas h _ _ _ _
    have u : event (uniform n) A = #A / (n.factorial : ℝ) := by
      simp [event, uniform, div_eq_mul_inv]
    rw [r, ← u]
    exact (event_le_tv _ _ A).trans_lt ((row_le_d _ _ t x).trans_lt (b.trans_lt l))

end Arche.Lessons.Next.N12Chains.SwapAnyTwo
