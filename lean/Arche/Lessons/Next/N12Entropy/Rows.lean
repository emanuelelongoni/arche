import Arche.Lessons.Next.N12Entropy.Excess
import Arche.Lessons.Entropy.Product

/-!
# One code for two worlds

A row of `n` independent tosses has the law `prod p n` of `Arche.Lessons.Entropy.Product`. Heads is
`true`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.Rows
open FiniteChance.Space FiniteChance.SourceCoding Finset Filter Excess
open Arche.Lessons.Entropy.Product (prod place)
open scoped Classical Topology
variable {S : Type} [Fintype S]

/-! ## Rows of independent tosses -/

/-- For independent tosses a sum over the places has `n` times the mean of one place. -/
lemma mean_row (p : Law S) (n : ℕ) (f : S → ℝ) :
    ∑ x, (prod p n).w x * ∑ i, f (x i) = n * ∑ a, p.w a * f a := by
  have h := sums (prod p n) univ fun (i : Fin n) x => f (x i)
  simp only [place, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [E, mul_comm] using h

/-- The entropy of the row is `n` times the entropy of one toss. -/
lemma entropy_row (p : Law S) (hp : ∀ a, 0 < p.w a) (n : ℕ) :
    entropy (prod p n) = n * entropy p := by
  rw [entropy, entropy, ← mean_row]
  refine sum_congr rfl fun x _ => ?_
  rw [← Real.logb_prod _ _ fun i _ => (one_div_pos.mpr (hp (x i))).ne']
  simp [prod]

lemma D₂_row (p q : Law S) (hp : ∀ a, 0 < p.w a) (hq : ∀ a, 0 < q.w a) (n : ℕ) :
    D₂ (prod p n).w (prod q n).w = n * D₂ p.w q.w := by
  rw [D₂, D₂, ← mean_row]
  refine sum_congr rfl fun x _ => ?_
  rw [← Real.logb_prod _ _ fun i _ => (div_pos (hp (x i)) (hq (x i))).ne', prod_div_distrib]
  rfl

lemma row_pos (p : Law S) (hp : ∀ a, 0 < p.w a) (n : ℕ) (x : Fin n → S) : 0 < (prod p n).w x :=
  show 0 < ∏ i, p.w (x i) from prod_pos fun i _ => hp (x i)

/-! ## Step 1: the mean of both -/

/-- The mean of two distributions. -/
def mean (p p' : Law S) : Law S where
  w x := (p.w x + p'.w x) / 2
  pos x := by linarith [p.pos x, p'.pos x]
  total := by rw [← sum_div, sum_add_distrib, p.total, p'.total]; norm_num

/-- Half a chance costs at most one bit. -/
lemma one_bit (p r : Law S) (hp : ∀ x, 0 < p.w x) (hr : ∀ x, p.w x / 2 ≤ r.w x) :
    D₂ p.w r.w ≤ 1 := by
  rw [D₂, ← p.total]
  refine sum_le_sum fun x _ => mul_le_of_le_one_right (p.pos x) ?_
  have r0 : 0 < r.w x := (half_pos (hp x)).trans_le (hr x)
  rw [Real.logb_le_iff_le_rpow one_lt_two (div_pos (hp x) r0), Real.rpow_one, div_le_iff₀ r0]
  linarith [hr x]

/-- Part (a), for the code of `Excess.excess` (b) that is made for the mean. -/
lemma both (p p' : Law S) (hp : ∀ x, 0 < p.w x) (hp' : ∀ x, 0 < p'.w x) (l : S → ℤ)
    (hl : Rounded (mean p p').w l) :
    ∃ k : S → ℕ, (∀ x, (k x : ℤ) = l x) ∧ (∃ w, code univ k w) ∧
      average p k < entropy p + 2 ∧ average p' k < entropy p' + 2 := by
  have hr (x) : 0 < (mean p p').w x := by
    change 0 < (p.w x + p'.w x) / 2
    linarith [hp x, hp' x]
  obtain ⟨k, e, c, -, h⟩ := (excess p hp).2.2 (mean p p') hr l hl
  obtain ⟨k', e', -, -, h'⟩ := (excess p' hp').2.2 (mean p p') hr l hl
  have : k' = k := funext fun x => by exact_mod_cast (e' x).trans (e x).symm
  subst this
  have b := one_bit p (mean p p') hp fun x => by
    change _ ≤ (p.w x + p'.w x) / 2
    linarith [hp' x]
  have b' := one_bit p' (mean p p') hp' fun x => by
    change _ ≤ (p.w x + p'.w x) / 2
    linarith [hp x]
  exact ⟨k', e, c, by linarith, by linarith⟩

/-! ## Step 2: many tosses -/

/-- A coin that shows heads with the chance `t`. -/
def coin (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : Law Bool where
  w b := if b then t else 1 - t
  pos b := by cases b <;> simp [h0.le, h1.le]
  total := by simp

lemma coin_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (b : Bool) : 0 < (coin t h0 h1).w b := by
  cases b <;> simp [coin, h0, h1]

/-- The coin with the chance `1 / 2`. -/
def fair : Law Bool := coin (1 / 2) (by norm_num) (by norm_num)
/-- The coin with the chance `9 / 10`. -/
def loaded : Law Bool := coin (9 / 10) (by norm_num) (by norm_num)

lemma fair_pos (b : Bool) : 0 < fair.w b := coin_pos _ _ _ b
lemma loaded_pos (b : Bool) : 0 < loaded.w b := coin_pos _ _ _ b

/-- What a code with the lengths `k` for rows of `n` tosses loses for each toss. -/
def loss (p : Law Bool) (n : ℕ) (k : (Fin n → Bool) → ℕ) : ℝ :=
  average (prod p n) k / n - entropy p

lemma loss_bounds (p : Law Bool) (hp : ∀ b, 0 < p.w b) {n : ℕ} (hn : 1 ≤ n)
    (k : (Fin n → Bool) → ℕ) (c : ∃ w, code univ k w)
    (h : average (prod p n) k < entropy (prod p n) + 2) :
    0 ≤ loss p n k ∧ loss p n k < 2 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨w, c⟩ := c
  obtain ⟨-, e, nn, -⟩ := (excess (prod p n) (row_pos p hp n)).2.1 k w c
  rw [← e, entropy_row p hp] at nn
  rw [entropy_row p hp] at h
  have r : loss p n k = (average (prod p n) k - n * entropy p) / n := by
    rw [loss]; field_simp
  rw [r]
  exact ⟨div_nonneg nn n0.le, (div_lt_div_iff_of_pos_right n0).mpr (by linarith)⟩

/-- Certifies `x.prob.codes.two-beliefs.solution`. (a) The code with the lengths `log₂ (1 / r)`,
rounded up, for the mean `r` of `p` and `p'`. (b) The same code for the rows of `n` tosses loses at
least nothing and less than `2 / n` bits for each toss, whichever of the two coins it is, and this
tends to zero. -/
theorem two_beliefs :
    (∀ (S : Type) [Fintype S] [Nontrivial S] (p p' : Law S), (∀ x, 0 < p.w x) → (∀ x, 0 < p'.w x) →
      ∃ k : S → ℕ, (∀ x, (k x : ℤ) = ⌈Real.logb 2 (1 / (mean p p').w x)⌉) ∧
        (∃ w, code univ k w) ∧
        average p k < entropy p + 2 ∧ average p' k < entropy p' + 2) ∧
    ∃ k : ∀ n : ℕ, (Fin n → Bool) → ℕ,
      (∀ n x, (k n x : ℤ) = ⌈Real.logb 2 (1 / (mean (prod fair n) (prod loaded n)).w x)⌉) ∧
      (∀ n, ∃ w, code univ (k n) w) ∧
      ∀ p ∈ ({fair, loaded} : Set (Law Bool)),
        (∀ n, 1 ≤ n → entropy (prod p n) = n * entropy p ∧
          0 ≤ loss p n (k n) ∧ loss p n (k n) < 2 / n) ∧
        Tendsto (fun n => loss p n (k n)) atTop (𝓝 0) := by
  refine ⟨fun S _ _ p p' hp hp' => both p p' hp hp' _ (rounded_ceil _), ?_⟩
  choose k e c h h' using fun n => both (prod fair n) (prod loaded n) (row_pos _ fair_pos n)
    (row_pos _ loaded_pos n) _ (rounded_ceil _)
  refine ⟨k, e, c, fun p hp => ?_⟩
  have pos : ∀ b, 0 < p.w b := by
    rcases hp with rfl | rfl
    · exact fair_pos
    · exact loaded_pos
  have b (n : ℕ) (hn : 1 ≤ n) := loss_bounds p pos hn (k n) (c n) (by
    rcases hp with rfl | rfl
    · exact h n
    · exact h' n)
  refine ⟨fun n hn => ⟨entropy_row p pos n, b n hn⟩, ?_⟩
  exact squeeze_zero' ((eventually_ge_atTop 1).mono fun n hn => (b n hn).1)
    ((eventually_ge_atTop 1).mono fun n hn => (b n hn).2.le) (tendsto_const_div_atTop_nhds_zero_nat 2)

end Arche.Lessons.Next.N12Entropy.Rows
