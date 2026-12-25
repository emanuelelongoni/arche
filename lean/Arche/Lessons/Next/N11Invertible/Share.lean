import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Which share of all square matrices is invertible

`share F n` is the number of invertible `n × n` matrices over the finite field `F`, divided by the
number of all `n × n` matrices over `F`.
-/

namespace Arche.Lessons.Next.N11Invertible.Share

open Matrix Finset Filter Topology

/-- The share `P_n(q)` of the invertible matrices among all `n × n` matrices over `F`. -/
noncomputable def share (F : Type*) [Field F] (n : ℕ) : ℝ :=
  (Nat.card {m : Matrix (Fin n) (Fin n) F // IsUnit m} : ℝ) / Nat.card (Matrix (Fin n) (Fin n) F)

/-! ### Step 1: the product -/

/-- The number of all matrices is `q ^ (n ^ 2)`. -/
lemma card_all (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card (Matrix (Fin n) (Fin n) F) = Nat.card F ^ n ^ 2 := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card (Fin n → Fin n → F) = _
  simp [sq, pow_mul]

/-- The invertible matrices are the elements of the group `GL n F`. -/
lemma card_invertible (F : Type*) [Field F] (n : ℕ) :
    Nat.card {m : Matrix (Fin n) (Fin n) F // IsUnit m} = Nat.card (GL (Fin n) F) :=
  (Nat.card_congr (Equiv.ofBijective
    (fun g : GL (Fin n) F => (⟨g.1, g.isUnit⟩ : {m : Matrix (Fin n) (Fin n) F // IsUnit m}))
    ⟨fun _ _ h => Units.ext (congrArg Subtype.val h), fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩)).symm

/-- Part (a), with the order of the general linear group as in the prose. -/
theorem share_eq (F : Type*) [Field F] [Finite F] (n : ℕ) :
    share F n = ∏ j ∈ Icc 1 n, (1 - ((Nat.card F : ℝ) ^ j)⁻¹) := by
  have : Fintype F := Fintype.ofFinite F
  have hq : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  have hq1 : 1 ≤ Nat.card F := Nat.card_pos
  -- The number of invertible matrices is the product of the `q ^ n - q ^ k`.
  have order : (Nat.card (GL (Fin n) F) : ℝ)
      = ∏ k ∈ range n, ((Nat.card F : ℝ) ^ n - (Nat.card F : ℝ) ^ k) := by
    rw [Matrix.card_GL_field, ← Fin.prod_univ_eq_prod_range
      (fun k => (Nat.card F : ℝ) ^ n - (Nat.card F : ℝ) ^ k), Nat.cast_prod]
    refine prod_congr rfl fun k _ => ?_
    rw [← Nat.card_eq_fintype_card, Nat.cast_sub (Nat.pow_le_pow_right hq1 k.2.le)]
    push_cast; rfl
  -- Take `q ^ n` out of each factor.
  have out : ∏ k ∈ range n, ((Nat.card F : ℝ) ^ n - (Nat.card F : ℝ) ^ k)
      = (Nat.card F : ℝ) ^ n ^ 2 * ∏ k ∈ range n, (1 - ((Nat.card F : ℝ) ^ (n - k))⁻¹) := by
    have c : (Nat.card F : ℝ) ^ n ^ 2 = ∏ _k ∈ range n, (Nat.card F : ℝ) ^ n := by
      rw [prod_const, card_range, sq, pow_mul]
    rw [c, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have e : (Nat.card F : ℝ) ^ n = (Nat.card F : ℝ) ^ k * (Nat.card F : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (mem_range.1 hk).le]
    rw [mul_sub, mul_one, e, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  -- `n - k` runs through `1, …, n`.
  have runs : ∏ k ∈ range n, (1 - ((Nat.card F : ℝ) ^ (n - k))⁻¹)
      = ∏ j ∈ Icc 1 n, (1 - ((Nat.card F : ℝ) ^ j)⁻¹) := by
    refine prod_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_ <;>
      intro k hk <;> simp only [mem_range, mem_Icc] at * <;> omega
  rw [share, card_invertible, card_all, order, out, runs, Nat.cast_pow,
    mul_div_cancel_left₀ _ (by positivity)]

/-! ### Step 2: what a product can lose -/

/-- If `0 ≤ a i ≤ 1`, then `∏ (1 - a i) ≥ 1 - ∑ a i`. -/
lemma lose {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    have ih := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨h0, h1⟩ := h m (mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => (h i (mem_insert_of_mem hi)).1
    rw [sum_insert hm, prod_insert hm]
    have := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1)
    nlinarith [mul_nonneg h0 hs]

/-! ### Step 3: the limit -/

/-- The product in terms of `x = 1/q`. -/
noncomputable def P (x : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Icc 1 n, (1 - x ^ j)

lemma P_succ (x : ℝ) (n : ℕ) : P x (n + 1) = P x n * (1 - x ^ (n + 1)) :=
  prod_Icc_succ_top (by omega) _

lemma P_two (x : ℝ) : P x 2 = (1 - x) * (1 - x ^ 2) := by
  rw [P_succ, P_succ]; simp [P]

lemma factor {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) {j : ℕ} (hj : j ≠ 0) :
    0 < x ^ j ∧ x ^ j < 1 :=
  ⟨pow_pos h0 _, pow_lt_one₀ h0.le (by linarith) hj⟩

lemma P_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (n : ℕ) : 0 < P x n :=
  prod_pos fun j hj => sub_pos.2 (factor h0 h1 (by have := (mem_Icc.1 hj).1; omega)).2

/-- Each new factor lies strictly between `0` and `1`, so the products decrease strictly. -/
lemma P_anti {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : StrictAnti (P x) :=
  strictAnti_nat_of_succ_lt fun n => by
    rw [P_succ]
    exact mul_lt_of_lt_one_right (P_pos h0 h1 n)
      (sub_lt_self _ (factor h0 h1 (Nat.succ_ne_zero n)).1)

/-- The numbers `x ^ j` with `3 ≤ j ≤ n` have a sum of at most `x ^ 3 / (1 - x)`. -/
lemma tail_sum {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Icc 3 n, x ^ j ≤ x ^ 3 / (1 - x) := by
  have hx : 0 < 1 - x := by linarith
  have h := geom_sum_Ico_le_of_lt_one (m := 3) (n := n + 1) h0.le (by linarith)
  have e : Ico 3 (n + 1) = Icc 3 n := by ext; simp only [mem_Ico, mem_Icc]; omega
  rwa [e] at h

/-- The lower bound for each product with at least three factors. -/
lemma P_lower {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) {n : ℕ} (hn : 3 ≤ n) :
    1 - x - x ^ 2 + x ^ 5 ≤ P x n := by
  have hx : 0 < 1 - x := by linarith
  have split : P x n = P x 2 * ∏ j ∈ Icc 3 n, (1 - x ^ j) := by
    have e : Icc 1 n = Icc 1 2 ∪ Icc 3 n := by ext; simp only [mem_union, mem_Icc]; omega
    have d : Disjoint (Icc 1 2) (Icc 3 n) := by
      rw [disjoint_left]; intro j; simp only [mem_Icc]; omega
    rw [P, e, prod_union d]; rfl
  have low : 1 - x ^ 3 / (1 - x) ≤ ∏ j ∈ Icc 3 n, (1 - x ^ j) :=
    le_trans (by linarith [tail_sum h0 h1 n]) (lose _ _ fun j hj =>
      have := factor h0 h1 (j := j) (by have := (mem_Icc.1 hj).1; omega)
      ⟨this.1.le, this.2.le⟩)
  calc 1 - x - x ^ 2 + x ^ 5 = (1 - x) * (1 - x ^ 2) * (1 - x ^ 3 / (1 - x)) := by
        field_simp; ring
    _ ≤ P x n := by
        rw [split, P_two]
        refine mul_le_mul_of_nonneg_left low (mul_nonneg hx.le ?_)
        nlinarith

/-- The products have a limit between the two bounds. -/
lemma P_limit {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    ∃ L, Tendsto (P x) atTop (𝓝 L) ∧ 1 - x - x ^ 2 < L ∧ L < (1 - x) * (1 - x ^ 2) := by
  have anti := P_anti h0 h1
  have bdd : BddBelow (Set.range (P x)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (P_pos h0 h1 n).le⟩
  refine ⟨_, tendsto_atTop_ciInf anti.antitone bdd, ?_, ?_⟩
  · have : 1 - x - x ^ 2 + x ^ 5 ≤ ⨅ n, P x n :=
      ge_of_tendsto (tendsto_atTop_ciInf anti.antitone bdd)
        (eventually_atTop.2 ⟨3, fun n hn => P_lower h0 h1 hn⟩)
    linarith [pow_pos h0 5]
  · calc ⨅ n, P x n ≤ P x 3 := ciInf_le bdd 3
      _ < P x 2 := anti (by norm_num)
      _ = _ := P_two x

/-- Certifies `grp.invertible.share.proof`. For a finite field `F` with `q` elements:
(a) the product formula for `n ≥ 1`; (b) the shares decrease strictly and have a limit strictly
between the two bounds; and for `q = 2` the bounds are `1/4` and `3/8`, and every share is more than
`1/4`. -/
theorem invertibleShare (F : Type*) [Field F] [Finite F] (q : ℕ) (hq : Nat.card F = q) :
    (∀ n, 1 ≤ n → share F n = ∏ j ∈ Icc 1 n, (1 - ((q : ℝ) ^ j)⁻¹)) ∧
    (∀ m n, 1 ≤ m → m < n → share F n < share F m) ∧
    (∃ L : ℝ, Tendsto (share F) atTop (𝓝 L) ∧
      1 - 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 < L ∧ L < (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2)) ∧
    (q = 2 → 1 - 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 = 1 / 4 ∧
      (1 - 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ 2) = 3 / 8 ∧ ∀ n, 1 ≤ n → 1 / 4 < share F n) := by
  subst hq
  have two : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)
  have h0 : (0 : ℝ) < (Nat.card F : ℝ)⁻¹ := by positivity
  have h1 : (Nat.card F : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) two
  have eq : share F = P (Nat.card F : ℝ)⁻¹ := by
    funext n; rw [share_eq, P]; simp only [inv_pow]
  have anti : StrictAnti (share F) := eq ▸ P_anti h0 h1
  obtain ⟨L, lim, low, up⟩ := P_limit h0 h1
  rw [← eq] at lim
  refine ⟨fun n _ => share_eq F n, fun m n _ h => anti h,
    ⟨L, lim, by simpa only [one_div, inv_pow] using low, by simpa only [one_div, inv_pow] using up⟩,
    fun h => ?_⟩
  rw [h] at low ⊢
  refine ⟨by norm_num, by norm_num, fun n _ => ?_⟩
  have := anti.antitone.le_of_tendsto lim n
  norm_num at low
  linarith

end Arche.Lessons.Next.N11Invertible.Share
