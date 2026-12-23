import Mathlib
import Arche.Lessons.RandomGraphs.Shared
import Arche.Lessons.FiniteChance.Deviations

/-! Auxiliary for `Giant`: independent trials, one for each step `t < m` and each vertex `w`, with the
probability `p`. The trials of the step `t` are given by the set `ω t` of the vertices with success. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Trials
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared

variable {V : Type} [Fintype V]

/-- The probability that the trials of one step succeed exactly for the vertices in `M`. -/
def rowWeight (p : ℝ) (M : Finset V) : ℝ := (∏ _v ∈ M, p) * ∏ _v ∈ univ \ M, (1 - p)

/-- The expectation of a product of functions of the single trials of one step. -/
lemma row_prod (p : ℝ) (h : V → Prop → ℝ) :
    ∑ M : Finset V, rowWeight p M * ∏ v, h v (v ∈ M) =
      ∏ v, (p * h v True + (1 - p) * h v False) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun M _ => ?_
  have a : ∏ v ∈ univ \ M, h v (v ∈ M) = ∏ v ∈ univ \ M, h v False :=
    prod_congr rfl fun v hv => by rw [eq_false (Finset.mem_sdiff.mp hv).2]
  have b : ∏ v ∈ M, h v (v ∈ M) = ∏ v ∈ M, h v True :=
    prod_congr rfl fun v hv => by rw [eq_true hv]
  rw [prod_mul_distrib, prod_mul_distrib, rowWeight, ← prod_sdiff (subset_univ M), a, b]
  ring

lemma row_total (p : ℝ) : ∑ M : Finset V, rowWeight p M = 1 := by
  simpa using row_prod (V := V) p fun _ _ => 1

lemma rowWeight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (M : Finset V) : 0 ≤ rowWeight p M :=
  mul_nonneg (prod_nonneg fun _ _ => h0) (prod_nonneg fun _ _ => sub_nonneg.mpr h1)

/-- The generating function of the number of successes in one step. -/
lemma row_pow (p x : ℝ) :
    ∑ M : Finset V, rowWeight p M * x ^ #M = (1 - p + p * x) ^ Fintype.card V := by
  have h := row_prod (V := V) p fun _ a => if a then x else 1
  have e : ∀ M : Finset V, (∏ v, if v ∈ M then x else 1) = x ^ #M := fun M => by
    rw [prod_ite_mem, univ_inter, prod_const]
  simp only [prod_const, ite_true, ite_false, mul_one, card_univ] at h
  rw [add_comm, ← h]
  refine sum_congr rfl fun M _ => ?_
  rw [← e M]
  congr 1
  exact prod_congr rfl fun v _ => by congr

/-- No vertex of `D` succeeds in one step with the probability `(1 - p) ^ |D|`. -/
lemma row_avoid (p : ℝ) (D : Finset V) :
    ∑ M : Finset V, rowWeight p M * ind (Disjoint D M) = (1 - p) ^ #D := by
  have h := row_prod (V := V) p fun v a => ind (v ∈ D → ¬ a)
  have e : ∀ M : Finset V, (∏ v, ind (v ∈ D → ¬ v ∈ M)) = ind (Disjoint D M) := fun M => by
    rw [ind_forall]; congr 1; rw [Finset.disjoint_left]
  simp_rw [e] at h
  rw [h]
  have r : ∀ v, p * ind (v ∈ D → ¬ True) + (1 - p) * ind (v ∈ D → ¬ False) =
      if v ∈ D then 1 - p else 1 := fun v => by by_cases hv : v ∈ D <;> simp [hv]
  simp_rw [r]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The successes among the vertices of `U`. -/
lemma row_inter (p : ℝ) (U : Finset V) (φ : Finset V → ℝ) :
    ∑ M : Finset V, rowWeight p M * φ (M ∩ U) =
      ∑ N ∈ U.powerset, p ^ #N * (1 - p) ^ (#U - #N) * φ N := by
  have one : ∀ N ∈ U.powerset, ∑ M : Finset V, rowWeight p M * ind (M ∩ U = N) =
      p ^ #N * (1 - p) ^ (#U - #N) := by
    intro N hN
    have hN := mem_powerset.mp hN
    have h := row_prod (V := V) p fun v a => ind (v ∈ U → (a ↔ v ∈ N))
    have e : ∀ M : Finset V, (∏ v, ind (v ∈ U → (v ∈ M ↔ v ∈ N))) = ind (M ∩ U = N) := fun M => by
      rw [ind_forall]; congr 1
      rw [eq_iff_iff, Finset.ext_iff]
      refine forall_congr' fun v => ?_
      rw [mem_inter]
      have := @hN v
      tauto
    simp_rw [e] at h
    rw [h]
    have r : ∀ v, p * ind (v ∈ U → (True ↔ v ∈ N)) + (1 - p) * ind (v ∈ U → (False ↔ v ∈ N)) =
        (if v ∈ N then p else 1) * if v ∈ U \ N then 1 - p else 1 := fun v => by
      by_cases a : v ∈ U <;> by_cases b : v ∈ N
      · simp [a, b]
      · simp [a, b]
      · exact (a (hN b)).elim
      · simp [a, b]
    simp_rw [r]
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const,
      prod_const, card_sdiff_of_subset hN]
  symm
  rw [sum_congr rfl fun N hN => by rw [← one N hN, sum_mul], sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_eq_single_of_mem (M ∩ U) (mem_powerset.mpr inter_subset_right)]
  · rw [ind_pos rfl, mul_one]
  · intro N _ ne; rw [ind_neg ne.symm, mul_zero, zero_mul]

/-! ### Several steps -/

/-- The results of the trials in `m` steps. -/
abbrev Rows (V : Type) (m : ℕ) := Fin m → Finset V

lemma rows_prod (p : ℝ) {m : ℕ} (h : Fin m → Finset V → ℝ) :
    ∑ ω : Rows V m, (∏ t, rowWeight p (ω t)) * ∏ t, h t (ω t) =
      ∏ t, ∑ M, rowWeight p M * h t M := by
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib]

variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

/-- The probability space of the trials. -/
def law (V : Type) [Fintype V] (m : ℕ) : Space.Law (Rows V m) where
  w ω := ∏ t, rowWeight p (ω t)
  pos ω := prod_nonneg fun t _ => rowWeight_nonneg h0 h1 _
  total := by simpa [row_total] using rows_prod (V := V) p (m := m) fun _ _ => 1

lemma E_prod {m : ℕ} (h : Fin m → Finset V → ℝ) :
    Space.E (law h0 h1 V m) (fun ω => ∏ t, h t (ω t)) = ∏ t, ∑ M, rowWeight p M * h t M := by
  rw [← rows_prod]; exact sum_congr rfl fun ω _ => mul_comm _ _

/-- Do the first step, and then the others. -/
lemma E_succ {m : ℕ} (F : Rows V (m + 1) → ℝ) : Space.E (law h0 h1 V (m + 1)) F =
    ∑ M, rowWeight p M * Space.E (law h0 h1 V m) fun ω => F (Fin.cons M ω) := by
  unfold Space.E
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Finset V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv_apply, law, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma P_eq {Ω : Type} [Fintype Ω] (q : Space.Law Ω) (A : Ω → Prop) :
    Space.P q A = Space.E q fun x => ind (A x) := rfl

/-- The union bound. -/
lemma P_exists_le {Ω : Type} [Fintype Ω] (q : Space.Law Ω) {κ : Type} (s : Finset κ)
    (A : κ → Ω → Prop) : Space.P q (fun x => ∃ k ∈ s, A k x) ≤ ∑ k ∈ s, Space.P q (A k) := by
  simp only [P_eq]
  rw [← Space.sums]
  refine Space.mono q fun x => ?_
  have pos : ∀ k ∈ s, 0 ≤ ind (A k x) := fun k _ => ind_nonneg _
  by_cases h : ∃ k ∈ s, A k x
  · obtain ⟨k, hk, a⟩ := h
    rw [ind_pos ⟨k, hk, a⟩, ← ind_pos a]
    exact single_le_sum pos hk
  · rw [ind_neg h]; exact sum_nonneg pos

lemma P_not {Ω : Type} [Fintype Ω] (q : Space.Law Ω) (A : Ω → Prop) :
    Space.P q (fun x => ¬ A x) = 1 - Space.P q A := by
  have h := Space.linear q 1 (-1) (fun _ => 1) fun x => ind (A x)
  rw [Space.const] at h
  rw [P_eq, P_eq]
  simp only [ind_not]
  convert h using 2
  · funext x; ring
  · ring

/-! ### The number of the vertices with a success -/

/-- The vertices with a success in the first `t` steps. In the prose they are those with `T_w ≤ t`,
where `T_w` is the first step in which the trial with `w` succeeds. -/
def hit {m : ℕ} (ω : Rows V m) (t : ℕ) : Finset V := univ.filter fun w => ∃ s : Fin m, s < t ∧ w ∈ ω s

/-- The vertices of `D` have no success in the first `t` steps: `P(T_w > t for all w in D)`. In
particular the `T_w` are independent with `P(T_w > t) = (1 - p) ^ t`. -/
lemma P_late {m t : ℕ} (ht : t ≤ m) (D : Finset V) :
    Space.E (law h0 h1 V m) (fun ω => ind (Disjoint D (hit ω t))) = ((1 - p) ^ #D) ^ t := by
  have e : ∀ ω : Rows V m, ind (Disjoint D (hit ω t)) =
      ∏ s : Fin m, ind ((s : ℕ) < t → Disjoint D (ω s)) := by
    intro ω
    rw [ind_forall]
    congr 1
    simp only [hit, Finset.disjoint_left, mem_filter, mem_univ, true_and, not_exists, not_and,
      eq_iff_iff]
    exact ⟨fun h s hs v hv => h hv s hs, fun h v hv s hs => h s hs hv⟩
  simp_rw [e]
  rw [E_prod h0 h1 fun s M => ind ((s : ℕ) < t → Disjoint D M)]
  have r : ∀ s : Fin m, (∑ M, rowWeight p M * ind ((s : ℕ) < t → Disjoint D M)) =
      if (s : ℕ) < t then (1 - p) ^ #D else 1 := by
    intro s
    by_cases hs : (s : ℕ) < t
    · simp only [hs, forall_const, ite_true]; exact row_avoid p D
    · simp only [hs, false_imp_iff, ind_true, mul_one, ite_false]; exact row_total p
  rw [prod_congr rfl fun s _ => r s, Fin.prod_univ_eq_prod_range (fun s => if s < t then
    (1 - p) ^ #D else 1) m, ← prod_filter, prod_const]
  congr 1
  rw [show (range m).filter (· < t) = range t by ext s; simp; omega, card_range]

/-- `N_t` is a sum of independent variables with the values `0` and `1`: it is rarely far below its
expectation, by Chebyshev's inequality. -/
lemma P_few {m t : ℕ} (ht : t ≤ m) {a : ℝ} (ha : 0 < a) :
    Space.P (law h0 h1 V m) (fun ω => (#(hit ω t) : ℝ) ≤
      Fintype.card V * (1 - (1 - p) ^ t) - a) ≤ Fintype.card V / a ^ 2 := by
  set n := Fintype.card V with hn
  set q := (1 - p) ^ t with hq
  have q0 : 0 ≤ q := pow_nonneg (by linarith) t
  have q1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  let W (ω : Rows V m) : ℝ := ∑ w, ind (Disjoint {w} (hit ω t))
  have W_eq : ∀ ω, (#(hit ω t) : ℝ) = n - W ω := by
    intro ω
    have : W ω = #(hit ω t)ᶜ := by
      simp only [W, disjoint_singleton_left, ind]
      rw [sum_boole]
      congr 2; ext w; simp
    rw [this, card_compl, Nat.cast_sub (card_le_univ _)]; ring
  have EW : Space.E (law h0 h1 V m) W = n * q := by
    rw [Space.sums, sum_congr rfl fun w _ => P_late h0 h1 ht {w}]
    simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul, ← hn, ← hq]
  have EW2 : Space.E (law h0 h1 V m) (fun ω => W ω ^ 2) ≤ (n * q) ^ 2 + n := by
    have s : ∀ ω, W ω ^ 2 = ∑ v, ∑ w, ind (Disjoint {v, w} (hit ω t)) := by
      intro ω
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      rw [← ind_and]; congr 1
      simp only [disjoint_singleton_left, disjoint_insert_left]
    simp_rw [s, Space.sums, P_late h0 h1 ht]
    have r : ∀ v w : V, ((1 - p) ^ #({v, w} : Finset V)) ^ t ≤ q ^ 2 + if v = w then 1 else 0 := by
      intro v w
      by_cases h : v = w
      · subst h
        simp only [pair_eq_singleton, card_singleton, pow_one, ite_true]
        have := sq_nonneg q
        change q ≤ _; linarith
      · rw [Finset.card_pair h, ite_eq_right h, add_zero, ← pow_mul, mul_comm, pow_mul]
    refine (sum_le_sum fun v _ => sum_le_sum fun w _ => r v w).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, card_univ, sum_ite_eq, mem_univ, ite_true, nsmul_eq_mul,
      mul_one, ← hn]
    ring
  have var : Space.variance (law h0 h1 V m) W ≤ n := by
    rw [Space.varIdentity, EW]; linarith
  have c := Deviations.chebyshev (law h0 h1 V m) W ha
  refine (Space.eventMono _ fun ω hω => ?_).trans (c.trans (by gcongr))
  rw [EW]
  rw [W_eq] at hω
  exact le_trans (by linarith) (le_abs_self _)

end Arche.Lessons.RandomGraphs.Trials
