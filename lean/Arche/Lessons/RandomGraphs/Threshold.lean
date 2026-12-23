import Mathlib
import Arche.Lessons.RandomGraphs.Independence

/-! Every increasing property has a threshold (Bollobás and Thomason). -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Threshold
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Independence

variable {V : Type} [Fintype V] {A : SimpleGraph V → Prop}

/-- In `G(n,1)` every pair is an edge. -/
lemma complete (hA : ∀ G H, G ≤ H → A G → A H) (h : ∃ G, A G) : prob 1 A = 1 := by
  refine le_antisymm (prob_le_one zero_le_one le_rfl _) ?_
  have c := contains (V := V) 1 (univ.filter fun e => ¬ e.IsDiag) (by simp)
  rw [one_pow] at c
  refine c.symm.trans_le (prob_mono zero_le_one le_rfl fun G hG => ?_)
  obtain ⟨K, hK⟩ := h
  exact hA K G (fun u v e => hG s(u, v) (by simpa using e.ne)) hK

/-- In `G(n,0)` no pair is an edge. -/
lemma empty (hA : ∀ G H, G ≤ H → A G → A H) (h : ∃ G, ¬ A G) : prob 0 A = 0 := by
  have c := avoids (V := V) 0 (univ.filter fun e => ¬ e.IsDiag) (by simp)
  rw [sub_zero, one_pow] at c
  have d := prob_mono (V := V) le_rfl zero_le_one
    (A := fun G => ∀ e ∈ univ.filter fun e : Sym2 V => ¬ e.IsDiag, e ∉ G.edgeSet)
    (B := fun G => ¬ A G) fun G hG a => by
      obtain ⟨K, hK⟩ := h
      exact hK (hA G K (fun u v e => (hG s(u, v) (by simpa using e.ne) e).elim) a)
  rw [c, prob_not] at d
  exact le_antisymm (by linarith) (prob_nonneg le_rfl zero_le_one _)

/-- Step 1, part (a): more edges help an increasing property. -/
lemma increasing (hA : ∀ G H, G ≤ H → A G → A H) {p q : ℝ} (h0 : 0 ≤ p) (h : p ≤ q)
    (h1 : q ≤ 1) : prob p A ≤ prob q A := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hp : 0 < 1 - p := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = 1 - (1 - q) / (1 - p) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr, sub_nonneg, div_le_one hp]; linarith
    have r1 : r ≤ 1 := by rw [hr, sub_le_self_iff]; exact div_nonneg (by linarith) hp.le
    have e : q = 1 - (1 - p) * (1 - r) := by rw [hr]; field_simp; ring
    unfold prob
    rw [e, ← mean_union]
    refine mean_mono h0 (by linarith) fun G => ?_
    rw [← mean_const (V := V) r (ind (A G))]
    exact mean_mono r0 r1 fun H => ind_mono (hA G _ le_sup_left)
  · by_cases ex : ∃ G, A G
    · rw [complete hA ex]; exact prob_le_one h0 h _
    · have : A = fun _ => False := by funext G; simpa using fun a => ex ⟨G, a⟩
      simp [this, prob, mean]

/-- The union of `m` independent copies has the property if one of them has it. -/
lemma copies (hA : ∀ G H, G ≤ H → A G → A H) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    prob (1 - (1 - p) ^ m) (fun G => ¬ A G) ≤ prob p (fun G => ¬ A G) ^ m := by
  induction m with
  | zero => simpa using prob_le_one (V := V) le_rfl zero_le_one _
  | succ m ih =>
    have a0 : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
    have a1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc prob (1 - (1 - p) ^ (m + 1)) (fun G => ¬ A G)
        = mean (1 - (1 - p) ^ m) (fun G => mean p fun H => ind (¬ A (G ⊔ H))) := by
          rw [mean_union _ _ fun G => ind (¬ A G), prob]; congr 1; ring
      _ ≤ mean (1 - (1 - p) ^ m) (fun G => prob p (fun H => ¬ A H) * ind (¬ A G)) := by
          refine mean_mono (by linarith) (by linarith) fun G => ?_
          rw [mul_comm, prob, ← mean_smul]
          refine mean_mono h0 h1 fun H => ?_
          rw [← ind_and]
          exact ind_mono fun h => ⟨fun a => h (hA _ _ le_sup_left a),
            fun a => h (hA _ _ le_sup_right a)⟩
      _ = prob p (fun H => ¬ A H) * prob (1 - (1 - p) ^ m) (fun G => ¬ A G) := mean_smul _ _ _
      _ ≤ _ := by
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_right ih (prob_nonneg h0 h1 _)

/-- Step 2. -/
lemma multiple (hA : ∀ G H, G ≤ H → A G → A H) {p : ℝ} (h0 : 0 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (h : m * p ≤ 1) : prob (m * p) (fun G => ¬ A G) ≤ prob p (fun G => ¬ A G) ^ m := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : p ≤ 1 := by nlinarith
  refine le_trans ?_ (copies hA h0 h1 m)
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) m
  rw [← sub_eq_add_neg] at b
  have a1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [prob_not, prob_not]
  linarith [increasing hA (by linarith : 0 ≤ 1 - (1 - p) ^ m) (by linarith : _ ≤ m * p) h]

/-- The expectation is a polynomial in `p`. -/
lemma continuous_mean (f : SimpleGraph V → ℝ) : Continuous fun p => mean p f := by
  unfold mean weight; fun_prop

/-- Some `p` gives the probability one half. -/
lemma half (hA : ∀ G H, G ≤ H → A G → A H) (h : (∃ G, A G) ∧ ∃ G, ¬ A G) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ prob q A = 1 / 2 := by
  have := intermediate_value_Icc zero_le_one
    (continuous_mean fun G => ind (A G)).continuousOn
  obtain ⟨q, hq, e⟩ := this (show (1 / 2 : ℝ) ∈ Set.Icc (prob 0 A) (prob 1 A) by
    rw [empty hA h.2, complete hA h.1]; norm_num)
  exact ⟨q, hq.1, hq.2, e⟩

/-- Step 3: a probability at which the property holds in half of the cases is a threshold. -/
lemma isThreshold {A : Property} (inc : Increasing A) (non : Nontrivial A) {q : ℕ → ℝ}
    (hq : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 ∧ prob (q n) (A n) = 1 / 2) : IsThreshold A q := by
  have pos : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [hq, non] with n h k
    refine h.1.lt_of_ne fun e => ?_
    rw [← e, empty (inc n) k.2] at h
    norm_num at h
  intro p hp
  constructor
  · intro lim
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / 2 by norm_num)
      (show max 0 (1 - ε) < 1 by simp [hε])
    have m1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun e => by subst e; norm_num at hm
    have m0 : (0:ℝ) < m := by exact_mod_cast m1
    have ev : ∀ᶠ n in atTop, p n / q n < 1 / m := lim.eventually_lt_const (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((ev.and hq).and pos)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨l, h0, h1, hh⟩, h2⟩ := hN n hn.le
    rw [div_lt_div_iff₀ h2 m0, one_mul, mul_comm] at l
    have a := increasing (inc n) (mul_nonneg m0.le (hp n).1) l.le h1
    have b := multiple (inc n) (hp n).1 m1 (l.le.trans h1)
    rw [prob_not, prob_not] at b
    have c := prob_nonneg (hp n).1 (hp n).2 (A n)
    rw [Real.dist_0_eq_abs, abs_of_nonneg c]
    by_contra! g
    have d := pow_le_pow_left₀ (sub_nonneg.mpr (prob_le_one (hp n).1 (hp n).2 (A n)))
      ((by linarith : _ ≤ 1 - ε).trans (le_max_right 0 _)) m
    linarith
  · intro lim
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((lim.eventually_ge_atTop ((m + 1 : ℕ) : ℝ)).and hq).and
      pos)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨l, h0, h1, hh⟩, h2⟩ := hN n hn.le
    rw [le_div_iff₀ h2] at l
    have a := increasing (inc n) (mul_nonneg (Nat.cast_nonneg _) h0) l (hp n).2
    have b := multiple (inc n) h0 (Nat.le_add_left 1 m) (l.trans (hp n).2)
    rw [prob_not, prob_not, hh, pow_succ] at b
    have c := prob_le_one (hp n).1 (hp n).2 (A n)
    rw [_root_.dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]
    have : (0:ℝ) ≤ (1 / 2) ^ m := by positivity
    rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at b
    linarith

/-- prob.graphs.threshold.proof. Part (a), and part (b): a sequence of probabilities with the value
one half exists for all large `n`, and every such sequence is a threshold. -/
theorem threshold (A : Property) (inc : Increasing A) :
    (∀ n p q, 0 ≤ p → p ≤ q → q ≤ 1 → prob p (A n) ≤ prob q (A n)) ∧
    (Nontrivial A →
      (∃ q : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 ∧ prob (q n) (A n) = 1 / 2) ∧
        IsThreshold A q) ∧
      ∀ q : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 ∧ prob (q n) (A n) = 1 / 2) →
        IsThreshold A q) := by
  refine ⟨fun n p q h0 h h1 => increasing (inc n) h0 h h1, fun non =>
    ⟨?_, fun q hq => isThreshold inc non hq⟩⟩
  have ex : ∀ n, ∃ q : ℝ, ((∃ G, A n G) ∧ ∃ G, ¬ A n G) →
      0 ≤ q ∧ q ≤ 1 ∧ prob q (A n) = 1 / 2 := fun n => by
    by_cases h : (∃ G, A n G) ∧ ∃ G, ¬ A n G
    · obtain ⟨q, hq⟩ := half (inc n) h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun g => (h g).elim⟩
  choose q hq using ex
  have ev : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 ∧ prob (q n) (A n) = 1 / 2 :=
    non.mono fun n h => hq n h
  exact ⟨q, ev, isThreshold inc non ev⟩

end Arche.Lessons.RandomGraphs.Threshold
