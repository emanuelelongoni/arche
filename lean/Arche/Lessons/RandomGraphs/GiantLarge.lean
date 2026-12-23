import Mathlib
import Arche.Lessons.RandomGraphs.Transfer
import Arche.Lessons.RandomGraphs.GiantEquation

/-! Auxiliary for `Giant`, Steps 2 and 3: for `c > 1` there is a component with at least
`(β - 2 η) n` vertices with high probability. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.GiantLarge
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Trials Arche.Lessons.RandomGraphs.Exploration
open Arche.Lessons.RandomGraphs.Transfer Arche.Lessons.RandomGraphs.GiantEquation

variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
lemma hit_mono {m : ℕ} (ω : Rows V m) {s t : ℕ} (h : s ≤ t) : hit ω s ⊆ hit ω t := by
  intro w hw
  obtain ⟨-, r, hr, m⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _, r, hr.trans_le h, m⟩

/-- There is an active vertex before each of the `m` steps that begin with the step `s`. -/
def During (s m : ℕ) (t : ℕ) (σ : State V) : Prop := s ≤ t → t < s + m → σ.1.Nonempty

/-- Step 2. If `N_t > t` for all these `t`, there is always an active vertex. The exploration starts
without an active vertex, and `N_t` is the number of the vertices with `T_w ≤ t`. -/
lemma during {n s m : ℕ} (ω : Rows V n) (h : ∀ t, s ≤ t → t < s + m → t < #(hit ω t)) :
    Holds (During s m) (fun t _ => rows ω t) (∅, univ) n := by
  intro t _ hs hm
  refine active_of_hit (disjoint_empty_left _) (by simp) (rows ω) t (hit ω t) (fun v hv => ?_)
    (h t hs hm)
  obtain ⟨-, r, hr, mem⟩ := mem_filter.mp hv
  exact ⟨r, hr, by rw [rows, dite_eq_left r.2]; exact mem⟩

/-- During this time only one component is explored. -/
lemma prob_component {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n s m : ℕ} (hn : s + m ≤ n) (hm : 0 < m) :
    trial (V := V) h0 h1 (During s m) (∅, univ) n ≤ prob p (fun G : SimpleGraph V => ∃ v, m ≤ size G v) := by
  rw [← transfer h0 h1]
  exact prob_mono h0 h1 fun G hG => one_component G (σ := (∅, univ)) rfl
    (fun t hs ht => hG t (by omega) hs ht) hm

/-- The finite set of the points `x = i / M`: if the counts at these points are not far below their
expectations, then `N_t > t` for all `t` between `η n` and `(β - η) n`. -/
lemma fine {c δ η β : ℝ} (hc : 0 < c) (hβ : β < 1) (hη : 0 < η) (hδ : 0 < δ)
    (hg : ∀ x, η ≤ x → x ≤ β - η → δ ≤ g c x) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (fineM : c / M ≤ δ / 4) (finen : c / n ≤ δ / 4) (N : ℕ → ℕ) (mono : Monotone N)
    (h : ∀ i ∈ range (M + 1), n * (1 - (1 - c / n) ^ (i * n / M)) - δ / 4 * n < N (i * n / M))
    (cn : c / n ≤ 1) (t : ℕ) (h1 : η * n ≤ t) (h2 : t ≤ (β - η) * n) : t < N t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have tn : t ≤ n := by
    have : (t : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set i := t * M / n with hi
  have iM : i ∈ range (M + 1) := by
    rw [mem_range, hi, Nat.lt_succ_iff]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right M tn)
  set r := i * n / M with hr
  have rt : r ≤ t := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm M t]
    exact Nat.div_mul_le_self _ _
  -- the point `r / n` is near to `t / n`
  have near : (t : ℝ) - n / M - 1 ≤ r := by
    have a : (t * M : ℝ) < (i + 1) * n := by
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (t * M / n)) hn
    have b : (i * n : ℝ) < (r + 1) * M := by
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (i * n / M)) hM
    have : (t : ℝ) * M - n - M < r * M := by linarith
    have : (t - n / M - 1 : ℝ) * M < r * M := by
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ M0.ne']; linarith
    exact (lt_of_mul_lt_mul_right this M0.le).le
  have e1 : (1 - c / n) ^ r ≤ Real.exp (-(c * (r / n))) := by
    have : 1 - c / n ≤ Real.exp (-(c / n)) := by
      have := Real.add_one_le_exp (-(c / n)); linarith
    refine (pow_le_pow_left₀ (by linarith) this r).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have e2 : Real.exp (-(c * (r / n))) ≤ Real.exp (-(c * (t / n))) + δ / 2 := by
    -- the derivative of `exp (-c x)` is between `-c` and `0` for `x ≥ 0`
    set u := c * (r / n) with hu
    set w := c * (t / n) with hw
    have u0 : 0 ≤ u := by positivity
    have d : w - u ≤ δ / 2 := by
      have : w - u = c / n * (t - r) := by rw [hu, hw]; ring
      rw [this]
      calc c / n * (t - r) ≤ c / n * (n / M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = c / M + c / n := by field_simp
        _ ≤ δ / 2 := by linarith
    have q : Real.exp (-w) ≥ Real.exp (-u) * (1 - (w - u)) := by
      have : Real.exp (-w) = Real.exp (-u) * Real.exp (-(w - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(w - u))])
        (Real.exp_pos _).le
    have one : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : Real.exp (-u) * (w - u) ≤ δ / 2 := by
      rcases le_total 0 (w - u) with p | p
      · exact (mul_le_of_le_one_left p one).trans d
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le p).trans (by linarith)
    linarith
  have gt := hg (t / n) (by rwa [le_div_iff₀ n0]) (by rwa [div_le_iff₀ n0])
  have hN := h i iM
  have key : (t : ℝ) < N r := by
    refine lt_trans ?_ hN
    have a : t / n + δ / 2 ≤ 1 - (1 - c / n) ^ r := by unfold g at gt; linarith
    have b := mul_le_mul_of_nonneg_left a n0.le
    rw [mul_add, mul_div_cancel₀ _ n0.ne'] at b
    have : 0 < δ * n := by positivity
    linarith
  exact (show t < N r by exact_mod_cast key).trans_le (mono rt)

/-- The union bound for the finite set, with Chebyshev's inequality for each point. -/
lemma prob_fine {c δ η β : ℝ} (hc : 0 < c) (hβ : β < 1) (hη : 0 < η) (hδ : 0 < δ)
    (hg : ∀ x, η ≤ x → x ≤ β - η → δ ≤ g c x) {n M s m : ℕ} (hV : Fintype.card V = n)
    (hM : 0 < M) (fineM : c / M ≤ δ / 4) (finen : c / n ≤ δ / 4) (h0 : 0 ≤ c / n) (h1 : c / n ≤ 1)
    (hs : η * n ≤ s) (hsm : (s + m : ℝ) ≤ (β - η) * n + 1) :
    1 - (M + 1) * (16 / (δ ^ 2 * n)) ≤
      trial (V := V) h0 h1 (During s m) (∅, univ) n := by
  have hn : 0 < n := hV ▸ Fintype.card_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let bad (i : ℕ) (ω : Rows V n) : Prop :=
    (#(hit ω (i * n / M)) : ℝ) ≤ n * (1 - (1 - c / n) ^ (i * n / M)) - δ / 4 * n
  have each : ∀ i ∈ range (M + 1), Space.P (Trials.law h0 h1 V n) (bad i) ≤ 16 / (δ ^ 2 * n) := by
    intro i hi
    have le : i * n / M ≤ n := Nat.div_le_of_le_mul
      (Nat.mul_le_mul_right n (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    have := P_few (V := V) h0 h1 le (show 0 < δ / 4 * n by positivity)
    rw [hV] at this
    refine this.trans_eq ?_
    field_simp; norm_num
  have u := (P_exists_le (Trials.law h0 h1 V n) (range (M + 1)) bad).trans (sum_le_sum each)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at u
  have c := P_not (Trials.law h0 h1 V n) fun ω => ∃ i ∈ range (M + 1), bad i ω
  have le : Space.P (Trials.law h0 h1 V n) (fun ω => ¬ ∃ i ∈ range (M + 1), bad i ω) ≤
      trial (V := V) h0 h1 (During s m) (∅, univ) n := by
    refine Space.eventMono _ fun ω hω => during ω fun t h2 h3 => ?_
    push Not at hω
    refine fine hc hβ hη hδ hg hn hM fineM finen (fun t => #(hit ω t))
      (fun _ _ h => card_le_card (hit_mono ω h)) (fun i hi => not_le.mp (hω i hi)) h1 t ?_ ?_
    · exact hs.trans (by exact_mod_cast h2)
    · have : (t + 1 : ℝ) ≤ s + m := by exact_mod_cast h3
      linarith
  linarith

/-- Step 3. For `0 < η < β / 2` there is with high probability a component with at least
`(β - 2 η) n` vertices. The window of steps is a little larger than in the prose, so that it contains
enough integers. -/
theorem large {c β η : ℝ} (hc : 1 < c) (hβ : 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β)))
    (hη : 0 < η) (h2 : 2 * η < β) :
    Tendsto (fun n : ℕ => prob (c / n) fun G : SimpleGraph (Fin n) =>
      ∃ v, (β - 2 * η) * n ≤ size G v) atTop (𝓝 1) := by
  have c0 : 0 < c := by linarith
  have e : g c β = 0 := by unfold g; linarith [hβ.2.2]
  obtain ⟨δ, hδ, hg⟩ := least c0 e (half_pos hη) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * c / δ)
  have M0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast M0
  have fineM : c / M ≤ δ / 4 := by
    rw [div_lt_iff₀ hδ] at hM
    rw [div_le_iff₀ M0]; linarith
  have lim : Tendsto (fun n : ℕ => 1 - (M + 1) * (16 / (δ ^ 2 * n))) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (16 / δ ^ 2)).const_mul (M + 1 : ℝ)
    have := this.const_sub 1
    rw [mul_zero, sub_zero] at this
    refine this.congr fun n => ?_
    rw [div_div]
  have cn := tendsto_const_div_atTop_nhds_zero_nat c
  have nn := (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [cn.eventually_le_const (show 0 < δ / 4 by positivity),
      cn.eventually_le_const one_pos, eventually_ge_atTop 1,
      nn.eventually_ge_atTop (4 / η)] with n finen h1 hn big
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h0 : 0 ≤ c / n := by positivity
    rw [div_le_iff₀ hη] at big
    have s1 := Nat.le_ceil (η / 2 * n)
    have s2 := Nat.ceil_lt_add_one (show 0 ≤ η / 2 * n by positivity)
    have pos : 0 < (β - 2 * η) * n := mul_pos (by linarith) n0
    have m1 := Nat.le_ceil ((β - 2 * η) * n)
    have m2 := Nat.ceil_lt_add_one pos.le
    set s := ⌈η / 2 * n⌉₊
    set m := ⌈(β - 2 * η) * n⌉₊
    have sm : (s + m : ℝ) ≤ (β - η / 2) * n := by nlinarith
    have smn : s + m ≤ n := by
      have : (s + m : ℝ) ≤ n := by nlinarith [hβ.2.1]
      exact_mod_cast this
    refine (prob_fine (V := Fin n) c0 hβ.2.1 (half_pos hη) hδ hg (Fintype.card_fin n) hM0 fineM
      finen h0 h1 s1 (by linarith)).trans ((prob_component h0 h1 smn (Nat.ceil_pos.mpr pos)).trans
        (prob_mono h0 h1 fun G => ?_))
    rintro ⟨v, hv⟩
    exact ⟨v, m1.trans (by exact_mod_cast hv)⟩
  · filter_upwards [cn.eventually_le_const one_pos] with n h1
    exact prob_le_one (by positivity) h1 _

end Arche.Lessons.RandomGraphs.GiantLarge
