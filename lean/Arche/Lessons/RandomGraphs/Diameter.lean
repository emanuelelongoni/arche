import Mathlib
import Arche.Lessons.RandomGraphs.Independence

/-! With high probability any two vertices of a random graph have a common neighbour. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Diameter
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Independence

variable {V : Type} [Fintype V]

/-- The vertex `w` is a common neighbour of `u` and `v` with the probability `p ^ 2`. -/
lemma prob_common (p : ℝ) {u v w : V} (huv : u ≠ v) (hu : w ≠ u) (hv : w ≠ v) :
    prob p (fun G : SimpleGraph V => G.Adj u w ∧ G.Adj v w) = p ^ 2 := by
  have h := contains p ({s(u, w), s(v, w)} : Finset (Sym2 V)) (by simp [hu.symm, hv.symm])
  have ne : s(u, w) ≠ s(v, w) := by simp [huv, hu.symm]
  rw [card_pair ne] at h
  rw [← h]
  congr 1
  funext G
  simp

/-- This is independent for the `n - 2` different `w`. -/
lemma prob_none (p : ℝ) {u v : V} (huv : u ≠ v) :
    prob p (fun G : SimpleGraph V => ¬ ∃ w, G.Adj u w ∧ G.Adj v w) =
      (1 - p ^ 2) ^ (Fintype.card V - 2) := by
  let s : Finset V := univ \ {u, v}
  have mem : ∀ w ∈ s, w ≠ u ∧ w ≠ v := fun w hw => by simpa [s, not_or] using hw
  have e : ∀ G : SimpleGraph V, ind (¬ ∃ w, G.Adj u w ∧ G.Adj v w) =
      ∏ w ∈ s, ind (¬ (G.Adj u w ∧ G.Adj v w)) := by
    intro G
    rw [← prod_coe_sort s, ind_forall]
    congr 1
    rw [eq_iff_iff, not_exists]
    refine ⟨fun h w => h w, fun h w a => h ⟨w, ?_⟩ a⟩
    simp only [s, Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact ⟨a.1.ne', a.2.ne'⟩
  unfold prob
  simp_rw [e]
  rw [mean_prod_of_disjoint p s _ fun w => {s(u, w), s(v, w)}]
  · have : ∀ w ∈ s, mean p (fun G : SimpleGraph V => ind (¬ (G.Adj u w ∧ G.Adj v w))) =
        1 - p ^ 2 := fun w hw => by
      rw [← prob_common p huv (mem w hw).1 (mem w hw).2]
      exact prob_not p _
    rw [prod_congr rfl this, prod_const, card_sdiff_of_subset (subset_univ _), card_univ,
      card_pair huv]
  · intro w _ G H h
    have a := h s(u, w) (by simp)
    have b := h s(v, w) (by simp)
    simp only [mem_edgeSet] at a b
    simp only [a, b]
  · intro w hw w' hw' ne
    have := mem w hw
    have := mem w' hw'
    rw [Function.onFun, Set.disjoint_left]
    intro e he he'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
    rcases he with rfl | rfl <;> rcases he' with h | h <;>
      simp only [Sym2.eq_iff] at h <;> grind

/-- Any two vertices have a common neighbour. -/
def Common (G : SimpleGraph V) : Prop := ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ G.Adj v w

/-- Step 1. The probability that some pair has no common neighbour. -/
lemma prob_some {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    prob p (fun G : SimpleGraph V => ¬ Common G) ≤
      (Fintype.card V).choose 2 * (1 - p ^ 2) ^ (Fintype.card V - 2) := by
  let A (e : Pair V) (G : SimpleGraph V) : Prop :=
    ¬ ∃ w, G.Adj e.1.out.1 w ∧ G.Adj e.1.out.2 w
  have le : ∀ G : SimpleGraph V, ¬ Common G → ∃ e ∈ (univ : Finset (Pair V)), A e G := by
    intro G h
    simp only [Common, not_forall] at h
    obtain ⟨u, v, huv, h⟩ := h
    refine ⟨⟨s(u, v), by simpa using huv⟩, mem_univ _, ?_⟩
    have o : s((s(u, v)).out.1, (s(u, v)).out.2) = s(u, v) := Quot.out_eq _
    rcases Sym2.eq_iff.mp o with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [A, a, b]; exact h
    · simp only [A, a, b]; exact fun ⟨w, x, y⟩ => h ⟨w, y, x⟩
  refine (prob_mono h0 h1 le).trans ((prob_exists_le h0 h1 _ _).trans (le_of_eq ?_))
  have : ∀ e : Pair V, prob p (A e) = (1 - p ^ 2) ^ (Fintype.card V - 2) := fun e => by
    refine prob_none p fun h => e.2 ?_
    rw [← Quot.out_eq e.1]
    exact h
  rw [sum_congr rfl fun e _ => this e, sum_const, card_univ, Shared.card_pair,
    nsmul_eq_mul]

lemma prob_common_ge {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    1 - n.choose 2 * (1 - p ^ 2) ^ (n - 2) ≤ prob p (fun G : SimpleGraph (Fin n) => Common G) := by
  have h := prob_some (V := Fin n) h0 h1
  rw [prob_not, Fintype.card_fin] at h
  linarith

/-- If the bound tends to zero, the claim holds with high probability. -/
lemma whp {p : ℕ → ℝ} (h : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (lim : Tendsto (fun n : ℕ => (n.choose 2 : ℝ) * (1 - p n ^ 2) ^ (n - 2)) atTop (𝓝 0)) :
    Whp p fun _ G => Common G := by
  have l := lim.const_sub 1
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with n hn using prob_common_ge hn.1 hn.2 n
  · filter_upwards [h] with n hn using prob_le_one hn.1 hn.2 _

/-- For a fixed `p` the bound tends to zero. -/
lemma fixed {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ) * (1 - p ^ 2) ^ (n - 2)) atTop (𝓝 0) := by
  have q0 : 0 < 1 - p ^ 2 := by nlinarith
  have q1 : 1 - p ^ 2 < 1 := by nlinarith
  have l := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (by rwa [abs_of_pos q0] : |1 - p ^ 2| < 1)).mul_const ((1 - p ^ 2) ^ 2)⁻¹
  rw [zero_mul] at l
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ l
  filter_upwards [eventually_ge_atTop 2] with n hn
  have e : (1 - p ^ 2) ^ (n - 2) = (1 - p ^ 2) ^ n * ((1 - p ^ 2) ^ 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  rw [e, ← mul_assoc]
  gcongr
  exact_mod_cast Nat.choose_le_pow n 2

/-- The smaller probability `n ^ (-1/2) C √(ln n)`. -/
def small (C : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ) * (C * √(Real.log n))

lemma small_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ small C n := by unfold small; positivity

lemma small_sq (C : ℝ) (n : ℕ) (hn : 1 ≤ n) : small C n ^ 2 = C ^ 2 * Real.log n / n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [small, mul_pow, mul_pow, Real.sq_sqrt (Real.log_natCast_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul this.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

lemma small_sq_zero (C : ℝ) : Tendsto (fun n => small C n ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n ^ 1 / n) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := h.const_mul (C ^ 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [small_sq C n hn, pow_one, mul_div_assoc]

/-- Step 2. For large `n` the bound is at most `n ^ (2 - C ^ 2)`. -/
lemma second (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    (n.choose 2 : ℝ) * (1 - small C n ^ 2) ^ (n - 2) ≤ (n : ℝ) ^ (2 - C ^ 2) := by
  have l := ((small_sq_zero C).const_mul 2).rexp
  rw [mul_zero, Real.exp_zero] at l
  filter_upwards [l.eventually_lt_const one_lt_two, eventually_ge_atTop 2,
    (small_sq_zero C).eventually_lt_const one_pos] with n h2 hn h1
  have pos : (0 : ℝ) < n := by positivity
  have a : (1 - small C n ^ 2) ^ (n - 2) ≤ Real.exp (-(small C n ^ 2 * (n - 2))) := by
    have : (1 - small C n ^ 2) ≤ Real.exp (-small C n ^ 2) := by
      have := Real.add_one_le_exp (-small C n ^ 2); linarith
    refine (pow_le_pow_left₀ (by linarith) this _).trans_eq ?_
    rw [← Real.exp_natCast_mul, Nat.cast_sub hn]
    congr 1; push_cast; ring
  have b : Real.exp (-(small C n ^ 2 * (n - 2))) =
      (n : ℝ) ^ (-C ^ 2) * Real.exp (2 * small C n ^ 2) := by
    rw [Real.rpow_def_of_pos pos, ← Real.exp_add]
    congr 1
    have : small C n ^ 2 * n = C ^ 2 * Real.log n := by
      rw [small_sq C n (by omega)]; field_simp
    linear_combination -this
  have c : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith
  calc (n.choose 2 : ℝ) * (1 - small C n ^ 2) ^ (n - 2)
      ≤ (n : ℝ) ^ 2 / 2 * Real.exp (-(small C n ^ 2 * (n - 2))) := by gcongr
    _ ≤ (n : ℝ) ^ 2 / 2 * ((n : ℝ) ^ (-C ^ 2) * 2) := by rw [b]; gcongr
    _ = (n : ℝ) ^ (2 - C ^ 2) := by
        rw [sub_eq_add_neg, Real.rpow_add pos, Real.rpow_two]; ring

/-- x.prob.graphs.diameter.solution. With high probability any two vertices have a common neighbour,
for a fixed `p`, and for `p = n ^ (-1/2) C √(ln n)` with each `C > √2`. -/
theorem common_neighbours :
    (∀ p : ℝ, 0 < p → p < 1 → Whp (fun _ => p) fun _ G => Common G) ∧
    ∀ C : ℝ, √2 < C → Whp (fun n => (n : ℝ) ^ (-(1 / 2) : ℝ) * (C * √(Real.log n)))
      fun _ G => Common G := by
  refine ⟨fun p h0 h1 => whp (.of_forall fun _ => ⟨h0.le, h1.le⟩) (fixed h0 h1), fun C hC => ?_⟩
  have C0 : 0 < C := (Real.sqrt_nonneg 2).trans_lt hC
  have C2 : 2 < C ^ 2 := (Real.sqrt_lt' C0).mp hC
  have r : ∀ᶠ n in atTop, 0 ≤ small C n ∧ small C n ≤ 1 := by
    filter_upwards [(small_sq_zero C).eventually_lt_const one_pos] with n h
    exact ⟨small_nonneg C0.le n, (sq_le_one_iff₀ (small_nonneg C0.le n)).mp h.le⟩
  refine whp r (squeeze_zero' ?_ (second C) ?_)
  · filter_upwards [r] with n h
    have : 0 ≤ 1 - small C n ^ 2 := by nlinarith
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg this _)
  · have := (tendsto_rpow_neg_atTop (y := C ^ 2 - 2) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa only [neg_sub, Function.comp_def] using this

end Arche.Lessons.RandomGraphs.Diameter
