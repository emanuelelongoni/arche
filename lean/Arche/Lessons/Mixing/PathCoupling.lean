import Mathlib
import Arche.Lessons.Mixing.MixingTime

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance Arche.Lessons.Mixing.MixingTime
noncomputable section
namespace Arche.Lessons.Mixing.PathCoupling
variable {S : Type*} [Fintype S] {G : SimpleGraph S} {P : Matrix S S ℝ}

/-- `C(w)`, the mean of the graph distance `ρ` under the table `w`. -/
def cost (G : SimpleGraph S) (w : S → S → ℝ) : ℝ := ∑ u, ∑ v, w u v * G.dist u v

/-- `D`, the greatest distance of two states in the graph. -/
def diameter (G : SimpleGraph S) : ℕ := univ.sup fun p : S × S => G.dist p.1 p.2

lemma dist_le_diameter (G : SimpleGraph S) (x y : S) : G.dist x y ≤ diameter G :=
  le_sup (f := fun p : S × S => G.dist p.1 p.2) (mem_univ (x, y))

/-- Step 1: joint distributions that share the middle distribution can be glued. For `β_z = 0`
the quotient is zero by the convention for division. -/
lemma glue (conn : G.Connected) {α β γ : S → ℝ} {w₁ w₂ : S → S → ℝ}
    (h₁ : Joint w₁ α β) (h₂ : Joint w₂ β γ) :
    ∃ w, Joint w α γ ∧ cost G w ≤ cost G w₁ + cost G w₂ := by
  have β0 (z : S) : 0 ≤ β z := h₁.2.2 z ▸ sum_nonneg fun u _ => h₁.1 u z
  let w₃ (u z v : S) : ℝ := w₁ u z * w₂ z v / β z
  have nn (u z v : S) : 0 ≤ w₃ u z v := div_nonneg (mul_nonneg (h₁.1 u z) (h₂.1 z v)) (β0 z)
  have last (u z : S) : ∑ v, w₃ u z v = w₁ u z := by
    simp only [w₃]
    rw [← sum_div, ← mul_sum, h₂.2.1]
    by_cases h : β z = 0
    · have := (sum_eq_zero_iff_of_nonneg fun u _ => h₁.1 u z).mp ((h₁.2.2 z).trans h) u
        (mem_univ u)
      rw [this, zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ h
  have first (z v : S) : ∑ u, w₃ u z v = w₂ z v := by
    simp only [w₃]
    rw [← sum_div, ← sum_mul, h₁.2.2]
    by_cases h : β z = 0
    · have := (sum_eq_zero_iff_of_nonneg fun v _ => h₂.1 z v).mp ((h₂.2.1 z).trans h) v
        (mem_univ v)
      rw [this, mul_zero, zero_div]
    · exact mul_div_cancel_left₀ _ h
  refine ⟨fun u v => ∑ z, w₃ u z v, ⟨fun u v => sum_nonneg fun z _ => nn u z v, fun u => ?_,
    fun v => ?_⟩, ?_⟩
  · rw [sum_comm]; simp_rw [last, h₁.2.1]
  · rw [sum_comm]; simp_rw [first, h₂.2.2]
  · have c₁ : cost G w₁ = ∑ u, ∑ v, ∑ z, w₃ u z v * G.dist u z := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [← sum_mul, last]
    have c₂ : cost G w₂ = ∑ u, ∑ v, ∑ z, w₃ u z v * G.dist z v := by
      rw [cost, sum_comm, sum_comm (s := univ) (t := univ) (f := fun u v => ∑ z, _)]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [← sum_mul, first]
    rw [c₁, c₂, cost, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast conn.dist_triangle) (nn u z v)

variable [DecidableEq S]

/-- The hypothesis: neighbours have a joint distribution with mean distance at most `r`. -/
def Near (G : SimpleGraph S) (P : Matrix S S ℝ) (r : ℝ) : Prop :=
  ∀ x y, G.Adj x y → ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r

/-- Step 2, along a path: the mean distance is at most `r` times the length. -/
lemma along (conn : G.Connected) (hP : Chain P) {r : ℝ} (near : Near G P r) {x y : S}
    (p : G.Walk x y) : ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r * p.length := by
  induction p with
  | @nil x =>
    refine ⟨fun u v => if u = v then P x u else 0, ⟨fun u v => ?_, fun u => by simp,
      fun v => by simp⟩, ?_⟩
    · dsimp only; split_ifs
      · exact hP.1 x u
      · exact le_rfl
    · simp [cost]
  | cons a q ih =>
    obtain ⟨w₁, h₁, c₁⟩ := near _ _ a
    obtain ⟨w₂, h₂, c₂⟩ := ih
    obtain ⟨w, h, c⟩ := glue conn h₁ h₂
    refine ⟨w, h, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- (a) -/
lemma allPairs (conn : G.Connected) (hP : Chain P) {r : ℝ} (near : Near G P r) (x y : S) :
    ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r * G.dist x y := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x y
  exact hp ▸ along conn hP near p

omit [DecidableEq S] in
/-- Step 3: one step of the chain, `w⁺ = ∑ w(x,y) w_xy`. -/
lemma advance {r : ℝ} (all : ∀ x y, ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r * G.dist x y)
    {μ ν : S → ℝ} {w : S → S → ℝ} (hw : Joint w μ ν) :
    ∃ w', Joint w' (μ ᵥ* P) (ν ᵥ* P) ∧ cost G w' ≤ r * cost G w := by
  choose k hk ck using all
  refine ⟨fun u v => ∑ x, ∑ y, w x y * k x y u v, ⟨fun u v => sum_nonneg fun x _ =>
    sum_nonneg fun y _ => mul_nonneg (hw.1 x y) ((hk x y).1 u v), fun u => ?_, fun v => ?_⟩, ?_⟩
  · rw [sum_comm]
    simp only [vecMul, dotProduct]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, (hk x _).2.1, ← sum_mul, hw.2.1]
  · rw [sum_comm]
    simp only [vecMul, dotProduct]
    calc
      _ = ∑ x, ∑ y, w x y * P y v := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        simp_rw [← mul_sum, (hk x _).2.2]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← sum_mul, hw.2.2]
  · calc
      _ = ∑ x, ∑ y, w x y * cost G (k x y) := by
        have swap (f : S → S → S → S → ℝ) :
            ∑ u, ∑ v, ∑ x, ∑ y, f x y u v = ∑ x, ∑ y, ∑ u, ∑ v, f x y u v := by
          have := sum_comm (s := univ) (t := univ)
            (f := fun (p q : S × S) => f q.1 q.2 p.1 p.2)
          simpa only [Fintype.sum_prod_type] using this
        simp only [cost, sum_mul, mul_sum, mul_assoc]
        exact swap _
      _ ≤ ∑ x, ∑ y, w x y * (r * G.dist x y) := sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ck x y) (hw.1 x y)
      _ = _ := by simp only [cost, mul_sum, mul_left_comm]

/-- Different states have the distance at least one. -/
lemma apart_le_cost (conn : G.Connected) {w : S → S → ℝ} (hw : ∀ x y, 0 ≤ w x y) :
    apart w ≤ cost G w := sum_le_sum fun u _ => sum_le_sum fun v _ => by
  split_ifs with h
  · exact mul_nonneg (hw u v) (Nat.cast_nonneg _)
  · exact le_mul_of_one_le_right (hw u v) (by exact_mod_cast conn.pos_dist_of_ne h)

/-- Step 4: the third step, used `t` times. -/
lemma iterate (conn : G.Connected) (hP : Chain P) {r : ℝ} (hr : 0 ≤ r) (near : Near G P r)
    (x y : S) (t : ℕ) :
    ∃ w, Joint w ((P ^ t) x) ((P ^ t) y) ∧ cost G w ≤ r ^ t * G.dist x y := by
  induction t with
  | zero =>
    refine ⟨fun u v => if x = u ∧ y = v then 1 else 0, ⟨fun u v => ?_, fun u => ?_,
      fun v => ?_⟩, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · by_cases h : x = u <;> simp [h]
    · by_cases h : y = v <;> simp [h]
    · simp [cost, ite_and]
  | succ t ih =>
    obtain ⟨w, hw, c⟩ := ih
    obtain ⟨w', hw', c'⟩ := advance (allPairs conn hP near) hw
    refine ⟨w', ?_, c'.trans ?_⟩
    · rwa [pow_add_row, pow_add_row, pow_one]
    · rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left c hr

/-- (b) -/
lemma rows (conn : G.Connected) (hP : Chain P) {r : ℝ} (hr : 0 ≤ r) (near : Near G P r)
    (x y : S) (t : ℕ) : tv ((P ^ t) x) ((P ^ t) y) ≤ r ^ t * G.dist x y := by
  obtain ⟨w, hw, c⟩ := iterate conn hP hr near x y t
  exact (tv_le_apart hw (pow_row_mem hP t x) (pow_row_mem hP t y)).trans
    ((apart_le_cost conn hw.1).trans c)

/-- prob.mixing.path-coupling.proof -/
theorem pathCoupling [Nonempty S] (conn : G.Connected) (hP : Chain P) {r : ℝ} (hr : 0 ≤ r)
    (near : ∀ x y, G.Adj x y → ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r) :
    (∀ x y, ∃ w, Joint w (P x) (P y) ∧ cost G w ≤ r * G.dist x y) ∧
    (∀ x y t, tv ((P ^ t) x) ((P ^ t) y) ≤ r ^ t * G.dist x y) ∧
    ∀ π ∈ simplex S, π ᵥ* P = π → ∀ t, d P π t ≤ r ^ t * diameter G := by
  refine ⟨allPairs conn hP near, rows conn hP hr near, fun π hπ st t =>
    (d_le_dbar hP hπ st t).trans (dbar_le fun x y => (rows conn hP hr near x y t).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast dist_le_diameter G x y) (pow_nonneg hr t)

end Arche.Lessons.Mixing.PathCoupling
