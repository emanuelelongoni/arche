import Mathlib
import Arche.Lessons.Next.N12Chance.Averages

/-! Do your friends have more friends than you? -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Friends
open Finset Arche.Lessons.FiniteChance.Space Arche.Lessons.Next.N12Chance.Averages

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The mean number of friends over all persons. -/
def mu : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V

/-- The chance of the person `v`: one of the friendships with equal chances, then one of its two
persons with the chance `1/2` each. -/
def chance (v : V) : ℝ := ∑ e ∈ G.edgeFinset, 1 / (#G.edgeFinset : ℝ) * if v ∈ e then 1 / 2 else 0

/-- The mean number of friends of the friends of `v`. -/
def f (v : V) : ℝ := (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / G.degree v

omit [DecidableEq V] in
lemma handshake : ∑ v, (G.degree v : ℝ) = 2 * #G.edgeFinset := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The person `v` occurs in `d(v)` of the `2m` pairs. -/
lemma chance_eq (v : V) : chance G v = G.degree v / (2 * #G.edgeFinset) := by
  have : #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  unfold chance
  rw [← mul_sum, ← sum_filter, sum_const, this, nsmul_eq_mul]
  ring

variable {G}

omit [DecidableEq V] in
lemma edges_pos (h : ∃ u v, G.Adj u v) : (0 : ℝ) < #G.edgeFinset := by
  obtain ⟨u, v, a⟩ := h
  exact_mod_cast card_pos.2 ⟨s(u, v), by simpa using a⟩

omit [DecidableEq V] in
lemma mean_eq [Nonempty V] : E (uniform V) (fun v => (G.degree v : ℝ)) = mu G := uniformE _

omit [DecidableEq V] in
lemma mu_pos [Nonempty V] (h : ∃ u v, G.Adj u v) : 0 < mu G := by
  have := edges_pos h
  have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold mu
  rw [handshake]
  positivity

/-- Step 1: the chances of the persons are the weights of asking inside, for the uniform choice of
a person and `N = d`. -/
theorem part_a (h : ∃ u v, G.Adj u v) :
    ∑ v, chance G v = 1 ∧ mu G ≤ ∑ v, (G.degree v : ℝ) * chance G v ∧
      (∑ v, (G.degree v : ℝ) * chance G v = mu G ↔ ∀ u v, G.degree u = G.degree v) := by
  have : Nonempty V := ⟨h.choose⟩
  have m := edges_pos h
  have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have pos : 0 < E (uniform V) (fun v => (G.degree v : ℝ)) := mean_eq (G := G) ▸ mu_pos h
  have nonneg : ∀ v, (0 : ℝ) ≤ G.degree v := fun v => Nat.cast_nonneg _
  let q := inside (uniform V) (fun v => (G.degree v : ℝ)) nonneg pos
  have weight : ∀ v, q.w v = chance G v := fun v => by
    have : q.w v = G.degree v * (Fintype.card V : ℝ)⁻¹ /
      E (uniform V) (fun v => (G.degree v : ℝ)) := rfl
    rw [this, mean_eq, chance_eq, mu, handshake]
    field_simp
  have exp : ∑ v, (G.degree v : ℝ) * chance G v = E q (fun v => (G.degree v : ℝ)) := by
    unfold E
    exact sum_congr rfl fun v _ => by rw [weight]
  obtain ⟨-, -, le, eq⟩ := inside_average (uniform V) (fun v => (G.degree v : ℝ)) nonneg pos
  rw [mean_eq] at le eq
  refine ⟨?_, exp ▸ le, ?_⟩
  · rw [← q.total]
    exact sum_congr rfl fun v _ => (weight v).symm
  · rw [exp]
    refine eq.trans ⟨fun s u v => ?_, fun s u v _ _ => by rw [s u v]⟩
    have w : ∀ v, 0 < (uniform V).w v := fun v => inv_pos.2 n
    exact_mod_cast s u v (w u) (w v)

/-- For `x, y > 0` the sum of `x/y` and `y/x` exceeds `2` by a square over `xy`. -/
lemma reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x / y + y / x - 2 ∧ (x / y + y / x - 2 = 0 ↔ x = y) := by
  have e : x / y + y / x - 2 = (x - y) ^ 2 / (x * y) := by field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_eq_zero_iff, or_iff_left (mul_pos hx hy).ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]

omit [DecidableEq V] in
/-- Step 2: a friend of each person. -/
theorem part_b (h : ∃ u v, G.Adj u v) (all : ∀ v, ∃ u, G.Adj v u) :
    mu G ≤ (∑ v, f G v) / Fintype.card V ∧
      ((∑ v, f G v) / Fintype.card V = mu G ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v) := by
  have : Nonempty V := ⟨h.choose⟩
  have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have d0 : ∀ v, (0 : ℝ) < G.degree v := fun v => by
    exact_mod_cast (G.degree_pos_iff_exists_adj v).2 (all v)
  let r : V → V → ℝ := fun v u => if G.Adj v u then (G.degree u : ℝ) / G.degree v else 0
  have ordered : ∑ v, f G v = ∑ v, ∑ u, r v u := sum_congr rfl fun v _ => by
    unfold f
    rw [sum_div, ← sum_filter, G.neighborFinset_eq_filter]
  -- each friendship contributes `d(u)/d(v) + d(v)/d(u)`
  let t : V → V → ℝ := fun v u => if G.Adj v u then
    (G.degree u : ℝ) / G.degree v + (G.degree v : ℝ) / G.degree u - 2 else 0
  have t0 : ∀ v u, 0 ≤ t v u := fun v u => by
    simp only [t]
    split
    · exact (reciprocal (d0 u) (d0 v)).1
    · exact le_rfl
  have two : ∑ v, ∑ u, (if G.Adj v u then (2 : ℝ) else 0) = 2 * ∑ v, (G.degree v : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_comm]
  have pairs : ∑ v, ∑ u, t v u = 2 * (∑ v, f G v - ∑ v, (G.degree v : ℝ)) := by
    have split : ∀ v u, t v u = r v u + r u v - if G.Adj v u then (2 : ℝ) else 0 := fun v u => by
      simp only [t, r, G.adj_comm u v]
      split <;> ring
    simp only [split, sum_sub_distrib, sum_add_distrib]
    rw [two, sum_comm (f := fun v u => r u v), ← ordered]
    ring
  have total0 : 0 ≤ ∑ v, ∑ u, t v u := sum_nonneg fun v _ => sum_nonneg fun u _ => t0 v u
  unfold mu
  constructor
  · rw [div_le_div_iff_of_pos_right n]
    linarith
  · rw [div_left_inj₀ n.ne']
    have zero : ∑ v, f G v = ∑ v, (G.degree v : ℝ) ↔ ∑ v, ∑ u, t v u = 0 := by
      rw [pairs]
      constructor <;> intro <;> linarith
    rw [zero, sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun u _ => t0 v u]
    simp only [mem_univ, true_implies, sum_eq_zero_iff_of_nonneg fun u _ => t0 _ u]
    refine forall₂_congr fun v u => ?_
    by_cases a : G.Adj v u
    · simp only [t, a, ite_true, true_implies]
      rw [(reciprocal (d0 u) (d0 v)).2, Nat.cast_inj, eq_comm]
    · simp [t, a]

/-- Five persons; any two are friends except `0` and `1`. -/
def five : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬(u = 0 ∧ v = 1) ∧ ¬(u = 1 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel five.Adj := fun u v => by unfold five; infer_instance

/-- Step 3: the numbers of friends and the means over the friends. -/
theorem five_values :
    (five.degree 0 = 3 ∧ five.degree 1 = 3 ∧ ∀ v, 2 ≤ v → five.degree v = 4) ∧
      f five 0 = 4 ∧ f five 1 = 4 ∧ ∀ v, 2 ≤ v → f five v = 7 / 2 := by
  have d : ∀ v, five.degree v = if v = 0 ∨ v = 1 then 3 else 4 := by decide
  have s : ∀ v, ∑ u ∈ five.neighborFinset v, five.degree u = if v = 0 ∨ v = 1 then 12 else 14 := by
    decide
  have e : ∀ v, f five v = ((∑ u ∈ five.neighborFinset v, five.degree u : ℕ) : ℝ) /
      five.degree v := fun v => by unfold f; rw [Nat.cast_sum]
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, fun v hv => ?_⟩
  · rw [e, s, d]; norm_num
  · rw [e, s, d]; norm_num
  · have : ¬(v = 0 ∨ v = 1) := by revert v; decide
    rw [e, s, d, ite_eq_right this, ite_eq_right this]; norm_num

open Classical in
/-- The answer to (c) for this group: two persons have `f > d`, and three have `f < d`. -/
theorem five_count : #{v | (five.degree v : ℝ) < f five v} = 2 ∧
    #{v | f five v < (five.degree v : ℝ)} = 3 := by
  obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := five_values
  have more : ∀ v, (five.degree v : ℝ) < f five v ↔ v = 0 ∨ v = 1 := fun v => by
    by_cases h : 2 ≤ v
    · rw [c v h, c' v h]
      have : ¬(v = 0 ∨ v = 1) := by revert v; decide
      norm_num [this]
    · have : v = 0 ∨ v = 1 := by revert v; decide
      rcases this with rfl | rfl
      · rw [a, a']; norm_num
      · rw [b, b']; norm_num
  have less : ∀ v, f five v < (five.degree v : ℝ) ↔ 2 ≤ v := fun v => by
    by_cases h : 2 ≤ v
    · rw [c v h, c' v h]; norm_num [h]
    · have : v = 0 ∨ v = 1 := by revert v; decide
      rcases this with rfl | rfl
      · rw [a, a']; norm_num
      · rw [b, b']; norm_num
  simp only [more, less]
  constructor <;> decide

open Classical in
/-- `x.prob.chance.friends.solution`: (a), (b) and the answer "no" to (c). -/
theorem friends :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ u v, G.Adj u v) →
      (∑ v, chance G v = 1 ∧ mu G ≤ ∑ v, (G.degree v : ℝ) * chance G v ∧
        (∑ v, (G.degree v : ℝ) * chance G v = mu G ↔ ∀ u v, G.degree u = G.degree v)) ∧
      ((∀ v, ∃ u, G.Adj v u) → mu G ≤ (∑ v, f G v) / Fintype.card V ∧
        ((∑ v, f G v) / Fintype.card V = mu G ↔
          ∀ u v, G.Adj u v → G.degree u = G.degree v))) ∧
    ¬∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∃ u v, G.Adj u v) → (∀ v, ∃ u, G.Adj v u) →
      #{v | f G v < (G.degree v : ℝ)} < #{v | (G.degree v : ℝ) < f G v} := by
  refine ⟨fun V _ G h => ⟨part_a h, part_b h⟩, fun claim => ?_⟩
  have := claim (Fin 5) five ⟨0, 2, by decide⟩ (by decide)
  have c := five_count
  have l : #{v | f five v < (five.degree v : ℝ)} = 3 := by convert c.2
  have m : #{v | (five.degree v : ℝ) < f five v} = 2 := by convert c.1
  have bad : 3 < 2 := by
    convert this
    · convert l.symm
    · convert m.symm
  omega

end Arche.Lessons.Next.N12Chance.Friends
