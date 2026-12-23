import Arche.Lessons.Extremal.Sidorenko
import Arche.Lessons.Extremal.Polarity

/-!
# Four-cycles with different vertices

The lower bound for closed walks of length four is not a lower bound for four-cycles. The examples
are one edge and the polarity graph. What remains true is the bound `p⁴n⁴ - 2n³`.
-/

open Finset

namespace Arche.Lessons.Extremal.FourCycles

open Arche.Lessons.Extremal.Sidorenko

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed walks `(x₁, x₂, x₃, x₄)` of length four with four different vertices. -/
def fourCycles : Finset (V × V × V × V) :=
  {w ∈ closedWalks G | w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2.1 ∧ w.1 ≠ w.2.2.2 ∧ w.2.1 ≠ w.2.2.1 ∧
    w.2.1 ≠ w.2.2.2 ∧ w.2.2.1 ≠ w.2.2.2}

/-- The closed walks with `x₁ = x₃` or `x₂ = x₄`. -/
def returning : Finset (V × V × V × V) :=
  {w ∈ closedWalks G | w.1 = w.2.2.1 ∨ w.2.1 = w.2.2.2}

/-- Neighbours are different, so only `x₁ = x₃` or `x₂ = x₄` is possible. -/
lemma closedWalks_eq : closedWalks G = fourCycles G ∪ returning G := by
  ext ⟨a, b, c, d⟩
  simp only [fourCycles, returning, mem_union, mem_filter]
  constructor
  · intro h
    have hw := h
    simp only [closedWalks, mem_filter, mem_univ, true_and] at hw
    by_cases h1 : a = c
    · exact Or.inr ⟨h, Or.inl h1⟩
    by_cases h2 : b = d
    · exact Or.inr ⟨h, Or.inr h2⟩
    exact Or.inl ⟨h, hw.1.ne, h1, hw.2.2.2.ne.symm, hw.2.1.ne, h2, hw.2.2.1.ne⟩
  · rintro (h | h) <;> exact h.1

/-- The number of the returning walks is at most `2 ∑ d(z)²`. -/
lemma card_returning_le : #(returning G) ≤ 2 * ∑ z, G.degree z ^ 2 := by
  have hs : #((univ : Finset V).sigma fun z => G.neighborFinset z ×ˢ G.neighborFinset z) =
      ∑ z, G.degree z ^ 2 := by
    rw [card_sigma]
    exact sum_congr rfl fun z _ => by rw [card_product, G.card_neighborFinset_eq_degree, sq]
  have h1 : #{w ∈ closedWalks G | w.1 = w.2.2.1} ≤ ∑ z, G.degree z ^ 2 := by
    rw [← hs]
    refine card_le_card_of_injOn (fun w => ⟨w.1, w.2.1, w.2.2.2⟩) ?_ ?_
    · rintro ⟨a, b, c, d⟩ hw
      simp only [closedWalks, coe_filter, mem_filter, mem_univ, true_and] at hw
      have h1 : G.Adj a b := hw.1.1
      have h3 : G.Adj c d := hw.1.2.2.1
      obtain rfl : a = c := hw.2
      simp [h1, h3]
    · rintro ⟨a, b, c, d⟩ hw ⟨a', b', c', d'⟩ hw' he
      have e1 : a = c := (mem_filter.mp (mem_coe.mp hw)).2
      have e2 : a' = c' := (mem_filter.mp (mem_coe.mp hw')).2
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      simp [← e1, ← e2, he.1, he.2.1, he.2.2]
  have h2 : #{w ∈ closedWalks G | w.2.1 = w.2.2.2} ≤ ∑ z, G.degree z ^ 2 := by
    rw [← hs]
    refine card_le_card_of_injOn (fun w => ⟨w.2.1, w.1, w.2.2.1⟩) ?_ ?_
    · rintro ⟨a, b, c, d⟩ hw
      simp only [closedWalks, coe_filter, mem_filter, mem_univ, true_and] at hw
      have h2 : G.Adj b c := hw.1.2.1
      have h4 : G.Adj d a := hw.1.2.2.2
      obtain rfl : b = d := hw.2
      simp [h4, h2]
    · rintro ⟨a, b, c, d⟩ hw ⟨a', b', c', d'⟩ hw' he
      have e1 : b = d := (mem_filter.mp (mem_coe.mp hw)).2
      have e2 : b' = d' := (mem_filter.mp (mem_coe.mp hw')).2
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      simp [← e1, ← e2, he.1, he.2.1, he.2.2]
  rw [returning, filter_or]
  have := card_union_le {w ∈ closedWalks G | w.1 = w.2.2.1} {w ∈ closedWalks G | w.2.1 = w.2.2.2}
  omega

/-- The returning walks are at most `2n³`. -/
lemma card_returning_le_cube : #(returning G) ≤ 2 * Fintype.card V ^ 3 := by
  refine (card_returning_le G).trans (Nat.mul_le_mul_left 2 ?_)
  calc ∑ z, G.degree z ^ 2 ≤ ∑ _z : V, Fintype.card V ^ 2 :=
        sum_le_sum fun z _ => Nat.pow_le_pow_left (G.degree_lt_card_verts z).le 2
    _ = _ := by simp; ring

/-- What is true: there are at least `p⁴n⁴ - 2n³` families of different vertices. -/
theorem what_is_true [Nonempty V] :
    density G ^ 4 * (Fintype.card V : ℝ) ^ 4 - 2 * (Fintype.card V : ℝ) ^ 3 ≤
      #(fourCycles G) := by
  have h1 := sidorenko G
  have h2 : #(closedWalks G) ≤ #(fourCycles G) + 2 * Fintype.card V ^ 3 := by
    rw [closedWalks_eq]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_returning_le_cube G) _)
  have h3 : (#(closedWalks G) : ℝ) ≤ #(fourCycles G) + 2 * (Fintype.card V : ℝ) ^ 3 := by
    exact_mod_cast h2
  linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Without a cycle of length four every closed walk of length four goes back on its own way. -/
lemma returns_of_no_cycle (h : ∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4) {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : a = c ∨ b = d := by
  by_contra! hne
  refine h a (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) ?_ rfl
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · simp [SimpleGraph.Walk.isPath_def, h2.ne, h3.ne, h4.ne, hne.2, h1.ne.symm, hne.1.symm]
  · simp [h1.ne, h4.ne.symm, h2.ne, hne.1, hne.2]

/-- Without a cycle of length four there are no families of different vertices, and all closed
walks are returning ones. -/
lemma no_fourCycles (h : ∀ v (c : G.Walk v v), c.IsCycle → c.length ≠ 4) :
    fourCycles G = ∅ ∧ closedWalks G = returning G := by
  have h0 : fourCycles G = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨a, b, c, d⟩ hw
    obtain ⟨hw, hne⟩ := mem_filter.mp hw
    simp only [closedWalks, mem_filter, mem_univ, true_and] at hw
    rcases returns_of_no_cycle G h hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 with e | e
    exacts [hne.2.1 e, hne.2.2.2.2.1 e]
  refine ⟨h0, ?_⟩
  conv_lhs => rw [closedWalks_eq, h0, empty_union]

omit [DecidableEq V] in
lemma density_pos (hm : 1 ≤ #G.edgeFinset) : 0 < density G := by
  have hn : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    obtain ⟨e, _⟩ := card_pos.mp hm
    induction e with | mk x y => exact hV.elim x
  have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) < #G.edgeFinset := by exact_mod_cast hm
  unfold density
  positivity

end General

/-- For a fixed density `p > 0` the term `2n³` is small compared with `p⁴n⁴`. -/
lemma second_term_small {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 3 / (p ^ 4 * (n : ℝ) ^ 4)) Filter.atTop
      (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => 2 / p ^ 4 * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / p ^ 4)
    rwa [mul_zero] at this
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The claim: at least `½ p⁴n⁴` families of four different vertices. -/
def Claim (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ #G.edgeFinset →
    1 / 2 * density G ^ 4 * (Fintype.card V : ℝ) ^ 4 ≤ #(fourCycles G)

/-- A graph with an edge and without four different vertices on a closed walk refutes the claim. -/
lemma not_claim {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) (h : fourCycles G = ∅) : ¬ Claim V G := by
  intro hc
  have := hc hm
  rw [h, card_empty, Nat.cast_zero] at this
  have hp := density_pos G hm
  have hn : (0 : ℝ) < Fintype.card V := by
    obtain ⟨e, _⟩ := card_pos.mp hm
    induction e with | mk x y => exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have : 0 < 1 / 2 * density G ^ 4 * (Fintype.card V : ℝ) ^ 4 := by positivity
  linarith

/-- The simplest example: one edge. -/
lemma one_edge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 ∧
    fourCycles (⊤ : SimpleGraph (Fin 2)) = ∅ := by
  constructor <;> decide

section Polar

open scoped Classical
open Polarity

variable (p : ℕ) [Fact p.Prime]

/-- What the prose says of the polarity graph: it has no four-cycle and at least
`½(n^{3/2} - n)` edges.
Its closed walks of length four have `x₁ = x₃` or `x₂ = x₄`, and their number is at most
`2 ∑ d(z)²`. Both this bound and `p⁴n⁴` have the order `n²`. -/
def PolarityExample : Prop :=
    (∀ v (c : (polarity p).Walk v v), c.IsCycle → c.length ≠ 4) ∧
    1 / 2 * ((Fintype.card (Line p) : ℝ) ^ (3 / 2 : ℝ) - Fintype.card (Line p)) ≤
      #(polarity p).edgeFinset ∧
    (∀ w ∈ closedWalks (polarity p), w.1 = w.2.2.1 ∨ w.2.1 = w.2.2.2) ∧
    #(closedWalks (polarity p)) ≤ 2 * ∑ z, (polarity p).degree z ^ 2 ∧
    ((Fintype.card (Line p) : ℝ) ^ 2 ≤ 2 * ∑ z, ((polarity p).degree z : ℝ) ^ 2 ∧
      2 * ∑ z, ((polarity p).degree z : ℝ) ^ 2 ≤ 4 * (Fintype.card (Line p) : ℝ) ^ 2) ∧
    (1 / 4 * (Fintype.card (Line p) : ℝ) ^ 2 ≤
        density (polarity p) ^ 4 * (Fintype.card (Line p) : ℝ) ^ 4 ∧
      density (polarity p) ^ 4 * (Fintype.card (Line p) : ℝ) ^ 4 ≤
        4 * (Fintype.card (Line p) : ℝ) ^ 2) ∧
    ¬ Claim (Line p) (polarity p)

/-- The better example. -/
theorem polarity_example : PolarityExample p := by
  obtain ⟨hv, hdeg, _, hno, hlow, hedge, _⟩ := polarityGraph p
  obtain ⟨h0, hret⟩ := no_fourCycles (polarity p) hno
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hne : Nonempty (Line p) := Fintype.card_pos_iff.mp (by rw [hv]; omega)
  have hsum := sum_degree (polarity p)
  have hle : ∀ z, (p : ℝ) ≤ (polarity p).degree z ∧ ((polarity p).degree z : ℝ) ≤ p + 1 := by
    intro z
    rcases hdeg z with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  have hn : (Fintype.card (Line p) : ℝ) = p ^ 2 + p + 1 := by exact_mod_cast hv
  have hconst : ∀ c : ℝ, ∑ _z : Line p, c = Fintype.card (Line p) * c := fun c => by simp
  have s1 : (Fintype.card (Line p) : ℝ) * p ≤ ∑ z, ((polarity p).degree z : ℝ) := by
    rw [← hconst]; exact sum_le_sum fun z _ => (hle z).1
  have s2 : ∑ z, ((polarity p).degree z : ℝ) ≤ Fintype.card (Line p) * (p + 1) := by
    rw [← hconst]; exact sum_le_sum fun z _ => (hle z).2
  have s3 : (Fintype.card (Line p) : ℝ) * p ^ 2 ≤ ∑ z, ((polarity p).degree z : ℝ) ^ 2 := by
    rw [← hconst]
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (by linarith) (hle z).1 2
  have s4 : ∑ z, ((polarity p).degree z : ℝ) ^ 2 ≤ Fintype.card (Line p) * (p + 1) ^ 2 := by
    rw [← hconst]
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (by positivity) (hle z).2 2
  rw [hsum] at s1 s2
  have hm : 1 ≤ #(polarity p).edgeFinset := by
    have : (0 : ℝ) < #(polarity p).edgeFinset := by
      refine lt_of_lt_of_le ?_ hlow
      rw [hn]; positivity
    exact_mod_cast this
  refine ⟨hno, hedge, ?_, ?_, ?_, ?_, not_claim _ hm h0⟩
  · intro w hw
    rw [hret] at hw
    exact (mem_filter.mp hw).2
  · rw [hret]
    exact card_returning_le _
  · generalize (Fintype.card (Line p) : ℝ) = n at *
    have n0 : 0 < n := by rw [hn]; positivity
    have a1 : n ≤ 2 * (p : ℝ) ^ 2 := by rw [hn]; nlinarith
    have a2 : ((p : ℝ) + 1) ^ 2 ≤ 2 * n := by rw [hn]; nlinarith
    constructor <;> nlinarith
  · generalize (Fintype.card (Line p) : ℝ) = n at *
    have n0 : 0 < n := by rw [hn]; positivity
    have a1 : n ≤ 2 * (p : ℝ) ^ 2 := by rw [hn]; nlinarith
    have a2 : ((p : ℝ) + 1) ^ 2 ≤ 2 * n := by rw [hn]; nlinarith
    have b1 : (p : ℝ) ≤ density (polarity p) * n := by
      refine le_of_mul_le_mul_left ?_ n0; linarith
    have b2 : density (polarity p) * n ≤ p + 1 := by
      refine le_of_mul_le_mul_left ?_ n0; linarith
    have p0 : (0 : ℝ) ≤ p := by positivity
    rw [← mul_pow]
    constructor
    · calc 1 / 4 * n ^ 2 ≤ 1 / 4 * (2 * (p : ℝ) ^ 2) ^ 2 := by gcongr
        _ = (p : ℝ) ^ 4 := by ring
        _ ≤ _ := by gcongr
    · calc (density (polarity p) * n) ^ 4 ≤ ((p : ℝ) + 1) ^ 4 :=
            pow_le_pow_left₀ (p0.trans b1) b2 4
        _ = (((p : ℝ) + 1) ^ 2) ^ 2 := by ring
        _ ≤ (2 * n) ^ 2 := by gcongr
        _ = _ := by ring

end Polar

/-- Certifies `comb.extremal.false-four-cycles.witness`: the claim fails for one edge, and what is
true is the bound `p⁴n⁴ - 2n³`, whose second term is small for a fixed density. The second part
is the polarity graph of each prime number. -/
theorem witness :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        1 ≤ #G.edgeFinset →
          1 / 2 * density G ^ 4 * (Fintype.card V : ℝ) ^ 4 ≤ #(fourCycles G)) ∧
    (∀ (p : ℕ) [Fact p.Prime], PolarityExample p) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj], density G ^ 4 * (Fintype.card V : ℝ) ^ 4 -
        2 * (Fintype.card V : ℝ) ^ 3 ≤ #(fourCycles G)) ∧
    (∀ p : ℝ, 0 < p → Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 3 / (p ^ 4 * (n : ℝ) ^ 4))
      Filter.atTop (nhds 0)) :=
  ⟨fun h => not_claim ⊤ one_edge.1.ge one_edge.2 (h (Fin 2) ⊤),
    fun p _ => polarity_example p,
    fun _ _ _ _ G _ => what_is_true G, fun _ hp => second_term_small hp⟩

end Arche.Lessons.Extremal.FourCycles
