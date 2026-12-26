import Arche.Lessons.Probabilistic.Shared
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card

/-! The crossing lemma for a set of pairs of edges, with the one property of drawings that its
proof needs as a hypothesis. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.Crossing
open Arche.Lessons.Probabilistic.Shared

variable {V : Type*} [Fintype V]

/-- The edges of `G` with both ends in `U`. Their number is `e_U`. -/
def within (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ U

/-- The pairs of `X` whose two edges have all their ends in `U`. Their number is `x_U`. -/
def pairsWithin (X : Finset (Sym2 (Sym2 V))) (U : Finset V) : Finset (Sym2 (Sym2 V)) :=
  X.filter fun x => ∀ e ∈ x, e.toFinset ⊆ U

/-- Step 1. `e_U ≤ x_U + 3 |U|`: one edge is removed from each pair. -/
lemma step1 (G : SimpleGraph V) (X : Finset (Sym2 (Sym2 V)))
    (plane : ∀ (U : Finset V) (F : Finset (Sym2 V)),
      (∀ e ∈ F, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U) →
      (∀ e ∈ F, ∀ f ∈ F, s(e, f) ∉ X) → #F ≤ 3 * #U) (U : Finset V) :
    #(within G U) ≤ #(pairsWithin X U) + 3 * #U := by
  -- the edge that is removed from a pair
  let one (x : Sym2 (Sym2 V)) : Sym2 V := (Quot.out x).1
  have one_mem (x) : one x ∈ x := Sym2.out_fst_mem x
  have left := plane U (within G U \ (pairsWithin X U).image one)
    (fun e he => by
      have h := mem_filter.mp (mem_sdiff.mp he).1
      exact ⟨by simpa using h.1, fun v hv => h.2 (Sym2.mem_toFinset.mpr hv)⟩)
    (fun e he f hf hx => by
      have he' := mem_sdiff.mp he
      have hf' := mem_sdiff.mp hf
      have hp : s(e, f) ∈ pairsWithin X U := mem_filter.mpr ⟨hx, fun g hg => by
        rcases Sym2.mem_iff.mp hg with rfl | rfl
        · exact (mem_filter.mp he'.1).2
        · exact (mem_filter.mp hf'.1).2⟩
      rcases Sym2.mem_iff.mp (one_mem s(e, f)) with h | h
      · exact he'.2 (mem_image.mpr ⟨_, hp, h⟩)
      · exact hf'.2 (mem_image.mpr ⟨_, hp, h⟩))
  have a := le_card_sdiff ((pairsWithin X U).image one) (within G U)
  have b : #((pairsWithin X U).image one) ≤ #(pairsWithin X U) := card_image_le
  omega

/-- Step 2, the means for a random set `U`: `p² e ≤ p⁴ |X| + 3 p n`. -/
lemma means (G : SimpleGraph V) (X : Finset (Sym2 (Sym2 V)))
    (hX : ∀ e f, s(e, f) ∈ X → e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ ∀ v, ¬ (v ∈ e ∧ v ∈ f))
    (weak : ∀ U : Finset V, #(within G U) ≤ #(pairsWithin X U) + 3 * #U)
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    p ^ 2 * #G.edgeFinset ≤ p ^ 4 * #X + 3 * (p * Fintype.card V) := by
  let q : V → ℝ := fun _ => p
  have two (e) (he : e ∈ G.edgeSet) : #e.toFinset = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet he)
  -- the mean of `|U|`
  have m1 : mean q (fun U => (#U : ℝ)) = p * Fintype.card V := by
    have h := mean_card q univ fun v U => {v} ⊆ U
    simp only [contains, prod_const, card_singleton, pow_one, sum_const, card_univ,
      nsmul_eq_mul, q] at h
    rw [mul_comm]
    simpa [q] using h
  -- the mean of `e_U`
  have m2 : mean q (fun U => (#(within G U) : ℝ)) = p ^ 2 * #G.edgeFinset := by
    unfold within
    rw [mean_card q G.edgeFinset fun (e : Sym2 V) U => e.toFinset ⊆ U,
      sum_congr rfl (g := fun _ => p ^ 2)
      fun e he => by rw [contains, prod_const, two e (by simpa using he)]]
    simp [mul_comm]
  -- the mean of `x_U`: a pair has four different ends
  have m3 : mean q (fun U => (#(pairsWithin X U) : ℝ)) = p ^ 4 * #X := by
    unfold pairsWithin
    rw [mean_card q X fun (x : Sym2 (Sym2 V)) U => ∀ e ∈ x, e.toFinset ⊆ U,
      sum_congr rfl (g := fun _ => p ^ 4) ?_]
    · simp [mul_comm]
    intro x
    induction x using Sym2.ind with | _ e f => ?_
    intro hx
    obtain ⟨he, hf, hd⟩ := hX e f hx
    have dis : Disjoint e.toFinset f.toFinset := disjoint_left.mpr fun v h1 h2 =>
      hd v ⟨Sym2.mem_toFinset.mp h1, Sym2.mem_toFinset.mp h2⟩
    have : (fun U : Finset V => ∀ g ∈ s(e, f), g.toFinset ⊆ U) =
        fun U => e.toFinset ∪ f.toFinset ⊆ U := by
      funext U; simp [union_subset_iff]
    rw [this, contains, prod_const, card_union_of_disjoint dis, two e he, two f hf]
  have h := mean_mono (p := q) (fun _ => p0) (fun _ => p1)
    (f := fun U => (#(within G U) : ℝ)) (g := fun U => (#(pairsWithin X U) : ℝ) + 3 * #U)
    fun U => by exact_mod_cast weak U
  rwa [mean_add, mean_mul, m1, m2, m3] at h

/-- geo.incidence.crossing.proof. `X` is a set of unordered pairs of edges without a common end.
If each set `F` of edges between vertices of `U` that contains no pair of `X` has at most `3 |U|`
elements, then `|X| ≥ e - 3 n`, and `|X| ≥ e³ / (64 n²)` for `e ≥ 4 n`. -/
theorem crossing (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) (X : Finset (Sym2 (Sym2 V)))
    (hX : ∀ e f, s(e, f) ∈ X → e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ ∀ v, ¬ (v ∈ e ∧ v ∈ f))
    (plane : ∀ (U : Finset V) (F : Finset (Sym2 V)),
      (∀ e ∈ F, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U) →
      (∀ e ∈ F, ∀ f ∈ F, s(e, f) ∉ X) → #F ≤ 3 * #U) :
    (#G.edgeFinset : ℤ) - 3 * Fintype.card V ≤ #X ∧
    (4 * Fintype.card V ≤ #G.edgeFinset →
      (#G.edgeFinset : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ #X) := by
  have weak := step1 G X plane
  constructor
  · -- `U` is the set of all vertices
    have h := weak univ
    simp only [within, pairsWithin, subset_univ, implies_true, filter_true, card_univ] at h
    omega
  · intro he
    have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have he' : (4 : ℝ) * Fintype.card V ≤ #G.edgeFinset := by exact_mod_cast he
    have e0 : (0 : ℝ) < #G.edgeFinset := by linarith
    have h := means G X hX weak (4 * Fintype.card V / #G.edgeFinset) (by positivity)
      ((div_le_one e0).mpr he')
    set n : ℝ := (Fintype.card V : ℝ)
    set e : ℝ := (#G.edgeFinset : ℝ)
    calc e ^ 3 / (64 * n ^ 2) = e / (4 * n / e) ^ 2 - 3 * n / (4 * n / e) ^ 3 := by
          field_simp; ring
      _ ≤ (#X : ℝ) := by
          have p0 : 0 < 4 * n / e := by positivity
          generalize 4 * n / e = p at h p0
          rw [show e / p ^ 2 - 3 * n / p ^ 3 = (p ^ 2 * e - 3 * (p * n)) / p ^ 4 by field_simp,
            div_le_iff₀ (by positivity)]
          linarith

end Arche.Lessons.Next.N10Incidence.Crossing
