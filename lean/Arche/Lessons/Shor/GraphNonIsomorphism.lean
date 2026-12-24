import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The protocol for graph non-isomorphism

`logic.complexity.graph-non-isomorphism.proof`. Graphs are simple graphs on `Fin n`. The verifier's
random choices are the pairs `(b, π)` with `b : Bool` (`false` for `0`, `true` for `1`) and `π` a
permutation; each has the weight `1 / (2 · n!)`, so a probability is a count divided by `2 · n!`.
A prover is any function of what it has seen: in one round a function of `H`, in two rounds a
function of `H₁` for the first answer and of `H₁, H₂` for the second.
-/

open Finset Classical

namespace Arche.Lessons.Shor.GraphNonIsomorphism

variable {n : ℕ}

/-- The graph `π(G)`: `π i` and `π j` are joined exactly if `i` and `j` are joined in `G`. -/
def act (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.map π.toEmbedding

lemma act_adj (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (act π G).Adj (π i) (π j) ↔ G.Adj i j := by
  exact SimpleGraph.map_adj_apply (f := π.toEmbedding)

lemma act_act (π σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    act π (act σ G) = act (π * σ) G := by
  simp only [act, SimpleGraph.map_map]; rfl

/-- The graphs are isomorphic if `G₁ = π(G₀)` for some `π`. -/
def Iso (G₀ G₁ : SimpleGraph (Fin n)) : Prop := ∃ π : Equiv.Perm (Fin n), G₁ = act π G₀

/-- The graph `G_b`. -/
def pick (G₀ G₁ : SimpleGraph (Fin n)) (b : Bool) : SimpleGraph (Fin n) := if b then G₁ else G₀

/-- The choices `(b, π)` for which the prover's answer `P (π (G_b))` is `b`. -/
noncomputable def accepted (G₀ G₁ : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Bool) :
    Finset (Bool × Equiv.Perm (Fin n)) := by
  classical
  exact univ.filter fun ω => P (act ω.2 (pick G₀ G₁ ω.1)) = ω.1

/-- Step 1, part (a): for non-isomorphic graphs the prover that answers with the number of the
graph to which `H` is isomorphic makes the verifier accept for every choice. -/
theorem part_a (G₀ G₁ : SimpleGraph (Fin n)) (h : ¬ Iso G₀ G₁) :
    ∃ P : SimpleGraph (Fin n) → Bool, accepted G₀ G₁ P = univ := by
  classical
  refine ⟨fun H => decide (¬ ∃ π : Equiv.Perm (Fin n), act π G₀ = H), ?_⟩
  ext ⟨b, π⟩
  simp only [accepted, mem_filter, mem_univ, true_and, iff_true]
  cases b with
  | false => simp [pick]
  | true =>
    simp only [pick, ite_true, decide_eq_true_eq]
    rintro ⟨ρ, hρ⟩
    apply h
    refine ⟨π⁻¹ * ρ, ?_⟩
    rw [← act_act, hρ, act_act, inv_mul_cancel]
    simp [act]

/-- Step 2, the count: if `G₁ = σ(G₀)`, then for every graph `H` there are as many `π` with
`π(G₁) = H` as with `π(G₀) = H`, since `π ↦ π σ` is a bijection between them. -/
lemma count_eq (G₀ : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (H : SimpleGraph (Fin n)) :
    #(univ.filter fun π : Equiv.Perm (Fin n) => act π (act σ G₀) = H) =
      #(univ.filter fun π : Equiv.Perm (Fin n) => act π G₀ = H) := by
  classical
  refine card_bij (fun π _ => π * σ) ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    rwa [← act_act]
  · intro π _ π' _ h; exact mul_right_cancel h
  · intro ρ hρ
    refine ⟨ρ * σ⁻¹, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    rw [act_act, inv_mul_cancel_right, hρ]

/-- The number of `π` with a given answer, sorted by the graph `H` that is sent. -/
lemma card_answer (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Bool) (c : Bool) :
    #(univ.filter fun π : Equiv.Perm (Fin n) => P (act π G) = c) =
      ∑ H ∈ univ.filter (fun H => P H = c), #(univ.filter fun π : Equiv.Perm (Fin n) => act π G = H) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun π => act π G) (t := univ.filter (fun H => P H = c))]
  · refine sum_congr rfl fun H hH => ?_
    congr 1; ext π
    simp only [mem_filter, mem_univ, true_and] at hH ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hH, h⟩
  · intro π hπ; simpa using hπ

/-- Step 2, part (b): if `G₀` and `G₁` are isomorphic, then for every prover exactly half of the
`2 · n!` choices are accepted: the verifier accepts with the probability `1/2`. -/
theorem part_b (G₀ G₁ : SimpleGraph (Fin n)) (h : Iso G₀ G₁) (P : SimpleGraph (Fin n) → Bool) :
    2 * #(accepted G₀ G₁ P) = #(univ : Finset (Bool × Equiv.Perm (Fin n))) := by
  classical
  obtain ⟨σ, rfl⟩ := h
  -- split by `b`
  have hsplit : #(accepted G₀ (act σ G₀) P) =
      #(univ.filter fun π : Equiv.Perm (Fin n) => P (act π G₀) = false) +
      #(univ.filter fun π : Equiv.Perm (Fin n) => P (act π (act σ G₀)) = true) := by
    rw [accepted, card_filter, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [pick, Bool.false_eq_true, ite_false, ite_true]
    ring
  -- for each `H` the two counts agree, and the answer is a function of `H`
  have hhalf : #(accepted G₀ (act σ G₀) P) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [hsplit, card_answer, card_answer]
    simp_rw [count_eq]
    rw [← sum_union (by rw [disjoint_left]; intro H h1 h2; simp_all)]
    have : (univ.filter fun H => P H = false) ∪ (univ.filter fun H => P H = true) = univ := by
      ext H; cases P H <;> simp_all
    rw [this, ← card_eq_sum_card_fiberwise (fun π _ => mem_univ (act π G₀)), card_univ]
  rw [hhalf, card_univ, Fintype.card_prod, Fintype.card_bool]

/-- The choices `(b₁, π₁, b₂, π₂)` of two independent questions for which both answers are right;
the second answer may depend on both graphs sent. -/
noncomputable def accepted₂ (G₀ G₁ : SimpleGraph (Fin n)) (P₁ : SimpleGraph (Fin n) → Bool)
    (P₂ : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Bool) :
    Finset ((Bool × Equiv.Perm (Fin n)) × (Bool × Equiv.Perm (Fin n))) := by
  classical
  exact univ.filter fun ω => P₁ (act ω.1.2 (pick G₀ G₁ ω.1.1)) = ω.1.1 ∧
    P₂ (act ω.1.2 (pick G₀ G₁ ω.1.1)) (act ω.2.2 (pick G₀ G₁ ω.2.1)) = ω.2.1

/-- `logic.complexity.graph-non-isomorphism.proof`: parts (a) and (b) for one question, and step 3
for two independent questions: different graphs are always accepted with a suitable prover, and
isomorphic ones are accepted for exactly a quarter of the choices, whatever the prover does. -/
theorem certificate (G₀ G₁ : SimpleGraph (Fin n)) :
    (¬ Iso G₀ G₁ → ∃ P, accepted G₀ G₁ P = univ) ∧
    (Iso G₀ G₁ → ∀ P, 2 * #(accepted G₀ G₁ P) = #(univ : Finset (Bool × Equiv.Perm (Fin n)))) ∧
    (¬ Iso G₀ G₁ → ∃ P₁ P₂, accepted₂ G₀ G₁ P₁ P₂ = univ) ∧
    (Iso G₀ G₁ → ∀ P₁ P₂, 4 * #(accepted₂ G₀ G₁ P₁ P₂) =
      #(univ : Finset ((Bool × Equiv.Perm (Fin n)) × (Bool × Equiv.Perm (Fin n))))) := by
  classical
  refine ⟨part_a G₀ G₁, part_b G₀ G₁, ?_, ?_⟩
  · intro h
    obtain ⟨P, hP⟩ := part_a G₀ G₁ h
    refine ⟨P, fun _ => P, ?_⟩
    ext ω
    have h1 : ω.1 ∈ accepted G₀ G₁ P := hP ▸ mem_univ _
    have h2 : ω.2 ∈ accepted G₀ G₁ P := hP ▸ mem_univ _
    simp only [accepted, mem_filter, mem_univ, true_and] at h1 h2
    simp [accepted₂, h1, h2]
  · intro h P₁ P₂
    -- the second question is independent of the first: for each first round, half are accepted
    have hc : #(accepted₂ G₀ G₁ P₁ P₂) = #(accepted G₀ G₁ P₁) * Fintype.card (Equiv.Perm (Fin n)) := by
      have hin : ∀ ω₁ : Bool × Equiv.Perm (Fin n),
          ∑ ω₂ : Bool × Equiv.Perm (Fin n),
            (if P₂ (act ω₁.2 (pick G₀ G₁ ω₁.1)) (act ω₂.2 (pick G₀ G₁ ω₂.1)) = ω₂.1 then 1 else 0)
            = Fintype.card (Equiv.Perm (Fin n)) := by
        intro ω₁
        have := part_b G₀ G₁ h (P₂ (act ω₁.2 (pick G₀ G₁ ω₁.1)))
        rw [card_univ, Fintype.card_prod, Fintype.card_bool, accepted, card_filter] at this
        omega
      rw [accepted₂, accepted, card_filter, card_filter, Fintype.sum_prod_type, sum_mul]
      refine Fintype.sum_congr _ _ fun ω₁ => ?_
      rw [← hin ω₁, mul_sum]
      refine Fintype.sum_congr _ _ fun ω₂ => ?_
      split_ifs <;> simp_all
    have hb := part_b G₀ G₁ h P₁
    rw [card_univ, Fintype.card_prod, Fintype.card_bool] at hb
    rw [hc, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    calc 4 * (#(accepted G₀ G₁ P₁) * Fintype.card (Equiv.Perm (Fin n)))
        = (2 * #(accepted G₀ G₁ P₁)) * (2 * Fintype.card (Equiv.Perm (Fin n))) := by ring
      _ = _ := by rw [hb]


end Arche.Lessons.Shor.GraphNonIsomorphism
