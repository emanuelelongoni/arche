import Mathlib
import Arche.Lessons.RandomGraphs.Shared

/-! Auxiliary for the folder `RandomGraphs`: the pairs inside a set of vertices and the pairs that
meet it, with their numbers and the probability that all or none of them are edges. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Pairs
open Arche.Lessons.RandomGraphs.Shared

variable {V : Type} [Fintype V]

/-- The pairs of different elements of `S`. -/
def inside (S : Finset V) : Finset (Sym2 V) := S.offDiag.image (Function.uncurry Sym2.mk)

omit [Fintype V] in
@[simp] lemma mem_inside {S : Finset V} {u v : V} :
    s(u, v) ∈ inside S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp only [inside, mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair,
    Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · exact fun h => ⟨u, v, h, .inl ⟨rfl, rfl⟩⟩

omit [Fintype V] in
lemma not_isDiag_of_mem_inside {S : Finset V} : ∀ e ∈ inside S, ¬ e.IsDiag := by
  intro e
  induction e with | _ u v => exact fun h => (mem_inside.mp h).2.2

omit [Fintype V] in
lemma card_inside (S : Finset V) : #(inside S) = (#S).choose 2 := Sym2.card_image_offDiag S

omit [Fintype V] in
lemma isClique_iff (G : SimpleGraph V) (S : Finset V) :
    G.IsClique S ↔ ∀ e ∈ inside S, e ∈ G.edgeSet := by
  refine ⟨fun h e => ?_, fun h u hu v hv n => h s(u, v) (mem_inside.mpr ⟨hu, hv, n⟩)⟩
  induction e with
  | _ u v =>
    intro he
    obtain ⟨hu, hv, n⟩ := mem_inside.mp he
    exact h hu hv n

omit [Fintype V] in
lemma isIndepSet_iff (G : SimpleGraph V) (S : Finset V) :
    G.IsIndepSet S ↔ ∀ e ∈ inside S, e ∉ G.edgeSet := by
  refine ⟨fun h e => ?_, fun h u hu v hv n => h s(u, v) (mem_inside.mpr ⟨hu, hv, n⟩)⟩
  induction e with
  | _ u v =>
    intro he
    obtain ⟨hu, hv, n⟩ := mem_inside.mp he
    exact h hu hv n

/-- The probability that all pairs in `S` are joined. -/
lemma prob_isClique (p : ℝ) (S : Finset V) :
    prob p (fun G : SimpleGraph V => G.IsClique (S : Set V)) = p ^ (#S).choose 2 := by
  simp only [isClique_iff, ← card_inside]
  exact contains p _ not_isDiag_of_mem_inside

/-- The probability that no pair in `S` is joined. -/
lemma prob_isIndepSet (p : ℝ) (S : Finset V) :
    prob p (fun G : SimpleGraph V => G.IsIndepSet (S : Set V)) = (1 - p) ^ (#S).choose 2 := by
  simp only [isIndepSet_iff, ← card_inside]
  exact avoids p _ not_isDiag_of_mem_inside

/-- The pairs that meet `S`. -/
def touching (S : Finset V) : Finset (Sym2 V) := inside univ \ inside Sᶜ

lemma mem_touching {S : Finset V} {u v : V} :
    s(u, v) ∈ touching S ↔ u ≠ v ∧ (u ∈ S ∨ v ∈ S) := by
  simp only [touching, Finset.mem_sdiff, mem_inside, mem_univ, mem_compl]
  tauto

lemma not_isDiag_of_mem_touching {S : Finset V} : ∀ e ∈ touching S, ¬ e.IsDiag :=
  fun e he => not_isDiag_of_mem_inside e (Finset.mem_sdiff.mp he).1

/-- `k (n - k) + k.choose 2` pairs meet a set of `k` vertices. -/
lemma card_touching (S : Finset V) :
    #(touching S) = #S * (Fintype.card V - #S) + (#S).choose 2 := by
  have sub : inside Sᶜ ⊆ inside univ := image_subset_image (offDiag_mono (subset_univ _))
  have le := card_le_univ S
  rw [touching, card_sdiff_of_subset sub, card_inside, card_inside, card_compl, card_univ]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le le
  rw [hm, Nat.add_sub_cancel_left]
  have : (#S + m).choose 2 = #S * m + (#S).choose 2 + m.choose 2 := by
    have h : ((#S + m).choose 2 : ℚ) = #S * m + (#S).choose 2 + m.choose 2 := by
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]; push_cast; ring
    exact_mod_cast h
  omega

end Arche.Lessons.RandomGraphs.Pairs
