import Arche.Lessons.HardTours.CoverMatching
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Covers and independent sets

The complements of the vertex covers are the independent sets. For separate edges the cover from a
matching is everything, and its complement is empty.
-/

namespace Arche.Lessons.Next.N13NearlyBest.CoverIndependent

open Finset
open HardTours.CoverMatching

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- Step 1: `C` is not a cover exactly if some edge has both ends outside `C`. -/
lemma cover_iff [Fintype V] [DecidableEq V] {C : Finset V} :
    IsCover G C ↔ G.IsIndepSet (Cᶜ : Finset V) := by
  rw [← not_iff_not]
  have h1 : ¬ IsCover G C ↔ ∃ u v, G.Adj u v ∧ u ∉ C ∧ v ∉ C := by simp [IsCover]
  rw [h1]
  constructor
  · rintro ⟨u, v, e, hu, hv⟩ h
    exact h (mem_coe.mpr (mem_compl.mpr hu)) (mem_coe.mpr (mem_compl.mpr hv)) e.ne e
  · intro h
    by_contra no
    push Not at no
    exact h fun u hu v hv _ e => by
      rw [mem_coe, mem_compl] at hu hv
      exact hv (no u v e hu)

/-- Part (a): the sum of the two numbers. -/
lemma alpha_add_tau (G : SimpleGraph V) : G.indepNum + tau G = Fintype.card V := by
  -- the complement of a largest independent set is a cover, and conversely
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨C, hC, e⟩ := exists_tau G
  have h1 := tau_le (cover_iff.mpr (by rw [compl_compl]; exact hI.isIndepSet) : IsCover G Iᶜ)
  have h2 := (cover_iff.mp hC).card_le_indepNum
  have h3 := card_add_card_compl I
  have h4 := card_add_card_compl C
  rw [hI.card_eq] at h3
  omega

/-- `G` consists of `2r` vertices and `r` edges without common ends. -/
structure Separate (G : SimpleGraph V) (r : ℕ) (E : Finset (Sym2 V)) : Prop where
  edges : ∀ e, e ∈ E ↔ e ∈ G.edgeSet
  matching : IsMatching G E
  card_edges : #E = r
  card_vertices : Fintype.card V = 2 * r

variable {r : ℕ} {E : Finset (Sym2 V)}

/-- The only matching that cannot be enlarged consists of all edges, and their ends are all
vertices. -/
lemma maximal_eq (h : Separate G r E) {M : Finset (Sym2 V)} (hM : IsMaximal G M) :
    M = E ∧ ends M = univ := by
  have e : M = E := by
    refine Subset.antisymm (fun e he => (h.edges e).mpr (hM.1.1 e he)) fun e he => ?_
    have sub : insert e M ⊆ E := insert_subset he fun f hf => (h.edges f).mpr (hM.1.1 f hf)
    exact hM.2 e ((h.edges e).mp he) ⟨fun f hf => (h.edges f).mp (sub hf),
      fun f hf g hg => h.matching.2 f (sub hf) g (sub hg)⟩
  subst e
  exact ⟨rfl, card_eq_iff_eq_univ _ |>.mp (by
    rw [card_ends h.matching, h.card_edges, h.card_vertices])⟩

/-- Step 2: the largest independent set. -/
lemma alpha_eq (h : Separate G r E) : G.indepNum = r := by
  classical
  refine le_antisymm ?_ ?_
  · -- an independent set contains at most one end of each edge, and each vertex is such an end
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have all : ends E = univ := (card_eq_iff_eq_univ _).mp (by
      rw [card_ends h.matching, h.card_edges, h.card_vertices])
    have ex : ∀ v, ∃ e ∈ E, v ∈ e := fun v => mem_ends.mp (all ▸ mem_univ v)
    choose f hf hv using ex
    rw [← hI.card_eq, ← h.card_edges]
    refine card_le_card_of_injOn f (fun v _ => hf v) fun u hu v hv' e => ?_
    by_contra ne
    have : f u = s(u, v) := (Sym2.mem_and_mem_iff ne).mp ⟨hv u, e ▸ hv v⟩
    exact hI.isIndepSet hu hv' ne ((h.edges _).mp (this ▸ hf u))
  · -- choose one end of each edge
    have ex (e : Sym2 V) : ∃ v, v ∈ e := by
      induction e using Sym2.inductionOn with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    choose f hf using ex
    have inj : Set.InjOn f E := fun e he g hg eq =>
      h.matching.2 e he g hg (f e) (hf e) (eq ▸ hf g)
    have ind : G.IsIndepSet (E.image f : Finset V) := by
      intro u hu v hv ne e
      simp only [coe_image, Set.mem_image, mem_coe] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      have he := (h.edges _).mpr ((G.mem_edgeSet).mpr e)
      have h1 := h.matching.2 a ha _ he _ (hf a) (Sym2.mem_mk_left _ _)
      have h2 := h.matching.2 b hb _ he _ (hf b) (Sym2.mem_mk_right _ _)
      exact ne (congrArg f (h1.trans h2.symm))
    rw [← h.card_edges, ← card_image_of_injOn inj]
    exact ind.card_le_indepNum

/-- Such a graph exists for each `r`. -/
lemma exists_separate (r : ℕ) : ∃ (G : SimpleGraph (Fin r × Bool)) (E : Finset _),
    Separate G r E := by
  let G : SimpleGraph (Fin r × Bool) :=
    { Adj := fun x y => x.1 = y.1 ∧ x.2 ≠ y.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  let f (i : Fin r) : Sym2 (Fin r × Bool) := s((i, false), (i, true))
  have mem (i : Fin r) (v : Fin r × Bool) (h : v ∈ f i) : v.1 = i := by
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> rfl
  have edge (e) : e ∈ univ.image f ↔ e ∈ G.edgeSet := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      simp only [mem_image, mem_univ, true_and, SimpleGraph.mem_edgeSet, f, G, Sym2.eq_iff,
        Prod.mk.injEq]
      cases a <;> cases b <;> simp [eq_comm]
  have inj : Function.Injective f := fun i j e => by
    have := mem j (i, false) (e ▸ Sym2.mem_mk_left _ _); exact this
  refine ⟨G, univ.image f, edge, ⟨fun e he => (edge e).mp he, ?_⟩, ?_, ?_⟩
  · intro e he g hg v hv hv'
    simp only [mem_image, mem_univ, true_and] at he hg
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := hg
    rw [← mem i v hv, ← mem j v hv']
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · simp [mul_comm]

/-- comb.approx.cover-and-independent.proof. (a) Complements, and the smallest cover and the largest
independent set. (b) For `r` separate edges: the numbers, the only matching to which no edge can be
added, the cover from it, and its empty complement, which is no approximation. Such graphs exist. -/
theorem cover_and_independent :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ C : Finset V, IsCover G C ↔ G.IsIndepSet (Cᶜ : Finset V)) ∧
      G.indepNum + tau G = Fintype.card V) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (E : Finset (Sym2 V)),
      1 ≤ r → Separate G r E → G.indepNum = r ∧ tau G = r ∧ IsMaximal G E ∧
        ∀ M, IsMaximal G M → IsCover G (ends M) ∧ ends M = univ ∧ #(ends M) = 2 * r ∧
          (ends M)ᶜ = ∅ ∧ ∀ β : ℝ, 0 < β → (#(ends M)ᶜ : ℝ) < β * G.indepNum) ∧
    ∀ r, ∃ (G : SimpleGraph (Fin r × Bool)) (E : Finset _), Separate G r E := by
  refine ⟨fun V _ _ G => ⟨fun C => cover_iff, alpha_add_tau G⟩, fun V _ _ G r E hr h => ?_,
    exists_separate⟩
  have a := alpha_eq h
  have s := alpha_add_tau G
  rw [a, h.card_vertices] at s
  refine ⟨a, by omega, ⟨h.matching, fun e he _ => (h.edges e).mpr he⟩, fun M hM => ?_⟩
  have e := (maximal_eq h hM).2
  refine ⟨cover_of_maximal hM, e, by rw [e, card_univ, h.card_vertices], by simp [e],
    fun β hβ => ?_⟩
  have : (0 : ℝ) < r := by exact_mod_cast hr
  rw [e, a]; simp; positivity

end Arche.Lessons.Next.N13NearlyBest.CoverIndependent
