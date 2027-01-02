import Arche.Lessons.Astra.CatModelLTopologyCategories1.Normal
import Arche.Lessons.Cells.Complex

/-! The quotient topology on realisation agrees with the successive cell attachments. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Closed

open CategoryTheory Set Topology
open scoped Simplicial
open Arche.Lessons.SimplicialSets.Realisation Arche.Lessons.SimplicialSets.Simplices
open Arche.Lessons.Cells.Complex

universe u

variable {X : SSet.{u}}

private theorem closed_of_pieces (A : Set (Space X))
    (h : ∀ (m : ℕ) (x : X _⦋m⦌), IsClosed (pt x ⁻¹' A)) : IsClosed A := by
  apply (isQuotientMap_quot_mk (r := Glue X)).isClosed_preimage.mp
  exact isClosed_sigma_iff.mpr fun ⟨m, x⟩ => h m x

private theorem zero_coord {m : ℕ} (s : Simplex m) (hs : ¬ ∀ i, 0 < s.1 i) :
    ∃ i, s.1 i = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hs
  exact ⟨i, le_antisymm (not_lt.mp hi) (s.2.1 i)⟩

private theorem positive_zero (s : Simplex 0) : ∀ i, 0 < s.1 i := by
  have he : s.1 0 = 1 := by simpa using s.2.2
  intro i
  rw [show i = 0 by omega, he]
  exact zero_lt_one

variable (θ : ∀ n : ℕ, D n ≃ₜ Simplex n)
  (pos : ∀ n (z : D n), ‖z.1‖ < 1 ↔ ∀ i, 0 < (θ n z).1 i)

/-- The open cells of dimensions strictly below the bound. -/
def sk (X : SSet.{u}) (k : ℕ) : Set (Space X) :=
  {p | ∃ c : (Σ n, X.nonDegenerate n), c.1 < k ∧ ∃ z : D c.1, ‖z.1‖ < 1 ∧
    pt c.2.1 (θ c.1 z) = p}

include pos

/-- Degeneracies and zero coordinates both lower the dimension of a representative. -/
theorem mem_sk (m : ℕ) (x : X _⦋m⦌) (s : Simplex m) :
    pt x s ∈ sk θ X (m + 1) := by
  obtain ⟨⟨c,t⟩,_,hd,hp,he⟩ := Normal.reduce x s
  refine ⟨c, Nat.lt_succ_of_le hd, (θ c.1).symm t, (pos _ _).mpr ?_, ?_⟩
  · rw [Homeomorph.apply_symm_apply]
    exact hp
  · rw [Homeomorph.apply_symm_apply]
    exact he

/-- Above the given skeleton, the inverse image of the set on a nondegenerate
simplex is a finite union of closed sets from its faces. -/
theorem closed_attach
    (disjoint : ∀ {m n : ℕ} (x : X.nonDegenerate m) (y : X.nonDegenerate n)
      (s : Simplex m) (t : Simplex n), (∀ i, 0 < s.1 i) → (∀ i, 0 < t.1 i) →
        pt x.1 s = pt y.1 t → m = n)
    (k : ℕ) (A : Set (Space X)) (ha : A ⊆ sk θ X k)
    (hc : ∀ m < k, ∀ e : X.nonDegenerate m,
      IsClosed ((fun z => pt e.1 (θ m z)) ⁻¹' A)) : IsClosed A := by
  apply closed_of_pieces
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x
    by_cases hx : x ∈ X.nonDegenerate m
    · by_cases hm : m < k
      · exact (θ m).isClosed_preimage.mp (hc m hm ⟨x, hx⟩)
      have boundary : ∀ s : Simplex m, pt x s ∈ A → ¬ ∀ i, 0 < s.1 i := by
        intro s hs hp
        obtain ⟨c, hck, z, hz, he⟩ := ha hs
        exact hm ((disjoint c.2 ⟨x, hx⟩ _ _ ((pos _ _).mp hz) hp he) ▸ hck)
      cases m with
      | zero =>
        rw [show pt x ⁻¹' A = ∅ from eq_empty_of_forall_notMem
          (fun s hs => boundary s hs (positive_zero s))]
        exact isClosed_empty
      | succ m =>
        have e : pt x ⁻¹' A = ⋃ i : Fin (m + 2), push (SimplexCategory.δ i) ''
            (pt (pull (SimplexCategory.δ i) x) ⁻¹' A) := by
          ext s
          constructor
          · intro hs
            obtain ⟨i, hi⟩ := zero_coord s (boundary s hs)
            refine mem_iUnion.mpr ⟨i, drop i s hi, ?_, push_drop i s hi⟩
            rw [mem_preimage, pt_pull, push_drop]
            exact hs
          · intro hs
            obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hs
            rw [mem_preimage, ← pt_pull]
            exact ht
        rw [e]
        have : CompactSpace (Simplex m) := (θ m).compactSpace
        exact isClosed_iUnion_of_finite fun i =>
          ((ih m m.lt_succ_self (pull (SimplexCategory.δ i) x)).isCompact.image
            (push (SimplexCategory.δ i)).continuous).isClosed
    · obtain ⟨l, hl, α, y, rfl⟩ := (X.mem_degenerate_iff_notMem_nonDegenerate x).mpr hx
      have e : pt (pull α y) = (pt y) ∘ (push α) := funext (pt_pull α y)
      change IsClosed (pt (pull α y) ⁻¹' A)
      rw [e]
      exact (ih l hl y).preimage (push α).continuous

/-- Each simplex lies entirely in a finite-dimensional skeleton. -/
theorem closed_union (A : Set (Space X)) (h : ∀ n, IsClosed (A ∩ sk θ X n)) :
    IsClosed A := by
  refine closed_of_pieces A fun m x => ?_
  have e : pt x ⁻¹' A = pt x ⁻¹' (A ∩ sk θ X (m + 1)) := by
    ext s
    exact (and_iff_left (mem_sk θ pos m x s)).symm
  rw [e]
  exact (h _).preimage (continuous_pt x)

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Closed
