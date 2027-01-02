import Arche.Lessons.Astra.ClaimsHelly1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsHelly1.Push
noncomputable section

open Shared Metric
variable {ι : Type*}

def copy (K : Set Plane) (x : Plane) := (fun v => x + v) '' K

lemma inside (s : Finset ι) (size : 3 ≤ s.card) (K : Set Plane) (C : ι → Set Plane)
    (cv : ∀ i ∈ s, Convex ℝ (C i))
    (h : ∀ t ⊆ s, t.card = 3 → ∃ x, ∀ i ∈ t, copy K x ⊆ C i) :
    ∃ x, ∀ i ∈ s, copy K x ⊆ C i := by
  refine meet s (fun i => {x | copy K x ⊆ C i}) (by simp) size ?_ h
  intro i hi x hx y hy a b ha hb e
  rintro _ ⟨v,hv,rfl⟩
  have eq : a • x + b • y + v = a • (x+v) + b • (y+v) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul]
  dsimp only
  rw [eq]
  exact cv i hi (hx ⟨v,hv,rfl⟩) (hy ⟨v,hv,rfl⟩) ha hb e

theorem cookies (s : Finset ι) (size : 3 ≤ s.card) (K : Set Plane) :
    (Convex ℝ K → ∀ p : ι → Plane,
      (∀ t ⊆ s, t.card = 3 → ∃ x, ∀ i ∈ t, p i ∈ copy K x) →
      ∃ x, ∀ i ∈ s, p i ∈ copy K x) ∧
    (∀ C : ι → Set Plane, (∀ i ∈ s, Convex ℝ (C i)) →
      (∀ t ⊆ s, t.card = 3 → ∃ x, ∀ i ∈ t, copy K x ⊆ C i) →
      ∃ x, ∀ i ∈ s, copy K x ⊆ C i) := by
  refine ⟨?_,inside s size K⟩
  intro cv p h
  refine meet s (fun i => {x | p i ∈ copy K x}) (by simp) size ?_ h
  rintro i _ x ⟨u,hu,eu⟩ y ⟨v,hv,ev⟩ a b ha hb e
  refine ⟨a • u + b • v,cv hu hv ha hb e,?_⟩
  dsimp only at eu ev
  change a • x + b • y + (a • u + b • v) = _
  rw [add_add_add_comm,← smul_add,← smul_add,eu,ev,← add_smul,e,one_smul]

theorem disc (s : Finset ι) (size : 3 ≤ s.card) (r : ℝ) (C : ι → Set Plane)
    (cv : ∀ i ∈ s, Convex ℝ (C i))
    (h : ∀ t ⊆ s, t.card = 3 → ∃ x, ∀ i ∈ t, closedBall x r ⊆ C i) :
    ∃ x, ∀ i ∈ s, closedBall x r ⊆ C i := by
  have eq (x : Plane) : closedBall x r = copy (closedBall 0 r) x := by
    ext y
    constructor
    · intro hy
      exact ⟨y-x,by simpa [mem_closedBall,dist_eq_norm] using hy,add_sub_cancel _ _⟩
    · rintro ⟨v,hv,rfl⟩
      simpa [mem_closedBall,dist_eq_norm] using hv
  obtain ⟨x,hx⟩ := inside s size (closedBall 0 r) C cv (by
    intro t sub card
    obtain ⟨x,hx⟩ := h t sub card
    exact ⟨x,fun i hi => (eq x) ▸ hx i hi⟩)
  exact ⟨x,fun i hi => (eq x).symm ▸ hx i hi⟩

end
end Arche.Lessons.Astra.ClaimsHelly1.Push
