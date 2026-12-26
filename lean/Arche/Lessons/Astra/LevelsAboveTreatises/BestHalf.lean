import Arche.Lessons.Convex.Duality

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestHalf
open Finset Matrix Arche.Lessons.Convex.Duality
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
noncomputable section

/-- One column per domino position. -/
def incidence (a b : E → V) : Matrix V E ℝ := Matrix.of fun v e =>
  (if a e = v then 1 else 0) + (if b e = v then 1 else 0)

def pack (a b : E → V) (x : E → ℝ) :=
  0 ≤ x ∧ ∀ v, (∑ e, ((if a e = v then x e else 0) + (if b e = v then x e else 0))) ≤ 1

def cover (a b : E → V) (y : V → ℝ) := 0 ≤ y ∧ ∀ e, 1 ≤ y (a e) + y (b e)

omit [Fintype V] in
lemma packing (a b : E → V) (x : E → ℝ) : pack a b x ↔ x ∈ X (incidence a b) 1 := by
  apply and_congr_right
  intro _
  change _ ↔ ∀ v, (incidence a b *ᵥ x) v ≤ 1
  simp [incidence,mulVec,dotProduct,add_mul]

omit [Fintype E] in
lemma covering (a b : E → V) (y : V → ℝ) : cover a b y ↔ y ∈ Y (incidence a b) 1 := by
  apply and_congr_right
  intro _
  change _ ↔ ∀ e, 1 ≤ ((incidence a b)ᵀ *ᵥ y) e
  simp [incidence,mulVec,dotProduct,add_mul,sum_add_distrib]

theorem inequality (a b : E → V) (x : E → ℝ) (y : V → ℝ)
    (hx : pack a b x) (hy : cover a b y) : (∑ e, x e) ≤ ∑ v, y v := by
  simpa only [one_dotProduct] using weak (incidence a b) 1 1
    ((packing a b x).mp hx) ((covering a b y).mp hy)

theorem meet (a b : E → V) :
    ∃ M, IsGreatest ((fun x => ∑ e, x e) '' {x | pack a b x}) M ∧
      IsLeast ((fun y => ∑ v, y v) '' {y | cover a b y}) M := by
  have h0 : pack a b 0 := by simp [pack]
  have h1 : cover a b 1 := by simp [cover]
  have bounded : BddAbove (((1:E → ℝ) ⬝ᵥ ·) '' X (incidence a b) 1) := by
    refine ⟨∑ _ : V, (1:ℝ),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    dsimp only
    rw [one_dotProduct]
    exact inequality a b x 1 ((packing _ _ _).mpr hx) h1
  have h := (duality (incidence a b) 1 1).2 ⟨_,(packing _ _ _).mp h0⟩ bounded
  simp only [packing,covering,Set.ofPred_mem_eq]
  simpa only [one_dotProduct] using h

/-- In a triangle each pair of edges meets, and each pair of vertices
is an edge. Coordinates give the three edge loads or three vertex marks. -/
theorem triangle :
    IsGreatest {k : ℕ | ∃ x y z : ℕ, x+y ≤ 1 ∧ y+z ≤ 1 ∧ z+x ≤ 1 ∧ k = x+y+z} 1 ∧
    IsLeast {k : ℕ | ∃ x y z : ℕ, 1 ≤ x+y ∧ 1 ≤ y+z ∧ 1 ≤ z+x ∧ k = x+y+z} 2 ∧
    IsGreatest {k : ℝ | ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      x+y ≤ 1 ∧ y+z ≤ 1 ∧ z+x ≤ 1 ∧ k = x+y+z} (3/2) ∧
    IsLeast {k : ℝ | ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      1 ≤ x+y ∧ 1 ≤ y+z ∧ 1 ≤ z+x ∧ k = x+y+z} (3/2) := by
  refine ⟨⟨⟨1,0,0,by norm_num⟩,?_⟩,⟨⟨1,1,0,by norm_num⟩,?_⟩,
    ⟨⟨1/2,1/2,1/2,by norm_num⟩,?_⟩,⟨⟨1/2,1/2,1/2,by norm_num⟩,?_⟩⟩
  · rintro _ ⟨x,y,z,a,b,c,rfl⟩; omega
  · rintro _ ⟨x,y,z,a,b,c,rfl⟩; omega
  · rintro _ ⟨x,y,z,_,_,_,a,b,c,rfl⟩; linarith
  · rintro _ ⟨x,y,z,_,_,_,a,b,c,rfl⟩; linarith

end
end Arche.Lessons.Astra.LevelsAboveTreatises.BestHalf
