import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Point
open Set
open scoped Classical
noncomputable def mass (A : Set ℝ) : ℝ := if 0 ∈ A then 1 else 0

theorem certificate :
    mass (Ico 0 1) = 1 ∧
    ((fun x : ℝ => x + 1) '' Ico 0 1 = Ico 1 2 ∧ mass (Ico 1 2) = 0) ∧
    (¬ ∀ (A : Set ℝ) (t : ℝ), mass ((fun x => x + t) '' A) = mass A) ∧
    (∀ A B, Disjoint A B → mass (A ∪ B) = mass A + mass B) ∧
    ∀ A : ℕ → Set ℝ, Pairwise (fun i j => Disjoint (A i) (A j)) → HasSum (fun n => mass (A n)) (mass (⋃ n, A n)) := by
  classical
  have e : (fun x : ℝ => x + 1) '' Ico 0 1 = Ico 1 2 := by
    ext y
    simp only [mem_image,mem_Ico]
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      constructor <;> linarith
    · rintro ⟨h,k⟩
      exact ⟨y-1,⟨by linarith,by linarith⟩,by ring⟩
  refine ⟨by norm_num [mass],⟨e,by norm_num [mass]⟩,?_,?_,?_⟩
  · intro h
    specialize h (Ico 0 1) 1
    rw [e] at h
    norm_num [mass] at h
  · intro A B h
    simp only [mass,mem_union]
    rw [disjoint_left] at h
    split_ifs <;> grind
  intro A h
  by_cases z : 0 ∈ ⋃ n, A n
  · obtain ⟨i,hi⟩ := mem_iUnion.mp z
    rw [mass,if_pos z]
    apply hasSum_single i
    · intro j ne
      exact if_neg (fun hj => disjoint_left.mp (h ne) hj hi)
    · simp [mass,hi]
  · simpa [mass,z,show ∀ i, 0 ∉ A i from fun i hi => z (mem_iUnion.mpr ⟨i,hi⟩)] using
      (hasSum_zero (β := ℕ) (α := ℝ))
end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Point
