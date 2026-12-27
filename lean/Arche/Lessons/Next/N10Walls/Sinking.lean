import Arche.Lessons.Next.N10Walls.CutCube
import Arche.Lessons.Next.N10Walls.Simple

/-! geo.walls.eg-sinking: the arriving edges and the numbers `h_i` of the cut cube. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Sinking
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections SharedC CutCube

/-- The function `x + 3y + 9z`. -/
def height : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := form ![1, 3, 9]

/-- The heights of the corners, in the order of the list `q`. -/
def heights : Fin 10 → ℤ := ![0, 2, 6, 8, 18, 20, 24, 25, 23, 17]

/-- The numbers of the edges from below. -/
def below : Fin 10 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3, 2, 1]

lemma height_pt (k : Fin 10) : height (pt (q k)) = heights k := by
  rw [height, form_pt, Int.cast_inj]
  revert k
  decide

lemma height_inj : InjOn height (K.extremePoints ℝ) := by
  rw [model.vertices one]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ e
  change height (pt (q k)) = height (pt (q l)) at e
  rw [height_pt, height_pt, Int.cast_inj] at e
  have : ∀ k l, heights k = heights l → k = l := by decide
  rw [this k l e]

lemma count : ∀ k, (Finset.univ.filter fun l => (k ≠ l ∧ {k, l} ∈ sets T) ∧
    heights l ≤ heights k).card = below k := by rw [sets_eq]; decide +kernel

/-- Each corner lies in exactly three facets. -/
lemma three_facets : ∀ v ∈ K.extremePoints ℝ, {G | SharedA.IsFacet K G ∧ v ∈ G}.ncard = 3 := by
  obtain ⟨-, ⟨-, d, -⟩, ⟨fac, -⟩, -⟩ := cut_cube
  rw [model.vertices one]
  rintro _ ⟨k, rfl⟩
  have wall_eq (i) : {x | x ∈ K ∧ form (A i) x = B i} =
      span (fun k => pt (q k)) (on T {i}) := by
    obtain ⟨⟨k, hk⟩, -⟩ := mem_sets.mp (facet_sets i).1
    rw [← (model.wall_hull ⟨_, model.mem_on.mp hk⟩).2]
    ext x
    rw [wall, ← model.walls]
    simp
  have inj : Function.Injective fun i => {x | x ∈ K ∧ form (A i) x = B i} := fun i j e => by
    have key : ∀ i j, on T {i} = on T {j} → i = j := by decide +kernel
    exact key i j (model.span_inj (facet_sets i).1 (facet_sets j).1
      ((wall_eq i).symm.trans (Eq.trans e (wall_eq j))))
  have eq : {G | SharedA.IsFacet K G ∧ pt (q k) ∈ G} =
      (fun i => {x | x ∈ K ∧ form (A i) x = B i}) '' (T k : Set (Fin 7)) := by
    ext G
    constructor
    · rintro ⟨⟨hG, e⟩, m⟩
      obtain ⟨i, rfl⟩ := (fac G).mp ⟨hG, by omega⟩
      exact ⟨i, (table_tight A B q k i).mpr m.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have := (fac _).mpr ⟨i, rfl⟩
      exact ⟨⟨this.1, by rw [this.2, d]⟩, q_mem k, (table_tight A B q k i).mp hi⟩
  have key : ∀ k, (T k).card = 3 := by decide +kernel
  rw [eq, ncard_image_of_injective _ inj, ncard_coe_finset, key k]

/-- geo.walls.eg-sinking. The cut cube is simple because each corner lies in three facets. Then the
table of the heights and of the arriving edges, the numbers `h_i`, and the three counts of faces,
each written as the sum over the corners. -/
theorem sinking :
    ((∀ v ∈ K.extremePoints ℝ, {G | SharedA.IsFacet K G ∧ v ∈ G}.ncard = 3) ∧ IsSimple K) ∧
    (InjOn height (K.extremePoints ℝ) ∧ (∀ x, height x = x 0 + 3 * x 1 + 9 * x 2) ∧
      ∀ k, height (pt (q k)) = heights k ∧ (arriving K height (pt (q k))).ncard = below k) ∧
    (hNumber K height 0 = 1 ∧ hNumber K height 1 = 4 ∧ hNumber K height 2 = 4 ∧
      hNumber K height 3 = 1) ∧
    (faceNumber K 0 = ∑ i ∈ Finset.range 4, hNumber K height i ∧ faceNumber K 0 = 10) ∧
    (faceNumber K 1 = hNumber K height 1 * 1 + hNumber K height 2 * 2 + hNumber K height 3 * 3 ∧
      faceNumber K 1 = 15) ∧
    (faceNumber K 2 = hNumber K height 2 * 1 + hNumber K height 3 * 3 ∧ faceNumber K 2 = 7) := by
  obtain ⟨-, ⟨pol, d, -⟩, -⟩ := cut_cube
  have simple : IsSimple K :=
    ((Simple.simple 3 (finrank_fin_fun ℝ) (by norm_num) pol d).out 1 3).mp three_facets
  have arr (k) : (arriving K height (pt (q k))).ncard = below k :=
    (model.arriving_eq one all (t := heights) height_pt k).trans (count k)
  have h (i) : hNumber K height i = (Finset.univ.filter fun k => below k = i).card :=
    model.hNumber_eq one arr i
  have h0 : hNumber K height 0 = 1 := (h 0).trans (by decide)
  have h1 : hNumber K height 1 = 4 := (h 1).trans (by decide)
  have h2 : hNumber K height 2 = 4 := (h 2).trans (by decide)
  have h3 : hNumber K height 3 = 1 := (h 3).trans (by decide)
  -- each face is counted at its highest corner
  have f (k) := DehnSommerville.part_a pol simple height_inj k
  simp only [d] at f
  have f0 : faceNumber K 0 = ∑ i ∈ Finset.range 4, hNumber K height i := by
    rw [f 0, show Finset.Icc 0 3 = Finset.range 4 from rfl]
    simp
  have f1 : faceNumber K 1 =
      hNumber K height 1 * 1 + hNumber K height 2 * 2 + hNumber K height 3 * 3 := by
    rw [f 1, show Finset.Icc 1 3 = {1, 2, 3} from rfl]
    simp
    ring
  have f2 : faceNumber K 2 = hNumber K height 2 * 1 + hNumber K height 3 * 3 := by
    rw [f 2, show Finset.Icc 2 3 = {2, 3} from rfl]
    simp
    ring
  refine ⟨⟨three_facets, simple⟩, ⟨height_inj, fun x => ?_, fun k => ⟨height_pt k, arr k⟩⟩,
    ⟨h0, h1, h2, h3⟩, ⟨f0, ?_⟩, ⟨f1, ?_⟩, ⟨f2, ?_⟩⟩
  · simp [height, form_apply, Fin.sum_univ_three]
  · rw [f0]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]
  · rw [f1, h1, h2, h3]
  · rw [f2, h2, h3]

end Arche.Lessons.Next.N10Walls.Sinking
