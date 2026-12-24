import Arche.Lessons.GeoPlane.SevenTriangles
import Arche.Lessons.GeoPlane.Transplant
import Mathlib.Analysis.Normed.Affine.Convex

/-! Two polygons that are not congruent and have the same tones. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.FalseHear
open Set Shared Gluing Plans SevenTriangles Transplant Matrix

/-- The matrix `T` of the witness. -/
def Tz : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 0, -1, 0, 1, 0;
     1, 0, 0, -1, 1, 0, 0;
     0, 0, 1, 1, 0, 0, 1;
     1, 1, -1, 0, 0, 0, 0;
     0, -1, 0, 0, -1, 0, 1;
     -1, 0, 0, 0, 0, -1, 1;
     0, 0, -1, 0, 1, 1, 0]

def T : Matrix (Fin 7) (Fin 7) ℝ := Tz.map (Int.cast : ℤ → ℝ)

/-- The matrix of a gluing, with whole numbers. -/
def mz (π : Fin 3 → Fin 7 → Fin 7) (s : Fin 3) : Matrix (Fin 7) (Fin 7) ℤ :=
  fun i k => if k = π s i then (if π s i = i then -1 else 1) else 0

lemma mz_cast (D : Drum base 7) (s : Fin 3) : D.mat s = (mz D.π s).map (Int.cast : ℤ → ℝ) := by
  ext i k
  simp only [Drum.mat, mz, Matrix.map_apply]
  split_ifs <;> simp

/-- Step 1. `T A_s = B_s T` for the three sides. -/
lemma respects (s : Fin 3) : T * planD.drum.mat s = planD'.drum.mat s * T := by
  have z : ∀ s, Tz * mz πD s = mz πD' s * Tz := by decide
  rw [mz_cast, mz_cast, T]
  have := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => M.map (Int.castRingHom ℝ)) (z s)
  rw [Matrix.map_mul, Matrix.map_mul] at this
  exact this

/-- The signs of the rows `3`, `5`, `6` are changed. -/
def sgn : Fin 7 → ℤ := ![1, 1, -1, 1, -1, -1, 1]

/-- Step 2. `T Tᵗ` becomes `2I + J`, where all entries of `J` are `1`. -/
lemma gram : ∀ i j, sgn i * (Tz * Tz.transpose) i j * sgn j = if i = j then 3 else 1 := by decide

/-- Step 2. `T` is invertible, because `2I + J` is positive definite. -/
lemma invertible : IsUnit T := by
  have sq : ∀ i, (sgn i : ℝ) * sgn i = 1 := by intro i; fin_cases i <;> simp [sgn]
  have G : T * T.transpose = fun i j => (sgn i : ℝ) * (if i = j then 3 else 1) * sgn j := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (gram i j)
    have e : (T * T.transpose) i j = (((Tz * Tz.transpose) i j : ℤ) : ℝ) := by
      simp [T, Matrix.mul_apply]
    push_cast at h
    rw [e, ← h]
    calc _ = ((sgn i : ℝ) * sgn i) * (((Tz * Tz.transpose) i j : ℤ) : ℝ) * (sgn j * sgn j) := by
          rw [sq, sq]; ring
      _ = _ := by ring
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro det
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  have q : v ⬝ᵥ ((T * T.transpose) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv, zero_dotProduct]
  have p : v ⬝ᵥ ((T * T.transpose) *ᵥ v) = 2 * ∑ i, v i ^ 2 + (∑ i, sgn i * v i) ^ 2 := by
    have : ∀ i, ((T * T.transpose) *ᵥ v) i = 2 * v i + sgn i * ∑ j, sgn j * v j := by
      intro i
      rw [G]
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, (sgn i : ℝ) * (if i = j then 3 else 1) * sgn j * v j =
          (if i = j then 2 * v j else 0) + sgn i * (sgn j * v j) := by
        intro j
        split_ifs with h
        · subst h; linear_combination (2 * v i) * sq i
        · ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp only [dotProduct, this]
    rw [Finset.mul_sum, pow_two (∑ i, (sgn i : ℝ) * v i), Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [q] at p
  have s0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : ∑ i, v i ^ 2 = 0 := by nlinarith [sq_nonneg (∑ i, sgn i * v i)]
  exact v0 (funext fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp this i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp this)

lemma dist_sq (x y : E) : dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Two points of the closure of `D` have at most the distance `√10`. -/
lemma small {x y : E} (hx : x ∈ closure planD.drum.dom) (hy : y ∈ closure planD.drum.dom) :
    dist x y ^ 2 ≤ 10 := by
  have hull : ∀ {x}, x ∈ closure planD.drum.dom → x ∈ convexHull ℝ (range qD) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (closure_minimal interior_subset (union_compact planD.drum).isClosed hx)
    have e : planD.drum.g i '' tri base = convexHull ℝ (planD.drum.g i '' range base) :=
      (planD.drum.g i).toAffineEquiv.toAffineMap.image_convexHull _
    rw [e] at hi
    refine convexHull_mono ?_ hi
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [show planD.drum.g i (base t) = vert (rD i) t from iso_vert _ _ _]
    refine ⟨(![![7, 0, 1], ![2, 6, 1], ![7, 6, 1], ![7, 0, 8], ![2, 3, 4], ![5, 6, 4],
      ![2, 6, 4]] : Fin 7 → Fin 3 → Fin 9) i t, ?_⟩
    fin_cases i <;> fin_cases t <;> norm_num [qD, vert, rD]
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, h⟩ := convexHull_exists_dist_ge2 (hull hx) (hull hy)
  refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
  rw [dist_sq]
  fin_cases k <;> fin_cases l <;> norm_num [qD]

/-- Step 3. The domains are not congruent. -/
lemma not_congruent (g : E ≃ᵢ E) : g '' planD.drum.dom ≠ planD'.drum.dom := by
  intro h
  have cl : g '' closure planD.drum.dom = closure planD'.drum.dom := by
    rw [← h]; exact g.toHomeomorph.image_closure _
  have on : ∀ k, qD' k ∈ closure planD'.drum.dom := fun k => by
    have : qD' k ∈ frontier planD'.drum.dom := by
      rw [frontierD']; exact mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩
    exact frontier_subset_closure this
  obtain ⟨x, hx, ex⟩ := cl.symm.subset (on 3)
  obtain ⟨y, hy, ey⟩ := cl.symm.subset (on 7)
  have := small hx hy
  rw [← g.dist_eq, ex, ey, dist_sq] at this
  norm_num [qD'] at this

/-- An open bounded connected set, bounded by a simple closed polygon. -/
def Polygonal (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ BoundedByPolygon Ω

/-- geo.drums.false-hear.witness. The two domains made of seven triangles. -/
theorem witness : Polygonal planD.drum.dom ∧ Polygonal planD'.drum.dom ∧
    SameTones planD.drum.dom planD'.drum.dom ∧
    ∀ g : E ≃ᵢ E, g '' planD.drum.dom ≠ planD'.drum.dom :=
  ⟨⟨dom_open _, dom_bounded _, connectedD, polygonD⟩,
    ⟨dom_open _, dom_bounded _, connectedD', polygonD'⟩,
    transplant _ _ T invertible respects, not_congruent⟩

/-- The claim geo.drums.false-hear is wrong. -/
theorem not_heard : ¬ ∀ Ω Ω' : Set E, Polygonal Ω → Polygonal Ω' → SameTones Ω Ω' →
    ∃ g : E ≃ᵢ E, g '' Ω = Ω' := fun h =>
  let ⟨g, hg⟩ := h _ _ witness.1 witness.2.1 witness.2.2.1
  witness.2.2.2 g hg

end Arche.Lessons.GeoPlane.FalseHear
