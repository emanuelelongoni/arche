import Arche.Lessons.CertFour.LinEuclidean.RightAngle

namespace Arche.Lessons.CertFour.LinEuclidean.ThreePoints
open Shared RightAngle

lemma norm_e₁ : ‖e₁‖ = 1 := by
  have := norm_sq_coord e₁
  simp only [e₁, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
  nlinarith [norm_nonneg (!₂[1, 0] : Plane)]

lemma norm_e₂ : ‖e₂‖ = 1 := by
  have := norm_sq_coord e₂
  simp only [e₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
  nlinarith [norm_nonneg (!₂[0, 1] : Plane)]

lemma inner_e : inner ℝ e₁ e₂ = 0 := by rw [inner_coord]; simp [e₁, e₂]

/-- Step 1: the images of `0`, `e₁`, `e₂` are not on a line. -/
lemma not_on_a_line {f : Plane → Plane} (hf : f ∈ E2) :
    ¬ Collinear ℝ {f 0, f e₁, f e₂} := by
  intro h
  have h01 : dist (f 0) (f e₁) = 1 := by rw [hf, dist_zero_left, norm_e₁]
  have h02 : dist (f 0) (f e₂) = 1 := by rw [hf, dist_zero_left, norm_e₂]
  have h12 : dist (f e₁) (f e₂) = √2 := by rw [hf]; exact (perp_iff norm_e₁ norm_e₂).1 inner_e
  have r1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  have r2 : √2 < 2 := by rw [Real.sqrt_lt'] <;> norm_num
  obtain ⟨c, u, hu⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).1 h
  obtain ⟨l0, h0⟩ := hu (f 0) (by simp)
  obtain ⟨l1, h1⟩ := hu (f e₁) (by simp)
  obtain ⟨l2, h2⟩ := hu (f e₂) (by simp)
  have d (a b : ℝ) : dist (a • u +ᵥ c) (b • u +ᵥ c) = |a - b| * ‖u‖ := by
    rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [h0, h1, d] at h01
  rw [h0, h2, d] at h02
  rw [h1, h2, d] at h12
  -- one of the three parameters lies between the other two, so one distance is the sum of the others
  have key : |l1 - l2| = |l0 - l1| + |l0 - l2| ∨ |l0 - l1| = |l0 - l2| + |l1 - l2| ∨
      |l0 - l2| = |l0 - l1| + |l1 - l2| := by
    rcases abs_cases (l0 - l1) with ⟨a, _⟩ | ⟨a, _⟩ <;>
    rcases abs_cases (l0 - l2) with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases abs_cases (l1 - l2) with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [a, b, c] <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
  rcases key with k | k | k
  · rw [k, add_mul, h01, h02] at h12; linarith
  · rw [k, add_mul, h02, h12] at h01; linarith
  · rw [k, add_mul, h01, h12] at h02; linarith

/-- Step 2: the equation of the set of points equidistant from `y` and `z`. -/
lemma equidistant_iff (w y z : Plane) :
    dist w y = dist w z ↔ inner ℝ w (z - y) = (‖z‖ ^ 2 - ‖y‖ ^ 2) / 2 := by
  have e : dist w y ^ 2 - dist w z ^ 2 = 2 * inner ℝ w (z - y) - ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [expand, expand, inner_sub_right]; ring
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  constructor <;> intro h <;> linarith

/-- For `n ≠ 0` the equation `w · n = k` describes a line. -/
lemma line_of_equation {n : Plane} (hn : n ≠ 0) (k : ℝ) :
    Collinear ℝ {w : Plane | inner ℝ w n = k} := by
  have pos : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_coord]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  rcases Set.eq_empty_or_nonempty {w : Plane | inner ℝ w n = k} with h | ⟨c, hc⟩
  · rw [h]; exact collinear_empty ℝ _
  refine (collinear_iff_of_mem hc).2 ⟨!₂[-n 1, n 0], fun w hw => ?_⟩
  simp only [Set.mem_ofPred_eq, inner_coord] at hc hw
  refine ⟨((w 1 - c 1) * n 0 - (w 0 - c 0) * n 1) / (n 0 ^ 2 + n 1 ^ 2), plane_ext ?_ ?_⟩
  · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
      Matrix.cons_val_zero]
    field_simp
    linear_combination n 0 * (hw - hc)
  · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination n 1 * (hw - hc)

/-- Step 3: two isometries that agree at the three points agree everywhere. -/
theorem agree {f g : Plane → Plane} (hf : f ∈ E2) (hg : g ∈ E2)
    (h0 : f 0 = g 0) (h1 : f e₁ = g e₁) (h2 : f e₂ = g e₂) : f = g := by
  funext x
  by_contra hne
  have eq (p : Plane) (hp : f p = g p) : dist (f p) (f x) = dist (f p) (g x) := by
    rw [hf]; rw [hp, hg]
  refine not_on_a_line hf ((line_of_equation (n := g x - f x)
    (sub_ne_zero.2 (Ne.symm hne)) ((‖g x‖ ^ 2 - ‖f x‖ ^ 2) / 2)).subset ?_)
  rintro w (rfl | rfl | rfl)
  · exact (equidistant_iff _ _ _).1 (eq 0 h0)
  · exact (equidistant_iff _ _ _).1 (eq e₁ h1)
  · exact (equidistant_iff _ _ _).1 (eq e₂ h2)

/-- grp.linear.isometry-determined-by-three-points.proof-distances-to-three-points -/
theorem threePoints :
    (∀ f ∈ E2, ∀ g ∈ E2, f 0 = g 0 → f e₁ = g e₁ → f e₂ = g e₂ → f = g) ∧
    (∀ r ∈ O2, ∀ s ∈ O2, r e₁ = s e₁ → r e₂ = s e₂ → r = s) ∧
    (∀ a, t a 0 = a) ∧ (∀ a b, t a 0 = t b 0 → t a = t b) := by
  refine ⟨fun f hf g hg => agree hf hg,
    fun r hr s hs => agree hr.1 hs.1 (hr.2.trans hs.2.symm), fun a => by simp [t], fun a b h => ?_⟩
  simp only [t, zero_add] at h
  rw [h]

end Arche.Lessons.CertFour.LinEuclidean.ThreePoints
