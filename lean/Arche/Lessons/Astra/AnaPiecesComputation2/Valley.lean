import Arche.Lessons.Astra.AnaPiecesComputation2.Geometry
import Arche.Lessons.Astra.AnaPiecesComputation2.Angles

namespace Arche.Lessons.Astra.AnaPiecesComputation2.Valley
open Shared Filter
open scoped ContDiff Topology Gradient RealInnerProductSpace
noncomputable section

def u (x : E) := x 0 ^ 2
def plane (a : ℝ) (b x : E) := a + ⟪b,x⟫
def flat (h d : ℝ) := plane (h^2) (p 0 (-(h^2)/d))

lemma dot (a b : ℝ) (x : E) : ⟪p a b,x⟫ = a*x 0 + b*x 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, p, mul_comm]

lemma grad (x : E) : HasGradientAt u (p (2*x 0) 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : HasFDerivAt (fun x : E => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [show u = (fun z : E => z 0 * z 0) by funext z; simp [u,sq]]
  refine (e.mul e).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp [dot]
  ring

lemma gradPlane (a : ℝ) (b x : E) : HasGradientAt (plane a b) b x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ E b).hasFDerivAt.const_add a

def fits (h d a : ℝ) (b : E) :=
  ∀ v ∈ ({p (-h) 0, p h 0, p 0 d} : Set E), plane a b v = u v

lemma unique (h d : ℝ) (hd : 0 < d) (hh : d < h) (a : ℝ) (b : E) :
    fits h d a b ↔ a = h^2 ∧ b = p 0 (-(h^2)/d) := by
  have e : b = p (b 0) (b 1) := by ext i; fin_cases i <;> rfl
  constructor
  · intro hf
    rw [e] at hf
    simp [fits, plane, u, p, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two] at hf
    obtain ⟨l,r,t⟩ := hf
    have ha : a = h^2 := by linarith
    refine ⟨ha,e.trans ?_⟩
    have z : b 0 = 0 := (mul_eq_zero.mp (show h * b 0 = 0 by linarith)).resolve_left (by linarith)
    have y : b 1 = -(h^2)/d := (eq_div_iff hd.ne').mpr (by linarith)
    rw [z,y]
  · rintro ⟨rfl,rfl⟩
    simp [fits, plane, u, p, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two ]
    field_simp
    ring

def good (h d : ℝ) := convexHull ℝ ({p 0 0, p h 0, p 0 d} : Set E)

lemma right (h d : ℝ) (hd : 0 < d) (hl : d < h) :
    (∀ v ∈ ({p 0 0, p h 0, p 0 d} : Set E), plane 0 (p h 0) v = u v) ∧
    ∀ v ∈ good h d, ‖gradient (plane 0 (p h 0)) v - gradient u v‖ ≤ h := by
  have hh := hd.trans hl
  constructor
  · simp [plane, u, p, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, sq]
  intro v hv
  have box : good h d ⊆ {x : E | x 0 ∈ Set.Icc (0:ℝ) h} := by
    apply convexHull_min
    · simp [Set.insert_subset_iff, p, hh.le]
    · exact (convex_Icc (0:ℝ) h).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  obtain ⟨a,b⟩ := box hv
  rw [(gradPlane _ _ _).gradient, (grad _).gradient, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,p,Real.sqrt_sq_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def width (i : ℕ) : ℝ := (1/2) * (1 / ((i:ℝ)+1))
lemma limits :
    (∀ i, 0 < width i ∧ width i < 1) ∧
    Tendsto (fun i => Metric.diam (tri (width i) (width i ^ 2))) atTop (𝓝 0) ∧
    ¬ Tendsto (fun i => gradient (flat (width i) (width i ^ 2)) 0) atTop (𝓝 (gradient u 0)) := by
  have hi (i : ℕ) : 0 < width i ∧ width i < 1 := by
    unfold width
    constructor
    · positivity
    · field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨hi, ?_, ?_⟩
  · have t : Tendsto width atTop (𝓝 0) := by
      unfold width
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)
    have e (i : ℕ) := (Geometry.shape (width i) (width i ^ 2)
      (pow_pos (hi i).1 _) (by nlinarith [(hi i).1, (hi i).2])).2.1
    simp_rw [e]
    simpa using t.const_mul 2
  · intro t
    have e (i : ℕ) : gradient (flat (width i) (width i ^ 2)) 0 = p 0 (-1) := by
      rw [flat, (gradPlane _ _ _).gradient, neg_div, div_self (pow_ne_zero _ (hi i).1.ne')]
    simp_rw [e] at t
    have bad := congrArg (fun v : E => v 1) (tendsto_nhds_unique t tendsto_const_nhds)
    rw [(grad _).gradient] at bad
    norm_num [p] at bad

theorem certificate :
    ContDiff ℝ ∞ u ∧ gradient u 0 = 0 ∧
    (∀ h d : ℝ, 0 < d → d < h →
      (0 : E) ∈ tri h d ∧ Metric.diam (tri h d) = 2*h ∧
      AffineIndependent ℝ ![p (-h) 0, p h 0, p 0 d] ∧
      (∀ a b, fits h d a b ↔ a = h^2 ∧ b = p 0 (-(h^2)/d)) ∧
      (∀ x, gradient (flat h d) x = p 0 (-(h^2)/d))) ∧
    (∀ h : ℝ, 0 < h → ∀ x, gradient (flat h (h^2)) x = p 0 (-1)) ∧
    Tendsto (fun h : ℝ => gradient (flat h (h^3)) 0 1) (𝓝[>] 0) atBot ∧
    (type_of% limits) ∧ Angles.Claims ∧ (type_of% right) := by
  refine ⟨?_,?_,?_,?_,?_,limits,Angles.certificate,right⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  · rw [(grad _).gradient]
    ext i
    fin_cases i <;> simp [p]
  · intro h d hd hl
    obtain ⟨a,b,c⟩ := Geometry.shape h d hd hl
    exact ⟨a,b,c,unique h d hd hl,fun x => (gradPlane _ _ x).gradient⟩
  · intro h hh x
    rw [flat, (gradPlane _ _ _).gradient, neg_div, div_self (pow_ne_zero _ hh.ne')]
  · apply (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    rw [flat, (gradPlane _ _ _).gradient]
    change -h⁻¹ = -(h^2)/h^3
    field_simp

end
end Arche.Lessons.Astra.AnaPiecesComputation2.Valley
