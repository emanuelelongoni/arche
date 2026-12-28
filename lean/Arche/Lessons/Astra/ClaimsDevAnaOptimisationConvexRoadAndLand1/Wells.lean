import Mathlib
open Set Real
open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Wells
noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 2)

def L (p q r x : P) := dist x p + dist x q + dist x r
def unit (p x : P) := ‖x-p‖⁻¹ • (x-p)

private lemma one {x p : P} (h : x ≠ p) : ‖unit p x‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

private lemma support {x p : P} (h : x ≠ p) (y : P) :
    dist x p + ⟪unit p x, y-x⟫ ≤ dist y p := by
  have hh : ⟪unit p x, x-p⟫ = dist x p := by
    rw [unit, real_inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm]
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    field_simp
  rw [← hh, ← inner_add_right, show x-p+(y-x) = y-p by abel, dist_eq_norm]
  exact (le_abs_self _).trans (by simpa [one h] using abs_real_inner_le_norm (unit p x) (y-p))

private lemma third {u v w : P} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : u+v+w = 0) : ⟪u,v⟫ = -1/2 := by
  have hi := norm_add_sq_real u v
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, hu,hv,hw] at hi
  linarith

theorem three :
    (∀ p q r : P, ConvexOn ℝ univ (L p q r)) ∧
    (∀ p q r x : P, x ≠ p → x ≠ q → x ≠ r →
      unit p x + unit q x + unit r x = 0 → ∀ y, L p q r x ≤ L p q r y) ∧
    (∀ u v w : P, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → u+v+w = 0 →
      ⟪u,v⟫ = -1/2 ∧ ⟪u,w⟫ = -1/2 ∧ ⟪v,w⟫ = -1/2) := by
  refine ⟨fun p q r => ((convexOn_dist p convex_univ).add (convexOn_dist q convex_univ)).add
    (convexOn_dist r convex_univ), ?_, ?_⟩
  · intro p q r x hp hq hr hs y
    have h := congrArg (fun z : P => ⟪z, y-x⟫) hs
    simp only [inner_add_left, inner_zero_left] at h
    unfold L
    linarith [support hp y, support hq y, support hr y]
  · intro u v w hu hv hw h
    exact ⟨third hu hv hw h, third hu hw hv (by rw [add_right_comm,h]),
      third hv hw hu (by rw [add_comm, ← add_assoc,h])⟩

theorem village (p q r : P) (hq : q ≠ p) (hr : r ≠ p)
    (h : ⟪unit p q,unit p r⟫ ≤ -1/2) (x : P) :
    dist p q + dist p r ≤ L p q r x := by
  have hn : ‖unit p q + unit p r‖ ≤ 1 := by
    have e := norm_add_sq_real (unit p q) (unit p r)
    rw [one hq, one hr] at e
    nlinarith
  have he : ⟪unit p q + unit p r, x-p⟫ ≤ dist x p := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn))
  have swap (a : P) : unit a p = -unit p a := by
    rw [unit, unit, norm_sub_rev p a, ← neg_sub a p, smul_neg]
  have a := support hq.symm x
  have b := support hr.symm x
  rw [swap, inner_neg_left] at a b
  rw [inner_add_left] at he
  unfold L
  linarith

private lemma nonstrict (p : P) : ¬ StrictConvexOn ℝ univ (fun x => dist x p) := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne p
  have hs := h.2 (mem_univ x) (mem_univ p) hx
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [dist_eq_norm, sub_self, norm_zero, smul_eq_mul, mul_zero, add_zero] at hs
  rw [show (1/2:ℝ) • x + (1/2:ℝ) • p - p = (1/2:ℝ) • (x-p) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hs
  exact lt_irrefl _ hs

private lemma strict (p : P) : StrictConvexOn ℝ univ (fun x => dist x p ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have e : a • x + b • y - p = a • (x-p) + b • (y-p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have he : a * dist x p ^ 2 + b * dist y p ^ 2 - dist (a • x + b • y) p ^ 2 =
      a * b * dist x y ^ 2 := by
    simp only [dist_eq_norm, e]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right,
      show x-y = (x-p)-(y-p) by abel, norm_sub_sq_real (x-p) (y-p)]
    linear_combination -(a*‖x-p‖^2 + b*‖y-p‖^2)*hab
  have hp := dist_pos.mpr hxy
  simp only [smul_eq_mul]
  exact sub_pos.mp (he.symm ▸ (show 0 < a*b*dist x y^2 by positivity))

def four (c u v x : P) :=
  dist (c+u) x + dist x (c-u) + (dist (c+v) x + dist x (c-v))

private lemma centre (c u v : P) (ho : ⟪u,v⟫ = 0) (x : P) :
    (∀ y, four c u v x ≤ four c u v y) ↔ x = c := by
  have hd (w : P) : dist (c+w) c + dist c (c-w) = dist (c+w) (c-w) := by
    simp only [dist_eq_norm, add_sub_cancel_left, sub_sub_cancel]
    rw [show c+w-(c-w) = (2:ℝ) • w by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    ring
  have along (w : P) (h : dist (c+w) x + dist x (c-w) = dist (c+w) (c-w)) :
      ∃ t : ℝ, x-c = t • w := by
    obtain ⟨a,b,_,_,hab,e⟩ := (dist_add_dist_eq_iff.mp h).mem_segment
    refine ⟨a-b, ?_⟩
    rw [← e, smul_add, smul_sub, sub_smul]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    rw [show a • c + a • w + (b • c - b • w) = (a • c + b • c) + (a • w - b • w) by abel, hc]
    abel
  constructor
  · intro h
    have hle := h c
    unfold four at hle
    rw [hd u, hd v] at hle
    obtain ⟨a,ha⟩ := along u (by linarith [dist_triangle (c+u) x (c-u), dist_triangle (c+v) x (c-v)])
    obtain ⟨b,hb⟩ := along v (by linarith [dist_triangle (c+u) x (c-u), dist_triangle (c+v) x (c-v)])
    have hz : ‖x-c‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        _ = ⟪a • u,b • v⟫ := by rw [← ha, ← hb]
        _ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, ho]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · rintro rfl y
    unfold four
    rw [hd u, hd v]
    exact add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)

theorem unique :
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {g : E → ℝ},
      StrictConvexOn ℝ s g → ∀ x ∈ s, ∀ y ∈ s, IsMinOn g s x → IsMinOn g s y → x = y) ∧
    (∀ p : P, ¬ StrictConvexOn ℝ univ (fun x => dist x p)) ∧
    (∀ p : P, StrictConvexOn ℝ univ (fun x => dist x p ^ 2)) ∧
    (∀ c u v : P, ⟪u,v⟫ = 0 → ∀ x, (∀ y, four c u v x ≤ four c u v y) ↔ x = c) :=
  ⟨fun h _ hx _ hy a b => h.eq_of_isMinOn a b hx hy, nonstrict, strict, centre⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand1.Wells
