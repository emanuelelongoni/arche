import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Median

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The whole perpendicular to QR through P. -/
def height (P Q R : Plane) : Set Plane := {x | inner ℝ (x-P) (R-Q) = 0}

/-- The whole line through P and the midpoint of QR. -/
noncomputable def median (P Q R : Plane) : Set Plane :=
  Set.range fun t : ℝ => AffineMap.lineMap P (midpoint ℝ Q R) t

lemma midpoint_on_height (P Q R : Plane) :
    midpoint ℝ Q R ∈ height P Q R ↔ ‖P-Q‖ = ‖P-R‖ := by
  change inner ℝ (midpoint ℝ Q R - P) (R-Q) = 0 ↔ _
  have mid : midpoint ℝ Q R - P = (-1/2 : ℝ) • ((P-Q) + (P-R)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [mid, show R-Q = (P-Q) - (P-R) by abel, inner_smul_left]
  rw [conj_trivial, mul_eq_zero, real_inner_add_sub_eq_zero_iff]
  norm_num

lemma median_eq_height (P Q R : Plane) (tri : LinearIndependent ℝ ![P-Q,R-Q]) :
    median P Q R = height P Q R ↔ ‖P-Q‖ = ‖P-R‖ := by
  rw [← midpoint_on_height]
  constructor
  · intro eq
    rw [← eq]
    exact ⟨1,by simp⟩
  intro perp
  change inner ℝ (midpoint ℝ Q R - P) (R-Q) = 0 at perp
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    simp [height, AffineMap.lineMap_apply_module', inner_smul_left, perp]
  · intro hx
    change inner ℝ (x-P) (R-Q) = 0 at hx
    have top := tri.span_eq_top_of_card_eq_finrank (by simp [Plane])
    have range : Set.range ![P-Q,R-Q] = ({P-Q,R-Q} : Set Plane) := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rw [range] at top
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp
      (show x-P ∈ Submodule.span ℝ ({P-Q,R-Q} : Set Plane) by rw [top]; trivial)
    have decomp : x-P = (-a) • (midpoint ℝ Q R - P) + (b+a/2) • (R-Q) := by
      rw [← e, midpoint_eq_smul_add, invOf_eq_inv]
      module
    have ne : R-Q ≠ 0 := (linearIndependent_fin2.mp tri).1
    rw [decomp, inner_add_left, inner_smul_left, inner_smul_left, perp] at hx
    have zero : b+a/2 = 0 := by
      simp only [conj_trivial, mul_zero, zero_add, mul_eq_zero, inner_self_eq_zero] at hx
      exact hx.resolve_right ne
    rw [zero, zero_smul, add_zero] at decomp
    exact ⟨-a, by simp only [AffineMap.lineMap_apply_module', ← decomp, sub_add_cancel]⟩

lemma map_median (f : Plane →ᵃ[ℝ] Plane) (P Q R : Plane) :
    f '' median P Q R = median (f P) (f Q) (f R) := by
  unfold median
  rw [← Set.range_comp]
  simp [Function.comp_def, AffineMap.apply_lineMap, AffineMap.map_midpoint]

/-- Claim m15. The source only needs its two sides at P to be equal. -/
theorem certificate (P Q R A B C : Plane) (f : Plane →ᵃ[ℝ] Plane)
    (source : LinearIndependent ℝ ![P-Q,R-Q]) (equal : ‖P-Q‖ = ‖P-R‖)
    (target : LinearIndependent ℝ ![A-B,C-B])
    (p : f P = A) (q : f Q = B) (r : f R = C) :
    f '' height P Q R = median A B C ∧
    (f '' height P Q R = height A B C ↔ ‖A-B‖ = ‖A-C‖) := by
  rw [← (median_eq_height P Q R source).mpr equal, map_median, p,q,r]
  exact ⟨rfl, median_eq_height A B C target⟩

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Median
