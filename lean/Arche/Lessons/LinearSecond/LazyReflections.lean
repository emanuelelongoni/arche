import Arche.Lessons.LinearSecond.Reflections

/-! The least number of reflections for an orthogonal map of `ℝⁿ`. -/

namespace Arche.Lessons.LinearSecond.LazyReflections
open LinearMap Module Arche.Lessons.Forms.Reflections Arche.Lessons.LinearSecond.Reflections
open scoped RealInnerProductSpace
noncomputable section

/-- `ℝⁿ` with the usual inner product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The usual inner product as a bilinear form. -/
def dot (n : ℕ) : LinearMap.BilinForm ℝ (E n) := innerₗ (E n)

variable {n : ℕ}

lemma dot_apply (x y : E n) : dot n x y = ⟪x, y⟫ := rfl

lemma dot_symm : (dot n).IsSymm := ⟨fun x y => real_inner_comm y x⟩

lemma dot_self (x : E n) (h : dot n x x = 0) : x = 0 := inner_self_eq_zero.mp h

lemma dot_restrict (U : Submodule ℝ (E n)) : ((dot n).restrict U).Nondegenerate :=
  ⟨fun x h => Subtype.ext (dot_self _ (h x)), fun x h => Subtype.ext (dot_self _ (h x))⟩

lemma dot_nondegenerate : (dot n).Nondegenerate :=
  ⟨fun x h => dot_self _ (h x), fun x h => dot_self _ (h x)⟩

/-- The space of the fixed vectors. -/
def fixed (T : E n ≃ₗ[ℝ] E n) : Submodule ℝ (E n) := (T.toLinearMap - LinearMap.id).ker

lemma mem_fixed (T : E n ≃ₗ[ℝ] E n) (v : E n) : v ∈ fixed T ↔ T v = v := sub_eq_zero

/-- Step 1. The restriction to the complement of the fixed vectors is a product of at most
`n - dim F` reflections, and these fix `F`. -/
lemma enough (T : E n ≃ₗ[ℝ] E n) (h : ∀ x y, ⟪T x, T y⟫ = ⟪x, y⟫) :
    ∃ l : List (Normal (dot n)), l.length ≤ n - finrank ℝ (fixed T) ∧ word l = T := by
  let F := fixed T
  let U := (dot n).orthogonal F
  have size : finrank ℝ U = n - finrank ℝ F := by
    rw [BilinForm.finrank_orthogonal dot_nondegenerate, finrank_euclideanSpace_fin]
  have sup : F ⊔ U = ⊤ := (BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    dot_symm.isRefl (dot_restrict F)).sup_eq_top
  have le : U.map T.toLinearMap ≤ U := by
    rintro _ ⟨u, hu, rfl⟩ f hf
    change ⟪f, T u⟫ = 0
    rw [← (mem_fixed T f).mp hf, h]
    exact hu f hf
  have eq : U.map T.toLinearMap = U :=
    Submodule.eq_of_le_of_finrank_eq le (LinearEquiv.finrank_map_eq T U)
  let R := T.ofSubmodules U U eq
  obtain ⟨l, hl, e⟩ := (Reflections.reflections (B := (dot n).restrict U) (by norm_num)
    ⟨fun x y => dot_symm.eq x.val y.val⟩ (dot_restrict U)).1 R (fun x => h x x)
  refine ⟨l.map (lift U), by rw [List.length_map, ← size]; exact hl, ?_⟩
  exact lift_whole dot_symm F U sup (fun z hz u hu => hu z hz) T
    (fun z hz => (mem_fixed T z).mp hz) l (fun x => by rw [e]; rfl)

/-- Step 2. A product of `k` reflections fixes a space of dimension at least `n - k`. -/
lemma not_fewer (T : E n ≃ₗ[ℝ] E n) (l : List (Normal (dot n))) (e : word l = T) :
    n - finrank ℝ (fixed T) ≤ l.length := by
  obtain ⟨Z, hZ, fix⟩ := fixed_space dot_symm dot_nondegenerate l
  have le : Z ≤ fixed T := fun z hz => (mem_fixed T z).mpr (e ▸ fix z hz)
  have := Submodule.finrank_mono le
  rw [finrank_euclideanSpace_fin] at hZ
  omega

/-- x.lin.second.lazy-reflections.solution. The least number of reflections with product `T`
is `n - dim F`, where `F` is the space of the fixed vectors of `T`. -/
theorem lazyReflections (T : E n ≃ₗ[ℝ] E n) (h : ∀ x y, ⟪T x, T y⟫ = ⟪x, y⟫) :
    IsLeast {k | ∃ l : List (Normal (dot n)), l.length = k ∧ word l = T}
      (n - finrank ℝ (fixed T)) := by
  constructor
  · obtain ⟨l, hl, e⟩ := enough T h
    exact ⟨l, le_antisymm hl (not_fewer T l e), e⟩
  · rintro _ ⟨l, rfl, e⟩
    exact not_fewer T l e

end
end Arche.Lessons.LinearSecond.LazyReflections
