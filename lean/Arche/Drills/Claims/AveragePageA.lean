import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Certificates for claims on the page of `geo.affine.average`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.AveragePageA

/-- `geo.affine.average#every-scale`: the rule `x ↦ ∑ λᵢ xᵢ` gives the same thing on every scale
`x ↦ a x + b` with `a ≠ 0`, for all numbers `xᵢ`, if and only if the weights have the sum `1`. -/
theorem every_scale {n : ℕ} (l : Fin n → ℝ) :
    (∀ a b : ℝ, a ≠ 0 → ∀ x : Fin n → ℝ,
      ∑ i, l i * (a * x i + b) = a * ∑ i, l i * x i + b) ↔ ∑ i, l i = 1 := by
  have key : ∀ (a b : ℝ) (x : Fin n → ℝ),
      ∑ i, l i * (a * x i + b) = a * ∑ i, l i * x i + (∑ i, l i) * b := by
    intro a b x
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun h => ?_, fun h a b _ x => by rw [key, h, one_mul]⟩
  have := h 1 1 one_ne_zero 0
  rw [key] at this
  linarith

/-- The age, in the year 2030, of a person born in the year `y`. -/
def age (y : ℝ) : ℝ := 2030 - y

/-- `geo.affine.average#ages`: the years and ages in the opening of the page; and if every number
grows by `1`, a weighted sum grows by the sum of the weights, so a sum of two by `2` and an average
of two by `1`. -/
theorem ages :
    (age 1990 = 40 ∧ age 2000 = 30 ∧ age 1990 + age 2000 = 70 ∧ age 1960 = 70 ∧
      (1990 : ℝ) + 2000 = 3990 ∧ (1990 : ℝ) + 2000 ≠ 1960) ∧
    (((1990 : ℝ) + 2000) / 2 = 1995 ∧ (age 1990 + age 2000) / 2 = 35 ∧ age 1995 = 35) ∧
    ((2 : ℝ) * 2000 - 1990 = 2010 ∧ 2 * age 2000 - age 1990 = 20 ∧ age 2010 = 20) ∧
    (∀ {ι : Type*} [Fintype ι] (l x : ι → ℝ),
      ∑ i, l i * (x i + 1) = ∑ i, l i * x i + ∑ i, l i) ∧
    (∀ x y : ℝ, (x + 1) + (y + 1) = (x + y) + 2 ∧
      ((x + 1) + (y + 1)) / 2 = (x + y) / 2 + 1) := by
  refine ⟨by norm_num [age], by norm_num [age], by norm_num [age], ?_, ?_⟩
  · intro ι _ l x
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  · intro x y
    constructor <;> ring

/-- The point `aA + bB + cC`, calculated with the origin `O`. -/
def comb {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (O : X) (a b c : ℝ)
    (A B C : X) : X :=
  (a • (A -ᵥ O) + b • (B -ᵥ O) + c • (C -ᵥ O)) +ᵥ O

section Triangle

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The average of three points with equal weights is two thirds of the way from the first to the
midpoint of the other two. -/
theorem third_eq (O A B C : X) :
    comb O (1/3) (1/3) (1/3) A B C = AffineMap.lineMap A (midpoint ℝ B C) (2/3 : ℝ) := by
  rw [← vsub_left_cancel_iff (p := O), comb, vadd_vsub, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (midpoint ℝ B C) A O, midpoint_vsub, invOf_eq_inv]
  module

/-- For three points that are not on a line, only the numbers `0` and `0` combine the shifts from
the first to the other two to the shift `0`. -/
theorem independent {A B C : X} (h : ¬ Collinear ℝ {A, B, C}) {a b : ℝ}
    (e : a • (B -ᵥ A) + b • (C -ᵥ A) = 0) : a = 0 ∧ b = 0 := by
  rw [collinear_iff_of_mem (p₀ := A) (by simp)] at h
  constructor
  · by_contra ha
    refine h ⟨C -ᵥ A, ?_⟩
    have : B -ᵥ A = (-(a⁻¹ * b)) • (C -ᵥ A) := by
      rw [← sub_eq_zero, ← smul_right_injective V ha |>.eq_iff, smul_zero, ← e]
      match_scalars <;> field_simp
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨_, by rw [← this, vsub_vadd]⟩
    · exact ⟨1, by simp⟩
  · by_contra hb
    refine h ⟨B -ᵥ A, ?_⟩
    have : C -ᵥ A = (-(b⁻¹ * a)) • (B -ᵥ A) := by
      rw [← sub_eq_zero, ← smul_right_injective V hb |>.eq_iff, smul_zero, ← e]
      match_scalars <;> field_simp
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨_, by rw [← this, vsub_vadd]⟩

/-- In a triangle, a point of the first two medians is the average of the corners. -/
theorem medians_unique {A B C : X} (h : ¬ Collinear ℝ {A, B, C}) (O : X) {Y : X}
    (h₁ : Y ∈ line[ℝ, A, midpoint ℝ B C]) (h₂ : Y ∈ line[ℝ, B, midpoint ℝ C A]) :
    Y = comb O (1/3) (1/3) (1/3) A B C := by
  obtain ⟨r, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h₁
  obtain ⟨s, hs⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h₂
  have e : (r / 2 - (1 - s)) • (B -ᵥ A) + (r / 2 - s / 2) • (C -ᵥ A) = 0 := by
    have := congrArg (· -ᵥ A) hs
    simp only [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_self, add_zero] at this
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ C A) B A, midpoint_vsub, midpoint_vsub,
      invOf_eq_inv, vsub_self] at this
    rw [← sub_eq_zero.2 this.symm]
    module
  obtain ⟨e₁, e₂⟩ := independent h e
  rw [third_eq, show r = 2 / 3 by linarith]

end Triangle

/-- `geo.affine.average#table`: the rows of the first table. The point `⅓A + ⅓B + ⅓C` (with any
origin `O`) is on the three medians, at two thirds of the way, and is the only common point if
`A, B, C` are not on a line; `A + B - C` is the fourth corner of a parallelogram; averages of
solutions, of functions with a given derivative and of polynomials with the value `1` at `0` are
again such; and the sum of two such polynomials has the value `2` at `0`. -/
theorem table :
    (∀ {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (O A B C : X),
      (comb O (1/3) (1/3) (1/3) A B C ∈ line[ℝ, A, midpoint ℝ B C] ∧
        comb O (1/3) (1/3) (1/3) A B C ∈ line[ℝ, B, midpoint ℝ C A] ∧
        comb O (1/3) (1/3) (1/3) A B C ∈ line[ℝ, C, midpoint ℝ A B]) ∧
      (comb O (1/3) (1/3) (1/3) A B C = AffineMap.lineMap A (midpoint ℝ B C) (2/3 : ℝ) ∧
        comb O (1/3) (1/3) (1/3) A B C = AffineMap.lineMap B (midpoint ℝ C A) (2/3 : ℝ) ∧
        comb O (1/3) (1/3) (1/3) A B C = AffineMap.lineMap C (midpoint ℝ A B) (2/3 : ℝ)) ∧
      (¬ Collinear ℝ {A, B, C} → ∀ Y : X, Y ∈ line[ℝ, A, midpoint ℝ B C] →
        Y ∈ line[ℝ, B, midpoint ℝ C A] → Y ∈ line[ℝ, C, midpoint ℝ A B] →
        Y = comb O (1/3) (1/3) (1/3) A B C) ∧
      (comb O 1 1 (-1) A B C -ᵥ B = A -ᵥ C ∧ comb O 1 1 (-1) A B C -ᵥ A = B -ᵥ C)) ∧
    (∀ {K ι m n : Type*} [Field K] [Fintype ι] [Fintype n] (M : Matrix m n K) (b : m → K)
      (l : ι → K) (x : ι → n → K), ∑ i, l i = 1 → (∀ i, M.mulVec (x i) = b) →
      M.mulVec (∑ i, l i • x i) = b) ∧
    (∀ {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (l : ι → ℝ) (F : ι → ℝ → ℝ), ∑ i, l i = 1 →
      (∀ i t, HasDerivAt (F i) (f t) t) → ∀ t, HasDerivAt (∑ i, l i • F i) (f t) t) ∧
    (∀ {K ι : Type*} [Field K] [Fintype ι] (l : ι → K) (p : ι → Polynomial K), ∑ i, l i = 1 →
      (∀ i, (p i).eval 0 = 1) → (∑ i, l i • p i).eval 0 = 1) ∧
    (∀ {K : Type*} [Field K] (p q : Polynomial K), p.eval 0 = 1 → q.eval 0 = 1 →
      (p + q).eval 0 = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V X _ _ _ O A B C
    have e₁ := third_eq O A B C
    have e₂ : comb O (1/3) (1/3) (1/3) A B C
        = AffineMap.lineMap B (midpoint ℝ C A) (2/3 : ℝ) := by
      rw [← third_eq O]; unfold comb; congr 1; abel
    have e₃ : comb O (1/3) (1/3) (1/3) A B C
        = AffineMap.lineMap C (midpoint ℝ A B) (2/3 : ℝ) := by
      rw [← third_eq O]; unfold comb; congr 1; abel
    refine ⟨⟨?_, ?_, ?_⟩, ⟨e₁, e₂, e₃⟩, fun h Y h₁ h₂ _ => medians_unique h O h₁ h₂, ?_, ?_⟩
    · rw [e₁]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · rw [e₂]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · rw [e₃]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · rw [comb, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right A C O, ← neg_vsub_eq_vsub_rev B O]
      module
    · rw [comb, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right B C O, ← neg_vsub_eq_vsub_rev A O]
      module
  · intro K ι m n _ _ _ M b l x hl h
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, h, ← Finset.sum_smul, hl, one_smul]
  · intro ι _ f l F hl h t
    have := HasDerivAt.sum (u := Finset.univ) fun i _ => (h i t).const_smul (l i)
    rwa [← Finset.sum_smul, hl, one_smul] at this
  · intro K ι _ _ l p hl h
    simp [Polynomial.eval_finsetSum, h, hl]
  · intro K _ p q hp hq
    rw [Polynomial.eval_add, hp, hq, one_add_one_eq_two]

/-- `geo.affine.average#no-other-rule`: in an affine space of dimension at least `n - 1`, finite or
infinite, a rule that makes one point out of `n ≥ 1` points and moves along with every affine map
of the space to itself is an average, with weights that are fixed once and for all. The average is
written with an arbitrary origin `O`. -/
theorem no_other_rule {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    {n : ℕ} (hn : 1 ≤ n) (hdim : ((n - 1 : ℕ) : Cardinal) ≤ Module.rank K V)
    (F : (Fin n → X) → X) (hF : ∀ (f : X →ᵃ[K] X) (P : Fin n → X), F (f ∘ P) = f (F P)) :
    ∃ l : Fin n → K, ∑ i, l i = 1 ∧
      ∀ (P : Fin n → X) (O : X), F P = (∑ i, l i • (P i -ᵥ O)) +ᵥ O := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hdim
  obtain ⟨v, hv⟩ : ∃ v : Fin m → V, LinearIndependent K v := by
    exact exists_linearIndependent_of_le_rank hdim
  obtain ⟨E₀⟩ : Nonempty X := inferInstance
  -- the independent points
  let E : Fin (m + 1) → X := Fin.cons E₀ fun i => v i +ᵥ E₀
  -- an affine map from its linear part and the image of `E₀`
  let aff : (V →ₗ[K] V) → X → (X →ᵃ[K] X) := fun g Y =>
    { toFun := fun Z => g (Z -ᵥ E₀) +ᵥ Y
      linear := g
      map_vadd' := fun Z w => by simp [vadd_vsub_assoc, add_vadd] }
  have aff_apply : ∀ g Y Z, aff g Y Z = g (Z -ᵥ E₀) +ᵥ Y := fun _ _ _ => rfl
  -- the result for the independent points is an average of them
  have hq : F E -ᵥ E₀ ∈ Submodule.span K (Set.range v) := by
    by_contra hq
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hq
    let g : V →ₗ[K] V :=
      LinearMap.id - (φ.smulRight ((φ (F E -ᵥ E₀))⁻¹ • (F E -ᵥ E₀)))
    have hgv : ∀ i, g (v i) = v i := fun i => by
      have : φ (v i) = 0 := hker (Submodule.subset_span ⟨i, rfl⟩)
      simp [g, this]
    have hfix : aff g E₀ ∘ E = E := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [aff_apply, E]
      · simp [aff_apply, E, hgv]
    have h := hF (aff g E₀) E
    rw [hfix, aff_apply] at h
    have h0 : g (F E -ᵥ E₀) = 0 := by simp [g, smul_smul, mul_inv_cancel₀ hφ]
    rw [h0, zero_vadd] at h
    exact hq (by rw [h, vsub_self]; exact Submodule.zero_mem _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hq
  refine ⟨Fin.cons (1 - ∑ i, c i) c, by simp [Fin.sum_univ_succ], fun P O => ?_⟩
  -- a map that carries the independent points to the given ones
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Module.Basis.span hv).constr K fun i => P i.succ -ᵥ P 0)
  have hgv : ∀ i, g (v i) = P i.succ -ᵥ P 0 := fun i => by
    have := LinearMap.congr_fun hg (Module.Basis.span hv i)
    rwa [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
  have hP : aff g (P 0) ∘ E = P := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [aff_apply, E]
    · simp [aff_apply, E, hgv]
  have h := hF (aff g (P 0)) E
  rw [hP, aff_apply, ← hc, map_sum] at h
  simp only [map_smul, hgv] at h
  rw [h, ← vsub_left_cancel_iff (p := O), vadd_vsub, vadd_vsub_assoc, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have : ∀ i : Fin m, c i • (P i.succ -ᵥ P 0)
      = c i • (P i.succ -ᵥ O) - c i • (P 0 -ᵥ O) := fun i => by
    rw [← smul_sub, vsub_sub_vsub_cancel_right]
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_smul]
  module

/-- The middle one of three real numbers. -/
noncomputable def middle (x y z : ℝ) : ℝ := max (min x y) (min (max x y) z)

/-- `middle` is what its name says: the order of the three numbers does not matter, and if they are
in order it is the second. -/
theorem middle_spec :
    (∀ x y z : ℝ, middle x y z = middle y x z ∧ middle x y z = middle x z y) ∧
    (∀ x y z : ℝ, x ≤ y → y ≤ z → middle x y z = y) := by
  refine ⟨fun x y z => ⟨?_, ?_⟩, fun x y z h₁ h₂ => ?_⟩
  · simp only [middle, min_comm x y, max_comm x y]
  · simp only [middle]
    grind
  · simp [middle, h₁, h₂]

/-- `geo.affine.average#median`: the median of three real numbers respects all maps `x ↦ a x + b`,
also with `a ≤ 0`; no weights at all give it for all triples; the median of `1, 2, 9` is `2`, and
their mean is `4`. -/
theorem median :
    (∀ a b x y z : ℝ, middle (a * x + b) (a * y + b) (a * z + b) = a * middle x y z + b) ∧
    (¬ ∃ l m n : ℝ, ∀ x y z : ℝ, middle x y z = l * x + m * y + n * z) ∧
    middle 1 2 9 = 2 ∧ ((1 : ℝ) + 2 + 9) / 3 = 4 := by
  refine ⟨fun a b x y z => ?_, ?_, ?_, by norm_num⟩
  · have key : ∀ u v : ℝ, u ≤ v → 0 ≤ a → a * u ≤ a * v :=
      fun u v h ha => mul_le_mul_of_nonneg_left h ha
    have key' : ∀ u v : ℝ, u ≤ v → a ≤ 0 → a * v ≤ a * u :=
      fun u v h ha => mul_le_mul_of_nonpos_left h ha
    have sorted : ∀ x y z : ℝ, x ≤ y → y ≤ z →
        middle (a * x + b) (a * y + b) (a * z + b) = a * middle x y z + b := by
      intro x y z h₁ h₂
      rw [middle_spec.2 x y z h₁ h₂]
      rcases le_total 0 a with ha | ha
      · exact middle_spec.2 _ _ _ (by linarith [key _ _ h₁ ha]) (by linarith [key _ _ h₂ ha])
      · rw [(middle_spec.1 _ _ _).1, (middle_spec.1 _ _ _).2, (middle_spec.1 _ _ _).1]
        exact middle_spec.2 _ _ _ (by linarith [key' _ _ h₂ ha]) (by linarith [key' _ _ h₁ ha])
    have s₁ := fun x y z => (middle_spec.1 x y z).1
    have s₂ := fun x y z => (middle_spec.1 x y z).2
    rcases le_total x y with h₁ | h₁ <;> rcases le_total y z with h₂ | h₂ <;>
      rcases le_total x z with h₃ | h₃
    · exact sorted x y z h₁ h₂
    · exact sorted x y z h₁ h₂
    · rw [s₂, s₂ x y z]; exact sorted x z y h₃ h₂
    · rw [s₂, s₁, s₂ x y z, s₁ x z y]; exact sorted z x y h₃ h₁
    · rw [s₁, s₁ x y z]; exact sorted y x z h₁ h₃
    · rw [s₁, s₂, s₁ x y z, s₂ y x z]; exact sorted y z x h₂ h₃
    · rw [s₁, s₂, s₁, s₁ x y z, s₂ y x z, s₁ y z x]; exact sorted z y x h₂ h₁
    · rw [s₁, s₂, s₁, s₁ x y z, s₂ y x z, s₁ y z x]; exact sorted z y x h₂ h₁
  · rintro ⟨l, m, n, h⟩
    have h₁ := h 1 0 0
    have h₂ := h 0 1 0
    have h₃ := h 0 0 1
    have h₄ := h 1 1 1
    norm_num [middle] at h₁ h₂ h₃ h₄
    linarith
  · norm_num [middle]

end Arche.Drills.Claims.AveragePageA
