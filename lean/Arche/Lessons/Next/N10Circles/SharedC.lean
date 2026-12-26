import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-! Three vectors of length one with the products `-1`, in a real space with a symmetric bilinear
form: the common part of `geo.circles.fourth-circle.proof` (dimension 4) and
`geo.circles.six-balls.proof` (dimension 5). -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.SharedC

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Three vectors of length one, each two with the product `-1`. -/
structure Tri (B : LinearMap.BilinForm ℝ V) (v₁ v₂ v₃ : V) : Prop where
  symm : ∀ x y, B x y = B y x
  h11 : B v₁ v₁ = 1
  h22 : B v₂ v₂ = 1
  h33 : B v₃ v₃ = 1
  h12 : B v₁ v₂ = -1
  h13 : B v₁ v₃ = -1
  h23 : B v₂ v₃ = -1

variable {B : LinearMap.BilinForm ℝ V} {v₁ v₂ v₃ : V}

namespace Tri

lemma h21 (h : Tri B v₁ v₂ v₃) : B v₂ v₁ = -1 := by rw [h.symm, h.h12]
lemma h31 (h : Tri B v₁ v₂ v₃) : B v₃ v₁ = -1 := by rw [h.symm, h.h13]
lemma h32 (h : Tri B v₁ v₂ v₃) : B v₃ v₂ = -1 := by rw [h.symm, h.h23]

/-- The products of a combination with the three vectors. -/
lemma comb (h : Tri B v₁ v₂ v₃) (a b c : ℝ) :
    B (a • v₁ + b • v₂ + c • v₃) v₁ = 2 * a - (a + b + c) ∧
    B (a • v₁ + b • v₂ + c • v₃) v₂ = 2 * b - (a + b + c) ∧
    B (a • v₁ + b • v₂ + c • v₃) v₃ = 2 * c - (a + b + c) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.h11,
    h.h22, h.h33, h.h12, h.h13, h.h23, h.h21, h.h31, h.h32]
  refine ⟨by ring, by ring, by ring⟩

/-- The three vectors are linearly independent. -/
lemma independent (h : Tri B v₁ v₂ v₃) {a b c : ℝ} (e : a • v₁ + b • v₂ + c • v₃ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.comb a b c
  rw [e, map_zero, LinearMap.zero_apply] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The sum of the three vectors has the products `-1` with each of them, and `-3` with itself. -/
lemma sum (h : Tri B v₁ v₂ v₃) :
    B (v₁ + v₂ + v₃) v₁ = -1 ∧ B (v₁ + v₂ + v₃) v₂ = -1 ∧ B (v₁ + v₂ + v₃) v₃ = -1 ∧
      B (v₁ + v₂ + v₃) (v₁ + v₂ + v₃) = -3 := by
  obtain ⟨h1, h2, h3⟩ := h.comb 1 1 1
  simp only [one_smul] at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [map_add, map_add, h1, h2, h3]; norm_num

end Tri

/-- The three conditions `B t vᵢ = 0`, as one linear map. -/
def conditions (B : LinearMap.BilinForm ℝ V) (v₁ v₂ v₃ : V) : V →ₗ[ℝ] ℝ × ℝ × ℝ :=
  (B.flip v₁).prod ((B.flip v₂).prod (B.flip v₃))

/-- The space of all `t` that are orthogonal to the three vectors. -/
def W (B : LinearMap.BilinForm ℝ V) (v₁ v₂ v₃ : V) : Submodule ℝ V :=
  LinearMap.ker (conditions B v₁ v₂ v₃)

lemma mem_W {t : V} : t ∈ W B v₁ v₂ v₃ ↔ B t v₁ = 0 ∧ B t v₂ = 0 ∧ B t v₃ = 0 := by
  simp [W, conditions, LinearMap.mem_ker]

/-- The three conditions are independent: their values can be prescribed. -/
lemma conditions_surjective (h : Tri B v₁ v₂ v₃) :
    Function.Surjective (conditions B v₁ v₂ v₃) := by
  rintro ⟨x, y, z⟩
  obtain ⟨h1, h2, h3⟩ :=
    h.comb ((x - (x + y + z)) / 2) ((y - (x + y + z)) / 2) ((z - (x + y + z)) / 2)
  refine ⟨_, Prod.ext (h1.trans ?_) (Prod.ext (h2.trans ?_) (h3.trans ?_))⟩ <;> dsimp only <;> ring

/-- So `W` has three dimensions less than the space. -/
lemma finrank_W [FiniteDimensional ℝ V] (h : Tri B v₁ v₂ v₃) :
    finrank ℝ (W B v₁ v₂ v₃) + 3 = finrank ℝ V := by
  have r := LinearMap.finrank_range_add_finrank_ker (conditions B v₁ v₂ v₃)
  rw [LinearMap.range_eq_top.mpr (conditions_surjective h), finrank_top] at r
  have : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  rw [this] at r
  rw [W]; omega

/-- If the form is positive on the image of an injective linear map whose image has one dimension
less than the space, then it is positive on `W`: a vector `t` with `B t t ≤ 0` would span with the
sum of the three vectors a plane without a vector of positive length. -/
lemma pos_W [FiniteDimensional ℝ V] {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (h : Tri B v₁ v₂ v₃) (f : U →ₗ[ℝ] V) (hf : Function.Injective f)
    (hd : finrank ℝ U + 1 = finrank ℝ V) (hpos : ∀ x, x ≠ 0 → 0 < B (f x) (f x)) {t : V}
    (ht : t ∈ W B v₁ v₂ v₃) (h0 : t ≠ 0) : 0 < B t t := by
  obtain ⟨h1, h2, h3⟩ := mem_W.mp ht
  set n := v₁ + v₂ + v₃ with hn
  have nn : B n n = -3 := h.sum.2.2.2
  have tn : B t n = 0 := by rw [hn, map_add, map_add, h1, h2, h3]; norm_num
  have nt : B n t = 0 := by rw [h.symm, tn]
  by_contra hneg
  rw [not_lt] at hneg
  -- `n` and `t` span a plane
  have li : LinearIndependent ℝ ![n, t] := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have e1 := congrArg (fun x => B x n) e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, nn, tn,
      map_zero, LinearMap.zero_apply] at e1
    have ha : a = 0 := by linarith
    rw [ha, zero_smul, zero_add] at e
    exact ⟨ha, (smul_eq_zero.mp e).resolve_right h0⟩
  have plane : finrank ℝ (Submodule.span ℝ (Set.range ![n, t])) = 2 := by
    simpa using finrank_span_eq_card li
  -- it has a vector in common with the positive subspace
  have meet : ¬ Disjoint (Submodule.span ℝ (Set.range ![n, t])) (LinearMap.range f) := by
    intro hdis
    have := Submodule.finrank_add_finrank_le_of_disjoint hdis
    rw [plane, LinearMap.finrank_range_of_inj hf] at this
    omega
  rw [Submodule.disjoint_def] at meet
  push Not at meet
  obtain ⟨x, hx, ⟨y, rfl⟩, hne⟩ := meet
  have hy : y ≠ 0 := by rintro rfl; exact hne (map_zero f)
  have p := hpos y hy
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, e⟩ := hx
  rw [← e] at p
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, nn, tn,
    nt] at p
  nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg b) (neg_nonneg.mpr hneg)]

end Arche.Lessons.Next.N10Circles.SharedC
end
