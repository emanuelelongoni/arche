import Arche.Lessons.CStarAlgebras.StinespringSpace

/-! Stinespring's theorem: the easy direction, uniqueness, and the assembled statement. -/

namespace Arche.Lessons.CStarAlgebras.Stinespring

open ContinuousLinearMap StinespringSpace
open scoped ComplexOrder

noncomputable section

universe u v

variable {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {φ : A →ₗ[ℂ] (H →L[ℂ] H)}

section One

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H →L[ℂ] K}

/-- `⟨π(a) V x, π(b) V y⟩ = ⟨φ(b* a) x, y⟩`. -/
theorem known_inner (h : Dilates φ π V) (a b : A) (x y : H) :
    inner ℂ (π b (V y)) (π a (V x)) = inner ℂ y (φ (star b * a) x) := by
  rw [h, map_mul, map_star]
  exact ((adjoint_inner_right V y _).trans (adjoint_inner_right (π b) (V y) _)).symm

/-- Step 1. The sum in the definition is `‖∑ π(aⱼ) V xⱼ‖²`. -/
theorem positive_of_dilates (h : Dilates φ π V) : CompletelyPositive φ := by
  intro n a x
  have e : ∑ i, ∑ j, inner ℂ (x i) (φ (star (a i) * a j) (x j)) =
      ((‖∑ j, π (a j) (V (x j))‖ ^ 2 : ℝ) : ℂ) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, π (a j) (V (x j)))
    push_cast
    refine Eq.trans ?_ this
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => (known_inner h _ _ _ _).symm
  rw [e]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Step 5. `φ(1) = V* V`, so `φ(1) = 1` if and only if `V` preserves the inner product. -/
theorem unital_iff (h : Dilates φ π V) :
    φ 1 = 1 ↔ ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y := by
  have e (x y : H) : inner ℂ x (φ 1 y) = inner ℂ (V x) (V y) := by
    rw [h, map_one]; exact adjoint_inner_right V x (V y)
  constructor
  · intro h1 x y; rw [← e, h1]; rfl
  · intro hV
    ext y
    exact ext_inner_left ℂ fun x => (e x y).trans (hV x y)

/-- The finite sums `∑ π(aⱼ) V xⱼ`. -/
def sums (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : (A →₀ H) →ₗ[ℂ] K :=
  Finsupp.lsum ℂ fun a => ((π a) ∘L V).toLinearMap

omit [CompleteSpace H] in
theorem sums_single (a : A) (x : H) : sums π V (Finsupp.single a x) = π a (V x) := by
  simp [sums]

omit [CompleteSpace H] in
theorem sums_dense (hm : Minimal π V) : DenseRange (sums π V) := by
  refine hm.mono ?_
  change ((Submodule.span ℂ _ : Submodule ℂ K) : Set K) ⊆ (LinearMap.range (sums π V) : Set K)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨Finsupp.single p.1 p.2, sums_single _ _⟩

/-- The inner products of these sums are determined by `φ`. -/
theorem sums_inner (h : Dilates φ π V) (z w : A →₀ H) :
    inner ℂ (sums π V z) (sums π V w) = form φ 1 z w := by
  induction z using Finsupp.induction_linear with
  | zero => simp [form]
  | add z z' a b => rw [map_add, inner_add_left, a, b, form_add_left]
  | single b y =>
    induction w using Finsupp.induction_linear with
    | zero => simp [form]
    | add w w' a b => rw [map_add, inner_add_right, a, b, form_add_right]
    | single a x => rw [sums_single, sums_single, known_inner h, form_single, mul_one]

end One

/-- Step 5. Two minimal triples are related by exactly one unitary map. -/
theorem unique {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {V₁ : H →L[ℂ] K₁} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}
    (h₁ : Dilates φ π₁ V₁) (h₂ : Dilates φ π₂ V₂) (m₁ : Minimal π₁ V₁) (m₂ : Minimal π₂ V₂) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ x, U (V₁ x) = V₂ x) ∧ ∀ a k, U (π₁ a k) = π₂ a (U k) := by
  have norms (w : A →₀ H) : ‖sums π₂ V₂ w‖ = ‖sums π₁ V₁ w‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, sums_inner h₁, sums_inner h₂]
  have d₁ := sums_dense m₁
  -- the map on the span, extended to `K₁`
  let T : K₁ →L[ℂ] K₂ := LinearMap.extendOfNorm (sums π₂ V₂) (sums π₁ V₁)
  have T_apply (w) : T (sums π₁ V₁ w) = sums π₂ V₂ w :=
    LinearMap.extendOfNorm_eq d₁ ⟨1, fun w => by rw [one_mul, norms]⟩ w
  have T_gen (a x) : T (π₁ a (V₁ x)) = π₂ a (V₂ x) := by
    rw [← sums_single, T_apply, sums_single]
  have T_norm : ∀ k, ‖T k‖ = ‖k‖ := by
    refine fun k => d₁.induction_on (p := fun k => ‖T k‖ = ‖k‖) k ?_ ?_
    · exact isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
    · intro w; rw [T_apply, norms]
  -- it is onto, because its image is complete and dense
  have iso : Isometry T := AddMonoidHomClass.isometry_of_norm T T_norm
  have onto : Function.Surjective T := by
    intro k
    have cl : IsClosed (Set.range T) := iso.isClosedEmbedding.isClosed_range
    have : closure (Set.range (sums π₂ V₂)) ⊆ Set.range T := by
      refine closure_minimal ?_ cl
      rintro _ ⟨w, rfl⟩; exact ⟨_, T_apply w⟩
    exact this (sums_dense m₂ k)
  let U : K₁ ≃ₗᵢ[ℂ] K₂ := LinearIsometryEquiv.ofSurjective ⟨T.toLinearMap, T_norm⟩ onto
  have U_eq (k) : U k = T k := rfl
  refine ⟨U, ⟨fun x => ?_, fun a k => ?_⟩, ?_⟩
  · have := T_gen 1 x
    rw [map_one, map_one] at this
    exact this
  · have : T ∘L π₁ a = π₂ a ∘L T := by
      refine ContinuousLinearMap.ext_on m₁ ?_
      rintro _ ⟨⟨b, x⟩, rfl⟩
      change T (π₁ a (π₁ b (V₁ x))) = π₂ a (T (π₁ b (V₁ x)))
      have ab := T_gen (a * b) x
      rw [map_mul, map_mul] at ab
      rw [T_gen]; exact ab
    exact DFunLike.congr_fun this k
  · rintro U' ⟨hV, hπ⟩
    have : (U' : K₁ →L[ℂ] K₂) = T := by
      refine ContinuousLinearMap.ext_on m₁ ?_
      rintro _ ⟨⟨b, x⟩, rfl⟩
      change U' (π₁ b (V₁ x)) = T (π₁ b (V₁ x))
      rw [hπ, hV, T_gen]
    ext k
    exact DFunLike.congr_fun this k

/-- ana.cstar.stinespring.proof. (a) `φ` is completely positive if and only if it has the form
`V* π(a) V`; (b) `K` can be chosen minimal, and two minimal triples are related by exactly one
unitary map; (c) `φ(1) = 1` if and only if `V` preserves the inner product. -/
theorem stinespring (φ : A →ₗ[ℂ] (H →L[ℂ] H)) :
    (CompletelyPositive φ ↔ ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      Dilates φ π V) ∧
    (CompletelyPositive φ → ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K)
      (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      Dilates φ π V ∧ Minimal π V) ∧
    (∀ (K₁ K₂ : Type (max u v)) [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
      [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
      (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁) (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂))
      (V₂ : H →L[ℂ] K₂), Dilates φ π₁ V₁ → Dilates φ π₂ V₂ → Minimal π₁ V₁ → Minimal π₂ V₂ →
      ∃! U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ x, U (V₁ x) = V₂ x) ∧ ∀ a k, U (π₁ a k) = π₂ a (U k)) ∧
    (∀ (K : Type (max u v)) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K), Dilates φ π V →
      (φ 1 = 1 ↔ ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)) := by
  refine ⟨⟨fun h => ⟨Space h, _, _, inferInstance, rep h, base h, dilates h⟩, ?_⟩,
    fun h => ⟨Space h, _, _, inferInstance, rep h, base h, dilates h, minimal h⟩, ?_, ?_⟩
  · rintro ⟨K, _, _, _, π, V, h⟩
    exact positive_of_dilates h
  · intro K₁ K₂ _ _ _ _ _ _ π₁ V₁ π₂ V₂ h₁ h₂ m₁ m₂
    exact unique h₁ h₂ m₁ m₂
  · intro K _ _ _ π V h
    exact unital_iff h

/-- The remark at the end of the statement, for `H = ℂ`: complete positivity is the condition
`φ(a* a) ≥ 0` on a state. -/
theorem complex_case (φ : A →ₗ[ℂ] (ℂ →L[ℂ] ℂ)) :
    CompletelyPositive φ ↔ ∀ a, 0 ≤ φ (star a * a) 1 := by
  constructor
  · intro h a
    simpa using h 1 (fun _ => a) (fun _ => 1)
  · intro h n a x
    have s (c : A) (z : ℂ) : φ c z = z * φ c 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have e : ∑ i, ∑ j, inner ℂ (x i) (φ (star (a i) * a j) (x j)) =
        φ (star (∑ i, x i • a i) * ∑ j, x j • a j) 1 := by
      rw [star_sum, Finset.sum_mul, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_mul_smul_comm, map_smul, smul_apply, s, RCLike.inner_apply, smul_eq_mul]
      simp only [Complex.star_def]
      ring
    rw [e]; exact h _

end

end Arche.Lessons.CStarAlgebras.Stinespring
