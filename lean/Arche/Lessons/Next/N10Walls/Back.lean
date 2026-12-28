import Arche.Lessons.Polytopes.Faces

/-! From the middle of a face one can go in both directions. The model of a polytope is the one of
`Arche.Lessons.Polytopes.Shared`: `poly a b` is the set given by the inequalities `a i x ≤ b i`,
`tight a b x` is `I(x)`, and `wall a b I` is `P_I`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.Back
open Polytopes.Shared

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- Step 1. The value of `a i` at `x₀ + ε (x₀ - x)` is `b i + ε (b i - a i x)` for `i ∈ I`. The
other inequalities are strict at `x₀`. -/
lemma go_back [Finite ι] {x₀ x : E} (h₀ : x₀ ∈ poly a b) (hx : x ∈ poly a b) :
    x ∈ wall a b (tight a b x₀) ↔ ∃ ε > (0:ℝ), x₀ + ε • (x₀ - x) ∈ poly a b := by
  have val {i} (hi : i ∈ tight a b x₀) (ε : ℝ) :
      a i (x₀ + ε • (x₀ - x)) = b i + ε * (b i - a i x) := by
    rw [map_add, map_smul, map_sub, show a i x₀ = b i from hi, smul_eq_mul]
  constructor
  · intro h
    obtain ⟨ε, pos, st⟩ := step (v := x₀ - x) h₀ fun i hi => by
      rw [map_sub, h.2 i hi, show a i x₀ = b i from hi, sub_self]
    exact ⟨ε, pos, st ε pos.le le_rfl⟩
  · rintro ⟨ε, pos, h⟩
    refine ⟨hx, fun i hi => le_antisymm (hx i) ?_⟩
    have := h i
    rw [val hi] at this
    by_contra! lt
    linarith [mul_pos pos (sub_pos.mpr lt)]

/-- Step 2. A linear function that is largest at `x₀` is constant on `P_I`. -/
lemma constant [Finite ι] {x₀ : E} (h₀ : x₀ ∈ poly a b) {c : E →ₗ[ℝ] ℝ}
    (top : ∀ y ∈ poly a b, c y ≤ c x₀) {x : E} (hx : x ∈ wall a b (tight a b x₀)) :
    c x = c x₀ := by
  obtain ⟨ε, pos, h⟩ := (go_back h₀ hx.1).mp hx
  refine le_antisymm (top x hx.1) ?_
  have := top _ h
  rw [map_add, map_smul, map_sub, smul_eq_mul] at this
  by_contra! lt
  linarith [mul_pos pos (sub_pos.mpr lt)]

/-- Step 3. The sum of the `a i` with `i ∈ I` is largest exactly on `P_I`. -/
lemma wall_face [Finite ι] {x₀ : E} (h₀ : x₀ ∈ poly a b) :
    IsFace (poly a b) (wall a b (tight a b x₀)) := by
  classical
  have := Fintype.ofFinite ι
  let J : Finset ι := Finset.univ.filter (· ∈ tight a b x₀)
  have mem (i) : i ∈ J ↔ i ∈ tight a b x₀ := by simp [J]
  have val (x : E) : (∑ i ∈ J, a i) x = ∑ i ∈ J, a i x := by simp
  have le (x) (hx : x ∈ poly a b) : (∑ i ∈ J, a i) x ≤ ∑ i ∈ J, b i := by
    rw [val]
    exact Finset.sum_le_sum fun i _ => hx i
  have iff (x) (hx : x ∈ poly a b) :
      (∑ i ∈ J, a i) x = ∑ i ∈ J, b i ↔ x ∈ wall a b (tight a b x₀) := by
    rw [val, Finset.sum_eq_sum_iff_of_le fun i _ => hx i]
    exact ⟨fun h => ⟨hx, fun i hi => h i ((mem i).mpr hi)⟩, fun h i hi => h.2 i ((mem i).mp hi)⟩
  have top := (iff x₀ h₀).mpr (mem_wall_tight h₀)
  refine ⟨⟨x₀, mem_wall_tight h₀⟩, ∑ i ∈ J, a i, ?_⟩
  ext x
  constructor
  · exact fun hx => ⟨hx.1, fun y hy => (le y hy).trans ((iff x hx.1).mpr hx).ge⟩
  · rintro ⟨hx, big⟩
    exact (iff x hx).mp (le_antisymm (le x hx) (top.ge.trans (big x₀ h₀)))

/-- Step 3. Each face that contains `x₀` contains `P_I`, by Step 2. -/
lemma smallest [Finite ι] {x₀ : E} (h₀ : x₀ ∈ poly a b) {F : Set E} (hF : IsFace (poly a b) F)
    (m : x₀ ∈ F) : wall a b (tight a b x₀) ⊆ F := by
  obtain ⟨-, c, rfl⟩ := hF
  exact fun x hx => ⟨hx.1, fun y hy => (m.2 y hy).trans (constant h₀ m.2 hx).ge⟩

lemma face_convex {F : Set E} (hF : IsFace (poly a b) F) : Convex ℝ F := by
  obtain ⟨-, c, rfl⟩ := hF
  intro x hx y hy s t hs ht hst
  refine ⟨convex_poly hx.1 hy.1 hs ht hst, fun z hz => ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc c z = s * c z + t * c z := by rw [← add_mul, hst, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) hs)
      (mul_le_mul_of_nonneg_left (hy.2 z hz) ht)

/-- Step 3. Each face is `P_{I(x₀)}` for the mean `x₀` of points of the face, one for each
inequality, at which this inequality is strict if that is possible. One more point is added, so that
there is always one. -/
lemma face_eq [Finite ι] {F : Set E} (hF : IsFace (poly a b) F) :
    ∃ x₀ ∈ F, F = wall a b (tight a b x₀) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := hF.1
  have ex (o : Option ι) : ∃ q ∈ F, ∀ i ∈ o, (∃ y ∈ F, a i y ≠ b i) → a i q ≠ b i := by
    cases o with
    | none => exact ⟨p, hp, by simp⟩
    | some i =>
      by_cases h : ∃ y ∈ F, a i y ≠ b i
      · obtain ⟨y, hy, ne⟩ := h
        refine ⟨y, hy, fun j hj _ => ?_⟩
        obtain rfl := Option.mem_some_iff.mp hj
        exact ne
      · refine ⟨p, hp, fun j hj k => ?_⟩
        obtain rfl := Option.mem_some_iff.mp hj
        exact (h k).elim
  choose q hq strict using ex
  let N : ℝ := Fintype.card (Option ι)
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have one : ∑ _o : Option ι, N⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  let x₀ := ∑ o, N⁻¹ • q o
  have h₀ : x₀ ∈ F := (face_convex hF).sum_mem (fun _ _ => (inv_pos.mpr pos).le) one fun o _ => hq o
  have all (i) (hi : i ∈ tight a b x₀) (x) (hx : x ∈ F) : a i x = b i := by
    by_contra ne
    have lt : a i x₀ < ∑ _o : Option ι, N⁻¹ * b i := by
      simp only [x₀, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_lt_sum
        (fun o _ => mul_le_mul_of_nonneg_left (hF.subset (hq o) i) (inv_pos.mpr pos).le)
        ⟨some i, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (inv_pos.mpr pos)⟩
      exact lt_of_le_of_ne (hF.subset (hq _) i) (strict (some i) i rfl ⟨x, hx, ne⟩)
    rw [← Finset.sum_mul, one, one_mul] at lt
    exact lt.ne hi
  exact ⟨x₀, h₀, Subset.antisymm (fun x hx => ⟨hF.subset hx, fun i hi => all i hi x hx⟩)
    (smallest (hF.subset h₀) hF h₀)⟩

/-- The common zeros of the `a i` with `i ∈ I` have the dimension `n` minus the rank. -/
lemma finrank_dirs [FiniteDimensional ℝ E] (I : Set ι) :
    finrank ℝ (dirs a I) + finrank ℝ (Submodule.span ℝ (a '' I)) = finrank ℝ E := by
  have : dirs a I = (Submodule.span ℝ (a '' I)).dualCoannihilator := by
    ext v
    rw [Submodule.mem_dualCoannihilator, mem_dirs]
    constructor
    · intro h f hf
      induction hf using Submodule.span_induction with
      | mem f hf => obtain ⟨i, hi, rfl⟩ := hf; exact h i hi
      | zero => rfl
      | add f g _ _ hf hg => rw [LinearMap.add_apply, hf, hg, add_zero]
      | smul t f _ hf => rw [LinearMap.smul_apply, hf, smul_zero]
    · exact fun h i hi => h _ (Submodule.subset_span (mem_image_of_mem a hi))
  rw [this, add_comm]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

/-- Step 4. Near `x₀` the set `P_I` is the subspace of the solutions of the equations with
`i ∈ I`, so it spans this subspace. -/
lemma dim_wall [Finite ι] [FiniteDimensional ℝ E] {x₀ : E} (h₀ : x₀ ∈ poly a b) :
    dim (wall a b (tight a b x₀)) + finrank ℝ (Submodule.span ℝ (a '' tight a b x₀)) =
      finrank ℝ E := by
  rw [dim, span_wall h₀, finrank_dirs]

/-- geo.walls.back.proof. The four parts, for the polytope given by the inequalities `a i x ≤ b i`
and a point `x₀` of it. -/
theorem back [Finite ι] [FiniteDimensional ℝ E] (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (_ : IsPolytope (poly a b)) (_ : (poly a b).Nonempty) :
    (∀ x₀ ∈ poly a b,
      -- (a)
      (∀ x ∈ poly a b, x ∈ wall a b (tight a b x₀) ↔
        ∃ ε > (0:ℝ), x₀ + ε • (x₀ - x) ∈ poly a b) ∧
      -- (b)
      (∀ c : E →ₗ[ℝ] ℝ, (∀ y ∈ poly a b, c y ≤ c x₀) →
        ∀ x ∈ wall a b (tight a b x₀), ∀ y ∈ wall a b (tight a b x₀), c x = c y) ∧
      -- (c), first half
      (IsFace (poly a b) (wall a b (tight a b x₀)) ∧ x₀ ∈ wall a b (tight a b x₀) ∧
        ∀ F, IsFace (poly a b) F → x₀ ∈ F → wall a b (tight a b x₀) ⊆ F) ∧
      -- (d)
      dim (wall a b (tight a b x₀)) =
        finrank ℝ E - finrank ℝ (Submodule.span ℝ (a '' tight a b x₀)) ∧
      finrank ℝ (Submodule.span ℝ (a '' tight a b x₀)) ≤ finrank ℝ E) ∧
    -- (c), second half
    ∀ F, IsFace (poly a b) F → ∃ x₀ ∈ F, F = wall a b (tight a b x₀) := by
  refine ⟨fun x₀ h₀ => ⟨fun x hx => go_back h₀ hx, fun c top x hx y hy =>
    (constant h₀ top hx).trans (constant h₀ top hy).symm,
    ⟨wall_face h₀, mem_wall_tight h₀, fun F hF m => smallest h₀ hF m⟩, ?_, ?_⟩,
    fun F hF => face_eq hF⟩
  all_goals have := dim_wall h₀; omega

end Arche.Lessons.Next.N10Walls.Back
