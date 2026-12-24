import Arche.Lessons.Convex.Elimination
import Arche.Lessons.Polytopes.TwoDescriptions

/-! Steps 1 and 3 of geo.polytopes.faces.proof: faces and sets of walls. -/

open Set Module Matrix
namespace Arche.Lessons.Polytopes.Walls
open Shared TwoDescriptions

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The lemma of Farkas for linear functions, from its form for matrices by a basis. -/
lemma farkas [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (a : ι → E →ₗ[ℝ] ℝ) (c : E →ₗ[ℝ] ℝ)
    (h : ∀ w, (∀ i, a i w ≤ 0) → c w ≤ 0) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ c = ∑ i, l i • a i := by
  let B := finBasis ℝ E
  let A : Matrix (Fin (finrank ℝ E)) ι ℝ := Matrix.of fun j i => a i (B j)
  by_contra no
  have none : ¬ ∃ x, 0 ≤ x ∧ A *ᵥ x = fun j => c (B j) := by
    rintro ⟨x, hx, e⟩
    refine no ⟨x, hx, B.ext fun j => ?_⟩
    rw [← congrFun e j]
    simp [A, mulVec, dotProduct, mul_comm]
  obtain ⟨y, hy, neg⟩ := (Convex.Elimination.farkas A _).mp none
  have val (f : E →ₗ[ℝ] ℝ) : f (-∑ j, y j • B j) = -∑ j, y j * f (B j) := by simp
  have := h (-∑ j, y j • B j) fun i => by
    rw [val, neg_nonpos]
    have := hy i
    simpa [A, mulVec, dotProduct, mul_comm] using this
  rw [val, neg_nonpos] at this
  exact neg.not_ge this

variable {ι : Type} {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- Step 1, first half. The sum of the `a i` with `i ∈ I` is largest exactly on `P_I`. -/
lemma isFace_wall [Finite ι] {I : Set ι} (h : (wall a b I).Nonempty) :
    IsFace (poly a b) (wall a b I) := by
  classical
  refine ⟨h, ∑ i ∈ I.toFinite.toFinset, a i, ?_⟩
  have val (x : E) : (∑ i ∈ I.toFinite.toFinset, a i) x = ∑ i ∈ I.toFinite.toFinset, a i x := by
    simp
  have le (x) (hx : x ∈ poly a b) : (∑ i ∈ I.toFinite.toFinset, a i) x ≤
      ∑ i ∈ I.toFinite.toFinset, b i := by
    rw [val]
    exact Finset.sum_le_sum fun i _ => hx i
  have eq (x) (hx : x ∈ wall a b I) : (∑ i ∈ I.toFinite.toFinset, a i) x =
      ∑ i ∈ I.toFinite.toFinset, b i := by
    rw [val]
    exact Finset.sum_congr rfl fun i hi => hx.2 i (by simpa using hi)
  ext x
  refine ⟨fun hx => ⟨hx.1, fun y hy => (le y hy).trans (eq x hx).ge⟩, ?_⟩
  rintro ⟨hx, top⟩
  obtain ⟨z, hz⟩ := h
  refine ⟨hx, fun i hi => ?_⟩
  have s := le_antisymm (le x hx) ((eq z hz).ge.trans (top z hz.1))
  rw [val] at s
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hx i).mp s i (by simpa using hi)

/-- Step 1, second half. A mean `x₀` of points of the face lies on no more walls than all of the
face, and the lemma of Farkas shows that the face is `P_{I(x₀)}`. -/
lemma face_eq_wall [FiniteDimensional ℝ E] [Finite ι] {F : Set E} (h : IsFace (poly a b) F) :
    ∃ x₀ ∈ F, F = wall a b (tight a b x₀) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨⟨p, hp⟩, c, eq⟩ := h
  have cv : Convex ℝ F := by
    rw [eq]
    intro x hx y hy s t hs ht hst
    refine ⟨convex_poly hx.1 hy.1 hs ht hst, fun z hz => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) hs
    have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) ht
    have h3 : c z = s * c z + t * c z := by rw [← add_mul, hst, one_mul]
    linarith
  have sub : F ⊆ poly a b := by rw [eq]; exact fun _ hx => hx.1
  let I : Set ι := {i | ∀ x ∈ F, a i x = b i}
  have mean (J : Finset ι) : ∃ x ∈ F, ∀ i ∈ J, i ∉ I → a i x < b i := by
    induction J using Finset.induction_on with
    | empty => exact ⟨p, hp, by simp⟩
    | @insert j J _ ih =>
      obtain ⟨x, hx, low⟩ := ih
      by_cases hj : j ∈ I
      · refine ⟨x, hx, fun i hi n => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (n hj).elim
        · exact low i hi n
      · obtain ⟨y, hy, ne⟩ : ∃ y ∈ F, a j y ≠ b j := by
          by_contra! all
          exact hj all
        refine ⟨(1/2:ℝ) • x + (1/2:ℝ) • y, cv hx hy (by norm_num) (by norm_num) (by norm_num),
          fun i hi n => ?_⟩
        simp only [map_add, map_smul, smul_eq_mul]
        have hx' := sub hx i
        have hy' := sub hy i
        rcases Finset.mem_insert.mp hi with rfl | hi
        · linarith [lt_of_le_of_ne hy' ne]
        · linarith [low i hi n]
  obtain ⟨x₀, h₀, low⟩ := mean Finset.univ
  have ti : tight a b x₀ = I := by
    ext i
    refine ⟨fun hi => ?_, fun hi => hi x₀ h₀⟩
    by_contra n
    exact (low i (Finset.mem_univ i) n).ne hi
  refine ⟨x₀, h₀, Subset.antisymm (fun x hx => ⟨sub hx, fun i hi => ?_⟩) ?_⟩
  · rw [ti] at hi
    exact hi x hx
  · have top : ∀ y ∈ poly a b, c y ≤ c x₀ := by
      have := h₀
      rw [eq] at this
      exact this.2
    obtain ⟨l, -, comb⟩ := farkas (fun i : tight a b x₀ => a i) c fun w hw => by
      obtain ⟨ε, pos, st⟩ := step (sub h₀) fun i hi => hw ⟨i, hi⟩
      have := top _ (st ε pos.le le_rfl)
      rw [map_add, map_smul, smul_eq_mul] at this
      by_contra! q
      linarith [mul_pos pos q]
    intro x hx
    have same : c x = c x₀ := by
      rw [comb]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hx.2 i i.2, show a i x₀ = b i from i.2]
    rw [eq]
    exact ⟨hx.1, fun y hy => (top y hy).trans same.ge⟩

/-- Faces of a face are faces, because the face is given by the inequalities of `P` and the
opposite ones for `i ∈ I`. -/
lemma face_trans [FiniteDimensional ℝ E] [Finite ι] {F G : Set E} (h : IsFace (poly a b) F)
    (k : IsFace F G) : IsFace (poly a b) G := by
  obtain ⟨x, -, eq⟩ := face_eq_wall h
  rw [eq, wall_eq_poly] at k
  obtain ⟨y, hy, eq'⟩ := face_eq_wall k
  have : G = wall a b (tight a b x ∪ tight a b y) := by
    rw [eq']
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [← wall_eq_poly] at h1
      refine ⟨h1.1, ?_⟩
      rintro i (hi | hi)
      · exact h1.2 i hi
      · exact h2 (.inl i) hi
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [← wall_eq_poly]; exact ⟨h1, fun i hi => h2 i (.inl hi)⟩, ?_⟩
      rintro (i | i) hi
      · exact h2 i (.inr hi)
      · exact congrArg Neg.neg (h2 i (.inl i.2))
  rw [this] at k ⊢
  exact isFace_wall k.1

/-- Step 3. The smallest face that contains `x` is `P_{I(x)}`, and `x` is in the inner part of this
face only. -/
lemma mem_innerPart_iff [FiniteDimensional ℝ E] [Finite ι] {F : Set E}
    (h : IsFace (poly a b) F) {x : E} (hx : x ∈ poly a b) :
    x ∈ innerPart (poly a b) F ↔ F = wall a b (tight a b x) := by
  have least {G : Set E} (hG : IsFace (poly a b) G) (m : x ∈ G) : wall a b (tight a b x) ⊆ G := by
    obtain ⟨y, -, eq⟩ := face_eq_wall hG
    rw [eq] at m ⊢
    exact fun z hz => ⟨hz.1, fun i hi => hz.2 i (m.2 i hi)⟩
  constructor
  · rintro ⟨m, small⟩
    exact (small _ (isFace_wall ⟨x, mem_wall_tight hx⟩) (least h m) (mem_wall_tight hx)).symm
  · intro eq
    refine ⟨eq ▸ mem_wall_tight hx, fun G hG sub m => Subset.antisymm sub ?_⟩
    rw [eq]
    exact least hG m

end Algebra

end Arche.Lessons.Polytopes.Walls
