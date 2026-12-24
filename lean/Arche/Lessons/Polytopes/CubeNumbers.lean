import Arche.Lessons.Polytopes.Cube

/-! The cube is simple. Its arriving edges and the checks of the exercise. -/

open Set Module
namespace Arche.Lessons.Polytopes.CubeNumbers
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2
open _root_.Arche.Lessons.Polytopes.Cube

variable {d : ℕ}

/-- The vertex with the coordinates `1` at `B`. -/
noncomputable abbrev corner (B : Finset (Fin d)) : Fin d → ℝ := mid ∅ B

lemma corner_apply (B : Finset (Fin d)) (i : Fin d) : corner B i = if i ∈ B then 1 else 0 :=
  (mid_mem ∅ B).2 i (Finset.notMem_empty i)

lemma part_empty (B : Finset (Fin d)) : part ∅ B = {corner B} := by
  refine Subset.antisymm (fun x hx => funext fun i => ?_) (singleton_subset_iff.mpr (mid_mem ∅ B))
  rw [hx.2 i (Finset.notMem_empty i), corner_apply]

lemma vertices : (cube d).extremePoints ℝ = range corner := by
  ext v
  constructor
  · intro hv
    obtain ⟨hF, e⟩ := (face_dim_zero cube_polytope _).mpr ⟨v, hv, rfl⟩
    obtain ⟨A, B, -, eq⟩ := face_part hF
    rw [eq, part_dim, Finset.card_eq_zero] at e
    rw [e, part_empty] at eq
    exact ⟨B, (singleton_injective eq).symm⟩
  · rintro ⟨B, rfl⟩
    have := (face_dim_zero cube_polytope (part ∅ B)).mp ⟨part_face ∅ B, by rw [part_dim]; rfl⟩
    obtain ⟨w, hw, e⟩ := this
    rw [part_empty] at e
    rwa [singleton_injective e]

lemma corner_inj : Function.Injective (corner : Finset (Fin d) → Fin d → ℝ) := fun B B' e =>
  (part_inj (Finset.disjoint_empty_left B) (Finset.disjoint_empty_left B')
    (by rw [part_empty, part_empty, e])).2

/-- The faces through the vertex `corner B`: only the free coordinates can be chosen. -/
lemma through {B : Finset (Fin d)} {F : Set (Fin d → ℝ)} (hF : IsFace (cube d) F)
    (v : corner B ∈ F) : ∃ A, F = part A (B \ A) := by
  obtain ⟨A, B', dis, rfl⟩ := face_part hF
  refine ⟨A, congrArg _ (Finset.ext fun i => ?_)⟩
  rw [Finset.mem_sdiff]
  by_cases a : i ∈ A
  · exact iff_of_false (Finset.disjoint_left.mp dis a) fun h => h.2 a
  · have h1 := v.2 i a
    rw [corner_apply] at h1
    split_ifs at h1 with p q q
    · exact iff_of_true q ⟨p, a⟩
    · norm_num at h1
    · norm_num at h1
    · exact iff_of_false q fun h => p h.1

lemma part_mono (B : Finset (Fin d)) {A A' : Finset (Fin d)} :
    part A (B \ A) ⊆ part A' (B \ A') ↔ A ⊆ A' := by
  refine ⟨part_sub, fun h x hx => ⟨hx.1, fun i hi => ?_⟩⟩
  have hi' : i ∉ A := fun k => hi (h k)
  rw [hx.2 i hi']
  simp [hi, hi']

lemma corner_mem (A B : Finset (Fin d)) : corner B ∈ part A (B \ A) := by
  refine (part_mono B).mpr (Finset.empty_subset A) ?_
  rw [Finset.sdiff_empty]
  exact mid_mem ∅ B

/-- The edge at `corner B` in the direction `i`. -/
def edge (B : Finset (Fin d)) (i : Fin d) : Set (Fin d → ℝ) := part {i} (B \ {i})

lemma edge_inj' (B : Finset (Fin d)) : Function.Injective (edge B) := fun i j e =>
  Finset.mem_singleton.mp ((part_mono B).mp (e : part {i} _ = part {j} _).subset
    (Finset.mem_singleton_self i))

/-- The edges at a vertex of a face are those in the directions of its free coordinates. -/
lemma edges_part (A B : Finset (Fin d)) :
    edgesAt (part A (B \ A)) (corner B) = edge B '' A := by
  rw [edgesAt_face cube_polytope (part_face A _)]
  ext K
  constructor
  · rintro ⟨⟨hK, one, vK⟩, sub⟩
    obtain ⟨A', rfl⟩ := through hK vK
    rw [part_dim, Finset.card_eq_one] at one
    obtain ⟨i, rfl⟩ := one
    exact ⟨i, Finset.singleton_subset_iff.mp ((part_mono B).mp sub), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨part_face _ _, ?_, corner_mem _ B⟩, ?_⟩
    · rw [edge, part_dim, Finset.card_singleton]
    · exact (part_mono B).mpr (Finset.singleton_subset_iff.mpr hi)

lemma part_univ (B : Finset (Fin d)) : part Finset.univ (B \ Finset.univ) = cube d := by
  ext x
  simp [part]

lemma edges_cube (B : Finset (Fin d)) : edgesAt (cube d) (corner B) = range (edge B) := by
  rw [← part_univ B, edges_part, Finset.coe_univ, image_univ]

lemma dim_cube : dim (cube d) = d := by rw [← part_univ ∅, part_dim, Finset.card_fin]

/-- The cube is simple, so the numbers `h_i` are defined. -/
lemma simple : IsSimple (cube d) := by
  classical
  intro v hv
  have hv' := hv
  rw [vertices] at hv'
  obtain ⟨B, rfl⟩ := hv'
  refine ⟨?_, fun K hK => ?_⟩
  · rw [edges_cube, ← image_univ, ncard_image_of_injective _ (edge_inj' B), ncard_univ, dim_cube]
    simp
  · let A : Finset (Fin d) := {i | edge B i ∈ K}
    have eK : edge B '' A = K := by
      ext L
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro hL
        have := hK hL
        rw [edges_cube] at this
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩, rfl⟩
    have e := (edges_part A B).trans eK
    refine ⟨_, ⟨part_face A (B \ A), ?_, corner_mem A B, e⟩, fun G hG =>
      face_unique cube_polytope hv hG.1 (part_face A _) hG.2.2.1 (corner_mem A B)
        (hG.2.2.2.trans e.symm)⟩
    rw [part_dim, ← eK, ncard_image_of_injective _ (edge_inj' B), ncard_coe_finset]

/-- Step 2. The linear function `∑ 2^i x_i`. -/
def weight (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin d, (2 ^ (i : ℕ) : ℝ) • LinearMap.proj i

lemma weight_apply (x : Fin d → ℝ) : weight d x = ∑ i : Fin d, 2 ^ (i : ℕ) * x i := by
  simp [weight]

/-- Step 2. It has different values at the vertices. -/
lemma weight_inj : InjOn (weight d) ((cube d).extremePoints ℝ) := by
  rw [vertices]
  rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ e
  have val (B : Finset (Fin d)) :
      weight d (corner B) = ((∑ i ∈ B.map Fin.valEmbedding, 2 ^ i : ℕ) : ℝ) := by
    rw [weight_apply, Finset.sum_map]
    simp [corner, mid, Finset.sum_ite_mem]
  rw [val, val, Nat.cast_inj] at e
  rw [Finset.map_injective _ (Finset.geomSum_injective le_rfl e)]

/-- Step 2. An edge goes up if its coordinate changes from `0` to `1`. So at a vertex as many edges
arrive as it has coordinates `1`. -/
lemma arriving_card (B : Finset (Fin d)) :
    (arriving (cube d) (weight d) (corner B)).ncard = B.card := by
  have eq : arriving (cube d) (weight d) (corner B) = edge B '' B := by
    have diff (i) {y : Fin d → ℝ} (hy : y ∈ edge B i) :
        weight d y - weight d (corner B) = 2 ^ (i : ℕ) * (y i - corner B i) := by
      rw [weight_apply, weight_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · ring
      · intro j _ ne
        have hj : j ∉ ({i} : Finset (Fin d)) := by simpa using ne
        rw [hy.2 j hj, (corner_mem {i} B).2 j hj, sub_self]
      · simp
    ext K
    constructor
    · rintro ⟨hK, top⟩
      rw [edges_cube] at hK
      obtain ⟨i, rfl⟩ := hK
      refine ⟨i, ?_, rfl⟩
      by_contra no
      have m : mid {i} (B \ {i}) ∈ edge B i := mid_mem _ _
      have := top _ m
      have e := diff i m
      have no : i ∉ B := no
      have pos : (0:ℝ) < 2 ^ (i : ℕ) := by positivity
      simp only [mid, Finset.mem_singleton, corner, no, Finset.notMem_empty, ite_true, ite_false] at e
      linarith
    · rintro ⟨i, hi, rfl⟩
      refine ⟨by rw [edges_cube]; exact mem_range_self i, fun y hy => ?_⟩
      have e := diff i hy
      have hi : i ∈ B := hi
      have one : corner B i = 1 := by rw [corner_apply, ite_eq_left hi]
      rw [one] at e
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (i : ℕ)) (sub_nonneg.mpr (hy.1 i).2)
      linarith
  rw [eq, ncard_image_of_injective _ (edge_inj' B), ncard_coe_finset]

/-- Step 2. -/
lemma h_count (i : ℕ) : hNumber (cube d) (weight d) i = d.choose i := by
  have : {v | v ∈ (cube d).extremePoints ℝ ∧ (arriving (cube d) (weight d) v).ncard = i} =
      corner '' (Finset.powersetCard i Finset.univ : Finset (Finset (Fin d))) := by
    rw [vertices]
    ext v
    constructor
    · rintro ⟨⟨B, rfl⟩, e⟩
      rw [arriving_card] at e
      exact ⟨B, by simpa using e, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨mem_range_self B, by rw [arriving_card]; simpa using hB⟩
  rw [hNumber, this, ncard_image_of_injective _ corner_inj, ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_fin]

/-- Step 3. The equation of part (a) of the theorem, by a computation with binomial numbers. -/
lemma binomial (k : ℕ) :
    ∑ i ∈ Finset.Icc k d, i.choose k * d.choose i = d.choose k * 2 ^ (d - k) := by
  rcases lt_or_ge d k with lt | le
  · rw [Finset.Icc_eq_empty (by omega), Nat.choose_eq_zero_of_lt lt, Finset.sum_empty, zero_mul]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show d + 1 - k = d - k + 1 by omega, ← Nat.sum_range_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Nat.choose_mul (Nat.le_add_right k j), Nat.add_sub_cancel_left]

/-- x.geo.polytopes.cube-faces.solution. The numbers `f_k` and `h_i`, the latter for the function
`∑ 2^i x_i` and so for each function with different values at the vertices, and then the three
checks by computation. -/
theorem cubeFaces (d : ℕ) :
    (IsPolytope (cube d) ∧ dim (cube d) = d ∧ IsSimple (cube d)) ∧
    (∀ k, faceNumber (cube d) k = 2 ^ (d - k) * d.choose k) ∧
    InjOn (weight d) ((cube d).extremePoints ℝ) ∧
    (∀ c : (Fin d → ℝ) →ₗ[ℝ] ℝ, InjOn c ((cube d).extremePoints ℝ) →
      ∀ i, hNumber (cube d) c i = d.choose i) ∧
    ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * faceNumber (cube d) k = 1 ∧
    (∀ i ≤ d, hNumber (cube d) (weight d) i = hNumber (cube d) (weight d) (d - i)) ∧
    ∀ k, ∑ i ∈ Finset.Icc k d, i.choose k * hNumber (cube d) (weight d) i =
      faceNumber (cube d) k := by
  refine ⟨⟨cube_polytope, dim_cube, simple⟩, face_count, weight_inj, fun c inj i => ?_, ?_,
    fun i hi => ?_, fun k => ?_⟩
  · rw [independent cube_polytope simple inj weight_inj, h_count]
  · have := add_pow (-1 : ℤ) 2 d
    rw [show (-1 : ℤ) + 2 = 1 by norm_num, one_pow] at this
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this.symm
    rw [face_count]
    push_cast
    ring
  · rw [h_count, h_count, Nat.choose_symm hi]
  · simp only [h_count]
    rw [binomial, face_count, mul_comm]

end Arche.Lessons.Polytopes.CubeNumbers
