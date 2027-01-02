import Arche.Lessons.CertFour.LinEuclidean.ThreePoints

namespace Arche.Lessons.CertFour.LinEuclidean.FollowBasis
open Shared RightAngle ThreePoints Matrix

/-- The columns of `A` are perpendicular unit vectors. -/
def OrthoCols (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ‖column A 0‖ = 1 ∧ ‖column A 1‖ = 1 ∧ inner ℝ (column A 0) (column A 1) = 0

lemma norm_eq_one_iff (x : Plane) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [← norm_sq_coord, pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]

/-- Perpendicular unit columns give `Aᵀ A = 1`: its entries are the dot products of the columns. -/
lemma gram {A : Matrix (Fin 2) (Fin 2) ℝ} (h : OrthoCols A) : Aᵀ * A = 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [norm_eq_one_iff] at h0 h1
  rw [inner_coord] at h2
  simp only [column] at h0 h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Such a matrix preserves distance and fixes `0`. -/
lemma act_mem {A : Matrix (Fin 2) (Fin 2) ℝ} (h : OrthoCols A) : act A ∈ O2 := by
  have g := gram h
  have lin := act_linear A
  have nrm (x : Plane) : ‖act A x‖ = ‖x‖ := by
    have e : ‖act A x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [act, star_trivial]
      rw [dotProduct_mulVec, vecMul_mulVec, g, vecMul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e
  refine ⟨fun x y => ?_, lin.map_zero⟩
  rw [dist_eq_norm, dist_eq_norm, ← lin.map_sub, nrm]

lemma rot_cols (θ : ℝ) : OrthoCols (Rot θ) := by
  refine ⟨(norm_eq_one_iff _).2 ?_, (norm_eq_one_iff _).2 ?_, ?_⟩
  · simp [column, Rot]
  · simp [column, Rot]
  · rw [inner_coord]; simp [column, Rot]; ring

lemma ref_cols (φ : ℝ) : OrthoCols (Ref φ) := by
  refine ⟨(norm_eq_one_iff _).2 ?_, (norm_eq_one_iff _).2 ?_, ?_⟩
  · simp [column, Ref]
  · simp [column, Ref]
  · rw [inner_coord]; simp [column, Ref]; ring

lemma unit_param {u : Plane} (h : ‖u‖ = 1) : ∃ θ, u 0 = Real.cos θ ∧ u 1 = Real.sin θ := by
  have n : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
    have e : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← (norm_eq_one_iff u).1 h]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
  have hc := Complex.norm_mul_cos_arg ⟨u 0, u 1⟩
  have hs := Complex.norm_mul_sin_arg ⟨u 0, u 1⟩
  rw [n, one_mul] at hc hs
  exact ⟨_, hc.symm, hs.symm⟩

/-- The unit vectors perpendicular to `(cos θ, sin θ)` are `±(-sin θ, cos θ)`. -/
lemma perp_unit {θ : ℝ} {w : Plane} (hw : ‖w‖ = 1) (h : w 0 * Real.cos θ + w 1 * Real.sin θ = 0) :
    (w 0 = -Real.sin θ ∧ w 1 = Real.cos θ) ∨ (w 0 = Real.sin θ ∧ w 1 = -Real.cos θ) := by
  have cs := Real.sin_sq_add_cos_sq θ
  -- the coefficient of `w` along `u₂`; the one along `u₁` is zero
  set β := -w 0 * Real.sin θ + w 1 * Real.cos θ with hβ
  have w0 : w 0 = -(β * Real.sin θ) := by
    rw [hβ]; linear_combination Real.cos θ * h - w 0 * cs
  have w1 : w 1 = β * Real.cos θ := by
    rw [hβ]; linear_combination Real.sin θ * h - w 1 * cs
  have b2 : β ^ 2 = 1 := by
    have := (norm_eq_one_iff w).1 hw
    rw [w0, w1] at this
    linear_combination this - β ^ 2 * cs
  rcases sq_eq_one_iff_of_ne b2 with b | b
  · left; rw [w0, w1, b]; constructor <;> ring
  · right; rw [w0, w1, b]; constructor <;> ring
where
  sq_eq_one_iff_of_ne {β : ℝ} (h : β ^ 2 = 1) : β = 1 ∨ β = -1 := by simpa using h

/-- Two perpendicular unit vectors are the columns of a rotation or of a reflection. -/
lemma pair_cases {A : Matrix (Fin 2) (Fin 2) ℝ} (h : OrthoCols A) :
    ∃ θ, A = Rot θ ∨ A = Ref (θ / 2) := by
  obtain ⟨θ, h0, h1⟩ := unit_param h.1
  have p := h.2.2
  rw [real_inner_comm, inner_coord, h0, h1] at p
  simp only [column] at h0 h1
  refine ⟨θ, ?_⟩
  have two : 2 * (θ / 2) = θ := by ring
  rcases perp_unit h.2.1 p with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [column] at a b
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [Rot, h0, h1, a, b]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [Ref, two, h0, h1, a, b]

/-- Part 1: follow `e₁` and `e₂`. -/
theorem part1 {s : Plane → Plane} (hs : s ∈ O2) :
    (∃ θ, s = act (Rot θ)) ∨ ∃ φ, s = act (Ref φ) := by
  obtain ⟨u1, u2, p⟩ := rightAngle.2.2 s hs e₁ e₂ norm_e₁ norm_e₂ inner_e
  let A : Matrix (Fin 2) (Fin 2) ℝ := .of fun i j => if j = 0 then s e₁ i else s e₂ i
  have c0 : column A 0 = s e₁ := by ext i; simp [column, A]
  have c1 : column A 1 = s e₂ := by ext i; simp [column, A]
  have key {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : act B ∈ O2) (e : A = B) : s = act B :=
    threePoints.2.1 s hs _ hB (by rw [act_e₁, ← e, c0]) (by rw [act_e₂, ← e, c1])
  obtain ⟨θ, h | h⟩ := pair_cases (A := A) (by rw [OrthoCols, c0, c1]; exact ⟨u1, u2, p⟩)
  · exact .inl ⟨θ, key (act_mem (rot_cols θ)) h⟩
  · exact .inr ⟨θ / 2, key (act_mem (ref_cols _)) h⟩

lemma cos_sin_iff (θ θ' : ℝ) : (Real.cos θ = Real.cos θ' ∧ Real.sin θ = Real.sin θ') ↔
    ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj a b)
    exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨k, hk⟩
    have : θ = θ' + k * (2 * Real.pi) := by linarith
    rw [this]
    exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

lemma rot_eq_iff (θ θ' : ℝ) : Rot θ = Rot θ' ↔ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  rw [← cos_sin_iff]
  constructor
  · intro h
    exact ⟨by simpa [Rot] using congrFun (congrFun h 0) 0,
      by simpa [Rot] using congrFun (congrFun h 1) 0⟩
  · rintro ⟨a, b⟩; rw [Rot, Rot, a, b]

lemma ref_eq_iff (φ φ' : ℝ) : Ref φ = Ref φ' ↔ ∃ k : ℤ, φ - φ' = k * Real.pi := by
  have : Ref φ = Ref φ' ↔ (Real.cos (2 * φ) = Real.cos (2 * φ') ∧
      Real.sin (2 * φ) = Real.sin (2 * φ')) := by
    constructor
    · intro h
      exact ⟨by simpa [Ref] using congrFun (congrFun h 0) 0,
        by simpa [Ref] using congrFun (congrFun h 1) 0⟩
    · rintro ⟨a, b⟩; rw [Ref, Ref, a, b]
  rw [this, cos_sin_iff]
  exact exists_congr fun k => by constructor <;> intro h <;> linarith

lemma det_rot (θ : ℝ) : (Rot θ).det = 1 := by
  rw [Rot, det_fin_two_of]; linear_combination Real.sin_sq_add_cos_sq θ

lemma det_ref (φ : ℝ) : (Ref φ).det = -1 := by
  rw [Ref, det_fin_two_of]; linear_combination -Real.sin_sq_add_cos_sq (2 * φ)

lemma rot_ne_ref (θ φ : ℝ) : Rot θ ≠ Ref φ := fun h => by
  have := congrArg det h
  rw [det_rot, det_ref] at this
  norm_num at this

lemma rot_transpose (θ : ℝ) : (Rot θ)ᵀ = Rot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rot]

lemma ref_transpose (φ : ℝ) : (Ref φ)ᵀ = Ref φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ref]

lemma rot_inv (θ : ℝ) : (Rot θ)⁻¹ = Rot (-θ) := by
  rw [← rot_transpose]; exact inv_eq_left_inv (gram (rot_cols θ))

lemma ref_inv (φ : ℝ) : (Ref φ)⁻¹ = Ref φ := by
  conv_rhs => rw [← ref_transpose]
  exact inv_eq_left_inv (gram (ref_cols φ))

/-- Every element of `O₂` is the map of a matrix `A` with orthonormal columns whose transpose, the
inverse, again acts as an element of `O₂`. -/
lemma matrix_of {s : Plane → Plane} (hs : s ∈ O2) :
    ∃ A, s = act A ∧ OrthoCols A ∧ act Aᵀ ∈ O2 := by
  rcases part1 hs with ⟨θ, h⟩ | ⟨φ, h⟩
  · exact ⟨_, h, rot_cols θ, by rw [rot_transpose]; exact act_mem (rot_cols _)⟩
  · exact ⟨_, h, ref_cols φ, by rw [ref_transpose]; exact act_mem (ref_cols _)⟩

lemma inverse_of {s : Plane → Plane} (hs : s ∈ O2) : ∃ r ∈ O2, r ∘ s = id ∧ s ∘ r = id := by
  obtain ⟨A, rfl, hA, hT⟩ := matrix_of hs
  refine ⟨_, hT, ?_, ?_⟩
  · rw [← act_mul, gram hA, act_one]
  · rw [← act_mul, mul_eq_one_comm.1 (gram hA), act_one]

lemma bijective_of {s : Plane → Plane} (hs : s ∈ O2) : Function.Bijective s := by
  obtain ⟨r, -, h1, h2⟩ := inverse_of hs
  exact Function.bijective_iff_has_inverse.2 ⟨r, congrFun h1, congrFun h2⟩

/-- grp.linear.o2-rotations-and-reflections.proof-follow-the-basis-vectors -/
theorem followBasis :
    -- 1
    (∀ s ∈ E2, s 0 = 0 → (∃ θ, s = act (Rot θ)) ∨ ∃ φ, s = act (Ref φ)) ∧
    -- 2
    ((∀ θ, act (Rot θ) ∈ E2 ∧ act (Rot θ) 0 = 0) ∧ ∀ φ, act (Ref φ) ∈ E2 ∧ act (Ref φ) 0 = 0) ∧
    -- 3
    ((∀ θ θ', act (Rot θ) = act (Rot θ') ↔ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi)) ∧
      (∀ φ φ', act (Ref φ) = act (Ref φ') ↔ ∃ k : ℤ, φ - φ' = k * Real.pi) ∧
      (∀ θ φ, act (Rot θ) ≠ act (Ref φ)) ∧
      (∀ θ, (Rot θ).det = 1) ∧ ∀ φ, (Ref φ).det = -1) ∧
    -- 4
    ((∀ s ∈ O2, IsLinearMap ℝ s ∧ (∃ A, s = act A ∧ OrthoCols A) ∧ Function.Bijective s ∧
        ∃ r ∈ O2, r ∘ s = id ∧ s ∘ r = id) ∧
      (∀ θ, (Rot θ)⁻¹ = Rot (-θ) ∧ act (Rot (-θ)) ∘ act (Rot θ) = id ∧
        act (Rot θ) ∘ act (Rot (-θ)) = id) ∧
      ∀ φ, (Ref φ)⁻¹ = Ref φ ∧ act (Ref φ) ∘ act (Ref φ) = id) ∧
    -- the disjoint union
    (O2 = SO2 ∪ Set.range (fun φ => act (Ref φ)) ∧
      Disjoint SO2 (Set.range fun φ => act (Ref φ))) := by
  have ne (θ φ : ℝ) : act (Rot θ) ≠ act (Ref φ) := fun h => rot_ne_ref θ φ (act_injective h)
  refine ⟨fun s h h0 => part1 ⟨h, h0⟩, ⟨fun θ => act_mem (rot_cols θ), fun φ => act_mem (ref_cols φ)⟩,
    ⟨fun θ θ' => act_injective.eq_iff.trans (rot_eq_iff θ θ'),
      fun φ φ' => act_injective.eq_iff.trans (ref_eq_iff φ φ'), ne, det_rot, det_ref⟩,
    ⟨fun s hs => ?_, fun θ => ⟨rot_inv θ, ?_, ?_⟩, fun φ => ⟨ref_inv φ, ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨A, h, hA, -⟩ := matrix_of hs
    exact ⟨h ▸ act_linear A, ⟨A, h, hA⟩, bijective_of hs, inverse_of hs⟩
  · rw [← act_mul, ← rot_transpose, gram (rot_cols θ), act_one]
  · rw [← act_mul, ← rot_transpose, mul_eq_one_comm.1 (gram (rot_cols θ)), act_one]
  · have := gram (ref_cols φ)
    rw [ref_transpose] at this
    rw [← act_mul, this, act_one]
  · ext s
    constructor
    · intro hs
      exact (part1 hs).imp (fun ⟨θ, h⟩ => ⟨θ, h.symm⟩) (fun ⟨φ, h⟩ => ⟨φ, h.symm⟩)
    · rintro (⟨θ, rfl⟩ | ⟨φ, rfl⟩)
      · exact act_mem (rot_cols θ)
      · exact act_mem (ref_cols φ)
  · rw [Set.disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨φ, h⟩
    exact ne θ φ h.symm

end Arche.Lessons.CertFour.LinEuclidean.FollowBasis
