import Arche.Lessons.Linear.EulerRotation
import Arche.Lessons.Spectral.Orthogonal

set_option autoImplicit false

namespace Arche.Drills.Items.TwoTurns

/-!
Certificates for the drills of `library/drills/dev.lin.spectral.orthogonal.two-turns.yaml`.

Lengths in `ℝⁿ` are those of `EuclideanSpace ℝ (Fin n)`. A real matrix `A` is orthogonal if `Aᵀ * A = 1`,
and `A *ᵥ v` is the vector `Av`. The rows and columns `1, 2, 3` of the drills are `0, 1, 2` here.
-/

open Matrix Module
open scoped RealInnerProductSpace

/-! ### Orthonormal columns -/

/-- The matrix of the drill `the-third-column`. -/
noncomputable def third (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![1, 2, a; 2, 1, b; 2, -2, c]

/-- The transpose of `third a b c` is its inverse exactly if `(a, b, c)` is perpendicular to the first
two columns and has the length `3`, and this holds for two triples only. -/
theorem third_orthogonal (a b c : ℝ) :
    ((third a b c)ᵀ * third a b c = 1 ↔
      a + 2 * b + 2 * c = 0 ∧ 2 * a + b - 2 * c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 ^ 2) ∧
    ((third a b c)ᵀ * third a b c = 1 ↔ (a = 2 ∧ b = -2 ∧ c = 1) ∨ (a = -2 ∧ b = 2 ∧ c = -1)) := by
  have h1 : (third a b c)ᵀ * third a b c = 1 ↔
      a + 2 * b + 2 * c = 0 ∧ 2 * a + b - 2 * c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 ^ 2 := by
    constructor
    · intro h
      have e (i j : Fin 3) := congrFun (congrFun h i) j
      have e0 := e 0 2
      have e1 := e 1 2
      have e2 := e 2 2
      simp [third, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [third, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  refine ⟨h1, h1.trans ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, h2⟩
    have hb : b = -a := by linarith
    have hc : c = a / 2 := by linarith
    subst hb hc
    have : (a - 2) * (a + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- Drill `dev.lin.spectral.orthogonal.two-turns/the-third-column`. The transpose of the matrix is its
inverse and the determinant is `1` exactly if `a = -2`, `b = 2`, `c = -1`.
The rest is the explanation: orthogonality says that `(a, b, c)` is perpendicular to `(1, 2, 2)` and
`(2, 1, -2)` and has the length `3`; the sum of the two equations is `3a + 3b = 0`, and `b = -a`,
`c = a/2`; so `a = 2` or `a = -2`. For `a = 2` the matrix is orthogonal too, with the determinant `-1`. -/
theorem the_third_column :
    (∀ a b c : ℝ, ((third a b c)ᵀ * third a b c = 1 ∧ third a b c * (third a b c)ᵀ = 1 ∧
      (third a b c).det = 1) ↔ a = -2 ∧ b = 2 ∧ c = -1) ∧
    (∀ a b c : ℝ, (third a b c)ᵀ * third a b c = 1 ↔
      a + 2 * b + 2 * c = 0 ∧ 2 * a + b - 2 * c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 ^ 2) ∧
    (∀ a b c : ℝ, (a + 2 * b + 2 * c) + (2 * a + b - 2 * c) = 3 * a + 3 * b) ∧
    (∀ a b c : ℝ, (a + 2 * b + 2 * c = 0 ∧ 2 * a + b - 2 * c = 0) ↔ b = -a ∧ c = a / 2) ∧
    (∀ a b c : ℝ, (third a b c)ᵀ * third a b c = 1 ↔
      (a = 2 ∧ b = -2 ∧ c = 1) ∨ (a = -2 ∧ b = 2 ∧ c = -1)) ∧
    (third 2 (-2) 1).det = -1 := by
  have d : (third 2 (-2) 1).det = -1 := by simp [third, det_fin_three]; norm_num
  refine ⟨fun a b c => ⟨?_, ?_⟩, fun a b c => (third_orthogonal a b c).1, fun a b c => by ring,
    fun a b c => ⟨?_, ?_⟩, fun a b c => (third_orthogonal a b c).2, d⟩
  · rintro ⟨h, -, h'⟩
    rcases (third_orthogonal a b c).2.1 h with ⟨rfl, rfl, rfl⟩ | h
    · rw [d] at h'; norm_num at h'
    · exact h
  · rintro ⟨rfl, rfl, rfl⟩
    have h := (third_orthogonal (-2) 2 (-1)).2.2 (.inr ⟨rfl, rfl, rfl⟩)
    refine ⟨h, mul_eq_one_comm.1 h, ?_⟩
    simp [third, det_fin_three]; norm_num
  · rintro ⟨h0, h1⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- The linear maps from `ℝⁿ` to itself. -/
abbrev Op (n : ℕ) := Module.End ℝ (EuclideanSpace ℝ (Fin n))

/-- `T` keeps the length of every vector. -/
def KeepsLengths {n : ℕ} (T : Op n) : Prop := ∀ v, ‖T v‖ = ‖v‖

/-- The reflection in the space of the vectors perpendicular to `u`. -/
noncomputable def mirror {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : Op n :=
  (ℝ ∙ u)ᗮ.reflection.toLinearMap

/-- Drill `dev.lin.spectral.orthogonal.two-turns/what-keeping-lengths-gives`, for every `n ≥ 1`.
Options 0, 1 and 4 hold for every linear map `T` that keeps lengths: there is an inverse, and it keeps
lengths; a real eigenvalue is `1` or `-1`; perpendicular vectors have perpendicular images.
Options 2 and 3 are false in every dimension `n ≥ 1`: some `T` that keeps lengths has a determinant
other than `1`, and for some `S` and `T` that keep lengths `S + T` does not.
The rest is the explanation: `T` is injective; `Tv = λv` gives `‖v‖ = |λ|‖v‖`; the reflection in the
space perpendicular to any `u ≠ 0` keeps lengths and has the determinant `-1`; `-T` keeps lengths, and
`-T + T = 0` does not; `T` keeps the inner product of any two vectors. -/
theorem what_keeping_lengths_gives {n : ℕ} (hn : 1 ≤ n) :
    ((∀ T : Op n, KeepsLengths T → ∃ R : Op n, R * T = 1 ∧ T * R = 1 ∧ KeepsLengths R) ∧
      (∀ T : Op n, KeepsLengths T → ∀ r : ℝ, T.HasEigenvalue r → r = 1 ∨ r = -1) ∧
      (¬ ∀ T : Op n, KeepsLengths T → LinearMap.det T = 1) ∧
      (¬ ∀ S T : Op n, KeepsLengths S → KeepsLengths T → KeepsLengths (S + T)) ∧
      (∀ T : Op n, KeepsLengths T → ∀ v w, ⟪v, w⟫ = 0 → ⟪T v, T w⟫ = 0)) ∧
    (∀ T : Op n, KeepsLengths T → Function.Injective T) ∧
    (∀ T : Op n, KeepsLengths T → ∀ (r : ℝ) v, T v = r • v → ‖v‖ = |r| * ‖v‖) ∧
    (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → KeepsLengths (mirror u) ∧ mirror u u = -u ∧
      (∀ v, ⟪u, v⟫ = 0 → mirror u v = v) ∧ LinearMap.det (mirror u) = -1) ∧
    (∀ T : Op n, KeepsLengths T → KeepsLengths (-T) ∧ -T + T = 0 ∧ ¬ KeepsLengths (-T + T)) ∧
    (∀ T : Op n, KeepsLengths T → ∀ v w, ⟪T v, T w⟫ = ⟪v, w⟫) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have inn : ∀ T : Op n, KeepsLengths T → ∀ v w, ⟪T v, T w⟫ = ⟪v, w⟫ := fun T h =>
    (LinearMap.norm_map_iff_inner_map_map T).1 h
  have inj : ∀ T : Op n, KeepsLengths T → Function.Injective T := by
    intro T h
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [← norm_eq_zero, ← h v, hv, norm_zero]
  have eig : ∀ T : Op n, KeepsLengths T → ∀ (r : ℝ) v, T v = r • v → ‖v‖ = |r| * ‖v‖ := by
    intro T h r v hv
    rw [← Real.norm_eq_abs, ← norm_smul, ← hv, h]
  have mir : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → KeepsLengths (mirror u) ∧ mirror u u = -u ∧
      (∀ v, ⟪u, v⟫ = 0 → mirror u v = v) ∧ LinearMap.det (mirror u) = -1 := by
    intro u hu
    refine ⟨fun v => (ℝ ∙ u)ᗮ.reflection.norm_map v,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg u, fun v hv =>
        Submodule.reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv), ?_⟩
    rw [mirror, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hu, pow_one]
  have neg : ∀ T : Op n, KeepsLengths T →
      KeepsLengths (-T) ∧ -T + T = 0 ∧ ¬ KeepsLengths (-T + T) := by
    intro T h
    refine ⟨fun v => by rw [LinearMap.neg_apply, norm_neg, h], neg_add_cancel T, fun h0 => hu ?_⟩
    have := h0 u
    rw [neg_add_cancel, LinearMap.zero_apply, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  refine ⟨⟨fun T h => ?_, fun T h r hr => ?_, fun h => ?_, fun h => ?_, fun T h v w hv => ?_⟩,
    inj, eig, mir, neg, inn⟩
  · let e := LinearEquiv.ofInjectiveEndo T (inj T h)
    have hT : ∀ v, T (e.symm v) = v := fun v => e.apply_symm_apply v
    refine ⟨e.symm.toLinearMap, LinearMap.ext fun v => e.symm_apply_apply v, LinearMap.ext hT,
      fun v => ?_⟩
    change ‖e.symm v‖ = ‖v‖
    rw [← h, hT]
  · obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    have := eig T h r v hv.apply_eq_smul
    have hr : |r| = 1 :=
      (mul_right_cancel₀ (norm_ne_zero_iff.2 hv.2) (by rw [one_mul]; exact this)).symm
    exact eq_or_eq_neg_of_abs_eq hr
  · have := h _ (mir u hu).1
    rw [(mir u hu).2.2.2] at this
    norm_num at this
  · have h1 : KeepsLengths (1 : Op n) := fun v => rfl
    exact (neg 1 h1).2.2 (h _ _ (neg 1 h1).1 h1)
  · rw [inn T h, hv]

/-- What the note of the first pile says. The map `v ↦ Av` keeps all lengths exactly if the columns of
`A` have length `1` and any two different ones have the inner product `0`. If two such matrices agree in
all columns except the column `j`, then their columns `j` are equal or negatives of each other. -/
theorem columns_decide {n : ℕ} :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, KeepsLengths (Matrix.toEuclideanLin A : Op n) ↔
      ∀ i j, A.col i ⬝ᵥ A.col j = if i = j then 1 else 0) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, Aᵀ * A = 1 → Bᵀ * B = 1 → ∀ j,
      (∀ i ≠ j, A.col i = B.col i) → B.col j = A.col j ∨ B.col j = -A.col j) := by
  have cols : ∀ A B : Matrix (Fin n) (Fin n) ℝ, ∀ i j, (Aᵀ * B) i j = A.col i ⬝ᵥ B.col j :=
    fun A B i j => rfl
  refine ⟨fun A => ?_, fun A B hA hB j h => ?_⟩
  · have h1 : KeepsLengths (Matrix.toEuclideanLin A : Op n) ↔ Aᵀ * A = 1 := by
      rw [KeepsLengths, LinearMap.norm_map_iff_inner_map_map]
      have key : ∀ v w, ⟪(Matrix.toEuclideanLin A : Op n) v, (Matrix.toEuclideanLin A : Op n) w⟫ =
          v.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ w.ofLp := by
        intro v w
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rfl
      constructor
      · intro h
        ext i j
        have := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        rw [key] at this
        simpa [Matrix.one_apply, EuclideanSpace.inner_single_left, eq_comm] using this
      · intro h v w
        rw [key, h, one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm]
    rw [h1, ← Matrix.ext_iff]
    simp only [cols, Matrix.one_apply]
  · have hA' := mul_eq_one_comm.1 hA
    have zero : ∀ i ≠ j, (Aᵀ * B) i j = 0 := by
      intro i hi
      rw [cols, h i hi, ← cols, hB, one_apply_ne hi]
    have hj : B.col j = (Aᵀ * B) j j • A.col j := by
      have : A * (Aᵀ * B) = B := by rw [← Matrix.mul_assoc, hA', one_mul]
      funext k
      calc B k j = (A * (Aᵀ * B)) k j := by rw [this]
        _ = A k j * (Aᵀ * B) j j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_single j (fun i _ hi => by rw [zero i hi, mul_zero]) (by simp)
        _ = _ := mul_comm _ _
    have a1 : A.col j ⬝ᵥ A.col j = 1 := by rw [← cols, hA, one_apply_eq]
    have b1 : B.col j ⬝ᵥ B.col j = 1 := by rw [← cols, hB, one_apply_eq]
    rw [hj, smul_dotProduct, dotProduct_smul, a1, smul_eq_mul, smul_eq_mul, mul_one,
      mul_self_eq_one_iff] at b1
    rcases b1 with e | e <;> rw [e] at hj
    · left; rw [hj, one_smul]
    · right; rw [hj, neg_one_smul]

/-! ### Turns and signs -/

/-- The matrix of the turn of the plane by the angle `t`. -/
noncomputable def turn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem turn_det (t : ℝ) : (turn t).det = 1 := by
  rw [turn, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq t]

theorem turn_mul (s t : ℝ) : turn s * turn t = turn (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

theorem turn_zero : turn 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn]

theorem turn_pow (t : ℝ) (k : ℕ) : turn t ^ k = turn (k * t) := by
  induction k with
  | zero => simp [turn_zero]
  | succ k ih => rw [pow_succ, ih, turn_mul]; push_cast; ring_nf

theorem turn_inv (t : ℝ) : (turn t)⁻¹ = turn (-t) :=
  inv_eq_right_inv (by rw [turn_mul, add_neg_cancel, turn_zero])

/-- A turn that brings one vector other than `0` back is a turn by full turns. -/
theorem turn_fix {t : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : turn t *ᵥ v = v) :
    ∃ m : ℤ, m * (2 * Real.pi) = t := by
  rw [← Real.cos_eq_one_iff]
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [turn, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e : (Real.cos t - 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h0 + v 1 * h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right fun hz => hv ?_)
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Every orthogonal matrix of size two with the determinant `1` is a turn. -/
theorem eq_turn {A : Matrix (Fin 2) (Fin 2) ℝ} (h : Aᵀ * A = 1) (d : A.det = 1) :
    ∃ t, A = turn t := by
  have e (i j : Fin 2) := congrFun (congrFun h i) j
  have e0 := e 0 0
  have e1 := e 1 1
  have e2 := e 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1 e2
  rw [det_fin_two] at d
  obtain ⟨t, hc, hs⟩ := Lessons.Spectral.Orthogonal.angle (A 0 0) (A 1 0) (by linarith)
  refine ⟨t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, hc, hs]
  · linear_combination A 0 0 * e2 - A 0 1 * e0 - A 1 0 * d
  · linear_combination A 1 0 * e2 - A 1 1 * e0 + A 0 0 * d

/-- The sum of a turn and its inverse. -/
theorem turn_add_inv (t : ℝ) : turn t + (turn t)⁻¹ = (2 * Real.cos t) • 1 := by
  rw [turn_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn] <;> ring

/-- `N` is the number of times that one must apply `A`, at least once, until every vector is back for
the first time. -/
def BackAfter (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) : Prop :=
  IsLeast {k : ℕ | 1 ≤ k ∧ ∀ v, A ^ k *ᵥ v = v} N

/-- After the turn by an `N`-th part of a full turn, in one direction or the other, every vector is back
after `N` times, and no vector other than `0` is back earlier. -/
theorem turn_back {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : A = turn (2 * Real.pi / N) ∨ A = turn (-(2 * Real.pi / N))) :
    BackAfter A N ∧ ∀ v ≠ 0, IsLeast {k : ℕ | 1 ≤ k ∧ A ^ k *ᵥ v = v} N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have back : A ^ N = 1 := by
    have h2 : turn (2 * Real.pi) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turn]
    have h3 : turn (-(2 * Real.pi)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turn]
    rcases h with rfl | rfl <;> rw [turn_pow]
    · rw [mul_div_cancel₀ _ hN', h2]
    · rw [mul_neg, mul_div_cancel₀ _ hN', h3]
  have first : ∀ v ≠ 0, ∀ k : ℕ, 1 ≤ k → A ^ k *ᵥ v = v → N ≤ k := by
    intro v hv k hk e
    have key : ∃ m : ℤ, (k : ℤ) = N * m := by
      have pi := Real.pi_pos
      rcases h with rfl | rfl <;> rw [turn_pow] at e <;> obtain ⟨m, hm⟩ := turn_fix hv e
      · refine ⟨m, ?_⟩
        have : (k : ℝ) = N * m := by field_simp at hm; linarith
        exact_mod_cast this
      · refine ⟨-m, ?_⟩
        have : (k : ℝ) = N * -m := by field_simp at hm; linarith
        exact_mod_cast this
    obtain ⟨m, hm⟩ := key
    exact Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 ⟨m, hm⟩)
  refine ⟨⟨⟨hN, fun v => by rw [back, one_mulVec]⟩, fun k hk => ?_⟩, fun v hv =>
    ⟨⟨hN, by rw [back, one_mulVec]⟩, fun k hk => first v hv k hk.1 hk.2⟩⟩
  exact first ![1, 0] (fun h => one_ne_zero (congrFun h 0)) k hk.1 (hk.2 _)

/-- Drill `dev.lin.spectral.orthogonal.two-turns/back-after-how-many`. For every orthogonal matrix of
size two with the determinant `1`: if `A + A⁻¹ = I`, then every vector is back for the first time after
`6` times, and if `A + A⁻¹ = -I`, after `3` times. No vector other than `0` is back earlier.
The rest is the explanation: `A` is a turn by some angle `θ`, and `A + A⁻¹ = 2cos θ I` for each such
`θ`. In the first case `cos θ = ½`, and `A` is the turn by `60` degrees in one direction or the other;
in the second `cos θ = -½`, and `A` is the turn by `120` degrees in one direction or the other. Both
cases occur. -/
theorem back_after_how_many :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * A = 1 → A.det = 1 →
      (A + A⁻¹ = 1 → BackAfter A 6 ∧ ∀ v ≠ 0, IsLeast {k : ℕ | 1 ≤ k ∧ A ^ k *ᵥ v = v} 6) ∧
      (A + A⁻¹ = -1 → BackAfter A 3 ∧ ∀ v ≠ 0, IsLeast {k : ℕ | 1 ≤ k ∧ A ^ k *ᵥ v = v} 3) ∧
      (∃ t, A = turn t) ∧
      (∀ t, A = turn t → A + A⁻¹ = (2 * Real.cos t) • 1 ∧
        (A + A⁻¹ = 1 → Real.cos t = 1 / 2) ∧ (A + A⁻¹ = -1 → Real.cos t = -(1 / 2))) ∧
      (A + A⁻¹ = 1 → A = turn (60 * (Real.pi / 180)) ∨ A = turn (-(60 * (Real.pi / 180)))) ∧
      (A + A⁻¹ = -1 → A = turn (120 * (Real.pi / 180)) ∨ A = turn (-(120 * (Real.pi / 180))))) ∧
    ((∃ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * A = 1 ∧ A.det = 1 ∧ A + A⁻¹ = 1) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * A = 1 ∧ A.det = 1 ∧ A + A⁻¹ = -1)) := by
  have c60 : Real.cos (60 * (Real.pi / 180)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three]; congr 1; ring
  have c120 : Real.cos (120 * (Real.pi / 180)) = -(1 / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]; congr 1; ring
  have orth : ∀ t, (turn t)ᵀ * turn t = 1 := by
    intro t
    have : (turn t)ᵀ = turn (-t) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turn]
    rw [this, turn_mul, neg_add_cancel, turn_zero]
  have same : ∀ s t, Real.cos t = Real.cos s → turn t = turn s ∨ turn t = turn (-s) := by
    intro s t h
    have : (Real.sin t - Real.sin s) * (Real.sin t + Real.sin s) = 0 := by
      linear_combination Real.sin_sq_add_cos_sq t - Real.sin_sq_add_cos_sq s -
        (Real.cos t + Real.cos s) * h
    rcases mul_eq_zero.1 this with h' | h'
    · left; rw [turn, turn, h, sub_eq_zero.1 h']
    · right; rw [turn, turn, Real.cos_neg, Real.sin_neg, h, eq_neg_of_add_eq_zero_left h']
  refine ⟨fun A h d => ?_, ⟨turn (60 * (Real.pi / 180)), orth _, turn_det _, ?_⟩,
    ⟨turn (120 * (Real.pi / 180)), orth _, turn_det _, ?_⟩⟩
  · obtain ⟨t, ht⟩ := eq_turn h d
    have cs : ∀ t, A = turn t → A + A⁻¹ = (2 * Real.cos t) • 1 ∧
        (A + A⁻¹ = 1 → Real.cos t = 1 / 2) ∧ (A + A⁻¹ = -1 → Real.cos t = -(1 / 2)) := by
      rintro t rfl
      refine ⟨turn_add_inv t, fun e => ?_, fun e => ?_⟩ <;> rw [turn_add_inv] at e <;>
        have := congrFun (congrFun e 0) 0 <;> simp at this <;> linarith
    have t6 : A + A⁻¹ = 1 → A = turn (60 * (Real.pi / 180)) ∨ A = turn (-(60 * (Real.pi / 180))) :=
      fun e => by rw [ht]; exact same _ _ (((cs t ht).2.1 e).trans c60.symm)
    have t3 : A + A⁻¹ = -1 →
        A = turn (120 * (Real.pi / 180)) ∨ A = turn (-(120 * (Real.pi / 180))) :=
      fun e => by rw [ht]; exact same _ _ (((cs t ht).2.2 e).trans c120.symm)
    refine ⟨fun e => turn_back (by norm_num) ?_, fun e => turn_back (by norm_num) ?_, ⟨t, ht⟩, cs,
      t6, t3⟩
    · rw [show 2 * Real.pi / (6 : ℕ) = 60 * (Real.pi / 180) by push_cast; ring]; exact t6 e
    · rw [show 2 * Real.pi / (3 : ℕ) = 120 * (Real.pi / 180) by push_cast; ring]; exact t3 e
  · rw [turn_add_inv, c60]; norm_num
  · rw [turn_add_inv, c120]; norm_num

/-! ### The pieces of an orthogonal map -/

/-- The orthonormal vectors `e (inl (0, i))`, `e (inl (1, i))` span a plane that `T` turns by `θ i`, and
on the line of the unit vector `e (inr j)` the map `T` is the sign `s j`. -/
def Pieces {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E)
    (e : (Fin 2 × ι) ⊕ κ → E) (θ : ι → ℝ) (s : κ → ℝ) : Prop :=
  (∀ i, T (e (.inl (0, i))) =
    Real.cos (θ i) • e (.inl (0, i)) + Real.sin (θ i) • e (.inl (1, i))) ∧
  (∀ i, T (e (.inl (1, i))) =
    (-Real.sin (θ i)) • e (.inl (0, i)) + Real.cos (θ i) • e (.inl (1, i))) ∧
  (∀ j, s j = 1 ∨ s j = -1) ∧ ∀ j, T (e (.inr j)) = s j • e (.inr j)

/-- The orthogonal sums of `Arche.Lessons.Spectral.Orthogonal` written with one orthonormal family. -/
theorem pieces_of_blocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E}
    {U : Submodule ℝ E} (h : Lessons.Spectral.Orthogonal.Blocks T U) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (e : (Fin 2 × ι) ⊕ κ → E) (θ : ι → ℝ) (s : κ → ℝ),
      Orthonormal ℝ e ∧ Submodule.span ℝ (Set.range e) = U ∧ Pieces T e θ s := by
  classical
  induction h with
  | empty =>
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun x => 0, fun _ => 0, fun _ => 0,
      ⟨fun x => ?_, fun x => ?_⟩, ?_, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim⟩
    · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩⟩
    · rcases x with ⟨_, ⟨⟩⟩ | ⟨⟨⟩⟩
    · rw [Submodule.span_eq_bot]; rintro _ ⟨x, rfl⟩; rfl
  | @lines U n e h =>
    have sp : Submodule.span ℝ (Set.range fun i => (e i : E)) = U := by
      have := congrArg (Submodule.map U.subtype) e.toBasis.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
      simpa [Function.comp_def] using this
    refine ⟨Empty, Fin n, inferInstance, inferInstance,
      Sum.elim (fun x => x.2.elim) fun i => (e i : E), fun _ => 0,
      fun i => if T (e i) = e i then 1 else -1, ⟨?_, ?_⟩, ?_, fun i => i.elim, fun i => i.elim,
      fun j => ?_, fun j => ?_⟩
    · rintro (⟨_, ⟨⟩⟩ | i); exact e.orthonormal.1 i
    · rintro (⟨_, ⟨⟩⟩ | i) (⟨_, ⟨⟩⟩ | j) ne
      exact e.orthonormal.2 fun h => ne (by rw [h])
    · rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union, sp]
    · dsimp only; split <;> simp
    · dsimp only [Sum.elim_inr]
      split
      · next h' => rw [h', one_smul]
      · next h' => rw [(h j).resolve_left h', neg_one_smul]
  | @plane U e t x y =>
    have sp : Submodule.span ℝ (Set.range fun i => (e i : E)) = U := by
      have := congrArg (Submodule.map U.subtype) e.toBasis.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
      simpa [Function.comp_def] using this
    refine ⟨Unit, Empty, inferInstance, inferInstance,
      Sum.elim (fun x => (e x.1 : E)) fun i => i.elim, fun _ => t, fun _ => 0, ⟨?_, ?_⟩, ?_,
      fun _ => x, fun _ => y, fun i => i.elim, fun i => i.elim⟩
    · rintro (⟨i, _⟩ | ⟨⟨⟩⟩); exact e.orthonormal.1 i
    · rintro (⟨i, _⟩ | ⟨⟨⟩⟩) (⟨j, _⟩ | ⟨⟨⟩⟩) ne
      exact e.orthonormal.2 fun h => ne (by rw [show i = j from h])
    · rw [Set.Sum.elim_range, Set.range_eq_empty (fun i : Empty => (i.elim : E)), Set.union_empty]
      conv_rhs => rw [← sp]
      congr 1
      ext v
      simp
  | @join U W a b h iha ihb =>
    obtain ⟨ι, κ, _, _, e, θ, s, oe, spe, e0, e1, e2, e3⟩ := iha
    obtain ⟨ι', κ', _, _, f, θ', s', of, spf, f0, f1, f2, f3⟩ := ihb
    have cross : ∀ i j, ⟪e i, f j⟫ = 0 := fun i j =>
      h (spf ▸ Submodule.subset_span ⟨j, rfl⟩) _ (spe ▸ Submodule.subset_span ⟨i, rfl⟩)
    have cross' : ∀ i j, ⟪f j, e i⟫ = 0 := fun i j => by rw [real_inner_comm]; exact cross i j
    let g : (Fin 2 × (ι ⊕ ι')) ⊕ (κ ⊕ κ') → E := fun x => match x with
      | .inl (k, .inl i) => e (.inl (k, i))
      | .inl (k, .inr i) => f (.inl (k, i))
      | .inr (.inl j) => e (.inr j)
      | .inr (.inr j) => f (.inr j)
    refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance, g, Sum.elim θ θ', Sum.elim s s',
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (⟨k, i | i⟩ | i | i)
      exacts [oe.1 _, of.1 _, oe.1 _, of.1 _]
    · rintro (⟨k, i | i⟩ | i | i) (⟨k', j | j⟩ | j | j) ne <;> dsimp only [g] <;>
        first
        | exact cross _ _
        | exact cross' _ _
        | exact oe.2 fun h => ne (by first | cases h; rfl | cases h)
        | exact of.2 fun h => ne (by first | cases h; rfl | cases h)
    · rw [← spe, ← spf, ← Submodule.span_union]
      congr 1
      ext v
      constructor
      · rintro ⟨⟨k, i | i⟩ | i | i, rfl⟩
        exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
      · rintro (⟨⟨k, i⟩ | i, rfl⟩ | ⟨⟨k, i⟩ | i, rfl⟩)
        exacts [⟨.inl (k, .inl i), rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inl (k, .inr i), rfl⟩,
          ⟨.inr (.inr i), rfl⟩]
    · rintro (i | i); exacts [e0 i, f0 i]
    · rintro (i | i); exacts [e1 i, f1 i]
    · rintro (i | i); exacts [e2 i, f2 i]
    · rintro (i | i); exacts [e3 i, f3 i]

/-- Every linear map of `ℝⁿ` that keeps inner products has an orthonormal basis made of `m` planes that
it turns and `l` lines on which it is `1` or `-1`. Here `2m + l = n`, and the determinant is the product
of the signs. -/
theorem splitting {n : ℕ} (T : Op n) (h : LinearMap.adjoint T * T = 1) :
    ∃ (m l : ℕ) (b : OrthonormalBasis ((Fin 2 × Fin m) ⊕ Fin l) ℝ (EuclideanSpace ℝ (Fin n)))
      (θ : Fin m → ℝ) (s : Fin l → ℝ),
      2 * m + l = n ∧ Pieces T b θ s ∧ LinearMap.det T = ∏ j, s j := by
  classical
  obtain ⟨ι, κ, _, _, e, θ, s, oe, spe, e0, e1, e2, e3⟩ :=
    pieces_of_blocks (Lessons.Spectral.Orthogonal.orthogonalForm T h)
  let c := OrthonormalBasis.mk oe spe.ge
  let i := Fintype.equivFin ι
  let k := Fintype.equivFin κ
  let q : (Fin 2 × ι) ⊕ κ ≃ (Fin 2 × Fin (Fintype.card ι)) ⊕ Fin (Fintype.card κ) :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) i) k
  let b := c.reindex q
  have hb0 : ∀ x j, b (.inl (x, j)) = e (.inl (x, i.symm j)) := by
    intro x j; simp [b, c, q, OrthonormalBasis.reindex_apply]
  have hb1 : ∀ j, b (.inr j) = e (.inr (k.symm j)) := by
    intro j; simp [b, c, q, OrthonormalBasis.reindex_apply]
  have P : Pieces T b (θ ∘ i.symm) (s ∘ k.symm) := by
    refine ⟨fun j => ?_, fun j => ?_, fun j => e2 _, fun j => ?_⟩
    · rw [hb0, hb0]; exact e0 _
    · rw [hb0, hb0]; exact e1 _
    · rw [hb1]; exact e3 _
  refine ⟨_, _, b, _, _, ?_, P, ?_⟩
  · have := finrank_eq_card_basis b.toBasis
    simpa using this.symm
  · have hM : LinearMap.toMatrix b.toBasis b.toBasis T =
        fromBlocks (blockDiagonal fun j => turn ((θ ∘ i.symm) j)) 0 0 (diagonal (s ∘ k.symm)) := by
      ext x y
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]
      have on := orthonormal_iff_ite.1 b.orthonormal
      rcases y with ⟨y, j⟩ | j
      · fin_cases y
        · change ⟪b x, T (b (.inl (0, j)))⟫ = _
          rw [P.1, inner_add_right, inner_smul_right, inner_smul_right, on, on]
          rcases x with ⟨x, j'⟩ | j'
          · by_cases hj : j' = j
            · subst hj; fin_cases x <;> simp [turn, blockDiagonal_apply]
            · simp [blockDiagonal_apply, hj]
          · simp
        · change ⟪b x, T (b (.inl (1, j)))⟫ = _
          rw [P.2.1, inner_add_right, inner_smul_right, inner_smul_right, on, on]
          rcases x with ⟨x, j'⟩ | j'
          · by_cases hj : j' = j
            · subst hj; fin_cases x <;> simp [turn, blockDiagonal_apply]
            · simp [blockDiagonal_apply, hj]
          · simp
      · rw [P.2.2.2, inner_smul_right, on]
        rcases x with ⟨x, j'⟩ | j'
        · simp
        · by_cases hj : j' = j
          · subst hj; simp
          · simp [hj]
    rw [← LinearMap.det_toMatrix b.toBasis, hM, det_fromBlocks_zero₂₁, det_blockDiagonal,
      det_diagonal, Finset.prod_eq_one fun j _ => turn_det _, one_mul]

/-- The operator `v ↦ Av` of a real matrix. -/
noncomputable abbrev op {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Op n := Matrix.toEuclideanLin A

/-- The matrix of size five that turns the first two coordinates by the angle `t` and leaves the other
three. -/
noncomputable def turnFive (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (fromBlocks (turn t) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)).reindex finSumFinEquiv finSumFinEquiv

/-- The diagonal matrix with the entries `-1, -1, 1, 1, 1`. -/
def twoSigns : Matrix (Fin 5) (Fin 5) ℝ := diagonal ![-1, -1, 1, 1, 1]

theorem turnFive_pow (t : ℝ) (k : ℕ) : turnFive t ^ k = turnFive (k * t) := by
  have h0 : turnFive 0 = 1 := by
    rw [turnFive, turn_zero, fromBlocks_one]; simp
  have hm : ∀ s t, turnFive s * turnFive t = turnFive (s + t) := by
    intro s t
    simp only [turnFive, reindex_apply]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [turn_mul]
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [pow_succ, ih, hm]; push_cast; ring_nf

theorem turnFive_orthogonal (t : ℝ) :
    (turnFive t)ᵀ * turnFive t = 1 ∧ (turnFive t).det = 1 := by
  have h : (turn t)ᵀ * turn t = 1 := by
    have : (turn t)ᵀ = turn (-t) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turn]
    rw [this, turn_mul, neg_add_cancel, turn_zero]
  constructor
  · simp only [turnFive, reindex_apply, transpose_submatrix]
    rw [submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
    simp [h]
  · rw [turnFive, det_reindex_self, det_fromBlocks_zero₂₁, turn_det, det_one, one_mul]

/-- A turn by an angle that is not a rational part of the full turn never comes back. -/
theorem never_back {r : ℝ} (hr : Irrational r) (k : ℕ) (hk : 1 ≤ k) :
    turn (r * (2 * Real.pi)) ^ k ≠ 1 ∧ turnFive (r * (2 * Real.pi)) ^ k ≠ 1 := by
  have h2 : turn (r * (2 * Real.pi)) ^ k ≠ 1 := by
    intro h
    rw [turn_pow] at h
    obtain ⟨m, hm⟩ := turn_fix (v := ![1, 0]) (fun h => one_ne_zero (congrFun h 0))
      (by rw [h, one_mulVec])
    have pi := Real.pi_pos
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    refine hr ⟨(m : ℚ) / k, ?_⟩
    push_cast
    rw [div_eq_iff hk']
    have : (m - r * k) * (2 * Real.pi) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))
  refine ⟨h2, fun h => h2 ?_⟩
  rw [turnFive_pow, turnFive] at h
  rw [turn_pow]
  have h' : fromBlocks (turn (k * (r * (2 * Real.pi)))) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    (reindex finSumFinEquiv finSumFinEquiv).injective (h.trans (by simp))
  rw [← fromBlocks_one, fromBlocks_inj] at h'
  exact h'.1

/-- Drill `dev.lin.spectral.orthogonal.two-turns/in-dimension-five`. For every real orthogonal matrix
`A` of size five: option 0, `A` has a real eigenvector; option 1, if `det A = 1`, then `Av = v` for some
`v ≠ 0`; option 2, if `det A = -1`, then `Av = -v` for some `v ≠ 0`.
Option 3 is false: for some orthogonal `A` no power `A^k` with `k ≥ 1` is the identity.
Option 4 is false: for some orthogonal `A` with the determinant `1` the number `-1` is an eigenvalue.
The rest is the explanation. `ℝ⁵` has an orthonormal basis made of `m` planes that `A` turns and `l`
lines on which `A` is `1` or `-1`; the number `l` is odd, so it is not `0`; the determinant is the
product of the signs; it is `1` exactly if the number of the signs `-1` is even, and then some line has
the sign `1`; if it is `-1`, some line has the sign `-1`. A turn by an angle that is not a rational part
of the full turn never comes back, in the plane or in `ℝ⁵`, and there are such angles. -/
theorem in_dimension_five :
    ((∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 →
        ∃ (r : ℝ) (v : Fin 5 → ℝ), v ≠ 0 ∧ A *ᵥ v = r • v) ∧
      (∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 → A.det = 1 → ∃ v ≠ 0, A *ᵥ v = v) ∧
      (∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 → A.det = -1 → ∃ v ≠ 0, A *ᵥ v = -v) ∧
      (¬ ∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 → ∃ k : ℕ, 1 ≤ k ∧ A ^ k = 1) ∧
      (¬ ∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 → A.det = 1 → ¬ ∃ v ≠ 0, A *ᵥ v = -v)) ∧
    (∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 →
      ∃ (m l : ℕ) (b : OrthonormalBasis ((Fin 2 × Fin m) ⊕ Fin l) ℝ (EuclideanSpace ℝ (Fin 5)))
        (θ : Fin m → ℝ) (s : Fin l → ℝ),
        2 * m + l = 5 ∧ Pieces (op A) b θ s ∧ Odd l ∧ 1 ≤ l ∧ A.det = ∏ j, s j ∧
        (A.det = 1 ↔ Even (Finset.univ.filter fun j => s j = -1).card) ∧
        (A.det = 1 → ∃ j, s j = 1) ∧ (A.det = -1 → ∃ j, s j = -1)) ∧
    ((∀ r : ℝ, Irrational r → ∀ k : ℕ, 1 ≤ k →
        turn (r * (2 * Real.pi)) ^ k ≠ 1 ∧ turnFive (r * (2 * Real.pi)) ^ k ≠ 1) ∧
      (∃ r : ℝ, Irrational r) ∧ ∀ t, (turnFive t)ᵀ * turnFive t = 1) ∧
    (twoSignsᵀ * twoSigns = 1 ∧ twoSigns.det = 1 ∧ ∃ v ≠ 0, twoSigns *ᵥ v = -v) := by
  classical
  have split : ∀ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 →
      ∃ (m l : ℕ) (b : OrthonormalBasis ((Fin 2 × Fin m) ⊕ Fin l) ℝ (EuclideanSpace ℝ (Fin 5)))
        (θ : Fin m → ℝ) (s : Fin l → ℝ),
        2 * m + l = 5 ∧ Pieces (op A) b θ s ∧ Odd l ∧ 1 ≤ l ∧ A.det = ∏ j, s j ∧
        (A.det = 1 ↔ Even (Finset.univ.filter fun j => s j = -1).card) ∧
        (A.det = 1 → ∃ j, s j = 1) ∧ (A.det = -1 → ∃ j, s j = -1) := by
    intro A hA
    have adj : LinearMap.adjoint (op A) * op A = 1 := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      refine (Matrix.toLpLin_mul_same _ Aᵀ A).symm.trans ?_
      rw [hA]
      exact Matrix.toLpLin_one _
    obtain ⟨m, l, b, θ, s, hml, P, hd⟩ := splitting (op A) adj
    have hd' : A.det = ∏ j, s j := by
      rw [← hd]; exact (LinearMap.det_toLpLin _ A).symm
    have odd : Odd l := by rw [← Nat.not_even_iff_odd]; intro ⟨x, hx⟩; omega
    have pw : ∏ j, s j = (-1) ^ (Finset.univ.filter fun j => s j = -1).card := by
      rw [← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      split
      · assumption
      · next h => exact (P.2.2.1 j).resolve_right h
    have ev : A.det = 1 ↔ Even (Finset.univ.filter fun j => s j = -1).card := by
      rw [hd', pw]
      exact neg_one_pow_eq_one_iff_even (by norm_num)
    refine ⟨m, l, b, θ, s, hml, P, odd, odd.pos, hd', ev, fun h => ?_, fun h => ?_⟩
    · by_contra hn
      push Not at hn
      have : (Finset.univ.filter fun j => s j = -1) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ => (P.2.2.1 j).resolve_left (hn j)
      rw [ev, this, Finset.card_univ, Fintype.card_fin] at h
      exact Nat.not_even_iff_odd.2 odd h
    · by_contra hn
      push Not at hn
      rw [hd', Finset.prod_eq_one fun j _ => (P.2.2.1 j).resolve_right (hn j)] at h
      norm_num at h
  have vec : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (v : EuclideanSpace ℝ (Fin 5)) (r : ℝ), ‖v‖ = 1 →
      op A v = r • v → v.ofLp ≠ 0 ∧ A *ᵥ v.ofLp = r • v.ofLp := by
    intro A v r hv h
    refine ⟨fun h0 => ?_, congrArg WithLp.ofLp h⟩
    have : v = 0 := WithLp.ofLp_injective _ h0
    rw [this, norm_zero] at hv
    exact zero_ne_one hv
  have two : twoSignsᵀ * twoSigns = 1 ∧ twoSigns.det = 1 ∧ ∃ v ≠ 0, twoSigns *ᵥ v = -v := by
    refine ⟨?_, ?_, ![1, 0, 0, 0, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    · rw [twoSigns, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i; fin_cases i <;> norm_num
    · rw [twoSigns, det_diagonal]; simp [Fin.prod_univ_succ]
    · funext i
      rw [twoSigns, mulVec_diagonal]
      fin_cases i <;> simp
  refine ⟨⟨fun A hA => ?_, fun A hA hd => ?_, fun A hA hd => ?_, fun h => ?_, fun h =>
    h _ two.1 two.2.1 two.2.2⟩, split,
    ⟨fun r hr k hk => never_back hr k hk, ⟨_, irrational_sqrt_two⟩,
      fun t => (turnFive_orthogonal t).1⟩, two⟩
  · obtain ⟨m, l, b, θ, s, -, P, -, hl, -⟩ := split A hA
    exact ⟨_, _, vec A _ _ (b.orthonormal.1 _) (P.2.2.2 ⟨0, hl⟩)⟩
  · obtain ⟨m, l, b, θ, s, -, P, -, -, -, -, h1, -⟩ := split A hA
    obtain ⟨j, hj⟩ := h1 hd
    have := vec A _ _ (b.orthonormal.1 _) (P.2.2.2 j)
    rw [hj, one_smul] at this
    exact ⟨_, this⟩
  · obtain ⟨m, l, b, θ, s, -, P, -, -, -, -, -, h1⟩ := split A hA
    obtain ⟨j, hj⟩ := h1 hd
    have := vec A _ _ (b.orthonormal.1 _) (P.2.2.2 j)
    rw [hj, neg_one_smul] at this
    exact ⟨_, this⟩
  · obtain ⟨k, hk, e⟩ := h _ (turnFive_orthogonal (√2 * (2 * Real.pi))).1
    exact (never_back irrational_sqrt_two k hk).2 e

/-! ### The axis -/

open Lessons.Linear.EulerRotation (rot turns rotation)

/-- `A` turns space about the line of the unit vector `u` by the angle `t`: there are `v` and `w` such
that `u, v, w` are the columns of a rotation matrix `P`, and `Au = u`, `Av = cos t v + sin t w`,
`Aw = -sin t v + cos t w`. -/
def TurnAbout (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) (t : ℝ) : Prop :=
  ∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, P.col 0 = u ∧ A *ᵥ P.col 0 = P.col 0 ∧
    A *ᵥ P.col 1 = Real.cos t • P.col 1 + Real.sin t • P.col 2 ∧
    A *ᵥ P.col 2 = (-Real.sin t) • P.col 1 + Real.cos t • P.col 2

theorem turnAbout_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ} {t : ℝ} :
    TurnAbout A u t ↔
      ∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, P.col 0 = u ∧ A * P = P * rot t := by
  refine exists_congr fun P => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h0, h1, h2⟩
    ext i j
    fin_cases j
    · refine (congrFun h0 i).trans ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, rot]
    · refine (congrFun h1 i).trans ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
    · refine (congrFun h2 i).trans ?_
      simp [Matrix.mul_apply, Fin.sum_univ_three, rot]; ring
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rw [← col_mul_eq_mulVec_col, h] <;> funext i <;>
      simp [col_apply, Matrix.mul_apply, Fin.sum_univ_three, rot] <;> ring

/-- A turn by the angle `t` is orthogonal, has the determinant `1` and the trace `1 + 2cos t`. -/
theorem TurnAbout.facts {A : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ} {t : ℝ}
    (h : TurnAbout A u t) : Aᵀ * A = 1 ∧ A.det = 1 ∧ A.trace = 1 + 2 * Real.cos t := by
  obtain ⟨P, hP, -, e⟩ := turnAbout_iff.1 h
  obtain ⟨hP1, hP2⟩ := mem_specialOrthogonalGroup_iff.1 hP
  have hi := (mem_orthogonalGroup_iff _ _).1 hP1
  have ht := (mem_orthogonalGroup_iff' _ _).1 hP1
  have hA : A = P * rot t * Pᵀ := by rw [← e, Matrix.mul_assoc, hi, mul_one]
  have hr : (rot t)ᵀ * rot t = 1 := by
    have := Real.sin_sq_add_cos_sq t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc Aᵀ * A = P * ((rot t)ᵀ * (Pᵀ * P) * rot t) * Pᵀ := by
          rw [hA]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [ht, mul_one, hr, mul_one, hi]
  · have := congrArg det e
    rw [det_mul, det_mul, hP2, mul_one, one_mul] at this
    rw [this]
    simp [rot, det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [hA, trace_mul_comm, ← Matrix.mul_assoc, ht, one_mul]
    simp [trace, rot, Fin.sum_univ_three]; ring

/-- A rotation matrix that fixes `w ≠ 0` and has the trace `1 + 2cos t` is a turn by `t` about the line
of `w`, seen from one of its two ends. -/
theorem turn_of_fixed {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (hd : A.det = 1)
    {w : Fin 3 → ℝ} (hw : w ≠ 0) (hf : A *ᵥ w = w) {t : ℝ} (tr : A.trace = 1 + 2 * Real.cos t) :
    ∃ c : ℝ, TurnAbout A (c • w) t := by
  have hs : A ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 hA, hd⟩
  have hp : 0 < w ⬝ᵥ w := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)) (Ne.symm (mt dotProduct_self_eq_zero.1 hw))
  let c := (√(w ⬝ᵥ w))⁻¹
  have hu : (c • w) ⬝ᵥ (c • w) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, ← sq, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hcf : A *ᵥ (c • w) = c • w := by rw [mulVec_smul, hf]
  obtain ⟨⟨P, hP, hP0⟩, -, ⟨-, hneg⟩, r, htr, -, -, all⟩ := rotation A hs _ hu hcf
  obtain ⟨-, ⟨h1, h2⟩, -, Q, hQ, hQ0, -, -, ⟨q1, q2⟩⟩ := all P hP hP0
  have hc : Real.cos r = Real.cos t := by linarith
  have : (Real.sin r - Real.sin t) * (Real.sin r + Real.sin t) = 0 := by
    linear_combination Real.sin_sq_add_cos_sq r - Real.sin_sq_add_cos_sq t -
      (Real.cos r + Real.cos t) * hc
  rcases mul_eq_zero.1 this with h | h
  · refine ⟨c, P, hP, hP0, by rw [hP0, hcf], ?_⟩
    rw [← hc, ← sub_eq_zero.1 h]; exact ⟨h1, h2⟩
  · refine ⟨-c, Q, hQ, by rw [hQ0, neg_smul], by rw [hQ0, hneg], ?_⟩
    rw [← hc, eq_neg_of_add_eq_zero_right h]
    rw [Real.cos_neg, Real.sin_neg] at q1 q2; exact ⟨q1, q2⟩

/-- The matrix of the drill `axis-and-angle`. -/
noncomputable def spin : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![2, -1, 2; 2, 2, -1; -1, 2, 2]

/-- Drill `dev.lin.spectral.orthogonal.two-turns/axis-and-angle`. The matrix is orthogonal with the
determinant `1`. It leaves `(1, a, b)` in its place exactly if `a = 1` and `b = 1`. And among the numbers
`d` from `0` to `180` it is a turn by `d` degrees, about whichever line, exactly for `d = 60`; it is one
about the line of `(1, 1, 1)`.
The rest is the explanation: each row has the sum `1`; the trace is `2`, and it is `1 + 2cos t` if the
matrix is a turn by `t`, so that `cos t = ½`. The vectors that do not move are the multiples of
`(1, 1, 1)`. -/
theorem axis_and_angle :
    (spinᵀ * spin = 1 ∧ spin.det = 1) ∧
    (∀ a b : ℝ, spin *ᵥ ![1, a, b] = ![1, a, b] ↔ a = 1 ∧ b = 1) ∧
    (∀ d : ℝ, 0 ≤ d → d ≤ 180 → ((∃ u, TurnAbout spin u (d * (Real.pi / 180))) ↔ d = 60)) ∧
    (∃ c : ℝ, TurnAbout spin (c • ![1, 1, 1]) (60 * (Real.pi / 180))) ∧
    (∀ i, ∑ j, spin i j = 1) ∧ spin.trace = 2 ∧
    (∀ u t, TurnAbout spin u t → spin.trace = 1 + 2 * Real.cos t ∧ Real.cos t = 1 / 2) ∧
    (∀ v : Fin 3 → ℝ, spin *ᵥ v = v ↔ ∃ c : ℝ, v = c • ![1, 1, 1]) := by
  have c60 : Real.cos (60 * (Real.pi / 180)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three]; congr 1; ring
  have ho : spinᵀ * spin = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hd : spin.det = 1 := by simp [spin, det_fin_three]; norm_num
  have tr : spin.trace = 2 := by simp [spin, trace, Fin.sum_univ_three]; norm_num
  have fix : ∀ v : Fin 3 → ℝ, spin *ᵥ v = v ↔ v 1 = v 0 ∧ v 2 = v 0 := by
    intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [spin, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      funext i
      fin_cases i <;> simp [spin, mulVec, dotProduct, Fin.sum_univ_three, h1, h2] <;> ring
  have cs : ∀ u t, TurnAbout spin u t → spin.trace = 1 + 2 * Real.cos t ∧ Real.cos t = 1 / 2 := by
    intro u t h
    have := h.facts.2.2
    exact ⟨this, by rw [tr] at this; linarith⟩
  have ex : ∃ c : ℝ, TurnAbout spin (c • ![1, 1, 1]) (60 * (Real.pi / 180)) :=
    turn_of_fixed ho hd (fun h => one_ne_zero (congrFun h 0)) ((fix _).2 ⟨rfl, rfl⟩)
      (by rw [tr, c60]; norm_num)
  refine ⟨⟨ho, hd⟩, fun a b => fix _, fun d h0 h1 => ⟨?_, ?_⟩, ex, fun i => ?_, tr, cs, fun v => ?_⟩
  · rintro ⟨u, h⟩
    have pi := Real.pi_pos
    have := Real.injOn_cos (x₁ := d * (Real.pi / 180)) (x₂ := 60 * (Real.pi / 180))
      ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ ((cs u _ h).2.trans c60.symm)
    exact mul_right_cancel₀ (by positivity) this
  · rintro rfl
    exact ⟨_, ex.choose_spec⟩
  · fin_cases i <;> simp [spin, Fin.sum_univ_three] <;> norm_num
  · rw [fix]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨v 0, funext fun i => ?_⟩
      fin_cases i <;> simp [h1, h2]
    · rintro ⟨c, rfl⟩; simp

/-- A map of `ℝ³` is a turn about some line through the origin. -/
def IsTurn (f : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∃ A u t, (∀ v, f v = A *ᵥ v) ∧ TurnAbout A u t

/-- The five maps of the drill `which-are-turns`. -/
def five : Fin 5 → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  ![fun v => ![-v 0, -v 1, v 2], fun v => ![-v 0, -v 1, -v 2], fun v => ![v 1, v 0, v 2],
    fun v => ![v 1, v 0, -v 2], fun v => ![v 1, v 2, v 0]]

/-- Their matrices. -/
def fiveMatrix : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![-1, 0, 0; 0, -1, 0; 0, 0, 1], !![-1, 0, 0; 0, -1, 0; 0, 0, -1],
    !![0, 1, 0; 1, 0, 0; 0, 0, 1], !![0, 1, 0; 1, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 0, 1; 1, 0, 0]]

/-- Drill `dev.lin.spectral.orthogonal.two-turns/which-are-turns`. The maps 0, 3 and 4 are turns about a
line through the origin, and the maps 1 and 2 are not.
The rest is the explanation. All five keep lengths. A linear map of `ℝ³` that keeps lengths is a turn
exactly if its determinant is `1`. The determinants are `1`, `-1`, `-1`, `1`, `1`. The first map is a
turn by `180` degrees about the third axis, the fourth by `180` degrees about the line of `(1, 1, 0)`,
the last by `120` degrees about the line of `(1, 1, 1)`. The third is the reflection that leaves the
plane `x = y` in its place and sends the perpendicular vector `(1, -1, 0)` to its negative. -/
theorem which_are_turns :
    (IsTurn (five 0) ∧ ¬ IsTurn (five 1) ∧ ¬ IsTurn (five 2) ∧ IsTurn (five 3) ∧
      IsTurn (five 4)) ∧
    (∀ i v, five i v ⬝ᵥ five i v = v ⬝ᵥ v) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = 1 → (IsTurn (A *ᵥ ·) ↔ A.det = 1)) ∧
    ((∀ i v, five i v = fiveMatrix i *ᵥ v) ∧ (∀ i, (fiveMatrix i)ᵀ * fiveMatrix i = 1) ∧
      ∀ i, (fiveMatrix i).det = ![1, -1, -1, 1, 1] i) ∧
    ((∃ c : ℝ, TurnAbout (fiveMatrix 0) (c • ![0, 0, 1]) (180 * (Real.pi / 180))) ∧
      (∃ c : ℝ, TurnAbout (fiveMatrix 3) (c • ![1, 1, 0]) (180 * (Real.pi / 180))) ∧
      (∃ c : ℝ, TurnAbout (fiveMatrix 4) (c • ![1, 1, 1]) (120 * (Real.pi / 180)))) ∧
    ((∀ v, five 2 v = v ↔ v 0 = v 1) ∧ five 2 ![1, -1, 0] = -![1, -1, 0]) := by
  have c180 : Real.cos (180 * (Real.pi / 180)) = -1 := by
    rw [← Real.cos_pi]; congr 1; ring
  have c120 : Real.cos (120 * (Real.pi / 180)) = -(1 / 2) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]; congr 1; ring
  have mat : ∀ i v, five i v = fiveMatrix i *ᵥ v := by
    intro i v
    funext j
    fin_cases i <;> fin_cases j <;>
      simp [five, fiveMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  have orth : ∀ i, (fiveMatrix i)ᵀ * fiveMatrix i = 1 := by
    intro i
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [fiveMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have dets : ∀ i, (fiveMatrix i).det = ![1, -1, -1, 1, 1] i := by
    intro i
    fin_cases i <;> simp [fiveMatrix, det_fin_three]
  have crit : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = 1 → (IsTurn (A *ᵥ ·) ↔ A.det = 1) := by
    intro A hA
    constructor
    · rintro ⟨B, u, t, h, hB⟩
      have : A = B := Matrix.ext_of_mulVec_single fun i => h _
      rw [this]; exact hB.facts.2.1
    · intro hd
      have hs : A ∈ specialOrthogonalGroup (Fin 3) ℝ :=
        mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' _ _).2 hA, hd⟩
      obtain ⟨u, hu, hf⟩ := Lessons.Linear.EulerRotation.fixedUnit A hs
      obtain ⟨⟨P, hP, hP0⟩, -, -, t, -, -, -, all⟩ := rotation A hs u hu hf
      exact ⟨A, u, t, fun v => rfl, P, hP, hP0, by rw [hP0, hf], (all P hP hP0).2.1⟩
  have key : ∀ i, IsTurn (five i) ↔ (![1, -1, -1, 1, 1] : Fin 5 → ℝ) i = 1 := by
    intro i
    rw [← dets, ← crit _ (orth i), ← funext (mat i)]
  refine ⟨⟨(key 0).2 (by simp), fun h => ?_, fun h => ?_, (key 3).2 (by simp),
    (key 4).2 (by simp)⟩, fun i v => ?_, crit, ⟨mat, orth, dets⟩, ⟨?_, ?_, ?_⟩, fun v => ?_, ?_⟩
  · have := (key 1).1 h; norm_num at this
  · have := (key 2).1 h; norm_num at this
  · rw [mat, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, orth, one_mulVec]
  · refine turn_of_fixed (orth 0) (dets 0) (fun h => one_ne_zero (congrFun h 2)) ?_ ?_
    · rw [← mat]; simp [five]
    · rw [c180]; simp [fiveMatrix, trace, Fin.sum_univ_three]; norm_num
  · refine turn_of_fixed (orth 3) (dets 3) (fun h => one_ne_zero (congrFun h 0)) ?_ ?_
    · rw [← mat]; simp [five]
    · rw [c180]; simp [fiveMatrix, trace, Fin.sum_univ_three]; norm_num
  · refine turn_of_fixed (orth 4) (dets 4) (fun h => one_ne_zero (congrFun h 0)) ?_ ?_
    · rw [← mat]; simp [five]
    · rw [c120]; simp [fiveMatrix, trace, Fin.sum_univ_three]
  · constructor
    · intro h; exact (congrFun h 1)
    · intro h; funext i; fin_cases i <;> simp [five, h]
  · funext i; fin_cases i <;> simp [five]

end Arche.Drills.Items.TwoTurns
