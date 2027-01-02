import Arche.Lessons.Next.N3Reach.Fold

/-! A fold for two conditions costs at most a cubic equation. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.FoldDegree

open Module EuclideanGeometry Polynomial IntermediateField
open Arche.Straightedge (L)
open Arche.Lessons.Constructions.Fold Arche.Lessons.Next.N3Reach.Fold

/-- Step 1 for one point and one line. The mirror image of `(x,y)` at `y = t x + u` lies on the line
`a x + b y + c = 0` if and only if `(1 + t²) A + 2 w λ = 0`. -/
lemma condition (x y a b c t u : ℝ) :
    L a b c (reflection (slopeLine t u) !₂[x, y] 0) (reflection (slopeLine t u) !₂[x, y] 1) ↔
      (1 + t^2) * (a*x + b*y + c) + 2 * (t*x - y + u) * (b - a*t) = 0 := by
  have pos : (1 + t^2 : ℝ) ≠ 0 := by positivity
  have e0 : reflection (slopeLine t u) !₂[x, y] 0 = x - 2 * t * (t*x - y + u) / (1 + t^2) := by
    rw [mirror_formula]; simp
  have e1 : reflection (slopeLine t u) !₂[x, y] 1 = y + 2 * (t*x - y + u) / (1 + t^2) := by
    rw [mirror_formula]; simp
  rw [e0, e1, L, ← mul_right_inj' pos, mul_zero]
  apply Eq.congr_left
  field_simp
  ring

/-- Step 1. When the line `y = t x + u` is a crease. -/
lemma crease_iff (x₀ y₀ a b c x₁ y₁ a' b' c' t u : ℝ) :
    IsCrease !₂[x₀, y₀] a b c !₂[x₁, y₁] a' b' c' (slopeLine t u) ↔
      (1 + t^2) * (a*x₀ + b*y₀ + c) + 2 * (t*x₀ - y₀ + u) * (b - a*t) = 0 ∧
      (1 + t^2) * (a'*x₁ + b'*y₁ + c') + 2 * (t*x₁ - y₁ + u) * (b' - a'*t) = 0 := by
  rw [← condition, ← condition]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨slopeLine_finrank t u, inferInstance, h⟩⟩

/-- A condition with `λ = d ≠ 0` determines the height `u`. -/
lemma height {k d t x y u : ℝ} (hd : d ≠ 0) :
    k + 2 * (t*x - y + u) * d = 0 ↔ u = y - t*x - k / (2*d) := by
  constructor
  · intro h; field_simp; linear_combination h
  · rintro rfl; field_simp; ring

/-- The line `x = m`. -/
def vertical (m : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' !₂[m, 0] (ℝ ∙ (!₂[0, 1] : Plane))

instance (m : ℝ) : Nonempty (vertical m) := by unfold vertical; infer_instance

lemma mem_vertical (m : ℝ) (z : Plane) : z ∈ vertical m ↔ z 0 = m := by
  rw [vertical, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun w : Plane => w 0) hr
    simp at h0
    linarith
  · intro h
    refine ⟨z 1, plane_ext ?_ ?_⟩ <;> simp [h]

lemma vertical_direction (m : ℝ) : ∀ v ∈ (vertical m).direction, v 0 = 0 := by
  intro v hv
  rw [vertical, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
  obtain ⟨r, rfl⟩ := hv
  simp

lemma vertical_finrank (m : ℝ) : finrank ℝ (vertical m).direction = 1 := by
  rw [vertical, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  simpa using congrArg (fun w : Plane => w 1) h

/-- Step 5. The mirror image at a vertical line. -/
lemma vertical_mirror (ℓ : AffineSubspace ℝ Plane) [Nonempty ℓ] (m : ℝ)
    (h : ∀ z : Plane, z ∈ ℓ ↔ z 0 = m) (d : ∀ v ∈ ℓ.direction, v 0 = 0) (z : Plane) :
    reflection ℓ z = !₂[2 * m - z 0, z 1] := by
  apply mirror
  · rw [h, midpoint_eq_smul_add]; simp; ring
  · rw [Submodule.mem_orthogonal]
    intro v hv
    rw [inner_eq, d v hv, midpoint_eq_smul_add]
    simp
    right; ring

section
variable {F : Type*} [Field F] [Algebra F ℝ]

/-- The polynomial `λ(T) = b - a T`. -/
def lam (a b : F) : F[X] := C b - C a * X

/-- The polynomial `R(T)` of step 2. -/
def R (x₀ y₀ a b c x₁ y₁ a' b' c' : F) : F[X] :=
  (1 + X^2) * (C (a*x₀ + b*y₀ + c) * lam a' b' - C (a'*x₁ + b'*y₁ + c') * lam a b) +
    2 * lam a b * lam a' b' * (C (x₀ - x₁) * X - C (y₀ - y₁))

omit [Algebra F ℝ] in
lemma R_degree (x₀ y₀ a b c x₁ y₁ a' b' c' : F) :
    (R x₀ y₀ a b c x₁ y₁ a' b' c').natDegree ≤ 3 := by
  unfold R lam
  compute_degree

lemma lam_eval (a b : F) (t : ℝ) :
    aeval t (lam a b) = algebraMap F ℝ b - algebraMap F ℝ a * t := by simp [lam]

omit [Algebra F ℝ] in
lemma lam_ne {a b : F} (h : a ≠ 0 ∨ b ≠ 0) : lam a b ≠ 0 := by
  intro e
  have e0 := congrArg (fun p : F[X] => p.coeff 0) e
  have e1 := congrArg (fun p : F[X] => p.coeff 1) e
  simp [lam] at e0 e1
  tauto

/-- fld.reach.fold-degree.proof. `F` is any field inside `ℝ`, for instance a subfield. The points and
the coefficients of the two lines lie in `F`, and there are only finitely many creases. Then each
crease is a line `x = m` with `m` in `F`, or a line `y = t x + u` where `t` has degree at most 3 over
`F` and `u` lies in `F(t)`. -/
theorem fold_degree (x₀ y₀ a b c x₁ y₁ a' b' c' : F) (hg : a ≠ 0 ∨ b ≠ 0) (hh : a' ≠ 0 ∨ b' ≠ 0) :
    let φ := algebraMap F ℝ
    let S := {ℓ | IsCrease !₂[φ x₀, φ y₀] (φ a) (φ b) (φ c) !₂[φ x₁, φ y₁] (φ a') (φ b') (φ c') ℓ}
    S.Finite → ∀ ℓ ∈ S,
      (∃ m : F, ∀ z : Plane, z ∈ ℓ ↔ z 0 = φ m) ∨
      ∃ t u : ℝ, (∀ z : Plane, z ∈ ℓ ↔ z 1 = t * z 0 + u) ∧
        IsIntegral F t ∧ finrank F F⟮t⟯ ≤ 3 ∧ u ∈ F⟮t⟯ := by
  intro φ S fin ℓ hℓ
  have inj : Function.Injective φ := φ.injective
  obtain ⟨dim, ne, hP, hQ⟩ := id hℓ
  obtain ⟨m, hm, d⟩ | ⟨t, u, rfl⟩ := vertical_or_slope ℓ dim
  · -- Step 5
    left
    have cond (ℓ : AffineSubspace ℝ Plane) [Nonempty ℓ] (m : ℝ)
        (h : ∀ z : Plane, z ∈ ℓ ↔ z 0 = m) (d : ∀ v ∈ ℓ.direction, v 0 = 0) (x y a b c : ℝ) :
        L a b c (reflection ℓ !₂[x, y] 0) (reflection ℓ !₂[x, y] 1) ↔
          a * (2*m - x) + b * y + c = 0 := by
      rw [vertical_mirror ℓ m h d]; simp [L]
    rw [cond ℓ m hm d] at hP hQ
    have solve {a : F} (b c x y : F) (ha : a ≠ 0)
        (e : φ a * (2*m - φ x) + φ b * φ y + φ c = 0) :
        m = φ ((x - (b*y + c)/a)/2) := by
      have ha' : φ a ≠ 0 := (map_ne_zero φ).mpr ha
      simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat]
      field_simp
      linear_combination e
    by_cases ha : a = 0
    · by_cases ha' : a' = 0
      · -- all vertical lines are creases
        exfalso
        refine Set.infinite_univ (α := ℝ) ((fin.preimage (f := vertical) ?_).subset ?_)
        · intro m _ n _ (h : vertical m = vertical n)
          have := (mem_vertical n !₂[m, 0]).mp (h ▸ (mem_vertical m _).mpr (by simp))
          simpa using this
        · intro n _
          refine ⟨vertical_finrank n, inferInstance, ?_, ?_⟩
          · rw [cond _ n (mem_vertical n) (vertical_direction n)]
            rw [ha, map_zero] at hP ⊢; linarith
          · rw [cond _ n (mem_vertical n) (vertical_direction n)]
            rw [ha', map_zero] at hQ ⊢; linarith
      · exact ⟨_, fun z => by rw [hm, ← solve b' c' x₁ y₁ ha' hQ]⟩
    · exact ⟨_, fun z => by rw [hm, ← solve b c x₀ y₀ ha hP]⟩
  right
  have crease (t u : ℝ) := crease_iff (φ x₀) (φ y₀) (φ a) (φ b) (φ c) (φ x₁) (φ y₁)
    (φ a') (φ b') (φ c') t u
  have R_eval (t : ℝ) : aeval t (R x₀ y₀ a b c x₁ y₁ a' b' c') =
      (1 + t^2) * ((φ a*φ x₀ + φ b*φ y₀ + φ c) * (φ b' - φ a'*t) -
        (φ a'*φ x₁ + φ b'*φ y₁ + φ c') * (φ b - φ a*t)) +
      2 * (φ b - φ a*t) * (φ b' - φ a'*t) * ((φ x₀ - φ x₁)*t - (φ y₀ - φ y₁)) := by
    simp only [R, map_add, map_mul, map_sub, map_one, map_pow, aeval_X, aeval_C, lam_eval,
      map_ofNat]
    rfl
  obtain ⟨h1, h2⟩ := (crease t u).mp hℓ
  -- Step 2: the slope is a root of `R`
  have root : aeval t (R x₀ y₀ a b c x₁ y₁ a' b' c') = 0 := by
    rw [R_eval]
    linear_combination (φ b' - φ a'*t) * h1 - (φ b - φ a*t) * h2
  -- Step 3: `R` is not 0
  have Rne : R x₀ y₀ a b c x₁ y₁ a' b' c' ≠ 0 := by
    intro zero
    have bad : {t : ℝ | φ b - φ a*t = 0 ∨ φ b' - φ a'*t = 0}.Finite := by
      have (a b : F) (h : a ≠ 0 ∨ b ≠ 0) : {t : ℝ | φ b - φ a*t = 0}.Finite := by
        refine ((lam a b).rootSet_finite ℝ).subset fun t ht => ?_
        exact mem_rootSet.mpr ⟨lam_ne h, (lam_eval a b t).trans ht⟩
      exact (this a b hg).union (this a' b' hh)
    -- the height for which the first equation holds
    let v (t : ℝ) : ℝ := φ y₀ - t*φ x₀ -
      (1 + t^2) * (φ a*φ x₀ + φ b*φ y₀ + φ c) / (2 * (φ b - φ a*t))
    refine bad.infinite_compl ((fin.preimage (f := fun t => slopeLine t (v t)) ?_).subset ?_)
    · exact fun t _ s _ h => slope_injective h
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at ht
      have e1 : (1 + t^2) * (φ a*φ x₀ + φ b*φ y₀ + φ c) +
          2 * (t*φ x₀ - φ y₀ + v t) * (φ b - φ a*t) = 0 := (height ht.1).mpr rfl
      refine (crease t (v t)).mpr ⟨e1, ?_⟩
      have r := R_eval t
      rw [zero, map_zero] at r
      apply mul_left_cancel₀ ht.1
      linear_combination (φ b' - φ a'*t) * e1 + r
  have int : IsIntegral F t := isAlgebraic_iff_isIntegral.mp ⟨_, Rne, root⟩
  refine ⟨t, u, mem_slopeLine t u, int, ?_, ?_⟩
  · rw [adjoin.finrank int]
    exact (natDegree_le_of_dvd (minpoly.dvd F t root) Rne).trans (R_degree ..)
  -- Step 4: the height
  have base (z : F) : φ z ∈ F⟮t⟯ := F⟮t⟯.algebraMap_mem z
  have ht : t ∈ F⟮t⟯ := mem_adjoin_simple_self F t
  have two : (2 : ℝ) ∈ F⟮t⟯ := by norm_num
  have solve (a b c x y : F) (nz : φ b - φ a*t ≠ 0)
      (e : (1 + t^2) * (φ a*φ x + φ b*φ y + φ c) + 2 * (t*φ x - φ y + u) * (φ b - φ a*t) = 0) :
      u ∈ F⟮t⟯ := by
    rw [(height nz).mp e]
    exact sub_mem (sub_mem (base y) (mul_mem ht (base x))) (div_mem
      (mul_mem (add_mem (one_mem _) (pow_mem ht 2)) (add_mem (add_mem (mul_mem (base a) (base x))
        (mul_mem (base b) (base y))) (base c)))
      (mul_mem two (sub_mem (base b) (mul_mem (base a) ht))))
  by_cases z : φ b - φ a*t = 0
  · by_cases z' : φ b' - φ a'*t = 0
    · -- all lines with this slope are creases
      exfalso
      have line_inj : Function.Injective (slopeLine t) := by
        intro u v h
        have := (mem_slopeLine t v !₂[0, u]).mp (h ▸ (mem_slopeLine t u _).mpr (by simp))
        simpa using this
      refine Set.infinite_univ (α := ℝ) ((fin.preimage line_inj.injOn).subset fun v _ => ?_)
      refine (crease t v).mpr ⟨?_, ?_⟩
      · rw [z] at h1 ⊢; linear_combination h1
      · rw [z'] at h2 ⊢; linear_combination h2
    · exact solve a' b' c' x₁ y₁ z' h2
  · exact solve a b c x₀ y₀ z h1

end

end Arche.Lessons.Next.N3Reach.FoldDegree
