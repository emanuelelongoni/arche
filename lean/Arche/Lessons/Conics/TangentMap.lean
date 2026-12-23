import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic

/-!
# A measure that tangent chords preserve

The plane is `ℝ × ℝ`. An ellipse is given by a positive definite symmetric matrix with the rows
`(a, b)` and `(b, c)` and by a centre `(m, n)`. Lines are Mathlib's `line[ℝ, P, Q]`.
-/

namespace Arche.Lessons.Conics.TangentMap
open Real

/-- The scalar product. -/
def dot (X Y : ℝ × ℝ) : ℝ := X.1 * Y.1 + X.2 * Y.2

/-- The determinant of two vectors: `0 < cross V W` says that `W` points to the left of `V`. -/
def cross (V W : ℝ × ℝ) : ℝ := V.1 * W.2 - V.2 * W.1

/-- A positive definite symmetric matrix `A` with the rows `(a, b)`, `(b, c)` and a centre `(m, n)`. -/
structure Ellipse where
  (a b c m n : ℝ)
  pos : ∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2

namespace Ellipse
variable (E : Ellipse)

/-- `q X = ⟨A (X - μ), X - μ⟩ - 1`. -/
def q (X : ℝ × ℝ) : ℝ :=
  E.a * (X.1 - E.m) ^ 2 + 2 * E.b * (X.1 - E.m) * (X.2 - E.n) + E.c * (X.2 - E.n) ^ 2 - 1

/-- The ellipse. -/
def curve : Set (ℝ × ℝ) := {X | E.q X = 0}

/-- The ellipse with its interior. -/
def D : Set (ℝ × ℝ) := {X | E.q X ≤ 0}

/-- The interior. -/
def inside : Set (ℝ × ℝ) := {X | E.q X < 0}

lemma a_pos : 0 < E.a := by simpa using E.pos 1 0 (by simp)

lemma det_pos : 0 < E.a * E.c - E.b ^ 2 := by
  have h := E.pos (-E.b) E.a (by simp [E.a_pos.ne'])
  have : 0 < E.a * (E.a * E.c - E.b ^ 2) := by linarith
  exact pos_of_mul_pos_right this E.a_pos.le

lemma continuous_q : Continuous E.q := by unfold q; fun_prop

end Ellipse

/-- The line through `P` and `Q` touches `D`: it meets `D` in exactly one point. -/
def Touches (D : Set (ℝ × ℝ)) (P Q : ℝ × ℝ) : Prop := ∃ M, (line[ℝ, P, Q] : Set (ℝ × ℝ)) ∩ D = {M}

/-- `D` is on the left when one goes from `P` to `Q`. -/
def OnLeft (D : Set (ℝ × ℝ)) (P Q : ℝ × ℝ) : Prop := ∀ X ∈ D, 0 ≤ cross (Q - P) (X - P)

/-- The unit vector `e`. -/
noncomputable def e (t : ℝ) : ℝ × ℝ := (cos t, sin t)
/-- Its derivative `e'`. -/
noncomputable def e' (t : ℝ) : ℝ × ℝ := (-sin t, cos t)

/-- `H ψ`, the supremum of `⟨X, e ψ⟩` for `X ∈ D`; it is a maximum by `isGreatest_H`. -/
noncomputable def H (E : Ellipse) (ψ : ℝ) : ℝ := sSup ((fun X => dot X (e ψ)) '' E.D)
noncomputable def α (E : Ellipse) (ψ : ℝ) : ℝ := ψ - arccos (H E ψ)
noncomputable def β (E : Ellipse) (ψ : ℝ) : ℝ := ψ + arccos (H E ψ)
/-- The density. -/
noncomputable def g (E : Ellipse) (θ : ℝ) : ℝ := (√(E.q (e θ)))⁻¹
noncomputable def G (E : Ellipse) (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..θ, g E t
/-- `Φ = β ∘ α⁻¹`. -/
noncomputable def Φ (E : Ellipse) (θ : ℝ) : ℝ := β E (Function.invFun (α E) θ)

variable (E : Ellipse)

/-! ### Step 1 -/

/-- `ρ² = ⟨A⁻¹ e, e⟩`. -/
noncomputable def R (ψ : ℝ) : ℝ :=
  (E.c * cos ψ ^ 2 - 2 * E.b * cos ψ * sin ψ + E.a * sin ψ ^ 2) / (E.a * E.c - E.b ^ 2)

lemma R_pos (ψ : ℝ) : 0 < R E ψ := by
  refine div_pos ?_ E.det_pos
  have := E.pos (-sin ψ) (cos ψ) (by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    nlinarith [sin_sq_add_cos_sq ψ])
  linarith

/-- The explicit formula for `H`. -/
noncomputable def F (ψ : ℝ) : ℝ := E.m * cos ψ + E.n * sin ψ + √(R E ψ)

/-- The point `M₀ = μ + ρ⁻¹ A⁻¹ e`. -/
noncomputable def M₀ (ψ : ℝ) : ℝ × ℝ :=
  (E.m + (E.c * cos ψ - E.b * sin ψ) / (E.a * E.c - E.b ^ 2) / √(R E ψ),
   E.n + (E.a * sin ψ - E.b * cos ψ) / (E.a * E.c - E.b ^ 2) / √(R E ψ))

lemma q_M₀ (ψ : ℝ) : E.q (M₀ E ψ) = 0 := by
  have h := sq_sqrt (R_pos E ψ).le
  have h0 : √(R E ψ) ≠ 0 := (sqrt_pos.2 (R_pos E ψ)).ne'
  have hd := E.det_pos.ne'
  have : E.q (M₀ E ψ) = R E ψ / √(R E ψ) ^ 2 - 1 := by
    simp only [Ellipse.q, M₀, add_sub_cancel_left]
    generalize √(R E ψ) = r at *
    unfold R
    field_simp
    ring
  rw [this, h, div_self (R_pos E ψ).ne', sub_self]

lemma dot_M₀ (ψ : ℝ) : dot (M₀ E ψ) (e ψ) = F E ψ := by
  have h := sq_sqrt (R_pos E ψ).le
  have h0 : √(R E ψ) ≠ 0 := (sqrt_pos.2 (R_pos E ψ)).ne'
  have : dot (M₀ E ψ) (e ψ) = E.m * cos ψ + E.n * sin ψ + R E ψ / √(R E ψ) := by
    simp only [dot, M₀, e]
    have hd := E.det_pos.ne'
    generalize √(R E ψ) = r at *
    unfold R
    field_simp
    ring
  rw [this, F, div_sqrt]

/-- The inequality of Cauchy and Schwarz for the form `A`, which replaces the substitution by `A^(-1/2)`. -/
lemma dot_le (ψ : ℝ) {X : ℝ × ℝ} (hX : X ∈ E.D) : dot X (e ψ) ≤ F E ψ := by
  have hX' : E.q X ≤ 0 := hX
  set v := X.1 - E.m
  set w := X.2 - E.n
  have hd := E.det_pos
  have key : (v * cos ψ + w * sin ψ) ^ 2 ≤ R E ψ := by
    have h1 : (E.a * v ^ 2 + 2 * E.b * v * w + E.c * w ^ 2) * R E ψ - (v * cos ψ + w * sin ψ) ^ 2
        = (v * (E.a * sin ψ - E.b * cos ψ) - w * (E.c * cos ψ - E.b * sin ψ)) ^ 2
          / (E.a * E.c - E.b ^ 2) := by
      unfold R; field_simp; ring
    have h2 : 0 ≤ (v * (E.a * sin ψ - E.b * cos ψ) - w * (E.c * cos ψ - E.b * sin ψ)) ^ 2
          / (E.a * E.c - E.b ^ 2) := by positivity
    have h3 : E.a * v ^ 2 + 2 * E.b * v * w + E.c * w ^ 2 ≤ 1 := by
      simp only [Ellipse.q] at hX'; linarith
    nlinarith [R_pos E ψ]
  have := le_sqrt_of_sq_le key
  simp only [dot, e, F]
  linarith [show X.1 * cos ψ + X.2 * sin ψ
    = v * cos ψ + w * sin ψ + (E.m * cos ψ + E.n * sin ψ) by simp only [v, w]; ring]

lemma isGreatest_F (ψ : ℝ) : IsGreatest ((fun X => dot X (e ψ)) '' E.D) (F E ψ) :=
  ⟨⟨M₀ E ψ, (q_M₀ E ψ).le, dot_M₀ E ψ⟩, by rintro _ ⟨X, hX, rfl⟩; exact dot_le E ψ hX⟩

lemma H_eq : H E = F E := funext fun ψ => (isGreatest_F E ψ).csSup_eq

/-- `H` is a maximum. -/
lemma isGreatest_H (ψ : ℝ) : IsGreatest ((fun X => dot X (e ψ)) '' E.D) (H E ψ) := by
  rw [H_eq]; exact isGreatest_F E ψ

lemma contDiff_H : ContDiff ℝ 2 (H E) := by
  rw [H_eq]
  have : ContDiff ℝ 2 (R E) := by unfold R; fun_prop
  have := this.sqrt (fun ψ => (R_pos E ψ).ne')
  unfold F
  fun_prop

/-- `H' = ⟨M₀, e'⟩`. -/
lemma hasDerivAt_H (ψ : ℝ) : HasDerivAt (H E) (dot (M₀ E ψ) (e' ψ)) ψ := by
  rw [H_eq]
  have c := hasDerivAt_cos ψ
  have s := hasDerivAt_sin ψ
  have hR : HasDerivAt (R E) ((-2 * E.c * cos ψ * sin ψ + 2 * E.b * sin ψ ^ 2 - 2 * E.b * cos ψ ^ 2
      + 2 * E.a * sin ψ * cos ψ) / (E.a * E.c - E.b ^ 2)) ψ := by
    unfold R
    convert ((((c.pow 2).const_mul E.c).sub ((c.const_mul (2 * E.b)).mul s)).add
      ((s.pow 2).const_mul E.a)).div_const (E.a * E.c - E.b ^ 2) using 1
    push_cast; ring
  unfold F
  convert ((c.const_mul E.m).add (s.const_mul E.n)).add (hR.sqrt (R_pos E ψ).ne') using 1
  have h0 : √(R E ψ) ≠ 0 := (sqrt_pos.2 (R_pos E ψ)).ne'
  have hd := E.det_pos.ne'
  simp only [dot, M₀, e']
  field_simp
  ring

/-- The derivative `H'`. -/
noncomputable def H' (ψ : ℝ) : ℝ := deriv (H E) ψ

/-- The point `He + xe'`. -/
noncomputable def pt (ψ x : ℝ) : ℝ × ℝ := (H E ψ * cos ψ - x * sin ψ, H E ψ * sin ψ + x * cos ψ)

lemma M₀_eq (ψ : ℝ) : M₀ E ψ = pt E ψ (H' E ψ) := by
  have h1 := dot_M₀ E ψ
  rw [← H_eq] at h1
  have h2 := (hasDerivAt_H E ψ).deriv
  have h3 := sin_sq_add_cos_sq ψ
  rw [pt, H', h2, ← h1]
  simp only [dot, e, e']
  ext
  · linear_combination (-(M₀ E ψ).1) * h3
  · linear_combination (-(M₀ E ψ).2) * h3

/-- Step 1. `M = He + H'e'` lies in `D`, and `H² + H'² < 1`. -/
lemma step_one (hD : E.D ⊆ {X | X.1 ^ 2 + X.2 ^ 2 < 1}) (ψ : ℝ) :
    pt E ψ (H' E ψ) ∈ E.D ∧ H E ψ ^ 2 + H' E ψ ^ 2 < 1 := by
  have h : pt E ψ (H' E ψ) ∈ E.D := by rw [← M₀_eq]; exact (q_M₀ E ψ).le
  refine ⟨h, ?_⟩
  have h2 : (pt E ψ (H' E ψ)).1 ^ 2 + (pt E ψ (H' E ψ)).2 ^ 2 < 1 := hD h
  simp only [pt] at h2
  nlinarith [sin_sq_add_cos_sq ψ, h2, show (H E ψ * cos ψ - H' E ψ * sin ψ) ^ 2
    + (H E ψ * sin ψ + H' E ψ * cos ψ) ^ 2
    = (H E ψ ^ 2 + H' E ψ ^ 2) * (sin ψ ^ 2 + cos ψ ^ 2) by ring]

/-! ### Step 2 -/

/-- `w = √(1 - H²)`. -/
noncomputable def w (ψ : ℝ) : ℝ := √(1 - H E ψ ^ 2)

variable {E} (hD : E.D ⊆ {X | X.1 ^ 2 + X.2 ^ 2 < 1})
include hD

lemma abs_H_lt (ψ : ℝ) : -1 < H E ψ ∧ H E ψ < 1 := by
  have := (step_one E hD ψ).2
  constructor <;> nlinarith [sq_nonneg (H' E ψ)]

lemma w_pos (ψ : ℝ) : 0 < w E ψ :=
  sqrt_pos.2 (by nlinarith [(step_one E hD ψ).2, sq_nonneg (H' E ψ)])

lemma abs_H'_lt (ψ : ℝ) : -w E ψ < H' E ψ ∧ H' E ψ < w E ψ := by
  have h := (step_one E hD ψ).2
  exact abs_lt.1 (lt_sqrt (abs_nonneg _) |>.2 (by rw [sq_abs]; linarith))

lemma hasDerivAt_arccos_H (ψ : ℝ) :
    HasDerivAt (fun ψ => arccos (H E ψ)) (-(H' E ψ / w E ψ)) ψ := by
  have h := abs_H_lt hD ψ
  have hH : HasDerivAt (H E) (H' E ψ) ψ := (hasDerivAt_H E ψ).differentiableAt.hasDerivAt
  convert (hasDerivAt_arccos h.1.ne' h.2.ne).comp ψ hH using 1
  · rfl
  · simp only [w]; ring

lemma hasDerivAt_α (ψ : ℝ) : HasDerivAt (α E) ((w E ψ + H' E ψ) / w E ψ) ψ := by
  convert (hasDerivAt_id ψ).sub (hasDerivAt_arccos_H hD ψ) using 1
  · rfl
  rw [add_div, div_self (w_pos hD ψ).ne']; ring

lemma hasDerivAt_β (ψ : ℝ) : HasDerivAt (β E) ((w E ψ - H' E ψ) / w E ψ) ψ := by
  convert (hasDerivAt_id ψ).add (hasDerivAt_arccos_H hD ψ) using 1
  · rfl
  rw [sub_div, div_self (w_pos hD ψ).ne']; ring

lemma deriv_α_pos (ψ : ℝ) : 0 < deriv (α E) ψ := by
  rw [(hasDerivAt_α hD ψ).deriv]
  exact div_pos (by linarith [(abs_H'_lt hD ψ).1]) (w_pos hD ψ)

lemma deriv_β_pos (ψ : ℝ) : 0 < deriv (β E) ψ := by
  rw [(hasDerivAt_β hD ψ).deriv]
  exact div_pos (by linarith [(abs_H'_lt hD ψ).2]) (w_pos hD ψ)

lemma contDiff_arccos_H : ContDiff ℝ 1 (fun ψ => arccos (H E ψ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ψ
  have h := abs_H_lt hD ψ
  exact (contDiffAt_arccos h.1.ne' h.2.ne).comp ψ
    ((contDiff_H E).of_le (by norm_num)).contDiffAt

lemma contDiff_α : ContDiff ℝ 1 (α E) := contDiff_id.sub (contDiff_arccos_H hD)
lemma contDiff_β : ContDiff ℝ 1 (β E) := contDiff_id.add (contDiff_arccos_H hD)

omit hD in
lemma H_periodic (ψ : ℝ) : H E (ψ + 2 * π) = H E ψ := by simp [H, e]

omit hD in
lemma α_add (ψ : ℝ) : α E (ψ + 2 * π) = α E ψ + 2 * π := by rw [α, α, H_periodic]; ring
omit hD in
lemma β_add (ψ : ℝ) : β E (ψ + 2 * π) = β E ψ + 2 * π := by rw [β, β, H_periodic]; ring

lemma strictMono_α : StrictMono (α E) := strictMono_of_deriv_pos (deriv_α_pos hD)
lemma strictMono_β : StrictMono (β E) := strictMono_of_deriv_pos (deriv_β_pos hD)

lemma bijective_α : Function.Bijective (α E) := by
  refine ⟨(strictMono_α hD).injective, (contDiff_α hD).continuous.surjective ?_ ?_⟩
  · refine Filter.tendsto_atTop_mono (f := fun ψ => ψ - π)
      (fun ψ => by unfold α; linarith [arccos_le_pi (H E ψ)]) ?_
    exact Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id
  · exact Filter.tendsto_atBot_mono (g := α E) (f := fun ψ => ψ)
      (fun ψ => by unfold α; linarith [arccos_nonneg (H E ψ)]) Filter.tendsto_id

lemma bijective_β : Function.Bijective (β E) := by
  refine ⟨(strictMono_β hD).injective, (contDiff_β hD).continuous.surjective ?_ ?_⟩
  · exact Filter.tendsto_atTop_mono (f := fun ψ => ψ)
      (fun ψ => by unfold β; linarith [arccos_nonneg (H E ψ)]) Filter.tendsto_id
  · refine Filter.tendsto_atBot_mono (g := β E) (f := fun ψ => ψ + π)
      (fun ψ => by unfold β; linarith [arccos_le_pi (H E ψ)]) ?_
    exact Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id

/-- `e(α) = He - we'`. -/
lemma e_α (ψ : ℝ) : e (α E ψ) = pt E ψ (-w E ψ) := by
  have h := abs_H_lt hD ψ
  simp only [e, α, pt, cos_sub, sin_sub, cos_arccos h.1.le h.2.le, sin_arccos, w]
  ext <;> simp only <;> ring

/-- `e(β) = He + we'`. -/
lemma e_β (ψ : ℝ) : e (β E ψ) = pt E ψ (w E ψ) := by
  have h := abs_H_lt hD ψ
  simp only [e, β, pt, cos_add, sin_add, cos_arccos h.1.le h.2.le, sin_arccos, w]
  ext <;> simp only <;> ring

/-! ### Step 3 -/

/-- `k = ⟨A e', e'⟩`. -/
noncomputable def k (E : Ellipse) (ψ : ℝ) : ℝ :=
  E.a * (-sin ψ) ^ 2 + 2 * E.b * (-sin ψ) * cos ψ + E.c * cos ψ ^ 2

omit hD in
lemma k_pos (ψ : ℝ) : 0 < k E ψ := E.pos _ _ (by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    nlinarith [sin_sq_add_cos_sq ψ])

omit hD in
/-- `q` is never negative on the line: otherwise `D` would contain points beyond the line. -/
lemma q_nonneg (ψ x : ℝ) : 0 ≤ E.q (pt E ψ x) := by
  by_contra! h
  let f : ℝ → ℝ × ℝ := fun t => ((pt E ψ x).1 + t * cos ψ, (pt E ψ x).2 + t * sin ψ)
  have hf : Continuous (fun t => E.q (f t)) := E.continuous_q.comp (by fun_prop)
  have h0 : E.q (f 0) < 0 := by simpa [f] using h
  obtain ⟨t, ht, htpos⟩ := (((hf.tendsto 0).eventually_lt_const h0).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have h1 := (isGreatest_H E ψ).2 ⟨f t, ht.le, rfl⟩
  have h2 : dot (f t) (e ψ) = H E ψ + t := by
    simp only [dot, f, pt, e]
    linear_combination (H E ψ + t) * sin_sq_add_cos_sq ψ
  have h3 : (0 : ℝ) < t := htpos
  simp only [h2] at h1
  linarith

omit hD in
/-- Step 3. On the line of the chord `q` is a quadratic function with a double zero. -/
lemma step_three (ψ x : ℝ) : E.q (pt E ψ x) = k E ψ * (x - H' E ψ) ^ 2 := by
  -- a quadratic polynomial in `s = x - H'` with the leading coefficient `k`
  obtain ⟨l, hl⟩ : ∃ l, ∀ s, E.q (pt E ψ (H' E ψ + s)) = k E ψ * s ^ 2 + l * s := by
    have h0 : E.q (pt E ψ (H' E ψ)) = 0 := by rw [← M₀_eq]; exact q_M₀ E ψ
    refine ⟨E.q (pt E ψ (H' E ψ + 1)) - k E ψ - E.q (pt E ψ (H' E ψ)), fun s => ?_⟩
    have : E.q (pt E ψ (H' E ψ + s)) = k E ψ * s ^ 2
      + (E.q (pt E ψ (H' E ψ + 1)) - k E ψ - E.q (pt E ψ (H' E ψ))) * s
      + E.q (pt E ψ (H' E ψ)) := by
        simp only [Ellipse.q, pt, k]; ring
    rw [this, h0]; ring
  have hk := k_pos (E := E) ψ
  have l0 : l = 0 := by
    have h := q_nonneg (E := E) ψ (H' E ψ + -l / (2 * k E ψ))
    rw [hl, show k E ψ * (-l / (2 * k E ψ)) ^ 2 + l * (-l / (2 * k E ψ))
      = -(l ^ 2 / (4 * k E ψ)) by field_simp; ring] at h
    by_contra hne
    have : 0 < l ^ 2 / (4 * k E ψ) := by positivity
    linarith
  have := hl (x - H' E ψ)
  rw [add_sub_cancel] at this
  rw [this, l0]; ring

/-! ### The geometric sentences of (a) -/

omit hD in
lemma mem_line {P Q X : ℝ × ℝ} : X ∈ (line[ℝ, P, Q] : Set (ℝ × ℝ)) ↔
    ∃ r : ℝ, X = (P.1 + r * (Q.1 - P.1), P.2 + r * (Q.2 - P.2)) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun r => ?_
  rw [eq_comm, AffineMap.lineMap_apply]
  constructor <;> intro h <;> rw [h] <;> ext <;> simp <;> ring

/-- The chord touches `D` in a point between its ends. -/
lemma chord_touches (ψ : ℝ) : ∃ M ∈ openSegment ℝ (e (α E ψ)) (e (β E ψ)),
    (line[ℝ, e (α E ψ), e (β E ψ)] : Set (ℝ × ℝ)) ∩ E.D = {M} := by
  have hw := w_pos hD ψ
  have h' := abs_H'_lt hD ψ
  refine ⟨pt E ψ (H' E ψ), ?_, ?_⟩
  · rw [e_α hD, e_β hD]
    refine ⟨(w E ψ - H' E ψ) / (2 * w E ψ), (w E ψ + H' E ψ) / (2 * w E ψ),
      div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
      by field_simp; ring, ?_⟩
    ext <;> simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> field_simp <;> ring
  · ext X
    rw [Set.mem_inter_iff, mem_line, Set.mem_singleton_iff, e_α hD, e_β hD]
    constructor
    · rintro ⟨⟨r, rfl⟩, hX⟩
      have hp : ((pt E ψ (-w E ψ)).1 + r * ((pt E ψ (w E ψ)).1 - (pt E ψ (-w E ψ)).1),
          (pt E ψ (-w E ψ)).2 + r * ((pt E ψ (w E ψ)).2 - (pt E ψ (-w E ψ)).2))
          = pt E ψ (-w E ψ + r * (2 * w E ψ)) := by
        ext <;> simp only [pt] <;> ring
      rw [hp] at hX ⊢
      have h2 : E.q (pt E ψ (-w E ψ + r * (2 * w E ψ))) ≤ 0 := hX
      rw [step_three] at h2
      have h3 : (-w E ψ + r * (2 * w E ψ) - H' E ψ) ^ 2 = 0 :=
        le_antisymm (by nlinarith [k_pos (E := E) ψ]) (sq_nonneg _)
      rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)]
    · rintro rfl
      refine ⟨⟨(w E ψ + H' E ψ) / (2 * w E ψ), ?_⟩, (step_one E hD ψ).1⟩
      ext <;> simp only [pt] <;> field_simp <;> ring

/-- `D` is on the left of the chord. -/
lemma chord_left (ψ : ℝ) : OnLeft E.D (e (α E ψ)) (e (β E ψ)) := by
  intro X hX
  have h := (isGreatest_H E ψ).2 ⟨X, hX, rfl⟩
  have : cross (e (β E ψ) - e (α E ψ)) (X - e (α E ψ)) = 2 * w E ψ * (H E ψ - dot X (e ψ)) := by
    rw [e_α hD, e_β hD]
    simp only [cross, pt, dot, e, Prod.fst_sub, Prod.snd_sub]
    linear_combination 2 * w E ψ * H E ψ * sin_sq_add_cos_sq ψ
  rw [this]
  exact mul_nonneg (by linarith [w_pos hD ψ]) (sub_nonneg.2 h)

/-! ### Step 4 -/

lemma q_e_pos (θ : ℝ) : 0 < E.q (e θ) := by
  by_contra! h
  have h1 : (e θ).1 ^ 2 + (e θ).2 ^ 2 < 1 := hD h
  simp only [e] at h1
  linarith [sin_sq_add_cos_sq θ]

lemma g_pos (θ : ℝ) : 0 < g E θ := inv_pos.2 (sqrt_pos.2 (q_e_pos hD θ))

lemma continuous_g : Continuous (g E) :=
  (E.continuous_q.comp (by unfold e; fun_prop)).sqrt.inv₀
    (fun θ => (sqrt_pos.2 (q_e_pos hD θ)).ne')

/-- Step 4. Both products are `1 / (√k w)`. -/
lemma step_four (ψ : ℝ) : g E (α E ψ) * deriv (α E) ψ = (√(k E ψ) * w E ψ)⁻¹ ∧
    g E (β E ψ) * deriv (β E) ψ = (√(k E ψ) * w E ψ)⁻¹ := by
  have hw := w_pos hD ψ
  have h' := abs_H'_lt hD ψ
  have hk := sqrt_pos.2 (k_pos (E := E) ψ)
  have p1 : 0 < w E ψ + H' E ψ := by linarith
  have p2 : 0 < w E ψ - H' E ψ := by linarith
  constructor
  · rw [(hasDerivAt_α hD ψ).deriv, g, e_α hD, step_three, sqrt_mul (k_pos ψ).le,
      show (-w E ψ - H' E ψ) ^ 2 = (w E ψ + H' E ψ) ^ 2 by ring, sqrt_sq p1.le]
    field_simp
  · rw [(hasDerivAt_β hD ψ).deriv, g, e_β hD, step_three, sqrt_mul (k_pos ψ).le, sqrt_sq p2.le]
    field_simp

/-! ### Step 5 -/

lemma hasDerivAt_G (θ : ℝ) : HasDerivAt (G E) (g E θ) θ :=
  ((continuous_g hD).integral_hasStrictDerivAt 0 θ).hasDerivAt

lemma Φ_α (ψ : ℝ) : Φ E (α E ψ) = β E ψ := by
  rw [Φ, Function.leftInverse_invFun (bijective_α hD).injective]

/-- Step 5. `G(β) - G(α)` has the derivative zero. -/
lemma step_five : ∃ γ, ∀ θ, G E (Φ E θ) = G E θ + γ := by
  have hd (ψ : ℝ) : HasDerivAt (fun ψ => G E (β E ψ) - G E (α E ψ)) 0 ψ := by
    have h := ((hasDerivAt_G hD (β E ψ)).comp ψ (hasDerivAt_β hD ψ)).sub
      ((hasDerivAt_G hD (α E ψ)).comp ψ (hasDerivAt_α hD ψ))
    rw [← (hasDerivAt_β hD ψ).deriv, ← (hasDerivAt_α hD ψ).deriv, (step_four hD ψ).1,
      (step_four hD ψ).2, sub_self] at h
    exact h
  refine ⟨G E (β E 0) - G E (α E 0), fun θ => ?_⟩
  obtain ⟨ψ, rfl⟩ := (bijective_α hD).surjective θ
  have := is_const_of_deriv_eq_zero (fun ψ => (hd ψ).differentiableAt) (fun ψ => (hd ψ).deriv) ψ 0
  rw [Φ_α hD]; linarith

/-- geo.conics.tangent-map.proof: `H` is a maximum, and parts (a), (b) and (c). -/
theorem tangentMap :
    (∀ ψ, IsGreatest ((fun X => dot X (e ψ)) '' E.D) (H E ψ)) ∧
    -- (a)
    (Function.Bijective (α E) ∧ ContDiff ℝ 1 (α E) ∧ (∀ ψ, 0 < deriv (α E) ψ) ∧
      ∀ ψ, α E (ψ + 2 * π) = α E ψ + 2 * π) ∧
    (Function.Bijective (β E) ∧ ContDiff ℝ 1 (β E) ∧ (∀ ψ, 0 < deriv (β E) ψ) ∧
      ∀ ψ, β E (ψ + 2 * π) = β E ψ + 2 * π) ∧
    (∀ ψ, (∃ M ∈ openSegment ℝ (e (α E ψ)) (e (β E ψ)),
        (line[ℝ, e (α E ψ), e (β E ψ)] : Set (ℝ × ℝ)) ∩ E.D = {M}) ∧
      OnLeft E.D (e (α E ψ)) (e (β E ψ))) ∧
    -- (b)
    ((∀ θ, 0 < g E θ) ∧ Continuous (g E) ∧
      ∀ ψ, g E (α E ψ) * deriv (α E) ψ = g E (β E ψ) * deriv (β E) ψ) ∧
    -- (c)
    ∃ γ, ∀ θ, G E (Φ E θ) = G E θ + γ :=
  ⟨isGreatest_H E, ⟨bijective_α hD, contDiff_α hD, deriv_α_pos hD, α_add⟩,
    ⟨bijective_β hD, contDiff_β hD, deriv_β_pos hD, β_add⟩,
    fun ψ => ⟨chord_touches hD ψ, chord_left hD ψ⟩,
    ⟨g_pos hD, continuous_g hD, fun ψ => (step_four hD ψ).1.trans (step_four hD ψ).2.symm⟩,
    step_five hD⟩

omit hD in
lemma exists_angle {Q : ℝ × ℝ} (hQ : Q.1 ^ 2 + Q.2 ^ 2 = 1) : ∃ s, Q = e s := by
  have hn : ‖Complex.mk Q.1 Q.2‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hQ, sqrt_one]
  have h1 := Complex.norm_mul_cos_arg (Complex.mk Q.1 Q.2)
  have h2 := Complex.norm_mul_sin_arg (Complex.mk Q.1 Q.2)
  rw [hn, one_mul] at h1 h2
  exact ⟨_, Prod.ext h1.symm h2.symm⟩

/-- The last paragraph of the statement: `e (Φ θ)` is the only second point of the circle on a
tangent from `e θ` that has `D` on its left. -/
theorem second_point (θ : ℝ) (Q : ℝ × ℝ) : (Q.1 ^ 2 + Q.2 ^ 2 = 1 ∧ Q ≠ e θ ∧
    Touches E.D (e θ) Q ∧ OnLeft E.D (e θ) Q) ↔ Q = e (Φ E θ) := by
  constructor
  · rintro ⟨hQ, hne, ⟨M, hM⟩, hleft⟩
    -- write `Q = e (θ + 2t)` with `0 < t < π`
    obtain ⟨t, t0, t1, rfl⟩ : ∃ t, 0 < t ∧ t < π ∧ Q = e (θ + 2 * t) := by
      obtain ⟨s, hs⟩ := exists_angle hQ
      set u := toIocMod two_pi_pos 0 (s - θ) with hu
      have hu1 := toIocMod_mem_Ioc two_pi_pos 0 (s - θ)
      have hu2 : s = θ + u + toIocDiv two_pi_pos 0 (s - θ) * (2 * π) := by
        have := toIocMod_add_toIocDiv_zsmul two_pi_pos 0 (s - θ)
        rw [zsmul_eq_mul] at this
        linarith
      have hQu : Q = e (θ + u) := by
        rw [hs, hu2]; simp only [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
      rw [← hu, zero_add] at hu1
      refine ⟨u / 2, by linarith [hu1.1], ?_, by rw [hQu]; congr 1; ring⟩
      rcases hu1.2.lt_or_eq with h | h
      · linarith
      · exact absurd (by rw [hQu, h]; simp [e]) hne
    have st := sin_pos_of_pos_of_lt_pi t0 t1
    set ψ := θ + t with hψ
    have e1 : θ = ψ - t := by rw [hψ]; ring
    have e2 : θ + 2 * t = ψ + t := by rw [hψ]; ring
    have hc (X : ℝ × ℝ) : cross (e (θ + 2 * t) - e θ) (X - e θ)
        = 2 * sin t * (cos t - dot X (e ψ)) := by
      rw [e2, e1]
      simp only [cross, e, dot, cos_add, sin_add, cos_sub, sin_sub, Prod.fst_sub, Prod.snd_sub]
      linear_combination 2 * sin t * cos t * sin_sq_add_cos_sq ψ
    -- so `H ψ = cos t`
    have hH : H E ψ = cos t := by
      refine ((isGreatest_H E ψ).unique ⟨⟨M, ?_, ?_⟩, ?_⟩)
      · exact (hM.symm ▸ Set.mem_singleton M : M ∈ _ ∩ E.D).2
      · obtain ⟨r, hr⟩ := mem_line.1 (hM.symm ▸ Set.mem_singleton M : M ∈ _ ∩ E.D).1
        have h1 := hc M
        have h2 : cross (e (θ + 2 * t) - e θ) (M - e θ) = 0 := by
          rw [hr]; simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
        rw [h2] at h1
        have := (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
        simp only; linarith
      · rintro _ ⟨X, hX, rfl⟩
        have h := hleft X hX
        rw [hc] at h
        have := nonneg_of_mul_nonneg_right h (by positivity)
        simp only; linarith
    have ha : arccos (H E ψ) = t := by rw [hH, arccos_cos t0.le t1.le]
    have h1 : α E ψ = θ := by rw [α, ha, hψ]; ring
    rw [← h1, Φ_α hD, h1, β, ha, hψ]; congr 1
  · rintro rfl
    obtain ⟨ψ, rfl⟩ := (bijective_α hD).surjective θ
    rw [Φ_α hD]
    refine ⟨by simp only [e]; exact cos_sq_add_sin_sq _, ?_, ?_, chord_left hD ψ⟩
    · intro h
      rw [e_α hD, e_β hD] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [pt] at h1 h2
      have : 2 * w E ψ * (sin ψ ^ 2 + cos ψ ^ 2) = 0 := by
        linear_combination (-sin ψ) * h1 + cos ψ * h2
      rw [sin_sq_add_cos_sq] at this
      linarith [w_pos hD ψ]
    · obtain ⟨M, -, h⟩ := chord_touches hD ψ
      exact ⟨M, h⟩

end Arche.Lessons.Conics.TangentMap
