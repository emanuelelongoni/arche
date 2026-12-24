import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Iterate
import Mathlib.Tactic
import Arche.Lessons.Conics.TangentChords
import Arche.Lessons.Conics.Poncelet

/-!
# Closed polygons between two circles

A proof without integrals, by the ratio of `TangentChords.lean`. From `Poncelet.lean` comes only the
lemma `e_eq_iff` on equal points of the unit circle. The centre of `D` is `O + d e(φ)`.
-/

namespace Arche.Lessons.Conics.PonceletCircles
open Real
open TangentMap (Touches OnLeft mem_line exists_angle e cross)
open TangentChords

/-- `T` sends each point `P` of `S` to another point `T P` of `S` such that the line from `P` to
`T P` touches `D` and has `D` on its left. -/
def IsTangentMap (O : ℝ × ℝ) (R : ℝ) (M : ℝ × ℝ) (r : ℝ) (T : circle O R → circle O R) : Prop :=
  ∀ P, T P ≠ P ∧ Touches (disc M r) P (T P) ∧ OnLeft (disc M r) P (T P)

/-! ### Angles on `S` -/

lemma pt_eq_iff (O : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {x y : ℝ} :
    pt O R x = pt O R y ↔ ∃ k : ℤ, x = y + 2 * π * k := by
  rw [← Poncelet.e_eq_iff]
  simp [pt, e, Prod.ext_iff, hR.ne']

lemma exists_pt {O : ℝ × ℝ} {R : ℝ} (hR : 0 < R) {P : ℝ × ℝ} (hP : P ∈ circle O R) :
    ∃ θ, P = pt O R θ := by
  have h : (P.1 - O.1) ^ 2 + (P.2 - O.2) ^ 2 = R ^ 2 := hP
  obtain ⟨θ, hθ⟩ := exists_angle (Q := ((P.1 - O.1) / R, (P.2 - O.2) / R)) (by
    simp only; field_simp; exact h)
  have h1 := congrArg Prod.fst hθ
  have h2 := congrArg Prod.snd hθ
  simp only [e] at h1 h2
  refine ⟨θ, ?_⟩
  rw [pt, ← h1, ← h2]
  ext <;> simp only <;> field_simp <;> ring

/-- Every point has an angle in a given half-open interval of length `2π`. -/
lemma exists_pt_Ico {O : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (θ₀ : ℝ) {P : ℝ × ℝ} (hP : P ∈ circle O R) :
    ∃ θ ∈ Set.Ico θ₀ (θ₀ + 2 * π), P = pt O R θ := by
  obtain ⟨η, rfl⟩ := exists_pt hR hP
  refine ⟨toIcoMod two_pi_pos θ₀ η, toIcoMod_mem_Ico _ _ _, (pt_eq_iff O hR).2
    ⟨toIcoDiv two_pi_pos θ₀ η, ?_⟩⟩
  have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos θ₀ η
  rw [zsmul_eq_mul] at this
  linarith

lemma pt_injOn (O : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {θ₀ x y : ℝ} (hx : x ∈ Set.Ico θ₀ (θ₀ + 2 * π))
    (hy : y ∈ Set.Ico θ₀ (θ₀ + 2 * π)) (h : pt O R x = pt O R y) : x = y := by
  obtain ⟨k, hk⟩ := (pt_eq_iff O hR).1 h
  have hp := two_pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra! h'
    nlinarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < k := by
    by_contra! h'
    nlinarith [hx.1, hy.2]
  have h3 : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  rw [hk, h3]; simp

/-! ### Step 1 -/

section
variable (R r d φ : ℝ)

/-- `δ(ψ)`: the number in `(0, π)` with `R cos δ(ψ) = r + d cos(ψ - φ)`. -/
noncomputable def δ (ψ : ℝ) : ℝ := arccos ((r + d * cos (ψ - φ)) / R)
noncomputable def α (ψ : ℝ) : ℝ := ψ - δ R r d φ ψ
noncomputable def β (ψ : ℝ) : ℝ := ψ + δ R r d φ ψ

variable {R r d φ}

lemma δ_period (ψ : ℝ) : δ R r d φ (ψ + 2 * π) = δ R r d φ ψ := by
  rw [δ, δ, show ψ + 2 * π - φ = ψ - φ + 2 * π by ring, cos_add_two_pi]

variable (hR : 0 < R) (hr : 0 < r) (hd : 0 ≤ d) (h : d + r < R)
include hR hr hd h

lemma quot_mem (ψ : ℝ) :
    -1 < (r + d * cos (ψ - φ)) / R ∧ (r + d * cos (ψ - φ)) / R < 1 := by
  have h1 := half_chord hr hd h (ψ - φ)
  have h2 := abs_lt.1 (abs_lt_of_sq_lt_sq
    (by nlinarith [sq_nonneg (d * sin (ψ - φ))] : (r + d * cos (ψ - φ)) ^ 2 < R ^ 2) hR.le)
  exact ⟨by rw [lt_div_iff₀ hR]; linarith, by rw [div_lt_one hR]; exact h2.2⟩

lemma δ_mem (ψ : ℝ) : 0 < δ R r d φ ψ ∧ δ R r d φ ψ < π := by
  have h1 := quot_mem (φ := φ) hR hr hd h ψ
  refine ⟨arccos_pos.2 h1.2, lt_of_le_of_ne (arccos_le_pi _) fun h' => ?_⟩
  rw [δ, arccos_eq_pi] at h'
  linarith

lemma cos_δ (ψ : ℝ) : R * cos (δ R r d φ ψ) = r + d * cos (ψ - φ) := by
  have h1 := quot_mem (φ := φ) hR hr hd h ψ
  rw [δ, cos_arccos h1.1.le h1.2.le]; field_simp

/-- `R² sin² δ - d² sin² (ψ - φ) > 0`. -/
lemma half_lt (ψ : ℝ) : |d * sin (ψ - φ)| < R * sin (δ R r d φ ψ) := by
  have h1 := half_chord hr hd h (ψ - φ)
  have h2 := δ_mem (φ := φ) hR hr hd h ψ
  have h3 := sin_pos_of_pos_of_lt_pi h2.1 h2.2
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  rw [← cos_δ hR hr hd h] at h1
  nlinarith [sin_sq_add_cos_sq (δ R r d φ ψ)]

/-- `R sin δ · δ' = d sin(ψ - φ)`. -/
lemma hasDerivAt_δ (ψ : ℝ) :
    HasDerivAt (δ R r d φ) (d * sin (ψ - φ) / (R * sin (δ R r d φ ψ))) ψ := by
  have h1 := quot_mem (φ := φ) hR hr hd h ψ
  have h2 : HasDerivAt (fun ψ => (r + d * cos (ψ - φ)) / R) (d * -sin (ψ - φ) / R) ψ := by
    have := (hasDerivAt_cos (ψ - φ)).comp_sub_const ψ φ
    exact ((this.const_mul d).const_add r).div_const R
  convert (hasDerivAt_arccos h1.1.ne' h1.2.ne).comp ψ h2 using 1
  · rfl
  · rw [δ, sin_arccos]
    ring

lemma abs_deriv_lt (ψ : ℝ) : |d * sin (ψ - φ) / (R * sin (δ R r d φ ψ))| < 1 := by
  have h1 := half_lt (φ := φ) hR hr hd h ψ
  have h2 := (abs_nonneg _).trans_lt h1
  rw [abs_div, abs_of_pos h2, div_lt_one h2]
  exact h1

lemma strictMono_α : StrictMono (α R r d φ) := strictMono_of_deriv_pos fun ψ => by
  have h1 : HasDerivAt (α R r d φ) _ ψ := (hasDerivAt_id ψ).sub (hasDerivAt_δ hR hr hd h ψ)
  rw [h1.deriv]
  linarith [(abs_lt.1 (abs_deriv_lt (φ := φ) hR hr hd h ψ)).2]

lemma strictMono_β : StrictMono (β R r d φ) := strictMono_of_deriv_pos fun ψ => by
  have h1 : HasDerivAt (β R r d φ) _ ψ := (hasDerivAt_id ψ).add (hasDerivAt_δ hR hr hd h ψ)
  rw [h1.deriv]
  linarith [(abs_lt.1 (abs_deriv_lt (φ := φ) hR hr hd h ψ)).1]

lemma surjective_α : Function.Surjective (α R r d φ) := by
  have hc : Continuous (α R r d φ) := continuous_iff_continuousAt.2 fun ψ =>
    ((hasDerivAt_id ψ).sub (hasDerivAt_δ hR hr hd h ψ)).continuousAt
  intro y
  refine mem_range_of_exists_le_of_exists_ge hc ⟨y, ?_⟩ ⟨y + π, ?_⟩
  · have := (δ_mem (φ := φ) hR hr hd h y).1
    unfold α; linarith
  · have := (δ_mem (φ := φ) hR hr hd h (y + π)).2
    unfold α; linarith

omit hr hd h in
/-- Two angles that satisfy the condition for touching give a point `Q ≠ P`. -/
lemma chord_ne (O : ℝ × ℝ) {ψ η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    pt O R (ψ + η) ≠ pt O R (ψ - η) := by
  intro h'
  have h2 := len_pt O hR (ψ + η) (ψ - η)
  rw [h', show (ψ + η - (ψ - η)) / 2 = η by ring] at h2
  have h3 := sin_pos_of_pos_of_lt_pi h0 h1
  rw [abs_of_pos h3] at h2
  have : len (pt O R (ψ - η)) (pt O R (ψ - η)) = 0 := by simp [len]
  rw [this] at h2
  exact (by positivity : 0 < 2 * R * sin η).ne h2

/-- The line `⟨X, e(ψ)⟩ = r + d cos(ψ - φ)` is a tangent of `D` that has `D` on its left. -/
lemma chord_tangent (O : ℝ × ℝ) (ψ : ℝ) :
    Touches (disc (pt O d φ) r) (pt O R (α R r d φ ψ)) (pt O R (β R r d φ ψ)) ∧
    OnLeft (disc (pt O d φ) r) (pt O R (α R r d φ ψ)) (pt O R (β R r d φ ψ)) := by
  have hcos := cos_δ (φ := φ) hR hr hd h ψ
  have h2 := δ_mem (φ := φ) hR hr hd h ψ
  have sδ := mul_pos hR (sin_pos_of_pos_of_lt_pi h2.1 h2.2)
  have hψ := sin_sq_add_cos_sq ψ
  have hc := cos_sub ψ φ
  have hs := sin_sub ψ φ
  have hdc : d * cos φ = d * cos (ψ - φ) * cos ψ + d * sin (ψ - φ) * sin ψ := by
    rw [hc, hs]; linear_combination (-(d * cos φ)) * hψ
  have hds : d * sin φ = d * cos (ψ - φ) * sin ψ - d * sin (ψ - φ) * cos ψ := by
    rw [hc, hs]; linear_combination (-(d * sin φ)) * hψ
  unfold α β
  generalize δ R r d φ ψ = η at *
  constructor
  · -- the point of contact is `M + r e(ψ)`
    refine ⟨pt (pt O d φ) r ψ, Set.ext fun X => ?_⟩
    rw [Set.mem_inter_iff, mem_line, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, rfl⟩, hX⟩
      have hw : (-(R * sin η) + d * sin (ψ - φ) + 2 * u * (R * sin η)) ^ 2 ≤ 0 := by
        simp only [disc, pt, Set.mem_ofPred_eq, cos_add, sin_add, cos_sub ψ η, sin_sub ψ η,
          hdc, hds] at hX
        have e0 : r ^ 2 + (-(R * sin η) + d * sin (ψ - φ) + 2 * u * (R * sin η)) ^ 2 ≤ r ^ 2 := by
          refine le_of_eq_of_le ?_ hX
          have hr' : r = R * cos η - d * cos (ψ - φ) := by linarith
          rw [hr']
          linear_combination (-((R * cos η - d * cos (ψ - φ)) ^ 2
            + (-(R * sin η) + d * sin (ψ - φ) + 2 * u * (R * sin η)) ^ 2)) * hψ
        linarith
      have hw' := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hw (sq_nonneg _))
      simp only [pt, cos_add, sin_add, cos_sub ψ η, sin_sub ψ η, hdc, hds]
      ext
      · simp only; linear_combination cos ψ * hcos - sin ψ * hw'
      · simp only; linear_combination sin ψ * hcos + cos ψ * hw'
    · rintro rfl
      refine ⟨⟨(R * sin η - d * sin (ψ - φ)) / (2 * (R * sin η)), ?_⟩, (pt_mem _ _ _).le⟩
      have hu : (R * sin η - d * sin (ψ - φ)) / (2 * (R * sin η)) * (2 * (R * sin η))
        = R * sin η - d * sin (ψ - φ) := div_mul_cancel₀ _ (by positivity)
      generalize (R * sin η - d * sin (ψ - φ)) / (2 * (R * sin η)) = u at *
      simp only [pt, cos_add, sin_add, cos_sub ψ η, sin_sub ψ η, hdc, hds]
      ext
      · simp only; linear_combination sin ψ * hu - cos ψ * hcos
      · simp only; linear_combination (-cos ψ) * hu - sin ψ * hcos
  · intro X hX
    have hX' : (X.1 - (O.1 + d * cos φ)) ^ 2 + (X.2 - (O.2 + d * sin φ)) ^ 2 ≤ r ^ 2 := hX
    set v := X.1 - (O.1 + d * cos φ) with hv
    set w := X.2 - (O.2 + d * sin φ) with hw
    have h3 : v * cos ψ + w * sin ψ ≤ r := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ hr.le)
      nlinarith [sq_nonneg (v * sin ψ - w * cos ψ)]
    have h4 : cross (pt O R (ψ + η) - pt O R (ψ - η)) (X - pt O R (ψ - η))
        = 2 * (R * sin η) * (r - (v * cos ψ + w * sin ψ)) := by
      have e1 : X.1 = v + O.1 + d * cos φ := by rw [hv]; ring
      have e2 : X.2 = w + O.2 + d * sin φ := by rw [hw]; ring
      simp only [cross, pt, Prod.fst_sub, Prod.snd_sub, e1, e2, cos_add, sin_add, cos_sub ψ η,
        sin_sub ψ η, hdc, hds]
      linear_combination 2 * (R * sin η) * (R * cos η - d * cos (ψ - φ)) * hψ
        + 2 * (R * sin η) * hcos
    rw [h4]
    exact mul_nonneg (by positivity) (by linarith)

/-- Step 1. The tangent map moves all angles forward: a strictly increasing lift `F`. -/
theorem lift (O : ℝ × ℝ) : ∃ F : ℝ → ℝ, StrictMono F ∧ (∀ θ, F (θ + 2 * π) = F θ + 2 * π) ∧
    ∀ θ Q, (Q ∈ circle O R ∧ Q ≠ pt O R θ ∧ Touches (disc (pt O d φ) r) (pt O R θ) Q ∧
      OnLeft (disc (pt O d φ) r) (pt O R θ) Q) ↔ Q = pt O R (F θ) := by
  have mα := strictMono_α (φ := φ) hR hr hd h
  -- `F = β ∘ α⁻¹`
  choose a ha using surjective_α (φ := φ) hR hr hd h
  have aα (ψ : ℝ) : a (α R r d φ ψ) = ψ := mα.injective (ha _)
  have ma : StrictMono a := fun x y hxy => mα.lt_iff_lt.1 (by rwa [ha, ha])
  have per (θ : ℝ) : a (θ + 2 * π) = a θ + 2 * π := by
    refine mα.injective ?_
    have : α R r d φ (a θ + 2 * π) = α R r d φ (a θ) + 2 * π := by rw [α, α, δ_period]; ring
    rw [ha, this, ha]
  have perF (θ : ℝ) : β R r d φ (a (θ + 2 * π)) = β R r d φ (a θ) + 2 * π := by
    rw [per, β, β, δ_period]; ring
  refine ⟨fun θ => β R r d φ (a θ), (strictMono_β hR hr hd h).comp ma, perF, fun θ Q => ⟨?_, ?_⟩⟩
  · rintro ⟨hQ, ne, ht, hl⟩
    obtain ⟨ψ, η, c⟩ := step_one hR hr hd h (pt_mem O R θ) hQ ne.symm ht hl
    have hη : δ R r d φ ψ = η := by
      rw [δ, ← c.touch, mul_div_cancel_left₀ _ hR.ne', arccos_cos c.pos.le c.lt.le]
    obtain ⟨k, hk⟩ := (pt_eq_iff O hR).1 c.left
    have hα : α R r d φ (ψ + 2 * π * k) = θ := by
      rw [hk, α, δ, show ψ + 2 * π * k - φ = ψ - φ + k * (2 * π) by ring, cos_add_int_mul_two_pi,
        ← δ, hη]; ring
    simp only
    rw [c.right, ← hα, aα, pt_eq_iff O hR]
    refine ⟨-k, ?_⟩
    rw [β, δ, show ψ + 2 * π * k - φ = ψ - φ + k * (2 * π) by ring, cos_add_int_mul_two_pi,
      ← δ, hη]
    push_cast; ring
  · rintro rfl
    have h1 := chord_tangent (φ := φ) hR hr hd h O (a θ)
    have h2 := δ_mem (φ := φ) hR hr hd h (a θ)
    have h3 := chord_ne hR O (ψ := a θ) h2.1 h2.2
    rw [ha] at h1
    refine ⟨pt_mem _ _ _, fun h' => h3 ?_, h1⟩
    rw [← ha θ] at h'
    simp only [aα] at h'
    exact h'

end

/-! ### Step 2 -/

/-- The ratio `|P - Q| / (t(P) + t(Q))`. -/
noncomputable def ratio (M : ℝ × ℝ) (r : ℝ) (P Q : ℝ × ℝ) : ℝ := len P Q / (t M r P + t M r Q)

open Polynomial in
/-- Step 2. The ratio takes each value `c > 0` at most four times. -/
theorem at_most_four {O : ℝ × ℝ} {R r d φ : ℝ} (hR : 0 < R)
    (hD : disc (pt O d φ) r ⊆ interior O R) {P : ℝ × ℝ} (hP : P ∈ circle O R) {c : ℝ}
    (hc : 0 < c) :
    {Q | Q ∈ circle O R ∧ Q ≠ P ∧ ratio (pt O d φ) r P Q = c}.Finite ∧
    {Q | Q ∈ circle O R ∧ Q ≠ P ∧ ratio (pt O d φ) r P Q = c}.ncard ≤ 4 := by
  classical
  have tP := t_pos hD hP
  obtain ⟨θ₀, rfl⟩ := exists_pt hR hP
  obtain ⟨T, hT⟩ : ∃ T, T = t (pt O d φ) r (pt O R θ₀) := ⟨_, rfl⟩
  rw [← hT] at tP
  -- the polynomial in `z = cos u + i sin u`
  let E : ℂ := Complex.exp (((θ₀ - φ : ℝ) : ℂ) * Complex.I)
  let E' : ℂ := Complex.exp (-((θ₀ - φ : ℝ) : ℂ) * Complex.I)
  let p : ℂ[X] := C (-(R : ℂ) ^ 2 + c ^ 2 * R * d * E) * X ^ 4 + C (2 * Complex.I * R * c * T) * X ^ 3
    + C (2 * (R : ℂ) ^ 2 + c ^ 2 * T ^ 2 - c ^ 2 * (R ^ 2 + d ^ 2 - r ^ 2)) * X ^ 2
    + C (-(2 * Complex.I * R * c * T)) * X + C (-(R : ℂ) ^ 2 + c ^ 2 * R * d * E')
  have hdeg : p.natDegree ≤ 4 := by simp only [p]; compute_degree
  have hp0 : p ≠ 0 := by
    intro h0
    have h3 : p.coeff 3 = 2 * Complex.I * R * c * T := by
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [h0, coeff_zero] at h3
    have : (2 * Complex.I * R * c * T : ℂ) ≠ 0 := by
      simp [hR.ne', hc.ne', tP.ne', Complex.I_ne_zero]
    exact this h3.symm
  -- `z` determines `Q`
  let g : ℂ → ℝ × ℝ := fun z => pt O R (θ₀ + 2 * z.arg)
  have hsub : {Q | Q ∈ circle O R ∧ Q ≠ pt O R θ₀ ∧ ratio (pt O d φ) r (pt O R θ₀) Q = c}
      ⊆ (p.roots.toFinset.image g : Finset (ℝ × ℝ)) := by
    rintro Q ⟨hQ, ne, hratio⟩
    have tQ := t_pos hD hQ
    obtain ⟨θ, hθ, rfl⟩ := exists_pt_Ico hR θ₀ hQ
    obtain ⟨u, rfl⟩ : ∃ u, θ = θ₀ + 2 * u := ⟨(θ - θ₀) / 2, by ring⟩
    have u0 : 0 < u := by
      refine lt_of_le_of_ne (by linarith [hθ.1]) fun h' => ne ?_
      rw [← h']; simp
    have u1 : u < π := by linarith [hθ.2]
    have su := sin_pos_of_pos_of_lt_pi u0 u1
    -- `2R sin u - c t(P) = c t(Q)`
    have hlen : len (pt O R θ₀) (pt O R (θ₀ + 2 * u)) = 2 * R * sin u := by
      rw [len_pt O hR, show (θ₀ - (θ₀ + 2 * u)) / 2 = -u by ring, sin_neg, abs_neg, abs_of_pos su]
    have h1 : 2 * R * sin u - c * T = c * t (pt O d φ) r (pt O R (θ₀ + 2 * u)) := by
      rw [ratio, hlen, ← hT, div_eq_iff (by positivity)] at hratio
      linarith
    -- the square of `t(Q)`
    have h2 : t (pt O d φ) r (pt O R (θ₀ + 2 * u)) ^ 2
        = R ^ 2 + d ^ 2 - r ^ 2 - 2 * R * d * cos (θ₀ - φ + 2 * u) := by
      rw [t, sq_sqrt (sqrt_pos.1 tQ).le, show θ₀ - φ + 2 * u = θ₀ + 2 * u - φ by ring, cos_sub]
      simp only [pt]
      linear_combination R ^ 2 * sin_sq_add_cos_sq (θ₀ + 2 * u) + d ^ 2 * sin_sq_add_cos_sq φ
    have h3 : 4 * R ^ 2 * sin u ^ 2 - 4 * R * c * T * sin u + c ^ 2 * T ^ 2
        = c ^ 2 * (R ^ 2 + d ^ 2 - r ^ 2 - 2 * R * d * cos (θ₀ - φ + 2 * u)) := by
      rw [← h2]
      linear_combination (2 * R * sin u - c * T + c * t (pt O d φ) r (pt O R (θ₀ + 2 * u))) * h1
    -- now in terms of `z` and `w = z⁻¹`
    obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp ((u : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = Complex.exp (-(u : ℂ) * Complex.I) := ⟨_, rfl⟩
    have hzw : z * w = 1 := by rw [hz, hw, ← Complex.exp_add]; simp
    have hsin : ((sin u : ℝ) : ℂ) = (w - z) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin, hz, hw]
    have hcos : ((cos (θ₀ - φ + 2 * u) : ℝ) : ℂ) = (E * z ^ 2 + E' * w ^ 2) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, hz, hw]
      simp only [E, E', ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 3 <;> push_cast <;> ring
    have h4 := congrArg (fun x : ℝ => (x : ℂ)) h3
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at h4
    rw [hsin, hcos] at h4
    have hroot : p.eval z = 0 := by
      simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have hI := Complex.I_sq
      have hz2 : z ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hzw, one_pow]
      linear_combination z ^ 2 * h4 - R ^ 2 * z ^ 2 * (w - z) ^ 2 * hI
        + (2 * R ^ 2 * z ^ 2 * (-1) + 2 * Complex.I * R * c * T * z) * hzw
        + (R ^ 2 - c ^ 2 * R * d * E') * hz2
    have harg : z.arg = u := by
      rw [hz, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨z, by rw [Multiset.mem_toFinset, mem_roots hp0]; exact hroot, by simp only [g, harg]⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc _ ≤ (p.roots.toFinset.image g : Set (ℝ × ℝ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (p.roots.toFinset.image g).card := Set.ncard_coe_finset _
    _ ≤ p.roots.toFinset.card := Finset.card_image_le
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 4 := hdeg

/-! ### Step 3 -/

lemma add_int {F : ℝ → ℝ} (per : ∀ θ, F (θ + 2 * π) = F θ + 2 * π) (n : ℕ) (θ : ℝ) :
    F^[n] (θ + 2 * π) = F^[n] θ + 2 * π :=
  ((show Function.Semiconj (· + 2 * π) F F from fun θ => (per θ).symm).iterate_right n θ).symm

/-- Step 3. A point that does not return gives infinitely many points with one ratio to `P₀`. -/
theorem step_three {O : ℝ × ℝ} {R r d φ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hD : disc (pt O d φ) r ⊆ interior O R) {T : circle O R → circle O R}
    (hT : IsTangentMap O R (pt O d φ) r T) {F : ℝ → ℝ} (mono : StrictMono F)
    (per : ∀ θ, F (θ + 2 * π) = F θ + 2 * π)
    (hF : ∀ (P : circle O R) θ, (P : ℝ × ℝ) = pt O R θ → (T P : ℝ × ℝ) = pt O R (F θ))
    {n : ℕ} {P₀ : circle O R} (h₀ : T^[n] P₀ = P₀) (P : circle O R) : T^[n] P = P := by
  have iter (m : ℕ) (P : circle O R) (θ : ℝ) (hP : (P : ℝ × ℝ) = pt O R θ) :
      (T^[m] P : ℝ × ℝ) = pt O R (F^[m] θ) := by
    induction m generalizing P θ with
    | zero => exact hP
    | succ m ih => exact ih (T P) _ (hF P θ hP)
  obtain ⟨θ₀, hθ₀⟩ := exists_pt hR P₀.2
  -- `F^n(θ₀) = θ₀ + 2πk`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, F^[n] θ₀ = θ₀ + 2 * π * k := by
    rw [← pt_eq_iff O hR, ← iter n P₀ θ₀ hθ₀, h₀, hθ₀]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun θ => F^[n] θ - 2 * π * k := ⟨_, rfl⟩
  have monoG : StrictMono G := by
    rw [hG]; exact fun x y hxy => sub_lt_sub_right (mono.iterate n hxy) _
  have G0 : G θ₀ = θ₀ := by rw [hG]; simp only [hk]; ring
  have G1 : G (θ₀ + 2 * π) = θ₀ + 2 * π := by rw [hG]; simp only [add_int per, hk]; ring
  have TG (P : circle O R) (θ : ℝ) (hP : (P : ℝ × ℝ) = pt O R θ) :
      (T^[n] P : ℝ × ℝ) = pt O R (G θ) := by
    rw [iter n P θ hP, pt_eq_iff O hR]
    exact ⟨k, by rw [hG]; ring⟩
  obtain ⟨θ, hθ, hP⟩ := exists_pt_Ico hR θ₀ P.2
  -- `G` fixes the angle of `P`
  suffices hfix : G θ = θ from Subtype.ext (by rw [TG P θ hP, hfix, hP])
  rcases hθ.1.eq_or_lt with h' | hlt
  · rw [← h', G0]
  by_contra hne
  -- `G` maps the open interval into itself
  have hI (j : ℕ) : G^[j] θ ∈ Set.Ioo θ₀ (θ₀ + 2 * π) := by
    induction j with
    | zero => exact ⟨hlt, hθ.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [← G0]; exact monoG ih.1, by rw [← G1]; exact monoG ih.2⟩
  -- the orbit is strictly monotone
  have inj : Function.Injective fun j => G^[j] θ := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (monoG.strictAnti_iterate_of_map_lt h').injective
    · exact (monoG.strictMono_iterate_of_lt_map h').injective
  have orbit (j : ℕ) : (((T^[n])^[j] P : circle O R) : ℝ × ℝ) = pt O R (G^[j] θ) := by
    induction j with
    | zero => exact hP
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact TG _ _ ih
  -- `T` keeps the ratio
  have keep (X Y : circle O R) : ratio (pt O d φ) r (T X) (T Y) = ratio (pt O d φ) r X Y :=
    ((tangent_chords hR hr hD).2 X X.2 (T X) (T X).2 Y Y.2 (T Y) (T Y).2
      (fun h' => (hT X).1 (Subtype.ext h'.symm)) (hT X).2.1 (hT X).2.2
      (fun h' => (hT Y).1 (Subtype.ext h'.symm)) (hT Y).2.1 (hT Y).2.2).symm
  have keepn (m : ℕ) (X Y : circle O R) :
      ratio (pt O d φ) r (T^[m] X) (T^[m] Y) = ratio (pt O d φ) r X Y := by
    induction m generalizing X Y with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, keep]
  have hratio (j : ℕ) : ratio (pt O d φ) r P₀ ((T^[n])^[j] P : circle O R)
      = ratio (pt O d φ) r P₀ P := by
    have h1 := keepn (n * j) P₀ P
    rw [Function.iterate_mul, Function.iterate_fixed h₀] at h1
    exact h1
  have h0mem : θ₀ ∈ Set.Ico θ₀ (θ₀ + 2 * π) := ⟨le_rfl, by linarith [two_pi_pos]⟩
  have hneP (j : ℕ) : pt O R (G^[j] θ) ≠ P₀ := by
    rw [hθ₀]
    exact fun h' => (hI j).1.ne' (pt_injOn O hR (Set.Ioo_subset_Ico_self (hI j)) h0mem h')
  have hpos : 0 < ratio (pt O d φ) r P₀ P := by
    refine div_pos (sqrt_pos.2 ?_) (add_pos (t_pos hD P₀.2) (t_pos hD P.2))
    by_contra! h'
    have h1 : (P₀ : ℝ × ℝ) ≠ P := by rw [hP]; exact (hneP 0).symm
    have s1 := sq_nonneg ((P₀ : ℝ × ℝ).1 - (P : ℝ × ℝ).1)
    have s2 := sq_nonneg ((P₀ : ℝ × ℝ).2 - (P : ℝ × ℝ).2)
    exact h1 (Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
      (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))))
  -- infinitely many points with one ratio
  refine Set.infinite_of_injective_forall_mem
    (s := {Q | Q ∈ circle O R ∧ Q ≠ P₀ ∧ ratio (pt O d φ) r P₀ Q = ratio (pt O d φ) r P₀ P})
    (f := fun j => pt O R (G^[j] θ)) (fun i j hij => ?_)
    (fun j => ⟨pt_mem _ _ _, hneP j, ?_⟩) (at_most_four hR hD P₀.2 hpos).1
  · exact inj (pt_injOn O hR (Set.Ioo_subset_Ico_self (hI i)) (Set.Ioo_subset_Ico_self (hI j)) hij)
  · rw [← orbit j]; exact hratio j

/-- geo.conics.poncelet-circles.proof: the tangent map `T` exists and is unique, and if `T^n` fixes
one point of `S`, it fixes all points of `S`. -/
theorem poncelet_circles {O M : ℝ × ℝ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hD : disc M r ⊆ interior O R) :
    (∃! T, IsTangentMap O R M r T) ∧
    ∀ T, IsTangentMap O R M r T → ∀ n : ℕ, 1 ≤ n → ∀ P₀, T^[n] P₀ = P₀ → ∀ P, T^[n] P = P := by
  obtain ⟨d, φ, hd, rfl⟩ := exists_polar O M
  obtain ⟨F, mono, per, hF⟩ := lift (φ := φ) hR hr hd (radii hR hD) O
  have next (T : circle O R → circle O R) (hT : IsTangentMap O R (pt O d φ) r T)
      (P : circle O R) (θ : ℝ) (hP : (P : ℝ × ℝ) = pt O R θ) : (T P : ℝ × ℝ) = pt O R (F θ) := by
    have h1 := hT P
    rw [hP] at h1
    exact (hF θ _).1 ⟨(T P).2, fun h' => h1.1 (Subtype.ext (h'.trans hP.symm)), h1.2⟩
  constructor
  · choose θ hθ using fun P : circle O R => exists_pt hR P.2
    have hex : IsTangentMap O R (pt O d φ) r fun P => ⟨pt O R (F (θ P)), pt_mem _ _ _⟩ := by
      intro P
      have h1 := (hF (θ P) _).2 rfl
      rw [← hθ P] at h1
      exact ⟨fun h' => h1.2.1 (congrArg Subtype.val h'), h1.2.2⟩
    exact ⟨_, hex, fun T hT => funext fun P => Subtype.ext (next T hT P _ (hθ P))⟩
  · intro T hT n _ P₀ h₀ P
    exact step_three hR hr hD hT mono per (next T hT) h₀ P

end Arche.Lessons.Conics.PonceletCircles
