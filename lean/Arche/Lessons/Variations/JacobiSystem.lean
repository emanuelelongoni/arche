import Mathlib
import Arche.Lessons.Contractions.Gronwall
import Arche.Lessons.Mechanics.LinearEquation
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.JacobiSystem

/-! The equation (P u')' = R u on [a,b], for the certificate of ana.variations.jacobi.proof:
solutions exist on the whole interval, and neighbouring starting values give neighbouring
solutions. -/

variable {a b : ℝ} {P R u du w dw : ℝ → ℝ}

/-- `u` solves (P u')' = R u on [a,b], and `du` is its derivative. -/
def Solves (P R : ℝ → ℝ) (a b : ℝ) (u du : ℝ → ℝ) : Prop := ∀ t ∈ Icc a b,
  HasDerivWithinAt u (du t) (Icc a b) t ∧
  HasDerivWithinAt (fun s => P s * du s) (R t * u t) (Icc a b) t

lemma Solves.cu (h : Solves P R a b u du) : ContinuousOn u (Icc a b) :=
  fun t ht => (h t ht).1.continuousWithinAt

lemma Solves.cdu (cP : ContinuousOn P (Icc a b)) (pos : ∀ t ∈ Icc a b, 0 < P t)
    (h : Solves P R a b u du) : ContinuousOn du (Icc a b) := by
  have c : ContinuousOn (fun s => P s * du s) (Icc a b) :=
    fun t ht => (h t ht).2.continuousWithinAt
  exact (c.div cP fun t ht => (pos t ht).ne').congr fun t ht =>
    (mul_div_cancel_left₀ (du t) (pos t ht).ne').symm

/-! ### The equation as a linear system for (u, P u') -/

def field (P R : ℝ → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (p.2.2 / P p.1, R p.1 * p.2.1)

lemma lipschitz (cP : ContinuousOn P (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < P t) : ∃ L : ℝ, ∀ s ∈ Icc a b, ∀ p ∈ (univ : Set (ℝ × ℝ)),
      ∀ q ∈ (univ : Set (ℝ × ℝ)), ‖field P R (s, p) - field P R (s, q)‖ ≤ L * ‖p - q‖ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cP.inv₀ fun t ht => (pos t ht).ne')
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn cR
  refine ⟨max C D, fun s hs p _ q _ => ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · change ‖p.2 / P s - q.2 / P s‖ ≤ _
    rw [← sub_div, div_eq_inv_mul, norm_mul]
    exact mul_le_mul ((hC s hs).trans (le_max_left _ _)) (norm_snd_le (p - q)) (norm_nonneg _)
      ((norm_nonneg _).trans ((hC s hs).trans (le_max_left _ _)))
  · change ‖R s * p.1 - R s * q.1‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul ((hD s hs).trans (le_max_right _ _)) (norm_fst_le (p - q)) (norm_nonneg _)
      ((norm_nonneg _).trans ((hD s hs).trans (le_max_right _ _)))

lemma Solves.system (pos : ∀ t ∈ Icc a b, 0 < P t) (h : Solves P R a b u du) (s : ℝ)
    (hs : s ∈ Icc a b) : HasDerivWithinAt (fun s => (u s, P s * du s))
      (field P R (s, (u s, P s * du s))) (Icc a b) s := by
  have e : field P R (s, (u s, P s * du s)) = (du s, R s * u s) := by
    simp only [field, mul_div_cancel_left₀ _ (pos s hs).ne']
  rw [e]
  exact (h s hs).1.prodMk (h s hs).2

lemma continuousField (cP : ContinuousOn P (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < P t) : ContinuousOn (field P R) (Icc a b ×ˢ univ) := by
  have c1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => P p.1) (Icc a b ×ˢ univ) :=
    cP.comp continuousOn_fst fun p hp => hp.1
  have c2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => R p.1) (Icc a b ×ˢ univ) :=
    cR.comp continuousOn_fst fun p hp => hp.1
  have c3 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc a b ×ˢ univ) := by fun_prop
  have c4 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc a b ×ˢ univ) := by fun_prop
  exact (c3.div c1 fun p hp => (pos p.1 hp.1).ne').prodMk (c2.mul c4)

/-- Grönwall: neighbouring starting values give neighbouring solutions. -/
lemma close (cP : ContinuousOn P (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < P t) : ∃ L : ℝ, ∀ u du w dw : ℝ → ℝ,
      Solves P R a b u du → Solves P R a b w dw → ∀ t ∈ Icc a b,
      ‖(w t - u t, P t * dw t - P t * du t)‖ ≤
        ‖(w a - u a, P a * dw a - P a * du a)‖ * Real.exp (L * (t - a)) := by
  obtain ⟨L, lip⟩ := lipschitz cP cR pos
  refine ⟨L, fun u du w dw hu hw t ht => ?_⟩
  exact Contractions.Gronwall.dependence (D := univ) (F := field P R)
    (x := fun s => (w s, P s * dw s)) (y := fun s => (u s, P s * du s))
    (continuousField cP cR pos) lip (mapsTo_univ _ _) (mapsTo_univ _ _)
    (hw.system pos) (hu.system pos) ht

lemma evaluate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℝ → E →L[ℝ] E}
    {N : E →L[ℝ] E} {t : ℝ} (v : E) (d : HasDerivWithinAt M N (Icc 0 (b - a)) (t - a)) :
    HasDerivWithinAt (fun t => M (t - a) v) (N v) (Icc a b) t := by
  have m : MapsTo (fun t => t - a) (Icc a b) (Icc 0 (b - a)) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have k : HasDerivWithinAt (fun t => t - a) 1 (Icc a b) t :=
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
  have h := HasDerivWithinAt.scomp (h := fun t => t - a) t d k m
  rw [one_smul] at h
  exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The solution with given starting values exists on the whole interval. -/
lemma exists_solution (ab : a ≤ b) (cP : ContinuousOn P (Icc a b))
    (cR : ContinuousOn R (Icc a b)) (pos : ∀ t ∈ Icc a b, 0 < P t) (α β : ℝ) :
    ∃ u du, Solves P R a b u du ∧ u a = α ∧ du a = β := by
  let B₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let B₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let A := fun s => (P (a + s))⁻¹ • B₁ + R (a + s) • B₂
  have sub : MapsTo (fun s => a + s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have c : ContinuousOn (fun s : ℝ => a + s) (Icc 0 (b - a)) := by fun_prop
  have c1 : ContinuousOn (fun s => (P (a + s))⁻¹) (Icc 0 (b - a)) :=
    (cP.comp c sub).inv₀ fun s hs => (pos _ (sub hs)).ne'
  have c2 : ContinuousOn (fun s => R (a + s)) (Icc 0 (b - a)) := cR.comp c sub
  have cA : ContinuousOn A (Icc 0 (b - a)) :=
    (c1.smul (continuousOn_const (c := B₁))).add (c2.smul (continuousOn_const (c := B₂)))
  obtain ⟨M, M0, dM⟩ := Mechanics.LinearEquation.exists_linear (sub_nonneg.mpr ab) cA
  let p := fun t => M (t - a) (α, P a * β)
  have dp (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt p ((P t)⁻¹ * (p t).2, R t * (p t).1) (Icc a b) t := by
    have m : t - a ∈ Icc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (evaluate (α, P a * β) (dM (t - a) m)).congr_deriv ?_
    simp [A, B₁, B₂, p]
  refine ⟨fun t => (p t).1, fun t => (P t)⁻¹ * (p t).2, fun t ht => ?_, by simp [p, M0], ?_⟩
  · have d1 : HasDerivWithinAt (fun t => (p t).1) ((P t)⁻¹ * (p t).2) (Icc a b) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (dp t ht)
    have d2 : HasDerivWithinAt (fun t => (p t).2) (R t * (p t).1) (Icc a b) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (dp t ht)
    refine ⟨d1, d2.congr ?_ ?_⟩
    · intro s hs
      exact mul_inv_cancel_left₀ (pos s hs).ne' _
    · exact mul_inv_cancel_left₀ (pos t ht).ne' _
  · simp [p, M0, (pos a (left_mem_Icc.mpr ab)).ne']

end Arche.Lessons.Variations.JacobiSystem
