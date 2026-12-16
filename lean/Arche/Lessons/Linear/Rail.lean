import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Roman I 5–6. The printed bracket ⟨x, y⟩ is `inner K y x`. -/

noncomputable section
namespace Arche.Rail

theorem floorCost (t : ℝ) :
    (5 - 2*t)^2 + (-t)^2 = 5 + 5*(t-2)^2 ∧
    (t ≠ 2 → 5 < (5 - 2*t)^2 + (-t)^2) := by
  have price : (5 - 2*t)^2 + (-t)^2 = 5 + 5*(t-2)^2 := by ring
  refine ⟨price, fun h => ?_⟩
  rw [price]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

theorem coefficient (x u : E) (hu : u ≠ 0) (a : K) :
    inner K u (x - a • u) = 0 ↔ a = inner K u x / inner K u u := by
  have safe : inner K u u ≠ 0 := inner_self_ne_zero.mpr hu
  rw [inner_sub_right, inner_smul_right, sub_eq_zero, eq_div_iff safe, eq_comm]

theorem probes (r u : E) :
    inner K u r = 0 ↔ ∀ t : K, inner K (t • u) r = 0 := by
  constructor
  · intro h t
    rw [inner_smul_left, h, mul_zero]
  · intro h
    simpa using h 1

variable (K)

def project (u : E) : E →ₗ[K] E where
  toFun x := (inner K u x / inner K u u) • u
  map_add' x y := by rw [inner_add_right, add_div, add_smul]
  map_smul' t x := by
    change (inner K u (t • x) / inner K u u) • u = t • ((inner K u x / inner K u u) • u)
    rw [inner_smul_right, mul_div_assoc, smul_smul]

theorem residual (x u : E) (hu : u ≠ 0) :
    inner K u (x - project K u x) = 0 :=
  (coefficient x u hu (inner K u x / inner K u u)).mpr rfl

theorem penalty (x u : E) (hu : u ≠ 0) (t : K) :
    ‖x - t • u‖ ^ 2 = ‖x - project K u x‖ ^ 2 + ‖project K u x - t • u‖ ^ 2 := by
  have along : project K u x - t • u = (inner K u x / inner K u u - t) • u :=
    (sub_smul _ _ _).symm
  have rightAngle : inner K (project K u x - t • u) (x - project K u x) = 0 := by
    rw [along]
    exact (probes _ _).mp (residual K x u hu) _
  have legs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    _ _ (inner_eq_zero_symm.mp rightAngle)
  simpa only [sub_add_sub_cancel, sq] using legs

theorem strict (x u : E) (hu : u ≠ 0) (t : K) (h : t • u ≠ project K u x) :
    ‖x - project K u x‖ < ‖x - t • u‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [penalty K x u hu t]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)))

theorem closest (x u : E) (hu : u ≠ 0) (q : E) (hq : ∃ t : K, q = t • u) :
    ‖x - q‖ ^ 2 = ‖x - project K u x‖ ^ 2 + ‖project K u x - q‖ ^ 2 ∧
    (q ≠ project K u x → ‖x - project K u x‖ < ‖x - q‖) ∧
    ((∀ t : K, ‖x - q‖ ≤ ‖x - t • u‖) ↔ inner K u (x - q) = 0) := by
  obtain ⟨t, rfl⟩ := hq
  refine ⟨penalty K x u hu t, strict K x u hu t, ?_⟩
  constructor
  · intro best
    have same : t • u = project K u x := by
      by_contra h
      exact (strict K x u hu t h).not_ge (best (inner K u x / inner K u u))
    rw [same]
    exact residual K x u hu
  · intro h s
    have same : t • u = project K u x := by rw [(coefficient x u hu t).mp h]; rfl
    rw [same]
    by_cases hs : s • u = project K u x
    · rw [hs]
    · exact (strict K x u hu s hs).le

/-- The two vanishing terms in exercise 6.14, for every such projection. -/
theorem adjoint (P : E →ₗ[K] E) (S : Submodule K E)
    (lands : ∀ x, P x ∈ S) (perp : ∀ x, ∀ s ∈ S, inner K s (x - P x) = 0)
    (x y : E) :
    inner K y (P x) = inner K (P y) (P x) ∧
    inner K (P y) (P x) = inner K (P y) x ∧
    inner K y (P x) = inner K (P y) x := by
  have left := inner_eq_zero_symm.mp (perp y (P x) (lands x))
  rw [inner_sub_left, sub_eq_zero] at left
  have right := perp x (P y) (lands y)
  rw [inner_sub_right, sub_eq_zero] at right
  exact ⟨left, right.symm, left.trans right.symm⟩

/-- Archē return after 6.14. Project an output, then move one P across. -/
theorem twice (P : E →ₗ[K] E) (S : Submodule K E)
    (lands : ∀ x, P x ∈ S) (perp : ∀ x, ∀ s ∈ S, inner K s (x - P x) = 0)
    (x y : E) :
    P (P x) = P x ∧ inner K (P y) (P x) = inner K y (P (P x)) ∧
    inner K y (P (P x)) = inner K y (P x) := by
  have inside : P x - P (P x) ∈ S := S.sub_mem (lands x) (lands (P x))
  have self := perp (P x) _ inside
  have fixed : P (P x) = P x := (sub_eq_zero.mp (inner_self_eq_zero.mp self)).symm
  exact ⟨fixed, (adjoint K P S lands perp (P x) y).2.2.symm, congrArg (inner K y) fixed⟩

theorem slide (x y u : E) (hu : u ≠ 0) :
    inner K y (project K u x) = inner K (project K u y) x := by
  have lands : ∀ z, project K u z ∈ K ∙ u := fun z =>
    Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have perp : ∀ z, ∀ s ∈ K ∙ u, inner K s (z - project K u z) = 0 := by
    intro z s hs
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact (probes _ _).mp (residual K z u hu) t
  exact (adjoint K _ _ lands perp x y).2.2

theorem slots (x r u : E) (a : K) :
    inner K (a • u) r = starRingEnd K a * inner K u r ∧
    inner K u (a • x) = a * inner K u x := by
  refine ⟨?_, inner_smul_right _ _ _⟩
  calc
    _ = starRingEnd K (inner K r (a • u)) := (inner_conj_symm _ _).symm
    _ = _ := by rw [inner_smul_right, map_mul, inner_conj_symm]

theorem realSlot (a : ℝ) (x y : E) [InnerProductSpace ℝ E] :
    inner ℝ (a • x) y = a * inner ℝ x y :=
  real_inner_smul_left _ _ _

theorem uniquePoint (x u : E) (hu : u ≠ 0) :
    (∀ t : K, inner K (t • u) (x - project K u x) = 0) ∧
    ∀ q : E, (∃ t : K, q = t • u) →
      ((∀ t : K, ‖x - q‖ ≤ ‖x - t • u‖) ↔ q = project K u x) := by
  refine ⟨(probes _ _).mp (residual K x u hu), fun q hq => ?_⟩
  rw [(closest K x u hu q hq).2.2]
  constructor
  · obtain ⟨t, rfl⟩ := hq
    intro h
    rw [(coefficient x u hu t).mp h]
    rfl
  · intro h
    rw [h]
    exact residual K x u hu

open Complex (I)

theorem hook :
  project ℝ !₂[(2 : ℝ), 1] !₂[(5 : ℝ), 0] = !₂[4, 2] ∧
  !₂[(5 : ℝ), 0] - !₂[(4 : ℝ), 2] = !₂[1, -2] ∧
  inner ℝ !₂[(2 : ℝ), 1] !₂[1, -2] = 0 ∧
  ‖!₂[(1 : ℝ), -2]‖ ^ 2 = 5 ∧
  ∀ q : EuclideanSpace ℝ (Fin 2), (∃ t : ℝ, q = t • !₂[(2 : ℝ), 1]) →
    q ≠ !₂[4, 2] → ‖!₂[(5 : ℝ), 0] - !₂[(4 : ℝ), 2]‖ < ‖!₂[(5 : ℝ), 0] - q‖ := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[5, 0]
  have hu : u ≠ 0 := by
    intro h
    simpa [u] using congrArg (fun z => z 0) h
  have huu : inner ℝ u u = 5 := by
    rw [PiLp.inner_apply]
    norm_num [u, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have hux : inner ℝ u x = 10 := by
    norm_num [u, x, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have hp : project ℝ u x = !₂[4, 2] := by
    change (inner ℝ u x / inner ℝ u u) • u = _
    rw [hux, huu]
    ext i
    fin_cases i <;> norm_num [u]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num
  · norm_num [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  · norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  · intro q hq
    rw [← hp]
    exact (closest ℝ x u hu q hq).2.1

theorem phase :
  project ℂ !₂[1, I] !₂[(0 : ℂ), 2] = !₂[-I, 1] ∧
  inner ℂ !₂[1, I] (!₂[(0 : ℂ), 2] - I • !₂[1, I]) = -4 * I ∧
  inner ℂ !₂[1, I] (!₂[(0 : ℂ), 2] - I • !₂[1, I]) ≠ 0 ∧
  ∀ q : EuclideanSpace ℂ (Fin 2), (∃ t : ℂ, q = t • !₂[1, I]) →
    q ≠ !₂[-I, 1] → ‖!₂[(0 : ℂ), 2] - !₂[-I, 1]‖ < ‖!₂[(0 : ℂ), 2] - q‖ := by
  let u : EuclideanSpace ℂ (Fin 2) := !₂[1, I]
  let x : EuclideanSpace ℂ (Fin 2) := !₂[0, 2]
  have hu : u ≠ 0 := by
    intro h
    simpa [u] using congrArg (fun z => z 0) h
  have huu : inner ℂ u u = 2 := by
    rw [PiLp.inner_apply]
    norm_num [u, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have hux : inner ℂ u x = -2 * I := by
    norm_num [u, x, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  have ha : inner ℂ u x / inner ℂ u u = -I := by rw [hux, huu]; ring
  have hp : project ℂ u x = !₂[-I, 1] := by
    change (inner ℂ u x / inner ℂ u u) • u = _
    rw [ha]
    ext i
    fin_cases i <;> norm_num [u]
  have miss : inner ℂ u (x - I • u) = -4 * I := by
    rw [inner_sub_right, inner_smul_right, hux, huu]
    ring
  refine ⟨hp, miss, ?_, ?_⟩
  · rw [miss]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · intro q hq
    rw [← hp]
    exact (closest ℂ x u hu q hq).2.1

theorem swapped :
    inner ℂ !₂[(0 : ℂ), 2] !₂[1, I] / inner ℂ !₂[1, I] !₂[1, I] = I := by
  have two : inner ℂ !₂[1, I] !₂[1, I] = 2 := by
    rw [PiLp.inner_apply]
    norm_num [RCLike.inner_apply, Fin.sum_univ_two]
  rw [two]
  norm_num [map_ofNat, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]

/-- Change the measurement, keeping the very same rail. -/
def meter (v : ℝ × ℝ) : ℝ := v.1 - 2 * v.2
def B (v w : ℝ × ℝ) : ℝ := meter v * meter w
def railPoint (t : ℝ) : ℝ × ℝ := (2*t, t)
def price (t : ℝ) : ℝ := B ((5, 0) - railPoint t) ((5, 0) - railPoint t)

theorem form (v w z : ℝ × ℝ) (a : ℝ) :
    B v w = B w v ∧ B (a • v + z) w = a * B v w + B z w ∧
    B w (a • v + z) = a * B w v + B w z ∧ 0 ≤ B v v := by
  have linear : meter (a • v + z) = a * meter v + meter z := by
    simp [meter]
    ring
  refine ⟨mul_comm _ _, ?_, ?_, mul_self_nonneg _⟩ <;> unfold B <;> rw [linear] <;> ring

theorem hidden (t : ℝ) : meter (railPoint t) = 0 ∧ price t = 25 := by
  have hit : meter ((5, 0) - railPoint t) = 5 := by
    simp [meter, railPoint]
  exact ⟨sub_self _, by norm_num [price, B, hit]⟩

theorem blind :
    railPoint 1 ≠ (0 : ℝ × ℝ) ∧ (∀ v, B v (railPoint 1) = 0) ∧
    (∀ t s, B ((5, 0) - railPoint t) (railPoint s) = 0 ∧ price t = 25 ∧ price t ≤ price s) ∧
    railPoint 0 ≠ railPoint 1 ∧ price 0 = price 1 := by
  refine ⟨by norm_num [railPoint], fun v => ?_, fun t s => ?_, by norm_num [railPoint], ?_⟩
  · rw [B, (hidden 1).1, mul_zero]
  · rw [B, (hidden s).1, mul_zero, (hidden t).2, (hidden s).2]
    exact ⟨rfl, rfl, le_rfl⟩
  · rw [(hidden 0).2, (hidden 1).2]

end Arche.Rail
end
