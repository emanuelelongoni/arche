import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Step 1 of grp.reflections.tits-cone.proof: the geometric representation of a Coxeter group. -/
namespace Arche.Lessons.Buildings.Geometric
open Real

variable {S W V : Type*} [Group W] {M : CoxeterMatrix S} [AddCommGroup V] [Module ℝ V]
  (α : Module.Basis S ℝ V)

/-- The values `β(α_s, α_t)`. In a Coxeter matrix the entry `0` stands for `∞`. -/
noncomputable def val (M : CoxeterMatrix S) (s t : S) : ℝ :=
  if M s t = 0 then -1 else -cos (π / M s t)

variable (M) in
/-- The bilinear form `β`. -/
noncomputable def β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := α.constr ℝ fun s => α.constr ℝ fun t => val M s t

@[simp] lemma β_basis (s t : S) : β M α (α s) (α t) = val M s t := by simp [β]
lemma val_symm (s t : S) : val M s t = val M t s := by rw [val, val, M.symmetric]
lemma β_symm (v w : V) : β M α v w = β M α w v := by
  have : β M α = (β M α).flip := α.ext fun s => α.ext fun t => by simp [val_symm]
  exact LinearMap.congr_fun₂ this v w
@[simp] lemma val_self (s : S) : val M s s = 1 := by simp [val]

variable (M) in
/-- `σ_s(v) = v - 2β(v, α_s)α_s` as a linear map. -/
noncomputable def refl₀ (s : S) : V →ₗ[ℝ] V :=
  LinearMap.id - (2 : ℝ) • ((β M α).flip (α s)).smulRight (α s)
lemma refl₀_apply (s : S) (v : V) : refl₀ M α s v = v - (2 * β M α v (α s)) • α s := by
  simp [refl₀, smul_smul]
lemma refl₀_sq (s : S) : Function.Involutive (refl₀ M α s) := by
  intro v
  simp only [refl₀_apply, map_sub, map_smul, β_basis, val_self]
  module

variable (M) in
/-- `σ_s` as an element of `GL(V)`. -/
noncomputable def refl (s : S) : V ≃ₗ[ℝ] V := LinearEquiv.ofInvolutive _ (refl₀_sq (M := M) α s)
lemma refl_apply (s : S) (v : V) : refl M α s v = v - (2 * β M α v (α s)) • α s :=
  refl₀_apply α s v
lemma refl_self (s : S) : refl M α s (α s) = -α s := by
  rw [refl_apply, β_basis, val_self]; module
lemma refl_sq (s : S) : refl M α s * refl M α s = 1 :=
  LinearEquiv.ext fun v => refl₀_sq α s v

/-- `σ_s` preserves `β`. -/
lemma refl_β (s : S) (v w : V) : β M α (refl M α s v) (refl M α s w) = β M α v w := by
  simp only [refl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, β_basis,
    val_self, smul_eq_mul, β_symm α (α s) w]
  ring

section plane
variable {s t : S} (hm : M s t ≠ 0) (hst : s ≠ t)

/-- The angle `π/m`. -/
noncomputable def φ (M : CoxeterMatrix S) (s t : S) : ℝ := π / M s t

include hm hst in
lemma two_le : 2 ≤ M s t := by
  have := M.off_diagonal s t hst; omega

include hm hst in
lemma sin_pos' : 0 < sin (φ M s t) := by
  have h : (2 : ℝ) ≤ M s t := by exact_mod_cast two_le hm hst
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos pi_pos (by linarith)
  · exact div_lt_self pi_pos (by linarith)

/-- The unit vector of the plane `P` with the direction `θ`, if `α_s` has the direction `0` and `α_t`
the direction `π - π/m`. -/
noncomputable def dir (M : CoxeterMatrix S) (s t : S) (θ : ℝ) : V :=
  (sin (θ + φ M s t) / sin (φ M s t)) • α s + (sin θ / sin (φ M s t)) • α t

include hm hst in
lemma dir_zero : dir α M s t 0 = α s := by
  simp [dir, (sin_pos' hm hst).ne']
include hm hst in
lemma dir_end : dir α M s t (π - φ M s t) = α t := by
  simp [dir, (sin_pos' hm hst).ne', sin_pi_sub]

include hm hst in
/-- `σ_s` sends the direction `θ` to `π - θ`. -/
lemma refl_dir_s (θ : ℝ) : refl M α s (dir α M s t θ) = dir α M s t (π - θ) := by
  have h := (sin_pos' hm hst).ne'
  have hv : val M t s = -cos (φ M s t) := by rw [val_symm, val, ite_eq_right hm]; rfl
  have e1 : sin (π - θ + φ M s t) = sin (θ - φ M s t) := by rw [← sin_pi_sub]; congr 1; ring
  rw [refl_apply]
  simp only [dir, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, β_basis,
    val_self, smul_eq_mul, hv, e1, sin_pi_sub]
  match_scalars
  · field_simp
    rw [sin_add, sin_sub]; ring
  · ring

include hm hst in
/-- `σ_t` sends the direction `θ` to `π - 2π/m - θ`. -/
lemma refl_dir_t (θ : ℝ) :
    refl M α t (dir α M s t θ) = dir α M s t (π - 2 * φ M s t - θ) := by
  have h := (sin_pos' hm hst).ne'
  have hv : val M s t = -cos (φ M s t) := by rw [val, ite_eq_right hm]; rfl
  have e1 : sin (π - 2 * φ M s t - θ + φ M s t) = sin (θ + φ M s t) := by
    rw [← sin_pi_sub]; congr 1; ring
  have e2 : sin (π - 2 * φ M s t - θ) = sin (θ + φ M s t + φ M s t) := by
    rw [← sin_pi_sub]; congr 1; ring
  rw [refl_apply]
  simp only [dir, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, β_basis,
    val_self, smul_eq_mul, hv, e1, e2]
  match_scalars
  · ring
  · field_simp
    rw [sin_add (θ + φ M s t), cos_add, sin_add]
    linear_combination sin θ * sin_sq_add_cos_sq (φ M s t)

include hm hst in
/-- `σ_sσ_t` is a rotation of `P` by `2π/m`. -/
lemma rotation (k : ℕ) (θ : ℝ) : ((refl M α s * refl M α t) ^ k) (dir α M s t θ) =
    dir α M s t (θ + k * (2 * φ M s t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, refl_dir_t α hm hst,
      refl_dir_s α hm hst]
    congr 1; push_cast; ring

include hm hst in
/-- `(σ_sσ_t)^m = 1`. -/
lemma braid : (refl M α s * refl M α t) ^ M s t = 1 := by
  have h := sin_pos' hm hst
  have full (θ : ℝ) : ((refl M α s * refl M α t) ^ M s t) (dir α M s t θ) = dir α M s t θ := by
    have e : (M s t : ℝ) * (2 * φ M s t) = 2 * π := by
      have : (M s t : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [φ]; field_simp
    rw [rotation α hm hst, e]
    simp only [dir, add_right_comm θ (2 * π), sin_add_two_pi]
  have fs := full 0
  have ft := full (π - φ M s t)
  rw [dir_zero α hm hst] at fs
  rw [dir_end α hm hst] at ft
  -- on the orthogonal complement of `P` both maps are the identity
  have orth (v : V) (h1 : β M α v (α s) = 0) (h2 : β M α v (α t) = 0) (k : ℕ) :
      ((refl M α s * refl M α t) ^ k) v = v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, refl_apply α t, h2]
      simp [refl_apply, h1]
  -- `V` is the sum of `P` and its orthogonal complement
  ext v
  have hv : val M s t = -cos (φ M s t) := by rw [val, ite_eq_right hm]; rfl
  have hv' : val M t s = -cos (φ M s t) := by rw [val_symm, hv]
  let a := β M α v (α s)
  let b := β M α v (α t)
  let c := cos (φ M s t)
  let d := sin (φ M s t)
  have hcd : d ^ 2 = 1 - c ^ 2 := sin_sq _
  have hd : d ^ 2 ≠ 0 := pow_ne_zero 2 h.ne'
  let p : V := ((a + c * b) / d ^ 2) • α s + ((b + c * a) / d ^ 2) • α t
  have h1 : β M α (v - p) (α s) = 0 := by
    simp only [p, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, β_basis, val_self, smul_eq_mul, hv']
    change a - ((a + c * b) / d ^ 2 * 1 + (b + c * a) / d ^ 2 * -c) = 0
    have : a - ((a + c * b) / d ^ 2 * 1 + (b + c * a) / d ^ 2 * -c) =
        a - a * (1 - c ^ 2) / d ^ 2 := by ring
    rw [this, ← hcd, mul_div_cancel_right₀ _ hd, sub_self]
  have h2 : β M α (v - p) (α t) = 0 := by
    simp only [p, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, β_basis, val_self, smul_eq_mul, hv]
    change b - ((a + c * b) / d ^ 2 * -c + (b + c * a) / d ^ 2 * 1) = 0
    have : b - ((a + c * b) / d ^ 2 * -c + (b + c * a) / d ^ 2 * 1) =
        b - b * (1 - c ^ 2) / d ^ 2 := by ring
    rw [this, ← hcd, mul_div_cancel_right₀ _ hd, sub_self]
  have e : v = (v - p) + p := by abel
  rw [e, map_add, orth _ h1 h2]
  simp only [p, map_add, map_smul, fs, ft]
  rfl
end plane

/-- Step 1. The defining relations of `W` hold for the `σ_s`. -/
lemma liftable : M.IsLiftable (refl M α) := by
  intro s t
  by_cases hst : s = t
  · subst hst; rw [M.diagonal, pow_one, refl_sq]
  by_cases hm : M s t = 0
  · rw [hm, pow_zero]
  · exact braid α hm hst

variable (cs : CoxeterSystem M W)
/-- The geometric representation. -/
noncomputable def σ : W →* (V ≃ₗ[ℝ] V) := cs.lift ⟨refl M α, liftable α⟩
@[simp] lemma σ_simple (s : S) : σ α cs (cs.simple s) = refl M α s :=
  cs.lift_apply_simple (liftable α) s

/-- Step 1. There is exactly one homomorphism with these values. -/
theorem unique (τ : W →* (V ≃ₗ[ℝ] V)) (h : ∀ s, τ (cs.simple s) = refl M α s) : τ = σ α cs :=
  cs.ext_simple fun s => by rw [h, σ_simple]

lemma σ_β (w : W) (v v' : V) : β M α (σ α cs w v) (σ α cs w v') = β M α v v' := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih => simp [refl_β, ih]

lemma σ_mul (w w' : W) (v : V) : σ α cs (w * w') v = σ α cs w (σ α cs w' v) := by
  rw [map_mul]; rfl

/-- Different `s` give different elements of `W`, because `σ_s ≠ σ_t`. -/
theorem simple_injective {M : CoxeterMatrix S} (cs : CoxeterSystem M W) :
    Function.Injective cs.simple := by
  intro s t h
  by_contra hst
  let α : Module.Basis S ℝ (S →₀ ℝ) := .ofRepr (.refl ℝ _)
  have h1 := congrArg (fun w => α.repr (σ α cs w (α s)) s) h
  have : t ≠ s := Ne.symm hst
  simp only [σ_simple, refl_self] at h1
  simp [refl_apply, this] at h1
  linarith

end Arche.Lessons.Buildings.Geometric
