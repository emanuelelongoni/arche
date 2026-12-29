import Arche.Lessons.Astra.GrpCrystalPatterns4.Splits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Matrices

open Arche.Lessons.Crystals Bieberbach PlaneGroups
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared
open Matrix
open scoped BigOperators

abbrev GLZ := GeneralLinearGroup (Fin 2) ℤ
abbrev V := Fin 2 → ℝ
abbrev ZV := Fin 2 → ℤ

def intAction : GLZ ≃* (ZV ≃ₗ[ℤ] ZV) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ ZV)

def realAction : GLZ →* (V ≃ₗ[ℝ] V) :=
  (GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V)).toMonoidHom.comp
    (GeneralLinearGroup.map (Int.castRingHom ℝ))

def integral (v : ZV) : V := fun i => v i

theorem integral_injective : Function.Injective integral := by
  intro u v h
  funext i
  have he : (u i : ℝ) = (v i : ℝ) := congrFun h i
  exact_mod_cast he

theorem action_integral (g : GLZ) (v : ZV) :
    realAction g (integral v) = integral (intAction g v) := by
  funext i
  change (((GeneralLinearGroup.map (Int.castRingHom ℝ) g).val) *ᵥ integral v) i =
    (((g.val *ᵥ v) i : ℤ) : ℝ)
  simp [mulVec, dotProduct, integral, GeneralLinearGroup.map, RingHom.mapMatrix_apply]

theorem realAction_injective : Function.Injective realAction := by
  intro g h he
  apply intAction.injective
  ext1 v
  apply integral_injective
  rw [← action_integral, ← action_integral, he]

def dotForm (x y : V) : ℝ := x 0 * y 0 + x 1 * y 1

def averaged (G : Subgroup GLZ) [Fintype G] (x y : V) : ℝ :=
  ∑ g : G, dotForm (realAction g x) (realAction g y)

theorem averaged_invariant (G : Subgroup GLZ) [Fintype G] (g : G) (x y : V) :
    averaged G (realAction g x) (realAction g y) = averaged G x y := by
  simpa only [averaged, Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, mul_apply_eq_comp] using
    Equiv.sum_comp (Equiv.mulRight g) (fun u : G => dotForm (realAction u x) (realAction u y))

private theorem dot_pos {x : V} (hx : x ≠ 0) : 0 < dotForm x x := by
  have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hn with h | h <;> unfold dotForm
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h]

@[instance_reducible]
def averagedCore (G : Subgroup GLZ) [Fintype G] : InnerProductSpace.Core ℝ V where
  inner := averaged G
  conj_inner_symm x y := by
    change averaged G y x = averaged G x y
    apply Finset.sum_congr rfl
    intro g _
    unfold dotForm
    ring
  re_inner_nonneg x := by
    change 0 ≤ averaged G x x
    unfold averaged
    exact Finset.sum_nonneg fun _ _ => by unfold dotForm; nlinarith
  add_left x y z := by
    change averaged G (x + y) z = averaged G x z + averaged G y z
    unfold averaged
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    simp only [map_add, dotForm, Pi.add_apply]
    ring
  smul_left x y r := by
    change averaged G (r • x) y = r * averaged G x y
    unfold averaged
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [map_smul, dotForm, Pi.smul_apply, smul_eq_mul]
    ring
  definite x h := by
    by_contra hx
    change averaged G x x = 0 at h
    apply (ne_of_gt (show 0 < averaged G x x from ?_)) h
    unfold averaged
    exact Finset.sum_pos (fun (g : G) _ => dot_pos ((realAction g).map_ne_zero_iff.mpr hx))
      Finset.univ_nonempty

private def ProductPlane := V

private instance : AddCommGroup ProductPlane := inferInstanceAs (AddCommGroup V)
private instance : Module ℝ ProductPlane := inferInstanceAs (Module ℝ V)
private instance : FiniteDimensional ℝ ProductPlane := inferInstanceAs (FiniteDimensional ℝ V)

set_option linter.style.haveILetI false in
theorem orthogonal_coordinates (G : Subgroup GLZ) [Fintype G] :
    ∃ F : V ≃ₗ[ℝ] ℂ,
      (∀ x y, inner ℝ (F x) (F y) = averaged G x y) ∧
      ∀ g : G, ∀ v, ‖F (realAction g v)‖ = ‖F v‖ := by
  let c : InnerProductSpace.Core ℝ ProductPlane := averagedCore G
  letI : NormedAddCommGroup ProductPlane := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ ProductPlane := {
    c with
    norm_smul_le := fun r x => by
      change Real.sqrt (averaged G (r • x) (r • x)) ≤ ‖r‖ * Real.sqrt (averaged G x x)
      have hs (u v : ProductPlane) :
          averaged G (r • u) v = r * averaged G u v := c.smul_left u v r
      have sym (u v : ProductPlane) :
          averaged G u v = averaged G v u := c.conj_inner_symm v u
      rw [hs, sym x (r • x), hs, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg r),
        Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]
    norm_sq_eq_re_inner := fun x => by
      change Real.sqrt (averaged G x x) ^ 2 = averaged G x x
      exact Real.sq_sqrt (c.re_inner_nonneg x) }
  have hr : Module.finrank ℝ ProductPlane = 2 := by
    change Module.finrank ℝ V = 2
    simp [V, Module.finrank_fintype_fun_eq_card]
  let a := (stdOrthonormalBasis ℝ ProductPlane).reindex (finCongr hr)
  let b := (stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)
  let F := a.repr.trans b.repr.symm
  refine ⟨F.toLinearEquiv, ?_, ?_⟩
  · intro x y
    let x' : ProductPlane := x
    let y' : ProductPlane := y
    change inner ℝ (F x') (F y') = _
    exact F.inner_map_map x' y'
  · intro g v
    let w : ProductPlane := v
    let w' : ProductPlane := realAction g v
    change ‖F w'‖ = ‖F w‖
    rw [F.norm_map, F.norm_map]
    change Real.sqrt (averaged G (realAction g v) (realAction g v)) =
      Real.sqrt (averaged G v v)
    rw [averaged_invariant]

end Arche.Lessons.Astra.GrpCrystalPatterns4.Matrices
