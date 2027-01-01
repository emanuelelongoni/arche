import Arche.Lessons.SurfaceWords.VanKampen
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Next.N4Turns.HomotopyInvariance
import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Single
open Arche.Lessons.Next.N4Turns Arche.Lessons.SurfaceWords
open Arche.Lessons.Topology.Cylinder
open scoped unitInterval
open Metric Multiplicative
set_option autoImplicit false

/-- Projection to a direction measured relative to the downward radius. -/
def direction (X : Set ℂ) (p : ℝ) (miss : ∀ z : X, z.val ≠ (p:ℂ)) : C(X,Circle) where
  toFun z := ⟨Complex.I * (z.val - p) / (‖z.val - p‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_norm]
    exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (miss z))))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (miss z)))

theorem radial (X E : Set ℂ) (p r : ℝ) (hr : 0 < r)
    (hX : X = E \ {(p:ℂ)}) (hE : Convex ℝ E)
    (e : C(Circle,X)) (he : ∀ z : Circle, (e z).val = (p:ℂ) - Complex.I * r * (z:ℂ)) :
    IsHomotopyEquivalence e := by
  have inside (z : X) : z.val ∈ E ∧ z.val ≠ (p:ℂ) := by
    have H := z.property
    exact hX.subset H
  let d := direction X p (fun z => (inside z).2)
  have project (z : X) :
      (d z : ℂ) = Complex.I * (z.val - p) / (‖z.val - p‖ : ℂ) := rfl
  have left : d.comp e = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (d (e z) : ℂ) = (z : ℂ)
    rw [project,he,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_mul,
      Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr.le,Circle.norm_coe,one_mul,mul_one]
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne')]
    linear_combination -(z:ℂ)*r*Complex.I_sq
  have ray (z : X) : (e (d z)).val - p = (r/‖z.val-p‖ : ℝ) • (z.val - p) := by
    rw [he,project,Complex.real_smul,Complex.ofReal_div]
    linear_combination (norm := ring) -(r:ℂ)*(z.val-p)/(‖z.val-p‖:ℂ) * Complex.I_sq
  let H (u : X × I) := (1-u.2.val) • u.1.val + u.2.val • (e (d u.1)).val
  have good (u : X × I) : H u ∈ X := by
    obtain ⟨z,t⟩ := u
    apply hX.symm.subset
    refine ⟨hE (inside z).1 (inside (e (d z))).1 (sub_nonneg.mpr t.2.2) t.2.1 (by ring),?_⟩
    change H (z,t) ≠ (p:ℂ)
    have nz := sub_ne_zero.mpr (inside z).2
    have pos : 0 < r / ‖z.val-p‖ := div_pos hr (norm_pos_iff.mpr nz)
    have coeff : 0 < 1-t.val + t.val*(r / ‖z.val-p‖) := by
      rcases t.2.1.eq_or_lt with h|h
      · rw [← h]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos h pos)
    apply sub_ne_zero.mp
    have eq : H (z,t) - (p:ℂ) =
        (1-t.val + t.val*(r / ‖z.val-p‖)) • (z.val - p) := by
      rw [add_smul,mul_smul,← ray]
      dsimp [H]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [eq]
    exact smul_ne_zero coeff.ne' nz
  refine ⟨d, ?_, HomotopyInvariance.homotopic_symm ?_⟩
  · rw [left]
    exact ⟨stay⟩
  · refine ⟨⟨⟨fun u => ⟨H u,good u⟩, Continuous.subtype_mk (by unfold H; fun_prop) _⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      change H (z,0) = z.val
      simp [H]
    · intro z
      apply Subtype.ext
      change H (z,1) = (e (d z)).val
      simp [H]

open CircleIntegers VanKampen

/-- Count clockwise turns positively. Multiplication in FundamentalGroup
traverses the right factor first, so degrees are added in reverse order. -/
def winding : FundamentalGroup Circle 1 ≃* Multiplicative ℤ := by
  let f : FundamentalGroup Circle 1 → Multiplicative ℤ :=
    fun x => ofAdd (-degClass x.toPath)
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨α,rfl⟩ := cls_surj a
      obtain ⟨β,rfl⟩ := cls_surj b
      change ofAdd (-deg α) = ofAdd (-deg β) at hab
      exact cls_eq.mpr (step3' α β (neg_injective (ofAdd.injective hab)))
    · intro n
      refine ⟨cls (film 1 (-n.toAdd)), ?_⟩
      change ofAdd (-deg (film 1 (-n.toAdd))) = n
      rw [step3,neg_neg]
      rfl
  refine MulEquiv.mk' (Equiv.ofBijective f bij) ?_
  intro a b
  obtain ⟨α,rfl⟩ := cls_surj a
  obtain ⟨β,rfl⟩ := cls_surj b
  change ofAdd (-deg (β.trans α)) = ofAdd (-deg α + -deg β)
  rw [step2,neg_add_rev]

theorem single (X E : Set ℂ) (p r : ℝ) (hr : 0 < r)
    (hX : X = E \ {(p:ℂ)}) (hE : Convex ℝ E)
    (e : C(Circle,X)) (he : ∀ z : Circle, (e z).val = (p:ℂ) - Complex.I * r * (z:ℂ))
    {G : Type*} [Group G] (g : G) :
    ∃! h : FundamentalGroup X (e 1) →* G,
      h (VanKampen.cls ((CircleIntegers.film 1 (-1)).map e.continuous)) = g := by
  let iso := MulEquiv.ofBijective (FundamentalGroup.map e 1)
    (HomotopyInvariance.equivalence_bijective (radial X E p r hr hX hE e he) 1)
  let W := iso.symm.trans winding
  let a := cls ((film 1 (-1)).map e.continuous)
  have eq : W a = ofAdd 1 := by
    change winding (iso.symm (iso (cls (film 1 (-1))))) = ofAdd 1
    rw [iso.symm_apply_apply]
    change ofAdd (-deg (film 1 (-1))) = ofAdd 1
    rw [step3,neg_neg]
  refine ⟨(zpowersHom G g).comp W.toMonoidHom, ?_, ?_⟩
  · change zpowersHom G g (W a) = g
    simp [eq]
  · intro h ha
    apply MonoidHom.ext
    intro x
    have gen : x = a ^ (W x).toAdd := by
      apply W.injective
      rw [map_zpow,eq]
      apply Multiplicative.toAdd.injective
      simp
    change h x = g ^ (W x).toAdd
    conv_lhs => rw [gen,map_zpow,ha]
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Single

