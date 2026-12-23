import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Sphere.Puncture
import Mathlib.Analysis.Complex.Basic

/-! The homology of the circle in degree 1 is not 0, which top.simplicial.false-homology.witness takes as
known. It is singular homology with coefficients in `ℤ`. -/
noncomputable section
namespace Arche.Lessons.Simplicial.CircleClass
open Set Metric CategoryTheory Limits AlgebraicTopology TauCeti

/-- The singular homology `H_n(X; ℤ)` of a space. -/
abbrev Hsing (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The unit circle in the complex plane. -/
abbrev S1 := sphere (0 : ℂ) 1

/-- The circle without `1` and `-1` is not connected: the imaginary part would have a zero. -/
lemma twoArcs (p : S1) (hp : p.val = 1) : ¬ IsPreconnected ({p}ᶜ ∩ {-p}ᶜ : Set S1) := by
  intro h
  let i : S1 := ⟨Complex.I,by simp⟩
  let j : S1 := ⟨-Complex.I,by simp⟩
  have im {x y : S1} (e : x.val.im ≠ y.val.im) : x ≠ y := fun g => e (by rw [g])
  have pi : (p.val).im = 0 := by rw [hp]; simp
  have mem (x : S1) (hx : x.val.im ≠ 0) : x ∈ ({p}ᶜ ∩ {-p}ᶜ : Set S1) :=
    ⟨im (by rwa [pi]),im (by rw [show (-p : S1).val.im = -p.val.im from rfl,pi,neg_zero]; exact hx)⟩
  obtain ⟨x,hx,h0⟩ := h.intermediate_value (mem j (by simp [j])) (mem i (by simp [i]))
    (f := fun x => x.val.im) (Complex.continuous_im.comp continuous_subtypeVal).continuousOn
    (show (0:ℝ) ∈ Icc _ _ by simp [i,j])
  have n : x.val.re * x.val.re + x.val.im * x.val.im = 1 := by
    have : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,this,one_pow]
  have h0 : x.val.im = 0 := h0
  rw [h0,mul_zero,add_zero,mul_self_eq_one_iff] at n
  rcases n with n | n
  · exact hx.1 (Subtype.ext (Complex.ext (by rw [n,hp]; rfl) (by rw [h0,pi])))
  · exact hx.2 (Subtype.ext (Complex.ext (by rw [n]; simp [hp]) (by rw [h0]; simp [hp])))

/-- `H₁` of the circle is not 0. The circle is covered by the complements of `1` and `-1`, which can be
contracted, and by Mayer–Vietoris `H₁` is the reduced `H₀` of their intersection. -/
theorem circleH1 : ¬ IsZero (Hsing 1 S1) := by
  intro h
  let p : S1 := ⟨1,by simp⟩
  have np : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have cover : ({p}ᶜ ∪ {-p}ᶜ : Set S1) = univ := by
    rw [← compl_inter,singleton_inter_eq_empty.2 (by simpa using np),compl_empty]
  have := contractibleSpace_sphere_compl_singleton p
  have := contractibleSpace_sphere_compl_singleton (-p)
  let δ := TopCat.reducedMayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of S1) (U := {p}ᶜ)
    (V := {-p}ᶜ) isOpen_compl_singleton isOpen_compl_singleton cover 0
  have hδ : IsIso δ := TopCat.isIso_reducedMayerVietorisδ_of_contractible _ _ _ _ 0
  have z := IsZero.of_iso h (asIso δ).symm
  have : Nonempty ↥({p}ᶜ ∩ {-p}ᶜ : Set S1) := by
    refine ⟨⟨⟨Complex.I,by simp⟩,fun e => ?_,fun e => ?_⟩⟩
    · have := congrArg (fun x : S1 => x.val.im) e
      simp [p] at this
    · have := congrArg (fun x : S1 => x.val.im) e
      simp [p] at this
  have con := pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero z
  exact twoArcs p rfl (isPreconnected_iff_preconnectedSpace.mpr inferInstance)

/-- `H₁` of a space that can be contracted is 0, so the circle is not homotopy equivalent to a space with
only one point. -/
theorem notPoint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Unique Y] (e : X ≃ₜ S1) :
    IsEmpty (ContinuousMap.HomotopyEquiv X Y) := by
  refine ⟨fun f => circleH1 ?_⟩
  have z : IsZero (Hsing 1 Y) :=
    isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of Y) one_ne_zero
  have g := e.symm.toHomotopyEquiv.trans f
  have i := g.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) 1
  have r := fun Z : TopCat.{0} => (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app Z
  exact ((z.of_iso (r (TopCat.of Y))).of_iso i).of_iso (r (TopCat.of S1)).symm

end Arche.Lessons.Simplicial.CircleClass
