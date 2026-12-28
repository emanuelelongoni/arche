import Arche.Lessons.Singular.Chains
import Arche.Lessons.VectorFields.RotationSum

/-! A way to read the integer in the cellular boundary formula. Sum the rotations of the paths of a singular one-chain. Every singular triangle has a single continuous angle, so all boundaries get value zero. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CircleTurns

open Set Metric Filter Topology
open scoped Classical ContinuousMap
open Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.VectorFields.Rotation
set_option linter.unusedSectionVars false
set_option maxHeartbeats 230000


open Arche.Lessons.VectorFields.RotationSum (clip continuous_clip clip_mid)

def point (t : ℝ) : Δ 2 :=
  ⟨![1 - clip t,clip t],fun i => by
    have le : clip t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have ge : 0 ≤ clip t := le_max_left _ _
    fin_cases i
    · exact sub_nonneg.mpr le
    · exact ge,by simp [Fin.sum_univ_two]⟩

lemma at_zero : point 0 = corner 0 := by
  ext i
  fin_cases i <;> simp [point,corner,clip]

lemma at_one : point 1 = corner 1 := by
  ext i
  fin_cases i <;> simp [point,corner,clip]

lemma through {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : (point t).1 1 = t :=
  clip_mid h.1 h.2

@[fun_prop] lemma path : Continuous point := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

variable {X : Type} [TopologicalSpace X] (g : X → ℂ)

def turn (p : C(Δ 2,X)) : ℝ := rot (fun t => g (p (point t))) 0 1

def read : (C(Δ 2,X) →₀ ℤ) →ₗ[ℤ] ℝ := Finsupp.linearCombination ℤ (turn g)

lemma single (p : C(Δ 2,X)) : read g (Finsupp.single p 1) = turn g p := by simp [read]

variable (cg : Continuous g) (ng : ∀ x, g x ≠ 0)
include cg ng

lemma on_triangle (p : C(Δ 3,X)) :
    ∃ a : Fin 3 → ℝ, ∀ i : Fin 3, turn g (p.comp (face i)) =
      (a (i.succAbove 1) - a (i.succAbove 0)) / (2 * Real.pi) := by
  let f : (Fin 3 → ℝ) → ℂ := fun z => if h : z ∈ splx 3 then g (p ⟨z,h⟩) else 0
  have on (z : Δ 3) : f z.1 = g (p z) := dite_eq_left z.2
  have c : ContinuousOn f (splx 3) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cg.comp p.continuous).congr (fun z => (on z).symm)
  have n : ∀ x ∈ splx 3, f x ≠ 0 := fun x hx => (on ⟨x,hx⟩).symm ▸ ng _
  obtain ⟨θ,hθ⟩ := convexAngle (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (Δ 3)))
    (convex_splx 3) c n
  refine ⟨fun i => θ (corner i).val,fun i => ?_⟩
  let φ := fun t => (face i (point t)).val
  have m : MapsTo φ (Icc (0:ℝ) 1) (splx 3) := fun _ _ => Subtype.property _
  have e := rot_along n hθ zero_le_one (φ := φ) (continuous_subtypeVal.comp ((face i).continuous.comp path)).continuousOn m
  refine (rot_congr fun t _ => (on (face i (point t))).symm).trans (e.trans ?_)
  simp only [φ,at_zero,at_one,face,aff_corner]

lemma boundary (x : C(Δ 3,X) →₀ ℤ) : read g (bd ℤ X 2 x) = 0 := by
  refine hom_ext (f := read g ∘ₗ bd ℤ X 2) (g := 0) (fun p => ?_) x
  obtain ⟨a,h⟩ := on_triangle g cg ng p
  rw [LinearMap.comp_apply,LinearMap.zero_apply,bd_single,map_sum,Fin.sum_univ_three]
  simp only [map_smul,single,h]
  norm_num [Fin.succAbove]
  ring

/-- If the induced map is multiplication by c on H₁, the change in
rotation of any closed singular path detects this integer. -/
theorem degree (f : C(X,X)) (c : ℤ)
    (hc : ∀ x, mapRed ℤ f 2 x = c • x) (p : C(Δ 2,X)) (cl : p (corner 0) = p (corner 1)) :
    turn g (f.comp p) = (c:ℝ) * turn g p := by
  have eq : p.comp (face (0 : Fin 2)) = p.comp (face (1 : Fin 2)) := by
    ext z
    have h : z = corner 0 := by
      ext i
      fin_cases i
      simpa [corner,Fin.sum_univ_one] using z.2.2
    rw [h]
    simp only [ContinuousMap.comp_apply,face,aff_corner]
    exact cl.symm
  let v : C(Δ 2,X) →₀ ℤ := Finsupp.single p 1
  have cyc : v ∈ Z (all (Sing ℤ X)) (none _) 2 := by
    refine ⟨Submodule.mem_top,?_⟩
    change bd ℤ X 1 v = 0
    simp [v,Fin.sum_univ_two,eq]
  have sub : psh ℤ f 2 v - c • v ∈ B (all (Sing ℤ X)) (none _) 2 :=
    (cls_eq ((into_all (push ℤ f) _).Z (into_none _ _) cyc)
      (Submodule.smul_mem _ c cyc)).mp (hc (cls cyc))
  obtain ⟨x,_,q,hq,e⟩ := mem_B.mp sub
  have ez : q = 0 := hq
  rw [ez,add_zero] at e
  have b := boundary g cg ng x
  change bd ℤ X 2 x = _ at e
  rw [e,map_sub,map_smul] at b
  simpa only [v,psh_single,single,zsmul_eq_mul] using sub_eq_zero.mp b

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CircleTurns
