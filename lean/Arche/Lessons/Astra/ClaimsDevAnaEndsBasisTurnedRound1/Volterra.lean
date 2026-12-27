import Arche.Lessons.HilbertSpaces.Volterra
import Arche.Lessons.FredholmOperators.HilbertSchmidt
open Set Filter Topology MeasureTheory
open Arche.Lessons.HilbertSpaces.Volterra
open Arche.Lessons.FredholmOperators.HilbertSchmidt

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Volterra

abbrev I := Icc (0:ℝ) 1
def prim (f : ℝ → ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def ans (f : ℝ → ℂ) (x : ℝ) := -(∫ t in Icc 0 x, ((x-t:ℝ):ℂ) * f t)

lemma twice (f : ℝ → ℂ) (hi : IntegrableOn f I) {x : ℝ} (hx : x ∈ I) :
    ans f x = -prim (prim f) x := by
  have e := recurrence 0 hx (hi.mono_set (Icc_subset_Icc_right hx.2))
  simp [K] at e
  unfold ans prim
  rw [intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc]
  congr 1
  push_cast
  rw [← e]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  rw [intervalIntegral.integral_of_le hy.1,integral_Icc_eq_integral_Ioc]

def Sol (f u v : ℝ → ℂ) := u 0 = 0 ∧ v 0 = 0 ∧
  ∀ x ∈ I, HasDerivWithinAt u (v x) I x ∧ HasDerivWithinAt v (-f x) I x

lemma unique (z : ℂ) (f u v w r : ℝ → ℂ)
    (hu : Sol (fun x => z*u x + f x) u v) (hw : Sol (fun x => z*w x + f x) w r) :
    EqOn u w I := by
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    ((-z) • ContinuousLinearMap.fst ℂ ℂ ℂ)
  let field := fun (t : ℝ) (p : ℂ × ℂ) => (p.2,-(z*p.1 + f t))
  have lip (t : ℝ) : LipschitzOnWith ‖L‖₊ (field t) univ := by
    have eq : field t = fun p => L p + (0,-f t) := by
      funext p; ext1 <;> simp [field,L] <;> ring
    rw [eq]
    exact (L.lipschitz.add_const _).lipschitzOnWith
  have pair (u v : ℝ → ℂ) (s : Sol (fun x => z*u x + f x) u v) (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun t => (u t,v t)) (field t (u t,v t)) I t :=
    (s.2.2 t ht).1.prodMk (s.2.2 t ht).2
  have e := ODE_solution_unique_of_mem_Icc_right (v := field) (s := fun _ => univ)
    (f := fun t => (u t,v t)) (g := fun t => (w t,r t))
    (fun t _ => lip t) (fun t ht => (pair _ _ hu t ht).continuousWithinAt)
    (fun t ht => (pair _ _ hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
    (fun t ht => (pair _ _ hw t ht).continuousWithinAt)
    (fun t ht => (pair _ _ hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
    (by simp [hu.1,hu.2.1,hw.1,hw.2.1])
  exact fun x hx => congrArg Prod.fst (e hx)

lemma dprim {f : ℝ → ℂ} (c : ContinuousOn f I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (prim f) (f x) I x := by
  have : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
  have i : IntervalIntegrable f volume 0 x :=
    (c.mono (show uIcc 0 x ⊆ I by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right i
    (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (c x hx)

lemma solves {f : ℝ → ℂ} (c : ContinuousOn f I) : Sol f (ans f) (-prim f) := by
  have cp : ContinuousOn (prim f) I := fun t ht => (dprim c t ht).continuousWithinAt
  have eq := twice f (c.integrableOn_Icc)
  refine ⟨by rw [eq (left_mem_Icc.mpr zero_le_one)]; simp [prim],by simp [prim],fun x hx => ?_⟩
  exact ⟨(dprim cp x hx).neg.congr (fun _ hy => eq hy) (eq hx), (dprim c x hx).neg⟩

#check ContinuousLinearMap.spectrum_eq
#check Module.End.hasEigenvalue_of_hasEigenvector
#check Module.End.mem_eigenspace_iff
#check MemLp.of_bound
