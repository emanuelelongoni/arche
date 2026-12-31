import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Target
open Atlas Cyclic FiniteOrbit Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
noncomputable section

/-- The symmetric square action in the coordinates (s²,t²,st). -/
def linear (e : V ≃ₗ[ℂ] V) (q : Triple) : Triple :=
  let a := e ![1,0] 0
  let b := e ![0,1] 0
  let c := e ![1,0] 1
  let d := e ![0,1] 1
  (a^2*q.1 + b^2*q.2.1 + 2*a*b*q.2.2,
   c^2*q.1 + d^2*q.2.1 + 2*c*d*q.2.2,
   a*c*q.1 + b*d*q.2.1 + (a*d+b*c)*q.2.2)

lemma expand (e : V ≃ₗ[ℂ] V) (u : V) (i : Fin 2) :
    e u i = u 0 * e ![1,0] i + u 1 * e ![0,1] i := by
  have h : u = u 0 • (![1,0] : V) + u 1 • (![0,1] : V) := by
    funext j
    fin_cases j <;> simp
  conv_lhs => rw [h,map_add,map_smul,map_smul]
  rfl

lemma linear_apply (e : V ≃ₗ[ℂ] V) (u : V) (w : ℂ) :
    linear e (w*u 0^2,w*u 1^2,w*u 0*u 1) =
      (w*e u 0^2,w*e u 1^2,w*e u 0*e u 1) := by
  rw [expand e u 0,expand e u 1]
  simp only [linear,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

lemma linear_project (e : V ≃ₗ[ℂ] V) (p : P) :
    linear e (project 2 p).val = (project 2 (e ![p.1,p.2] 0,e ![p.1,p.2] 1)).val := by
  simpa only [one_mul,Matrix.cons_val_zero,Matrix.cons_val_one] using!
    linear_apply e ![p.1,p.2] 1

def applyLinear (e : V ≃ₗ[ℂ] V) (q : T) : T := by
  refine ⟨linear e q.val,?_⟩
  obtain ⟨p,rfl⟩ := Cyclic.onto 2 (by decide) q
  rw [linear_project]
  exact (project 2 _).property

lemma continuous_applyLinear (e : V ≃ₗ[ℂ] V) : Continuous (applyLinear e) := by
  apply Continuous.subtype_mk
  unfold linear
  fun_prop

lemma vec_eta (u : V) : ![u 0,u 1] = u := by
  funext j
  fin_cases j <;> rfl

lemma inverse (e : V ≃ₗ[ℂ] V) (q : T) : applyLinear e.symm (applyLinear e q) = q := by
  obtain ⟨p,rfl⟩ := Cyclic.onto 2 (by decide) q
  apply Subtype.ext
  change linear e.symm (linear e _) = _
  rw [linear_project,linear_project,vec_eta,e.symm_apply_apply]
  rfl

def change (e : V ≃ₗ[ℂ] V) : T ≃ₜ T where
  toFun := applyLinear e
  invFun := applyLinear e.symm
  left_inv := inverse e
  right_inv := inverse e.symm
  continuous_toFun := continuous_applyLinear e
  continuous_invFun := continuous_applyLinear e.symm

lemma change_project (e : V ≃ₗ[ℂ] V) (p : P) :
    change e (project 2 p) = project 2 (e ![p.1,p.2] 0,e ![p.1,p.2] 1) :=
  Subtype.ext (linear_project e p)

lemma commute (e : V ≃ₗ[ℂ] V) (x : L) :
    blow (changeBasis e x) = change e (blow x) := by
  obtain ⟨w,u,hu,rfl⟩ := all_make x
  rw [changeBasis_make _ _ _ hu]
  apply Subtype.ext
  change proj 2 _ = linear e (proj 2 _)
  rw [proj_make w u hu,proj_make w (e u) ((map_ne_zero_iff e e.injective).mpr hu),linear_apply]

lemma zero_fixed (e : V ≃ₗ[ℂ] V) : change e ⟨0,by simp⟩ = ⟨0,by simp⟩ := by
  apply Subtype.ext
  change linear e 0 = 0
  simp [linear]

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Target
