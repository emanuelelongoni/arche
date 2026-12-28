import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation2.Shears
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def phi (b : E → E) (h : ℝ) (x : E × E) := (x.1,x.2 + h • b x.1)
def psi (a : E → E) (h : ℝ) (x : E × E) := (x.1 + h • a x.2,x.2)
def step (a b : E → E) (h : ℝ) := psi a h ∘ phi b h
def undo (a b : E → E) (h : ℝ) (x : E × E) :=
  let q := x.1 - h • a x.2
  (q,x.2 - h • b q)

omit [FiniteDimensional ℝ E] in
lemma inverse (a b : E → E) (h : ℝ) :
    Function.LeftInverse (undo a b h) (step a b h) ∧
    Function.RightInverse (undo a b h) (step a b h) := by
  constructor <;> intro x <;> simp [undo,step,phi,psi]

open ContinuousLinearMap in
def lower (S : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (fst ℝ E E).prod ((snd ℝ E E) + S.comp (fst ℝ E E))

open ContinuousLinearMap in
def upper (S : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  ((fst ℝ E E) + S.comp (snd ℝ E E)).prod (snd ℝ E E)

lemma dets (S : E →L[ℝ] E) : (lower S).det = 1 ∧ (upper S).det = 1 := by
  let e := Module.finBasis ℝ E
  let f := LinearMap.fst ℝ E E
  let g := LinearMap.snd ℝ E E
  let l := LinearMap.inl ℝ E E
  let r := LinearMap.inr ℝ E E
  constructor
  · let T := (lower S).toLinearMap
    have d : f ∘ₗ T ∘ₗ l = LinearMap.id := by ext; rfl
    have z : f ∘ₗ T ∘ₗ r = 0 := by ext; rfl
    have d' : g ∘ₗ T ∘ₗ r = LinearMap.id := by
      ext x; change x + S 0 = x; simp
    change LinearMap.det T = 1
    rw [← LinearMap.det_toMatrix (e.prod e),LinearMap.toMatrix_prod_eq_fromBlocks,d,z,d',
      map_zero,Matrix.det_fromBlocks_zero₁₂]
    simp
  · let T := (upper S).toLinearMap
    have d : f ∘ₗ T ∘ₗ l = LinearMap.id := by
      ext x; change x + S 0 = x; simp
    have z : g ∘ₗ T ∘ₗ l = 0 := by ext; rfl
    have d' : g ∘ₗ T ∘ₗ r = LinearMap.id := by ext; rfl
    change LinearMap.det T = 1
    rw [← LinearMap.det_toMatrix (e.prod e),LinearMap.toMatrix_prod_eq_fromBlocks,d,z,d',
      map_zero,Matrix.det_fromBlocks_zero₂₁]
    simp

omit [FiniteDimensional ℝ E] in
lemma derivative {a b : E → E} (da : Differentiable ℝ a) (db : Differentiable ℝ b)
    (h : ℝ) (x : E × E) :
    HasFDerivAt (step a b h)
      ((upper (h • fderiv ℝ a (phi b h x).2)).comp (lower (h • fderiv ℝ b x.1))) x := by
  have p : HasFDerivAt (phi b h) (lower (h • fderiv ℝ b x.1)) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
      (((db x.1).hasFDerivAt.comp x hasFDerivAt_fst).const_smul h))
  have q (z : E × E) : HasFDerivAt (psi a h) (upper (h • fderiv ℝ a z.2)) z :=
    (hasFDerivAt_fst.add (((da z.2).hasFDerivAt.comp z hasFDerivAt_snd).const_smul h)).prodMk
      hasFDerivAt_snd
  exact (q _).comp x p

def form (x y : E × E) := ⟪x.1,y.2⟫ - ⟪x.2,y.1⟫

omit [FiniteDimensional ℝ E] in
lemma hessian [CompleteSpace E] {K : E → ℝ} (hk : ContDiff ℝ 2 K) :
    Differentiable ℝ (gradient K) ∧
    ∀ x u v, ⟪fderiv ℝ (gradient K) x u,v⟫ = ⟪u,fderiv ℝ (gradient K) x v⟫ := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d (x : E) : HasFDerivAt (gradient K) (R.comp (fderiv ℝ (fderiv ℝ K) x)) x :=
    R.hasFDerivAt.comp x (((hk.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt)
  refine ⟨fun x => (d x).differentiableAt,?_⟩
  intro x u v
  have t (w : StrongDual ℝ E) (y : E) : ⟪R w,y⟫ = w y := by
    exact congrArg (fun f : StrongDual ℝ E => f y) ((toDual ℝ E).apply_symm_apply w)
  rw [(d x).fderiv,real_inner_comm _ u,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,t,t]
  exact hk.contDiffAt.isSymmSndFDerivAt (by simp) u v

lemma volume_step [MeasurableSpace E] [BorelSpace E] {a b : E → E}
    (da : ContDiff ℝ 1 a) (db : ContDiff ℝ 1 b) (h : ℝ) :
    (∀ x, (fderiv ℝ (step a b h) x).det = 1) ∧
    ∀ (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (s : Set (E × E)), MeasurableSet s →
      μ (step a b h '' s) = μ s := by
  have der := derivative (da.differentiable one_ne_zero) (db.differentiable one_ne_zero) h
  have det (x : E × E) : (fderiv ℝ (step a b h) x).det = 1 := by
    rw [(der x).fderiv]
    let P := lower (h • fderiv ℝ b x.1)
    let Q := upper (h • fderiv ℝ a (phi b h x).2)
    change LinearMap.det (Q.toLinearMap * P.toLinearMap) = 1
    rw [map_mul]
    change Q.det * P.det = 1
    rw [(dets _).2,(dets _).1,mul_one]
  refine ⟨det,?_⟩
  intro μ _ s hs
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ (f' := fderiv ℝ (step a b h)) hs
    (fun x _ => (der x).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inverse a b h).1.injective.injOn]
  simp [det]

omit [FiniteDimensional ℝ E] in
lemma symplectic [CompleteSpace E] {K U : E → ℝ} (hk : ContDiff ℝ 2 K) (hu : ContDiff ℝ 2 U)
    (h : ℝ) (x v w : E × E) :
    let T := fderiv ℝ (step (gradient K) (-gradient U) h) x
    form (T v) (T w) = form v w := by
  have da := hessian hk
  have db := hessian hu
  dsimp only
  rw [(derivative da.1 db.1.neg h x).fderiv]
  have up (p : E) (u z : E × E) :
      form (upper (h • fderiv ℝ (gradient K) p) u)
        (upper (h • fderiv ℝ (gradient K) p) z) = form u z := by
    simp [form,upper,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      da.2 p u.2 z.2]
  simp only [ContinuousLinearMap.comp_apply,up]
  rw [fderiv_neg]
  simp [form,lower,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    db.2 x.1 v.1 w.1]

theorem certificate [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (a b : E → E) (h : ℝ) :
    (Function.Bijective (step a b h) ∧ Function.LeftInverse (undo a b h) (step a b h) ∧
      Function.RightInverse (undo a b h) (step a b h)) ∧
    (ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      (∀ x, (fderiv ℝ (step a b h) x).det = 1) ∧
      ∀ (μ : Measure (E × E)) [μ.IsAddHaarMeasure] (s : Set (E × E)), MeasurableSet s →
        μ (step a b h '' s) = μ s) ∧
    (∀ K U : E → ℝ, ContDiff ℝ 2 K → ContDiff ℝ 2 U →
      a = gradient K → b = -gradient U →
      Differentiable ℝ (step a b h) ∧
      ∀ x v w, let T := fderiv ℝ (step a b h) x
               form (T v) (T w) = form v w) := by
  obtain ⟨l,r⟩ := inverse a b h
  refine ⟨⟨⟨l.injective,r.surjective⟩,l,r⟩,fun da db => volume_step da db h,?_⟩
  rintro K U hk hu rfl rfl
  exact ⟨fun x => (derivative (hessian hk).1 (hessian hu).1.neg h x).differentiableAt,
    symplectic hk hu h⟩

end
end Arche.Lessons.Astra.AnaStepsComputation2.Shears
