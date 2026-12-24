import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Arche.Lessons.VectorBundles.Projections
import Arche.Lessons.Singular.CellProjective

/-! The projective line over `K = ℝ, ℂ`, the bundle of the lines over it, and its homeomorphism
with a sphere: tools for part (c) of top.bundles.line-classes. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Lines
open Function Matrix Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Projections
open Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.Singular.Excision (Eu Sph)
open scoped LinearAlgebra.Projectivization ComplexConjugate

variable (K : Type) [RCLike K]
/-- The space of the lines in `K²`, with the quotient topology. -/
abbrev PL := ℙ K (Fin 2 → K)
variable {K}

/-- The square of the length. -/
def nn (v : Fin 2 → K) : ℝ := ‖v 0‖^2 + ‖v 1‖^2
lemma nn_pos {v : Fin 2 → K} (h : v ≠ 0) : 0 < nn v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have h0 := sq_nonneg ‖v 0‖
  have h1 := sq_nonneg ‖v 1‖
  have hi : 0 < ‖v i‖^2 := by have := norm_pos_iff.mpr hi; positivity
  unfold nn
  fin_cases i
  · exact add_pos_of_pos_of_nonneg hi h1
  · exact add_pos_of_nonneg_of_pos h0 hi
lemma nn_ne {v : Fin 2 → K} (h : v ≠ 0) : (nn v : K) ≠ 0 := by exact_mod_cast (nn_pos h).ne'
lemma nn_eq (v : Fin 2 → K) : (nn v : K) = conj (v 0) * v 0 + conj (v 1) * v 1 := by
  rw [RCLike.conj_mul,RCLike.conj_mul,nn]; push_cast; rfl

/-- The matrix of the orthogonal projection to the line of `v`. -/
def pm (v : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K := fun i j => v i * conj (v j) / (nn v : K)
lemma pm_mulVec (v w : Fin 2 → K) :
    pm v *ᵥ w = ((conj (v 0) * w 0 + conj (v 1) * w 1) / (nn v : K)) • v := by
  funext i
  simp only [mulVec,dotProduct,Fin.sum_univ_two,pm,Pi.smul_apply,smul_eq_mul]
  ring
lemma pm_self {v : Fin 2 → K} (h : v ≠ 0) (c : K) : pm v *ᵥ (c • v) = c • v := by
  rw [mulVec_smul,pm_mulVec,← nn_eq,div_self (nn_ne h),one_smul]
lemma pm_smul {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : pm (c • v) = pm v := by
  funext i j
  have h : (‖c‖^2 : K) ≠ 0 := by simpa using hc
  have e : (nn (c • v) : K) = (‖c‖^2 : K) * (nn v : K) := by
    simp only [nn,Pi.smul_apply,smul_eq_mul,norm_mul]; push_cast; ring
  simp only [pm,e,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [show c * v i * (conj c * conj (v j)) = (c * conj c) * (v i * conj (v j)) by ring,RCLike.mul_conj]
  exact mul_div_mul_left _ _ h

lemma continuous_nn : Continuous (nn (K := K)) := by unfold nn; fun_prop
/-- The projection to a line, as a function of the line. -/
def P : C(PL K,Matrix (Fin 2) (Fin 2) K) where
  toFun := Projectivization.lift (fun v => pm v.1) (by
    rintro v w c h
    have hc : c ≠ 0 := by rintro rfl; exact v.2 (by rw [h,zero_smul])
    change pm v.1 = pm w.1
    rw [h,pm_smul hc])
  continuous_toFun := by
    rw [Projectivization.continuous_iff]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun v : {v : Fin 2 → K // v ≠ 0} => pm v.1 i j
    unfold pm
    exact Continuous.div₀ (((continuous_apply i).comp continuous_subtypeVal).mul
      (RCLike.continuous_conj.comp ((continuous_apply j).comp continuous_subtypeVal)))
      (RCLike.continuous_ofReal.comp (continuous_nn.comp continuous_subtypeVal)) fun v => nn_ne v.2
@[simp] lemma P_mk (v : Fin 2 → K) (h : v ≠ 0) : P (.mk K v h) = pm v := rfl
lemma P_sq (x : PL K) : P x * P x = P x := by
  induction x using Projectivization.ind with | h v hv =>
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec,P_mk,pm_mulVec v (Pi.single i 1),pm_self hv]
/-- The image of the projection is the line. -/
lemma fix_eq (x : PL K) : fix (P x) = x.submodule := by
  induction x using Projectivization.ind with | h v hv =>
  ext w
  rw [mem_fix,P_mk,Projectivization.submodule_mk,Submodule.mem_span_singleton]
  constructor
  · intro h; exact ⟨_,(pm_mulVec v w).symm.trans h⟩
  · rintro ⟨c,rfl⟩; exact pm_self hv c

variable (K) in
/-- The bundle `γ`: its fibre at a line `x` is `x`, and its total space is a subspace of
`ℙ × K²`. -/
def γ : VBundle.{0,0} K (PL K) := proj P P_sq
lemma γ_rank : (γ K).HasRank 1 := fun x => by
  change Module.finrank K (fix (P x)) = 1
  rw [fix_eq]; exact x.finrank_submodule
/-- The vectors of the fibre of `γ` are the vectors of the line. -/
lemma mem_fib (x : PL K) (v : Fin 2 → K) : (∃ w : (γ K).Fib x, w.1 = v) ↔ v ∈ x.submodule := by
  rw [← fix_eq]; exact ⟨fun ⟨w,h⟩ => h ▸ w.2,fun h => ⟨⟨v,h⟩,rfl⟩⟩
lemma mem_fib_mk (v : Fin 2 → K) (h : v ≠ 0) : v ∈ fix (P (.mk K v h)) := by
  rw [P_mk,mem_fix]; simpa using pm_self h 1
/-- Continuity of a map to the total space of `γ`. -/
lemma γ_cont {Z : Type*} [TopologicalSpace Z] {f : Z → (γ K).Total} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧ Continuous fun z => (f z).vec.1 :=
  proj_continuous_iff

/-- A continuous family of vectors gives a continuous family of lines. -/
def line {Z : Type*} [TopologicalSpace Z] (v : Z → Fin 2 → K) (hv : Continuous v) (h : ∀ z, v z ≠ 0) :
    C(Z,PL K) := ⟨fun z => .mk K (v z) (h z),
      Projectivization.continuous_mk'.comp (hv.subtype_mk h)⟩

/-! ### The projective line is a sphere -/
/-- `[a:b] ↦ (2 a b̄, |a|² - |b|²) / (|a|² + |b|²)`. -/
def F (x : PL K) : K × ℝ := (2 * P x 0 1,RCLike.re (P x 0 0) - RCLike.re (P x 1 1))
lemma continuous_F : Continuous (F (K := K)) := by
  have h (i j) : Continuous fun x : PL K => P x i j :=
    (continuous_apply j).comp ((continuous_apply i).comp P.continuous)
  exact (continuous_const.mul (h 0 1)).prodMk
    ((RCLike.continuous_re.comp (h 0 0)).sub (RCLike.continuous_re.comp (h 1 1)))
lemma F_mk (v : Fin 2 → K) (h : v ≠ 0) :
    F (.mk K v h) = (2 * (v 0 * conj (v 1) / (nn v : K)),(‖v 0‖^2 - ‖v 1‖^2) / nn v) := by
  have this (i : Fin 2) : RCLike.re (pm v i i) = ‖v i‖^2 / nn v := by
    rw [pm,RCLike.mul_conj]
    have : (‖v i‖ : K)^2 / (nn v : K) = ((‖v i‖^2 / nn v : ℝ) : K) := by push_cast; rfl
    rw [this,RCLike.ofReal_re]
  rw [F,P_mk,this,this,← sub_div]; rfl
lemma F_injective : Injective (F (K := K)) := by
  intro x y hxy
  have key : P x = P y := by
    induction x using Projectivization.ind with | h v hv =>
    induction y using Projectivization.ind with | h w hw =>
    rw [F_mk,F_mk,Prod.mk.injEq] at hxy
    obtain ⟨h₁,h₂⟩ := hxy
    have h₁ : pm v 0 1 = pm w 0 1 := mul_left_cancel₀ two_ne_zero h₁
    have hc (u : Fin 2 → K) : pm u 1 0 = conj (pm u 0 1) := by
      simp only [pm,map_div₀,map_mul,RCLike.conj_conj,RCLike.conj_ofReal]; ring
    have hd (u : Fin 2 → K) (i) : pm u i i = ((‖u i‖^2 / nn u : ℝ) : K) := by
      rw [pm,RCLike.mul_conj]; push_cast; rfl
    have hs {u : Fin 2 → K} (h : u ≠ 0) : ‖u 0‖^2 / nn u + ‖u 1‖^2 / nn u = 1 := by
      rw [← add_div]; exact div_self (nn_pos h).ne'
    have sv := hs hv
    have sw := hs hw
    rw [sub_div,sub_div] at h₂
    funext i j
    rw [P_mk,P_mk]
    fin_cases i <;> fin_cases j
    · exact (hd v 0).trans (.trans (congrArg _ (by linarith)) (hd w 0).symm)
    · exact h₁
    · exact (hc v).trans (.trans (congrArg _ h₁) (hc w).symm)
    · exact (hd v 1).trans (.trans (congrArg _ (by linarith)) (hd w 1).symm)
  exact Projectivization.submodule_injective (by rw [← fix_eq,← fix_eq,key])
lemma F_sphere (x : PL K) : ‖(F x).1‖^2 + (F x).2^2 = 1 := by
  induction x using Projectivization.ind with | h v hv =>
  have h := (nn_pos hv).ne'
  rw [F_mk]
  simp only [norm_mul,norm_div,RCLike.norm_conj,RCLike.norm_ofReal,abs_of_pos (nn_pos hv),RCLike.norm_two]
  field_simp
  unfold nn; ring
lemma F_surj {w : K} {t : ℝ} (h : ‖w‖^2 + t^2 = 1) : ∃ x : PL K, F x = (w,t) := by
  by_cases ht : 1 + t = 0
  · have t1 : t = -1 := by linarith
    have hw : w = 0 := by
      subst t1
      have : ‖w‖^2 = 0 := by linarith
      simpa using this
    refine ⟨.mk K ![0,1] (fun h => one_ne_zero (congrFun h 1)),?_⟩
    rw [F_mk,hw,t1]
    simp [nn]
  · let v : Fin 2 → K := ![((1+t:ℝ):K),conj w]
    have hv : v ≠ 0 := fun h => ht (by
      have h : ((1+t:ℝ):K) = 0 := congrFun h 0
      exact_mod_cast h)
    have hn : nn v = 2 * (1+t) := by
      change ‖((1+t:ℝ):K)‖^2 + ‖conj w‖^2 = _
      rw [RCLike.norm_ofReal,sq_abs,RCLike.norm_conj]; linarith
    refine ⟨.mk K v hv,?_⟩
    rw [F_mk,hn]
    refine Prod.ext ?_ ?_
    · change 2 * (((1+t:ℝ):K) * conj (conj w) / ((2 * (1+t) : ℝ) : K)) = w
      have : ((1+t:ℝ):K) ≠ 0 := by exact_mod_cast ht
      rw [RCLike.conj_conj,RCLike.ofReal_mul]
      push_cast at *
      field_simp
    · change (‖((1+t:ℝ):K)‖^2 - ‖conj w‖^2) / (2 * (1+t)) = t
      rw [RCLike.norm_ofReal,sq_abs,RCLike.norm_conj,div_eq_iff (mul_ne_zero two_ne_zero ht)]
      linarith

instance : CompactSpace (PL K) := by
  have h : ∀ v : Metric.sphere (0 : Fin 2 → K) 1, v.1 ≠ 0 := fun v => ne_zero_of_mem_unit_sphere v
  have hs : Surjective (line (fun v : Metric.sphere (0 : Fin 2 → K) 1 => v.1) continuous_subtypeVal h) := by
    intro x
    induction x using Projectivization.ind with | h v hv =>
    have hn : (‖v‖ : K) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    refine ⟨⟨(‖v‖ : K)⁻¹ • v,by rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg v),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩,?_⟩
    exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨_,rfl⟩
  exact hs.compactSpace (ContinuousMap.continuous _)

/-- The projective line is homeomorphic to a sphere. -/
def sphereHomeo {n : ℕ} (ι : K × ℝ ≃ₜ Eu n) (hι : ∀ p, ‖ι p‖^2 = ‖p.1‖^2 + p.2^2) : PL K ≃ₜ Sph n := by
  let f : PL K → Sph n := fun x => ⟨ι (F x),by
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,hι,F_sphere,one_pow]⟩
  have hf : Continuous f := (ι.continuous.comp continuous_F).subtype_mk _
  have hb : Bijective f := by
    refine ⟨fun x y h => F_injective (ι.injective (congrArg Subtype.val h)),fun y => ?_⟩
    obtain ⟨x,hx⟩ := F_surj (w := (ι.symm y.1).1) (t := (ι.symm y.1).2) (by
      rw [← hι,ι.apply_symm_apply,mem_sphere_zero_iff_norm.mp y.2,one_pow])
    exact ⟨x,Subtype.ext (by change ι (F x) = _; rw [hx]; exact ι.apply_symm_apply _)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

def ιR : ℝ × ℝ ≃ₜ Eu 2 where
  toFun p := !₂[p.1,p.2]
  invFun x := (x.ofLp 0,x.ofLp 1)
  left_inv p := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def ιC : ℂ × ℝ ≃ₜ Eu 3 where
  toFun p := !₂[p.1.re,p.1.im,p.2]
  invFun x := (⟨x.ofLp 0,x.ofLp 1⟩,x.ofLp 2)
  left_inv p := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    have : (fun x : Eu 3 => (⟨x.ofLp 0,x.ofLp 1⟩ : ℂ)) = fun x => (x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I :=
      funext fun x => Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
/-- `ℝP¹` is a circle. -/
def circle : PL ℝ ≃ₜ Sph 2 := sphereHomeo ιR fun p => by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖p.1‖^2 + ‖p.2‖^2 = _
  rw [Real.norm_eq_abs p.2,sq_abs]
/-- `ℂP¹` is a sphere of the dimension `2`. -/
def sphere : PL ℂ ≃ₜ Sph 3 := sphereHomeo ιC fun p => by
  rw [EuclideanSpace.norm_sq_eq,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three]
  change ‖p.1.re‖^2 + ‖p.1.im‖^2 + ‖p.2‖^2 = _
  simp only [Real.norm_eq_abs,sq_abs]; ring
end Arche.Lessons.CharacteristicClasses.Lines
