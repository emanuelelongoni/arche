import Mathlib
import Arche.Lessons.CharacteristicClasses.ProductPS
import Arche.Lessons.CharacteristicClasses.LineClasses

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Taut
open Function Matrix Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Projections
open Arche.Lessons.VectorBundles.Shared.VBundle Arche.Lessons.VectorBundles.Cocycles
open Arche.Lessons.CharacteristicClasses
open Hyper ProductPS Axis Iterate Power Cochains Relative RealClass ComplexClass
open scoped LinearAlgebra.Projectivization ComplexConjugate

variable {K : Type} [RCLike K] {m n : ℕ}

def nn (v : V K m) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nn_ne {v : V K m} (h : v ≠ 0) : (nn v : K) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hpos : 0 < nn v := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  exact_mod_cast hpos.ne'

lemma nn_eq (v : V K m) : (nn v : K) = ∑ j, conj (v j) * v j := by
  simp only [nn,RCLike.conj_mul]; push_cast; rfl

def pm (v : V K m) : Matrix (Fin (m+1)) (Fin (m+1)) K := fun i j => v i * conj (v j) / (nn v : K)

lemma pm_mulVec (v w : V K m) :
    pm v *ᵥ w = ((∑ j, conj (v j) * w j) / (nn v : K)) • v := by
  funext i
  simp only [mulVec,dotProduct,pm,Pi.smul_apply,smul_eq_mul,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma pm_self {v : V K m} (h : v ≠ 0) (c : K) : pm v *ᵥ (c • v) = c • v := by
  rw [mulVec_smul,pm_mulVec,← nn_eq,div_self (nn_ne h),one_smul]

lemma pm_smul {c : K} (hc : c ≠ 0) (v : V K m) : pm (c • v) = pm v := by
  funext i j
  have h : (‖c‖^2 : K) ≠ 0 := by simpa using hc
  have e : (nn (c • v) : K) = (‖c‖^2 : K) * (nn v : K) := by
    simp only [nn,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    push_cast; rfl
  simp only [pm,e,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [show c * v i * (conj c * conj (v j)) = (c * conj c) * (v i * conj (v j)) by ring,RCLike.mul_conj]
  exact mul_div_mul_left _ _ h

def P : C(PS K m,Matrix (Fin (m+1)) (Fin (m+1)) K) where
  toFun := Projectivization.lift (fun v => pm v.1) (by
    rintro v w c h
    have hc : c ≠ 0 := by rintro rfl; exact v.2 (by rw [h,zero_smul])
    change pm v.1 = pm w.1
    rw [h,pm_smul hc])
  continuous_toFun := by
    have hnn : Continuous (nn (K := K) (m := m)) := by unfold nn; fun_prop
    rw [Projectivization.continuous_iff]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun v : {v : V K m // v ≠ 0} => pm v.1 i j
    unfold pm
    exact Continuous.div₀ (((continuous_apply i).comp continuous_subtypeVal).mul
      (RCLike.continuous_conj.comp ((continuous_apply j).comp continuous_subtypeVal)))
      (RCLike.continuous_ofReal.comp (hnn.comp continuous_subtypeVal)) fun v => nn_ne v.2

lemma P_mk (v : V K m) (h : v ≠ 0) : P (.mk K v h) = pm v := rfl

lemma P_sq (x : PS K m) : P x * P x = P x := by
  induction x using Projectivization.ind with | h v hv =>
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec,P_mk,pm_mulVec v (Pi.single i 1),pm_self hv]

lemma fix_eq (x : PS K m) : fix (P x) = x.submodule := by
  induction x using Projectivization.ind with | h v hv =>
  ext w
  rw [mem_fix,P_mk,Projectivization.submodule_mk,Submodule.mem_span_singleton]
  constructor
  · intro h; exact ⟨_,(pm_mulVec v w).symm.trans h⟩
  · rintro ⟨c,rfl⟩; exact pm_self hv c

def taut (K : Type) [RCLike K] (m : ℕ) : VBundle.{0,0} K (PS K m) := proj P P_sq

lemma rank : (taut K m).HasRank 1 := fun x => by
  change Module.finrank K (fix (P x)) = 1
  rw [fix_eq]; exact x.finrank_submodule

lemma taut_one : taut K 1 = Lines.γ K := by
  have h : P (K := K) (m := 1) = Lines.P := by
    ext1 x
    induction x using Projectivization.ind with | h v hv =>
    rw [P_mk,Lines.P_mk]
    funext i j
    change v i * conj (v j) / (nn v : K) = v i * conj (v j) / (Lines.nn v : K)
    rw [nn,Fin.sum_univ_two]; rfl
  unfold taut Lines.γ
  congr

def induced (f : V K m →ₗ[K] V K n) (hf : Injective f) : C(PS K m,PS K n) :=
  ⟨Projectivization.map f hf,Projectivization.continuous_map _ (LinearMap.continuous_of_finiteDimensional _)⟩

lemma pull_iso (f : V K m →ₗ[K] V K n) (hf : Injective f) :
    Isom (taut K m) ((taut K n).pull (induced f hf)) := by
  have sub (x : PS K m) : Submodule.map f (fix (P x)) = fix (P (induced f hf x)) := by
    rw [fix_eq,fix_eq]
    induction x using Projectivization.ind with | h v hv =>
    change Submodule.map f (Projectivization.mk K v hv).submodule =
      (Projectivization.mk K (f v) (fun h => hv (hf (h.trans (map_zero _).symm)))).submodule
    rw [Projectivization.submodule_mk,Projectivization.submodule_mk,Submodule.map_span,Set.image_singleton]
  let L (x : PS K m) := (f.domRestrict (fix (P x))).codRestrict (fix (P (induced f hf x)))
    (fun w => by rw [← sub]; exact ⟨w,w.2,rfl⟩)
  refine isom_of_bijective ⟨L,?_⟩ (fun x => ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),?_⟩)
  · apply pull_continuous_iff.mpr
    have h := proj_continuous_iff.mp (continuous_id (X := (taut K m).Total))
    exact ⟨h.1,proj_continuous_iff.mpr ⟨(induced f hf).continuous.comp h.1,
      f.continuous_of_finiteDimensional.comp h.2⟩⟩
  · intro y
    have h : y.val ∈ fix (P (induced f hf x)) := y.property
    have h := (sub x).ge h
    obtain ⟨v,hv,e⟩ := h
    exact ⟨⟨v,hv⟩,Subtype.ext e⟩

def realA (m : ℕ) : HC (ZMod 2) (PS ℝ m) ∅ 1 := w₁ (taut ℝ m) rank
def complexA (m : ℕ) : HC ℤ (PS ℂ m) ∅ 2 := -c₁ (taut ℂ m) rank

lemma naturalR (f : V ℝ m →ₗ[ℝ] V ℝ n) (hf : Injective f) :
    pul (induced f hf) 1 (realA n) = realA m := by
  exact ((w₁_iso rank (rank.pull (induced f hf)) (pull_iso f hf).some).trans
    (w₁_pull rank (induced f hf) (Set.mapsTo_empty _ _))).symm

lemma naturalC (f : V ℂ m →ₗ[ℂ] V ℂ n) (hf : Injective f) :
    pul (induced f hf) 2 (complexA n) = complexA m := by
  rw [complexA,map_neg,complexA]
  exact congrArg Neg.neg ((c₁_iso rank (rank.pull (induced f hf)) (pull_iso f hf).some).trans
    (c₁_pull rank (induced f hf) (Set.mapsTo_empty _ _))).symm

lemma classesR : Classes (gen_real (R := ZMod 2)) realA := by
  refine ⟨?_,?_,fun i => naturalR (Jl i) (Jl_inj i),fun _ => naturalR incl' incl_inj⟩
  · simpa only [realA,taut_one] using LineClasses.certificate.{0,0,0}.2.2.1.2.2
  · obtain ⟨E,_,he⟩ := LineClasses.certificate.{0,0,0}.2.2.1.2.1
    intro r h
    have e : E (realA 1) = 1 := by simpa only [realA,taut_one] using he
    have hr := congrArg E h
    rw [map_smul,e,map_zero,smul_eq_mul,mul_one] at hr
    exact hr

lemma classesC : Classes (gen_complex (R := ℤ)) complexA := by
  obtain ⟨D,_,hD,ht⟩ := LineClasses.certificate.{0,0,0}.2.2.2.1
  obtain ⟨_,_,⟨E,_,he⟩,_⟩ := LineClasses.certificate.{0,0,0}.2.2.2.2 D hD ht
  have e : E (complexA 1) = 1 := by simp only [complexA,taut_one,map_neg,he,neg_neg]
  refine ⟨?_,?_,fun i => naturalC (Jl i) (Jl_inj i),fun _ => naturalC incl' incl_inj⟩
  · intro x
    exact ⟨E x,E.injective (by rw [map_smul,e,smul_eq_mul,mul_one])⟩
  · intro r h
    have hr := congrArg E h
    rw [map_smul,e,map_zero,smul_eq_mul,mul_one] at hr
    exact hr

theorem real_product (m : ℕ) (Y : Type) [TopologicalSpace Y] :
    Free (R := ZMod 2) (ContinuousMap.fst : C(Y × PS ℝ m,Y))
      (pul ContinuousMap.snd 1 (realA m)) (m+1) :=
  ProductPS.product gen_real classesR m Y

theorem complex_product (m : ℕ) (Y : Type) [TopologicalSpace Y] :
    Free (R := ℤ) (ContinuousMap.fst : C(Y × PS ℂ m,Y))
      (pul ContinuousMap.snd 2 (complexA m)) (m+1) :=
  ProductPS.product gen_complex classesC m Y

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Taut
