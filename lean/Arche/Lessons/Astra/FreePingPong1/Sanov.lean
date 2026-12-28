import Arche.Lessons.Astra.FreePingPong1.Elements

namespace Arche.Lessons.Astra.FreePingPong1.Sanov
open Matrix
open scoped MatrixGroups
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def U (m : R) : SL(2,R) := ⟨!![1,m;0,1], by simp [det_fin_two]⟩
def L (m : R) : SL(2,R) := ⟨!![1,0;m,1], by simp [det_fin_two]⟩
def pair (m : R) (t : Bool) := if t then U m else L m

def upper : Multiplicative R →* SL(2,R) where
  toFun x := U x.toAdd
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  map_mul' x y := by
    apply Subtype.ext
    change _ = (U x.toAdd).val * (U y.toAdd).val
    ext i j; fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

def lower : Multiplicative R →* SL(2,R) where
  toFun x := L x.toAdd
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  map_mul' x y := by
    apply Subtype.ext
    change _ = (L x.toAdd).val * (L y.toAdd).val
    ext i j; fin_cases i <;> fin_cases j <;> simp [L,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma powers (m : ℝ) (n : ℤ) :
    U m ^ n = U (n*m) ∧ L m ^ n = L (n*m) := by
  have e : (Multiplicative.ofAdd m)^n = Multiplicative.ofAdd (n*m) := by
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]
  exact ⟨(map_zpow upper (Multiplicative.ofAdd m) n).symm.trans (congrArg upper e),
    (map_zpow lower (Multiplicative.ofAdd m) n).symm.trans (congrArg lower e)⟩

lemma grow {m x y : ℝ} (hm : 2 ≤ |m|) (h : |x| < |y|) (n : ℤ) (hn : n ≠ 0) :
    |y| < |x + n*m*y| := by
  have hn' : 1 ≤ |(n : ℝ)| := by exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)
  have he : 2 ≤ |(n : ℝ)*m| := by rw [abs_mul]; nlinarith
  have tri := abs_add_le (x + (n : ℝ)*m*y) (-x)
  rw [show x + (n:ℝ)*m*y + -x = (n:ℝ)*m*y by ring,abs_neg,abs_mul] at tri
  nlinarith [abs_nonneg y]

lemma large {m : ℝ} (hm : 2 ≤ |m|) : Function.Injective (FreeGroup.lift (pair m)) := by
  let A : Set (Fin 2 → ℝ) := {v | |v 1| < |v 0|}
  let B : Set (Fin 2 → ℝ) := {v | |v 0| < |v 1|}
  apply Elements.two (U m) (L m) A B (Set.disjoint_left.mpr fun v h k => lt_asymm (a := |v 1|) (b := |v 0|) h k)
    ⟨![1,0],by simp [A]⟩ ⟨![0,1],by simp [B]⟩
  · intro n hn v hv
    rw [(powers m n).1]
    change |(!![1,(n:ℝ)*m;0,1] *ᵥ v) 1| < |(!![1,(n:ℝ)*m;0,1] *ᵥ v) 0|
    simpa [mulVec,dotProduct,Fin.sum_univ_two] using
      (grow hm (x := v 0) (y := v 1) hv n hn)
  · intro n hn v hv
    rw [(powers m n).2]
    change |(!![1,0;(n:ℝ)*m,1] *ᵥ v) 0| < |(!![1,0;(n:ℝ)*m,1] *ᵥ v) 1|
    simpa [mulVec,dotProduct,Fin.sum_univ_two,add_comm] using
      (grow hm (x := v 1) (y := v 0) hv n hn)

lemma specialize (f : R →+* S) (m : R) :
    (SpecialLinearGroup.map f).comp (FreeGroup.lift (pair m)) = FreeGroup.lift (pair (f m)) := by
  ext t i j
  simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  change f ((pair m t) i j) = (pair (f m) t) i j
  cases t <;> fin_cases i <;> fin_cases j <;> simp [pair,U,L]

lemma pullback (f : R →+* S) (m : R) (h : Function.Injective (FreeGroup.lift (pair (f m)))) :
    Function.Injective (FreeGroup.lift (pair m)) := by
  rw [← specialize] at h
  exact fun _ _ e => h (congrArg (SpecialLinearGroup.map f) e)

lemma one_bad : ¬ Function.Injective (FreeGroup.lift (pair (1:ℝ))) := by
  have inv : (L (1:ℝ))⁻¹ = L (-1) := (map_inv lower (Multiplicative.ofAdd (1:ℝ))).symm
  have braid : U (1:ℝ) * (L 1)⁻¹ * U 1 = (L 1)⁻¹ * U 1 * (L 1)⁻¹ := by
    rw [inv]
    apply Subtype.ext
    change (U (1:ℝ)).val * (L (-1:ℝ)).val * (U (1:ℝ)).val = (L (-1:ℝ)).val * (U (1:ℝ)).val * (L (-1:ℝ)).val
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U,L,Matrix.mul_apply,Fin.sum_univ_two]
  intro inj
  let x := FreeGroup.of true
  let y := FreeGroup.of false
  have e : x * y⁻¹ * x = y⁻¹ * x * y⁻¹ := by
    apply inj
    simpa [x,y,pair] using braid
  have eq := congrArg (FreeGroup.lift (fun t : Bool => Multiplicative.ofAdd (if t then (1:ℤ) else 0))) e
  have c := congrArg Multiplicative.toAdd eq
  norm_num [x,y] at c

open Polynomial

lemma transc {m : ℝ} (h : Transcendental ℤ m) :
    Function.Injective (FreeGroup.lift (pair m)) := by
  have universal : Function.Injective (FreeGroup.lift (pair (X : ℤ[X]))) :=
    pullback (aeval (2:ℝ)).toRingHom _ (large (by simp))
  let f : ℤ[X] →+* ℝ := (aeval m).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp h
  have same := specialize f X
  rw [show f X = m from aeval_X m] at same
  rw [← same]
  intro a b e
  apply universal
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply hf
  exact congrArg (fun M : SL(2,ℝ) => M i j) e

lemma small : ∃ m : ℝ, 0 < |m| ∧ |m| < 2 ∧ Elements.Free (pair m) := by
  refine ⟨Real.pi⁻¹, by positivity, ?_, Elements.conclusions _ (transc ?_)⟩
  · rw [abs_of_pos (by positivity), inv_lt_iff_one_lt_mul₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  · exact fun h => Real.transcendental_pi (IsAlgebraic.inv_iff.mp h)

theorem certificate :
    (∀ m : ℝ, 2 ≤ |m| → Elements.Free (pair m)) ∧
    Elements.Free (pair (2 : ℤ)) ∧
    (Subgroup.closure (Set.range (pair (2 : ℤ)))).map
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) = Subgroup.closure (Set.range (pair (2 : ℝ))) ∧
    ¬ Function.Injective (FreeGroup.lift (pair (1:ℝ))) ∧
    ∃ m : ℝ, 0 < |m| ∧ |m| < 2 ∧ Elements.Free (pair m) := by
  refine ⟨fun _ h => Elements.conclusions _ (large h), Elements.conclusions _ ?_, ?_, one_bad, small⟩
  · exact pullback (Int.castRingHom ℝ) 2 (large (by norm_num))
  · rw [← FreeGroup.range_lift_eq_closure,← MonoidHom.range_comp,specialize,
      FreeGroup.range_lift_eq_closure]
    norm_num

end
end Arche.Lessons.Astra.FreePingPong1.Sanov
