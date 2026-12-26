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
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [U,one_apply]
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

def lower : Multiplicative R →* SL(2,R) where
  toFun x := L x.toAdd
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [L,one_apply]
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma powers (m : ℝ) (n : ℤ) :
    U m ^ n = U (n*m) ∧ L m ^ n = L (n*m) := by
  have e : (Multiplicative.ofAdd m)^n = Multiplicative.ofAdd (n*m) := by
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]
  exact ⟨(map_zpow upper _ n).symm.trans (congrArg upper e),
    (map_zpow lower _ n).symm.trans (congrArg lower e)⟩

lemma grow {m x y : ℝ} (hm : 2 ≤ |m|) (h : |x| < |y|) (n : ℤ) (hn : n ≠ 0) :
    |y| < |x + n*m*y| := by
  have hn' : 1 ≤ |(n : ℝ)| := by exact_mod_cast (show 1 ≤ |n| by omega)
  have he : 2 ≤ |(n : ℝ)*m| := by rw [abs_mul]; nlinarith
  have tri := abs_add_le (x + (n : ℝ)*m*y) (-x)
  rw [add_neg_cancel_left,abs_neg,abs_mul] at tri
  nlinarith [abs_nonneg y]

lemma large {m : ℝ} (hm : 2 ≤ |m|) : Function.Injective (FreeGroup.lift (pair m)) := by
  let A : Set (Fin 2 → ℝ) := {v | |v 1| < |v 0|}
  let B : Set (Fin 2 → ℝ) := {v | |v 0| < |v 1|}
  apply Elements.two (U m) (L m) A B (Set.disjoint_left.mpr fun _ h k => lt_asymm h k)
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
