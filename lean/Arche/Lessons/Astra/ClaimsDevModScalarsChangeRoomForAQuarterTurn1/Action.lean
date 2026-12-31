import Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Gauss
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Action
open MeasureTheory Set Real Filter Topology
noncomputable section

open TensorProduct
abbrev S := GaussianInt
def i : S := Zsqrtd.sqrtd
lemma ii : i*i = -1 := by simp [i,Zsqrtd.dmuld]

variable {N : Type*} [AddCommGroup N] [Module S N]

def act : S ⊗[ℤ] N →ₗ[S] N := (LinearMap.id : N →ₗ[ℤ] N).liftBaseChange S
@[simp] lemma actPure (s : S) (v : N) : act (s ⊗ₜ[ℤ] v) = s • v := rfl

def diff (v : N) := i ⊗ₜ[ℤ] v - (1:S) ⊗ₜ[ℤ] (i • v)
@[simp] lemma zeroAct (v : N) : act (diff v) = 0 := by simp [diff]

def imaginary : S →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
  (AddMonoidHom.mk' Zsqrtd.im (fun _ _ => rfl) : S →+ ℤ)

lemma unique : Function.Injective (diff : N → S ⊗[ℤ] N) := by
  let p := (TensorProduct.lid ℤ N).toLinearMap.comp (imaginary.rTensor N)
  have pi : imaginary i = 1 := rfl
  have po : imaginary 1 = 0 := rfl
  have left (v : N) : p (diff v) = v := by
    simp [diff,p,pi,po]
  exact Function.LeftInverse.injective (g := p) left

omit [Module S N] in
lemma pair (z : S ⊗[ℤ] N) :
    ∃ u v : N, z = (1:S) ⊗ₜ[ℤ] u + i ⊗ₜ[ℤ] v := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨u,v,rfl⟩ := ha
    obtain ⟨x,y,rfl⟩ := hb
    exact ⟨u+x,v+y,by rw [tmul_add, tmul_add]; abel⟩
  | tmul s v =>
    have e : s = s.re • (1:S) + s.im • i := by
      ext <;> simp [zsmul_eq_mul,i]
    refine ⟨s.re • v,s.im • v,?_⟩
    rw [tmul_smul, tmul_smul, smul_tmul', smul_tmul', ← add_tmul, ← e]

lemma ker (z : S ⊗[ℤ] N) : act z = 0 ↔ ∃! v, diff v = z := by
  constructor
  · obtain ⟨u,v,rfl⟩ := pair z
    simp only [map_add,actPure,one_smul]
    intro h
    have e : diff v = (1:S) ⊗ₜ[ℤ] u + i ⊗ₜ[ℤ] v := by
      rw [eq_neg_of_add_eq_zero_left h,tmul_neg,diff]; abel
    exact ⟨v,e,fun y hy => unique (hy.trans e.symm)⟩
  · rintro ⟨v,rfl,_⟩
    exact zeroAct v

lemma rotate (v : N) : i • diff v = diff (-(i • v)) := by
  unfold diff
  rw [smul_sub, smul_tmul',smul_tmul',smul_eq_mul,smul_eq_mul,ii,mul_one,
    smul_neg,smul_smul,ii,neg_one_smul,neg_neg,tmul_neg,neg_tmul]
  abel

lemma five : ∃ m : Module S (ZMod 5), ∀ v : ZMod 5, @SMul.smul S (ZMod 5) m.toSMul i v = 2*v := by
  let e := Gauss.evalRoot (n := 5) ⟨2,by decide⟩
  refine ⟨Module.compHom (ZMod 5) e, fun v => ?_⟩
  change e i * v = _
  simp [e,i,Gauss.evalRoot]

theorem certificate :
    (∀ (s : S) (v : N), act (s ⊗ₜ[ℤ] v) = s • v) ∧
    Function.Surjective (act : S ⊗[ℤ] N → N) ∧
    (∀ z : S ⊗[ℤ] N, act z = 0 ↔ ∃! v, diff v = z) ∧
    (Function.Injective (act : S ⊗[ℤ] N → N) ↔ Subsingleton N) ∧
    (∀ [Module S (ZMod 5)], (∀ v : ZMod 5, i • v = 2*v) →
      ∀ z : S ⊗[ℤ] ZMod 5, act z = 0 → i • z = (3:ℕ) • z) := by
  refine ⟨actPure, fun v => ⟨1 ⊗ₜ[ℤ] v, by simp⟩, ker, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨fun x y => unique (h (by simp))⟩
    · intro h x y _
      obtain ⟨u,v,rfl⟩ := pair x
      obtain ⟨a,b,rfl⟩ := pair y
      rw [Subsingleton.elim u a, Subsingleton.elim v b]
  · intro inst h z hz
    obtain ⟨v,rfl,_⟩ := (ker z).mp hz
    rw [rotate,h,show -(2*v) = v+v+v by exact (by decide : ∀ t : ZMod 5, -(2*t) = t+t+t) v]
    simp only [diff,smul_add,tmul_add]
    abel

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Action
