import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Quaternions
namespace TensorLemma
open TensorProduct
noncomputable section
variable {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [DecidableEq ι] (e : Module.Basis ι K B)
local notation "T" => A ⊗[K] B
local notation "E" => (equivFinsuppOfBasisRight (M := A) e)

lemma left (a : A) (z : T) (i : ι) :
    E ((a ⊗ₜ[K] (1:B))*z) i = a * E z i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [mul_add,hx,hy]

lemma right (a : A) (z : T) (i : ι) :
    E (z*(a ⊗ₜ[K] (1:B))) i = E z i * a := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [add_mul,hx,hy]

variable [Algebra.IsCentral K A]
include e in
lemma collapse (z : T) (h : ∀ a : A, (a ⊗ₜ[K] (1:B))*z = z*(a ⊗ₜ[K] (1:B))) :
    ∃ b : B, z = (1:A) ⊗ₜ[K] b := by
  have hc : ∀ i, ∃ k : K, algebraMap K A k = E z i := by
    intro i
    apply Algebra.mem_bot.mp
    apply Algebra.IsCentral.out (K := K)
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← left, h, right]
  choose k hk using hc
  refine ⟨∑ i ∈ (E z).support, k i • e i, ?_⟩
  conv_lhs => rw [← (E).symm_apply_apply z, equivFinsuppOfBasisRight_symm_apply]
  rw [tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hk, ← smul_tmul, Algebra.smul_def, mul_one]

variable [IsSimpleRing A] [IsSimpleRing B]
-- The possible leading coefficients form the ideal closed under all sandwiches.
omit [Algebra.IsCentral K A] [IsSimpleRing B] in
lemma normalize (I : TwoSidedIdeal T) (z : T) (hz : z ∈ I) (i : ι) (hi : E z i ≠ 0) :
    ∃ u ∈ I, E u i = 1 ∧ ∀ j, E z j = 0 → E u j = 0 := by
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {a | ∃ u ∈ I, E u i = a ∧ ∀ j, E z j = 0 → E u j = 0}
    ⟨0,I.zero_mem,by simp,by simp⟩
    (by
      rintro _ _ ⟨u,hu,rfl,h⟩ ⟨v,hv,rfl,g⟩
      exact ⟨u+v,I.add_mem hu hv,by simp,fun j hj => by simp [h j hj,g j hj]⟩)
    (by
      rintro _ ⟨u,hu,rfl,h⟩
      exact ⟨-u,I.neg_mem hu,by simp,fun j hj => by simp [h j hj]⟩)
    (by
      rintro a _ ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_left (a ⊗ₜ[K] (1:B)) u hu,left e a u i,
        fun j hj => by rw [left,h j hj,mul_zero]⟩)
    (by
      rintro _ a ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_right u (a ⊗ₜ[K] (1:B)) hu,right e a u i,
        fun j hj => by rw [right,h j hj,zero_mul]⟩)
  have hj : E z i ∈ J := by
    unfold J
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨z,hz,rfl,fun _ h => h⟩
  have one := IsSimpleRing.one_mem_of_ne_zero_mem J hi hj
  simpa only [J,TwoSidedIdeal.mem_mk',Set.mem_ofPred_eq] using one

include e in
omit [IsSimpleRing B] in
lemma shortest (I : TwoSidedIdeal T) (hI : I ≠ ⊥) :
    ∃ b : B, b ≠ 0 ∧ (1:A) ⊗ₜ[K] b ∈ I := by
  classical
  obtain ⟨x,hx,h0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have ex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (E z).support.card = n :=
    ⟨_,x,hx,fun h => h0 (h.symm ▸ TwoSidedIdeal.zero_mem _),rfl⟩
  obtain ⟨z,hz,hn,hm⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((E).injective.ne hn |>.trans_eq (map_zero (E)))
  obtain ⟨u,hu,h1,hs⟩ := normalize e I z hz i (Finsupp.mem_support_iff.mp hi)
  have comm : ∀ a : A, (a ⊗ₜ[K] (1:B))*u = u*(a ⊗ₜ[K] (1:B)) := by
    intro a
    let t := a ⊗ₜ[K] (1:B)
    let v := t*u-u*t
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left t u hu) (I.mul_mem_right u t hu)
    have sub : (E v).support ⊂ (E z).support := by
      constructor
      · intro j hj
        contrapose hj
        simp only [Finsupp.mem_support_iff, ne_eq, not_not] at *
        simp [v,t,left,right,hs j hj]
      · intro hh
        have := hh hi
        simp [v,t,left,right,h1] at this
    apply sub_eq_zero.mp
    by_contra h
    exact (Nat.find_min' ex ⟨v,hv,h,rfl⟩).not_gt
      (hm ▸ Finset.card_lt_card sub)
  obtain ⟨b,hb⟩ := collapse e u comm
  refine ⟨b,?_,hb ▸ hu⟩
  rintro rfl
  simp [hb] at h1

-- Standalone proof of the cited tensor simplicity lemma.
theorem simple : IsSimpleRing T := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  obtain ⟨b,hb,hm⟩ := shortest (Module.Free.chooseBasis K B) I hI
  let f : B →ₐ[K] T := Algebra.TensorProduct.includeRight
  have h : (1:B) ∈ I.comap f.toRingHom :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hb (by rw [TwoSidedIdeal.mem_comap]; exact hm)
  rw [TwoSidedIdeal.mem_comap] at h
  change f 1 ∈ I at h
  rw [map_one] at h
  exact Or.inr (I.eq_top h)

end
end TensorLemma
open TensorProduct
noncomputable section

local notation "H" => Quaternion ℝ
def bar : H →ₐ[ℝ] Hᵐᵒᵖ where
  __ := (starRingEquiv : H ≃+* Hᵐᵒᵖ).toRingHom
  commutes' r := by
    change MulOpposite.op (star (algebraMap ℝ H r)) = MulOpposite.op (algebraMap ℝ H r)
    simp

def action : H ⊗[ℝ] H →ₐ[ℝ] Module.End ℝ H :=
  (AlgHom.mulLeftRight ℝ H).comp (Algebra.TensorProduct.map (AlgHom.id ℝ H) bar)

lemma formula (a b x : H) : action (a ⊗ₜ[ℝ] b) x = a*x*star b := by
  simp only [action,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply]
  rfl

lemma realCenter : Algebra.IsCentral ℝ H where
  out := by
    intro q h
    rw [Subalgebra.mem_center_iff] at h
    have hi := h ⟨0,1,0,0⟩
    have hj := h ⟨0,0,1,0⟩
    have h1 := congrArg (fun z : H => z.imJ) hi
    have h2 := congrArg (fun z : H => z.imK) hi
    have h3 := congrArg (fun z : H => z.imK) hj
    simp at h1 h2 h3
    refine Algebra.mem_bot.mpr ⟨q.re,?_⟩
    change (↑q.re : H) = q
    ext <;> simp <;> linarith

/-- x.ring.noncomm.quaternions.solution -/
theorem matrices : ∃ e : H ⊗[ℝ] H ≃ₐ[ℝ] Module.End ℝ H,
    (∀ a b x : H, e (a ⊗ₜ[ℝ] b) x = a*x*star b) ∧
    Nonempty (H ⊗[ℝ] H ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) := by
  let := realCenter
  let : IsSimpleRing (H ⊗[ℝ] H) := TensorLemma.simple
  have hi := action.toRingHom.injective
  have hd : Module.finrank ℝ (H ⊗[ℝ] H) = Module.finrank ℝ (Module.End ℝ H) := by
    rw [Module.finrank_tensorProduct]
    exact (Module.finrank_linearMap ℝ ℝ H H).symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := action.toLinearMap)).mp hi
  let e := AlgEquiv.ofBijective action ⟨hi,hs⟩
  let v : Module.Basis (Fin 4) ℝ H := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
  exact ⟨e,formula,⟨e.trans (LinearMap.toMatrixAlgEquiv v)⟩⟩
end
end Arche.Lessons.NoncommutativeRings.Quaternions
