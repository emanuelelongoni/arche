import Mathlib
namespace Arche.Lessons.NoncommutativeRings.SkolemNoether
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

variable {K A B C : Type*} [Field K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C] [FiniteDimensional K A]

lemma decompose [IsSimpleRing C] [IsArtinianRing C] (S : Ideal C) [IsSimpleModule C S]
    (ρ : C →ₐ[K] Module.End K A) :
    ∃ n : ℕ, ∃ e : A ≃ₗ[K] (Fin n → S), ∀ c x, e (ρ c x) = c • e x := by
  let _ : Module C A := Module.compHom A ρ.toRingHom
  have : IsScalarTower K C A := by
    constructor
    intro k c x
    change ρ (k • c) x = k • ρ c x
    rw [map_smul]; rfl
  have := Module.Finite.of_restrictScalars_finite K C A
  obtain ⟨n,⟨e⟩⟩ := ((IsSimpleRing.isIsotypic C C).isIsotypicOfType A S).linearEquiv_fun
  exact ⟨n,e.restrictScalars K,fun c x => e.map_smul c x⟩

lemma sameDimension [IsSimpleRing C] [FiniteDimensional K C]
    (ρ σ : C →ₐ[K] Module.End K A) :
    ∃ e : A ≃ₗ[K] A, ∀ c x, e (ρ c x) = σ c (e x) := by
  have := IsArtinianRing.of_finite K C
  obtain ⟨_,_,S,hS,_⟩ := (IsSimpleRing.isIsotypic C C).linearEquiv_fun
  obtain ⟨n,e,he⟩ := decompose S ρ
  obtain ⟨m,d,hd⟩ := decompose S σ
  have h := e.finrank_eq.symm.trans d.finrank_eq
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := IsSimpleModule.nontrivial C S
  have hnm : n = m := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := S)) h
  subst m
  refine ⟨e.trans d.symm,fun c x => d.injective ?_⟩
  simp [hd,he]

variable [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B]
def act (f : B →ₐ[K] A) : A ⊗[K] Bᵐᵒᵖ →ₐ[K] Module.End K A :=
  (AlgHom.mulLeftRight K A).comp (Algebra.TensorProduct.map (AlgHom.id K A) (AlgHom.op f))

lemma intertwine (f g : B →ₐ[K] A) :
    ∃ e : A ≃ₗ[K] A, ∀ a x b, e (a*x*f b) = a*e x*g b := by
  have := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  have : IsSimpleRing (A ⊗[K] Bᵐᵒᵖ) := TensorLemma.simple
  obtain ⟨e,he⟩ := sameDimension (act f) (act g)
  refine ⟨e,fun a x b => ?_⟩
  specialize he (a ⊗ₜ[K] MulOpposite.op b) x
  simp only [act,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply] at he
  exact he

/-- ring.noncomm.skolem-noether.proof -/
theorem conjugate (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b, g b = ↑u * f b * ↑u⁻¹ := by
  obtain ⟨e,he⟩ := intertwine f g
  let w := e 1
  have hw (a : A) : e a = a*w := by simpa [w] using he a 1 1
  obtain ⟨a,ha⟩ := e.surjective 1
  rw [hw] at ha
  have hwa : w*a = 1 := by
    apply e.injective
    rw [hw,hw,mul_assoc,ha,mul_one,one_mul]
  let u : Aˣ := ⟨a,w,ha,hwa⟩
  refine ⟨u,fun b => ?_⟩
  have hb : f b * w = w * g b := by
    rw [← hw]
    simpa [w] using he 1 1 b
  change g b = a * f b * w
  rw [mul_assoc,hb,← mul_assoc,ha,one_mul]

/-- ring.noncomm.skolem-noether.proof, automorphisms. -/
theorem inner (g : A ≃ₐ[K] A) : ∃ u : Aˣ, ∀ b, g b = ↑u * b * ↑u⁻¹ :=
  conjugate (AlgHom.id K A) g.toAlgHom
end
end Arche.Lessons.NoncommutativeRings.SkolemNoether
