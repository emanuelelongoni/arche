import Mathlib
namespace Arche.Lessons.NoncommutativeRings.CentralTensor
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

-- Length counts distinct right factors. Repeated factors combine by bilinearity.
def LengthIn (I : TwoSidedIdeal T) (n : ℕ) : Prop :=
  ∃ (s : Finset B) (c : B → A), s.card = n ∧
    (∑ b ∈ s, c b ⊗ₜ[K] b) ∈ I ∧ (∑ b ∈ s, c b ⊗ₜ[K] b) ≠ 0

omit [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B] in
lemma lengthOf (I : TwoSidedIdeal T) (z : T) (hz : z ∈ I) (hn : z ≠ 0) :
    LengthIn I (E z).support.card := by
  classical
  let c := Function.extend e (E z) (fun _ => 0)
  have he : (∑ b ∈ (E z).support.image e, c b ⊗ₜ[K] b) = z := by
    rw [Finset.sum_image e.injective.injOn]
    conv_rhs => rw [← (E).symm_apply_apply z,equivFinsuppOfBasisRight_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show c (e i) = E z i from e.injective.extend_apply _ _ _]
  exact ⟨_,c,Finset.card_image_of_injective _ e.injective,he.symm ▸ hz,he.symm ▸ hn⟩

set_option maxHeartbeats 800000 in
omit [IsSimpleRing B] in
lemma shortest (I : TwoSidedIdeal T) (hI : I ≠ ⊥) :
    ∃ b : B, b ≠ 0 ∧ (1:A) ⊗ₜ[K] b ∈ I := by
  classical
  obtain ⟨x,hx,h0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have ex : ∃ n, LengthIn I n :=
    ⟨_,lengthOf (Module.Free.chooseBasis K B) I x hx (fun h => h0 (h.symm ▸ TwoSidedIdeal.zero_mem _))⟩
  obtain ⟨s,c,hm,hz,hn⟩ := Nat.find_spec ex
  let z := ∑ b ∈ s, c b ⊗ₜ[K] b
  have li : LinearIndepOn K id (s : Set B) := by
    rw [linearIndepOn_iff_notMem_span]
    intro b hb hd
    have hd' : b ∈ Submodule.span K (↑(s.erase b) : Set B) := by
      rw [Finset.coe_erase]
      change b ∈ Submodule.span K (id '' ((s : Set B) \ {b})) at hd
      rwa [Set.image_id] at hd
    obtain ⟨r,_,hr⟩ := (Submodule.mem_span_finset (R := K) (s := s.erase b)).mp hd'
    have eq : (∑ y ∈ s.erase b, (c y + r y • c b) ⊗ₜ[K] y) = z := by
      simp only [add_tmul,smul_tmul,Finset.sum_add_distrib,← tmul_sum,hr]
      exact Finset.sum_erase_add s (fun y => c y ⊗ₜ[K] y) hb
    have small : LengthIn I (s.erase b).card :=
      ⟨_,fun y => c y + r y • c b,rfl,eq.symm ▸ hz,eq.symm ▸ hn⟩
    exact (Nat.find_min' ex small).not_gt (hm ▸ Finset.card_erase_lt_of_mem hb)
  let d := Module.Basis.extend li
  let P := equivFinsuppOfBasisRight (M := A) d
  have bound : (P z).support.card ≤ s.card := by
    refine Finset.card_le_card_of_injOn d ?_ d.injective.injOn
    intro j hj
    by_contra h
    apply (Finsupp.mem_support_iff.mp hj)
    unfold z
    rw [map_sum,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    let k : li.extend (Set.subset_univ _) := ⟨b,Module.Basis.subset_extend li hb⟩
    have hk : d k = b := Module.Basis.extend_apply_self li k
    have hne : k ≠ j := by rintro rfl; exact h (hk.symm ▸ hb)
    rw [show P = equivFinsuppOfBasisRight (M := A) d from rfl,
      equivFinsuppOfBasisRight_apply_tmul_apply,← hk,d.repr_self,Finsupp.single_eq_of_ne hne.symm,
      zero_smul]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((P).injective.ne hn |>.trans_eq (map_zero (P)))
  obtain ⟨u,hu,h1,hs⟩ := normalize d I z hz i (Finsupp.mem_support_iff.mp hi)
  have comm : ∀ a : A, (a ⊗ₜ[K] (1:B))*u = u*(a ⊗ₜ[K] (1:B)) := by
    intro a
    let t := a ⊗ₜ[K] (1:B)
    let v := t*u-u*t
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left t u hu) (I.mul_mem_right u t hu)
    have sub : (P v).support ⊂ (P z).support := by
      constructor
      · intro j hj
        contrapose hj
        simp only [Finsupp.mem_support_iff, ne_eq, not_not] at *
        simp [v,t,P,left,right,hs j hj]
      · intro hh
        have := hh hi
        simp [v,t,P,left,right,h1] at this
    apply sub_eq_zero.mp
    by_contra h
    exact (Nat.find_min' ex (lengthOf d I v hv h)).not_gt
      (lt_of_lt_of_le (Finset.card_lt_card sub) (bound.trans_eq hm))
  obtain ⟨b,hb⟩ := collapse d u comm
  refine ⟨b,?_,hb ▸ hu⟩
  rintro rfl
  simp [hb] at h1

/-- ring.noncomm.central-tensor.proof, steps 1–3. -/
theorem simple : IsSimpleRing T := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  obtain ⟨b,hb,hm⟩ := shortest I hI
  let f : B →ₐ[K] T := Algebra.TensorProduct.includeRight
  have h : (1:B) ∈ I.comap f.toRingHom :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hb (by rw [TwoSidedIdeal.mem_comap]; exact hm)
  rw [TwoSidedIdeal.mem_comap] at h
  change f 1 ∈ I at h
  rw [map_one] at h
  exact Or.inr (I.eq_top h)

/-- ring.noncomm.central-tensor.proof, step 4. -/
theorem center (z : T) : z ∈ Subalgebra.center K T ↔
    ∃ b ∈ Subalgebra.center K B, z = (1:A) ⊗ₜ[K] b := by
  classical
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := collapse (Module.Free.chooseBasis K B) z (fun _ => h _)
    refine ⟨b,Subalgebra.mem_center_iff.mpr ?_,rfl⟩
    intro c
    apply Algebra.TensorProduct.includeRight_injective (A := A) (algebraMap K A).injective
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using h ((1:A) ⊗ₜ[K] c)
  · rintro ⟨b,hb,rfl⟩ y
    induction y using TensorProduct.inductionOn with
    | tmul a c => simp [Algebra.TensorProduct.tmul_mul_tmul,Subalgebra.mem_center_iff.mp hb c]
    | add x y hx hy => rw [add_mul,mul_add,hx,hy]
/-- ring.noncomm.central-tensor.proof, centrality corollary. -/
theorem central [Algebra.IsCentral K B] : Algebra.IsCentral K T where
  out := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := (center z).mp hz
    obtain ⟨k,rfl⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hb)
    exact Algebra.mem_bot.mpr ⟨k,(Algebra.TensorProduct.includeRight
      (A := A) (B := B) (R := K)).commutes k |>.symm⟩
/-- ring.noncomm.central-tensor.proof, including both centre assertions. -/
theorem tensor : IsSimpleRing T ∧
    (∀ z : T, z ∈ Subalgebra.center K T ↔ ∃ b ∈ Subalgebra.center K B, z = (1:A) ⊗ₜ[K] b) ∧
    (Algebra.IsCentral K B → Algebra.IsCentral K T) :=
  ⟨simple,center,fun _ => central⟩
end
end Arche.Lessons.NoncommutativeRings.CentralTensor
