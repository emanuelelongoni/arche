import Arche.Lessons.Operator.Chains

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Central

open Module LinearMap Arche.Lessons.Operator.Chains
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

def central (N : End K V) : Submodule K (End K V) where
  carrier := {S | Commute S N}
  zero_mem' := Commute.zero_left _
  add_mem' := fun _ _ h k => Commute.add_left h k
  smul_mem' := fun c _ h => Commute.smul_left h c

variable (N : End K V) (m : I → ℕ) (v : I → V)
  (pos : ∀ i, 0 < m i) (last : ∀ i, (N ^ m i) (v i) = 0)
  (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (N ^ j.val) (v i))

omit [Fintype I] in
private lemma push (S : central N) (x : V) (j : ℕ) :
    S.val ((N ^ j) x) = (N ^ j) (S.val x) :=
  DFunLike.congr_fun ((show Commute S.val N from S.property).pow_right j).eq x

omit [Fintype I] in
include pos last hb in
theorem evaluation :
    ∃ e : central N ≃ₗ[K] (∀ i, ker (N ^ m i)), ∀ S i, (e S i).val = S.val (v i) := by
  let E : central N →ₗ[K] (∀ i, ker (N ^ m i)) := {
    toFun S i := ⟨S.val (v i),by rw [mem_ker,← push,last,map_zero]⟩
    map_add' S T := rfl
    map_smul' c S := rfl }
  have inj : Function.Injective E := by
    intro S T he
    apply Subtype.ext
    apply b.ext
    rintro ⟨i,j⟩
    have eq : S.val (v i) = T.val (v i) := congrArg Subtype.val (congrFun he i)
    rw [hb,push,push,eq]
  have surj : Function.Surjective E := by
    intro w
    let S := b.constr K (fun a : Idx m => (N ^ a.2.val) (w a.1).val)
    have hs (i : I) (j : Fin (m i)) : S (b ⟨i,j⟩) = (N ^ j.val) (w i).val :=
      b.constr_basis K _ _
    have com : Commute S N := by
      change S * N = N * S
      apply b.ext
      rintro ⟨i,j⟩
      rw [mul_apply_eq_comp,mul_apply_eq_comp,hs,hb,← mul_apply_eq_comp,← pow_succ',
        ← mul_apply_eq_comp,← pow_succ']
      by_cases hj : j.val + 1 < m i
      · have ht := hs i ⟨_,hj⟩
        rw [hb] at ht
        exact ht
      · rw [show j.val+1 = m i by omega,last,map_zero,show (N ^ m i) (w i).val = 0 from (w i).property]
    refine ⟨⟨S,com⟩,?_⟩
    funext i
    apply Subtype.ext
    change S (v i) = _
    simpa [hb] using hs i ⟨0,pos i⟩
  exact ⟨LinearEquiv.ofBijective E ⟨inj,surj⟩,fun _ _ => rfl⟩

variable [FiniteDimensional K V]

include last hb in
theorem kernel_size (k : ℕ) : finrank K (ker (N ^ k)) = ∑ i, min k (m i) := by
  have h := finrank_range_add_finrank_ker (N ^ k)
  rw [tailRank N m v last b hb,finrank_eq_card_basis b] at h
  simp only [Idx,Fintype.card_sigma,Fintype.card_fin] at h
  apply Nat.add_left_cancel (n := ∑ i, (m i - k))
  rw [h,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega
