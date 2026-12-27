import Arche.Lessons.Operator.Chains

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Central

open Module LinearMap Arche.Lessons.Operator.Chains
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

def central (N : End K V) : Submodule K (End K V) where
  carrier := {S | Commute S N}
  zero_mem' := Commute.zero_left _
  add_mem' := fun h k => Commute.add_left h k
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
      have step (z : V) : N ((N ^ j.val) z) = (N ^ (j.val+1)) z := by rw [pow_succ']; rfl
      rw [mul_apply_eq_comp,mul_apply_eq_comp,hs,hb,step,step]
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

private theorem layers (d a : ℕ) :
    (∑ k ∈ Finset.range d, if k+1 ≤ a then 1 else 0) = min d a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,ih]
    split <;> omega

private theorem square_count (d : ℕ) (h : ∀ i, m i ≤ d) :
    (∑ k ∈ Finset.range d, count m (k+1)^2) = ∑ i, ∑ j, min (m i) (m j) := by
  simp only [count,sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hd : min (m i) (m j) ≤ d := (min_le_left _ _).trans (h i)
  rw [← min_eq_right hd,← layers]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

private theorem count_sum (d : ℕ) (h : ∀ i, m i ≤ d) :
    (∑ k ∈ Finset.range d, count m (k+1)) = ∑ i, m i := by
  unfold count
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (layers d (m i)).trans (min_eq_right (h i))

def loss (N : End K V) (k : ℕ) :=
  finrank K (range (N ^ k)) - finrank K (range (N ^ (k+1)))

include pos last hb in
theorem dimensions :
    finrank K (central N) = ∑ i, ∑ j, min (m i) (m j) ∧
    (∀ k, loss N k = count m (k+1)) ∧
    finrank K (central N) = ∑ k ∈ Finset.range (finrank K V), (loss N k)^2 ∧
    (∀ k, finrank K V ≤ k → loss N k = 0) ∧
    finrank K V ≤ finrank K (central N) ∧
    (0 < finrank K V → (finrank K (central N) = finrank K V ↔ Fintype.card I = 1)) := by
  obtain ⟨e,_⟩ := evaluation N m v pos last b hb
  have dim : finrank K V = ∑ i, m i := by
    simpa [Idx,Fintype.card_sigma] using finrank_eq_card_basis b
  have bound (i : I) : m i ≤ finrank K V := by
    rw [dim]
    exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have first : finrank K (central N) = ∑ i, ∑ j, min (m i) (m j) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => kernel_size N m v last b hb (m i)
  have hl (k) : loss N k = count m (k+1) := (lengths N m v last b hb k).1.symm
  have hc : finrank K (central N) = ∑ k ∈ Finset.range (finrank K V), (loss N k)^2 := by
    simp_rw [hl]
    exact first.trans (square_count m _ bound).symm
  have total : (∑ k ∈ Finset.range (finrank K V), loss N k) = finrank K V := by
    simp_rw [hl]
    exact (count_sum m _ bound).trans dim.symm
  have small (k : ℕ) (_ : k ∈ Finset.range (finrank K V)) : loss N k ≤ loss N k ^ 2 := by
    exact Nat.le_self_pow (by decide) _
  refine ⟨first,hl,hc,?_,total.symm.trans_le ((Finset.sum_le_sum small).trans_eq hc.symm),?_⟩
  · intro k hk
    rw [hl,count]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by have := bound i; omega)
  · intro hV
    rw [hc,eq_comm]
    nth_rw 1 [← total]
    constructor
    · intro he
      have eq := (Finset.sum_eq_sum_iff_of_le small).mp he 0 (Finset.mem_range.mpr hV)
      have init : loss N 0 = Fintype.card I := by
        simp [hl,count,show ∀ i, 1 ≤ m i from pos]
      rw [init] at eq
      have hi : Nonempty I := by
        by_contra! h
        simp [dim] at hV
      have := Fintype.card_pos (α := I)
      nlinarith
    · intro h
      apply Finset.sum_congr rfl
      intro k _
      have le : loss N k ≤ 1 := by
        rw [hl,count]
        exact (Finset.sum_le_sum (g := fun _ => (1 : ℕ)) (fun i _ => by split <;> omega)).trans
          (by simp [h])
      have : loss N k = 0 ∨ loss N k = 1 := by omega
      rcases this with h|h <;> rw [h] <;> decide

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Central
