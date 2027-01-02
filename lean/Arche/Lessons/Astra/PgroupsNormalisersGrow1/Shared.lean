import Mathlib

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Shared
variable {G : Type*} [Group G] {p n k d : ℕ} {H M : Subgroup G}

/-- Only indices zero through d are part of the chain. -/
def Chain (p k d : ℕ) (H M : Subgroup G) : Prop :=
  ∃ f : ℕ → Subgroup G, f 0 = H ∧ f d = M ∧
    (∀ i ≤ d, Nat.card (f i) = p^(k+i)) ∧
    ∀ i < d, f i < f (i+1) ∧ ((f i).subgroupOf (f (i+1))).Normal ∧
      (f i).relIndex (f (i+1)) = p

def Result (p n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal ∧ ∀ k : ℕ, Nat.card H = p^k →
    k ≤ n ∧ Chain p k (n-k) H ⊤ ∧ (k < n →
      ∃ K : Subgroup G, H < K ∧ (H.subgroupOf K).Normal ∧ H.relIndex K = p ∧
        Nat.card K = p^(k+1))

theorem zero (h : Nat.card H = p^k) : Chain p k 0 H H := by
  refine ⟨fun _ => H,rfl,rfl,?_,by simp⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h

theorem index [Finite G] (le : H ≤ M) (h : Nat.card H = p^k)
    (m : Nat.card M = p^(k+1)) : H.relIndex M = p := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
  have he := H.relIndex_mul_card M
  rw [inf_eq_left.mpr le] at he
  rw [he,m,h,pow_succ,mul_comm]

theorem subnormal (h : Chain p k d H M) (hm : M.IsSubnormal) : H.IsSubnormal := by
  obtain ⟨f,h0,hd,_,hs⟩ := h
  have aux (i : ℕ) (hi : i ≤ d) : (f i).IsSubnormal := by
    induction hi using Nat.decreasingInduction with
    | self => rwa [hd]
    | of_succ i hi ih => exact .step _ _ (hs i hi).1.le ih (hs i hi).2.1
  exact h0 ▸ aux 0 (Nat.zero_le _)

theorem conclude [Finite G] [Fact p.Prime] (hG : Nat.card G = p^n)
    (make : ∀ (H : Subgroup G) (k : ℕ), Nat.card H = p^k → k ≤ n → Chain p k (n-k) H ⊤) :
    Result p n G := by
  intro A
  have bound (k : ℕ) (h : Nat.card A = p^k) : k ≤ n := by
    by_contra! hlt
    have := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt
    rw [← hG,← h] at this
    exact this.not_ge A.card_le_card_group
  obtain ⟨j,hj⟩ := ((IsPGroup.of_card hG).to_subgroup A).exists_card_eq
  refine ⟨subnormal (make A j hj (bound j hj)) .top, ?_⟩
  intro k hk
  have h := make A k hk (bound k hk)
  refine ⟨bound k hk,h,fun hlt => ?_⟩
  obtain ⟨f,h0,_,hc,hs⟩ := h
  rw [← h0]
  have s := hs 0 (by omega)
  exact ⟨f 1,s.1,s.2.1,s.2.2,hc 1 (by omega)⟩

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Shared
