import Arche.Lessons.PGroups.CentralChain

namespace Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Generators

open Subgroup Arche.Lessons.PGroups.CentralChain

variable {G : Type*} [Group G] {p n : ℕ}

private theorem grow [Finite G] (hp : p.Prime) (order : Nat.card G = p ^ n)
    {H K : Subgroup G} (h : H < K) {i : ℕ} (bound : p ^ i ≤ Nat.card H) :
    p ^ (i+1) ≤ Nat.card K := by
  have d := K.card_subgroup_dvd_card
  rw [order] at d
  obtain ⟨j, _, size⟩ := (Nat.dvd_prime_pow hp).mp d
  have lt := bound.trans_lt (card_lt_of_lt h)
  rw [size] at lt ⊢
  exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).mp lt)

private theorem enlarge {i : ℕ} (f : Fin i → G) {x : G} (hx : x ∉ closure (Set.range f)) :
    closure (Set.range f) < closure (Set.range (Fin.cons x f : Fin (i+1) → G)) := by
  rw [Fin.range_cons]
  refine lt_of_le_not_ge (closure_mono (Set.subset_insert _ _)) ?_
  exact fun h => hx (h (subset_closure (Set.mem_insert x _)))

/-- Adjoin outside elements until reaching the whole group, then pad with identities. -/
theorem adjoin (hp : p.Prime) (order : Nat.card G = p ^ n) :
    ∃ f : Fin n → G, closure (Set.range f) = ⊤ := by
  let : Finite G := Nat.finite_of_card_ne_zero (order.trans_ne (pow_ne_zero _ hp.ne_zero))
  have stage (i : ℕ) : ∃ f : Fin i → G, closure (Set.range f) = ⊤ ∨
      p ^ i ≤ Nat.card (closure (Set.range f)) := by
    induction i with
    | zero => exact ⟨Fin.elim0, .inr (by rw [pow_zero]; exact Nat.card_pos)⟩
    | succ i ih =>
      obtain ⟨f,h⟩ := ih
      by_cases done : closure (Set.range f) = ⊤
      · refine ⟨Fin.cons 1 f, .inl (top_unique ?_)⟩
        rw [← done, Fin.range_cons]
        exact closure_mono (Set.subset_insert _ _)
      obtain ⟨x,hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr done)
      exact ⟨Fin.cons x f, .inr (grow hp order (enlarge f hx.2) (h.resolve_left done))⟩
  obtain ⟨f,h⟩ := stage n
  refine ⟨f, h.elim id ?_⟩
  intro b
  apply eq_of_le_of_card_ge le_top
  rwa [card_top, order]

/-- A normal subgroup of the complementary order gives the quotient.
In the same chain, one new generator at each level suffices. -/
theorem alongChain (hp : p.Prime) (order : Nat.card G = p ^ n) :
    (∀ k ≤ n, ∃ N : Subgroup G, N.Normal ∧ Nat.card (G ⧸ N) = p ^ k) ∧
    (∃ f : Fin n → G, closure (Set.range f) = ⊤) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite G := Nat.finite_of_card_ne_zero (order.trans_ne (pow_ne_zero _ hp.ne_zero))
  obtain ⟨C,h0,hn,strict,normal,cards,_⟩ := central_chain order
  constructor
  · intro k hk
    let i : Fin (n+1) := ⟨n-k, by omega⟩
    refine ⟨C i, normal i, ?_⟩
    have q := (C i).card_mul_index
    rw [cards i, order] at q
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i.val)
    rw [← pow_add, show i.val + k = n from Nat.sub_add_cancel hk]
    exact q
  · have level (i : Fin (n+1)) : ∃ f : Fin i.val → G, closure (Set.range f) = C i := by
      induction i using Fin.induction with
      | zero => exact ⟨Fin.elim0, by rw [h0]; simp⟩
      | succ i ih =>
        obtain ⟨f, hf⟩ := ih
        have lt := strict (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
        obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_lt lt
        let f' : Fin (i.val+1) → G := Fin.cons x f
        have sub : closure (Set.range f') ≤ C i.succ := by
          rw [show Set.range f' = insert x (Set.range f) from Fin.range_cons x f]
          apply (closure_le _).mpr
          exact Set.insert_subset hx (fun y hy => lt.le (hf ▸ (subset_closure hy :
            y ∈ closure (Set.range f))))
        have bigger : C i.castSucc < closure (Set.range f') := by
          rw [← hf]
          exact enlarge f (by rwa [hf])
        refine ⟨f', eq_of_le_of_card_ge sub ?_⟩
        rw [cards i.succ]
        exact grow hp order bigger (cards i.castSucc).ge
    exact hn ▸ level (Fin.last n)

end Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Generators
