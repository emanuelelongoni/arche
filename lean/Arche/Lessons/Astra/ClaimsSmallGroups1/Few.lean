import Mathlib

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Few
set_option autoImplicit false

open Subgroup

theorem generators (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, S.card ≤ Nat.log 2 (Nat.card G) ∧
      closure (S : Set G) = ⊤ ∧ Submonoid.closure (S : Set G) = ⊤ := by
  classical
  letI := Fintype.ofFinite G
  let F := univ.filter (fun S : Finset G => 2^S.card ≤ Nat.card (closure (S : Set G)))
  have empty : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [card_empty,pow_zero]
    exact Nat.card_pos
  obtain ⟨S,hS,maxi⟩ := exists_max_image F Finset.card empty
  have lower := (mem_filter.mp hS).2
  have full : closure (S : Set G) = ⊤ := by
    by_contra h
    obtain ⟨x,hx⟩ : ∃ x : G, x ∉ closure (S : Set G) := by
      by_contra! h'
      exact h (eq_top_iff'.mpr h')
    have miss : x ∉ S := fun hs => hx (subset_closure hs)
    have lt : closure (S : Set G) < closure (↑(insert x S) : Set G) := by
      refine lt_of_le_not_ge (closure_mono (fun y hy => mem_insert_of_mem hy)) ?_
      exact fun le => hx (le (subset_closure (mem_insert_self _ _)))
    have growth := Subgroup.card_lt_of_lt lt
    obtain ⟨k,hk⟩ := Subgroup.card_dvd_of_le lt.le
    have big : 2 ≤ k := by
      by_contra! h'
      interval_cases k <;> simp_all
    have step : insert x S ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hk,card_insert_of_notMem miss,pow_succ]
      exact Nat.mul_le_mul lower big
    have e := maxi _ step
    rw [card_insert_of_notMem miss] at e
    omega
  rw [full,Subgroup.card_top] at lower
  refine ⟨S,Nat.le_log_of_pow_le (by decide) lower,full,?_⟩
  rw [← Subgroup.closure_toSubmonoid_of_finite,full]
  rfl

abbrev Code (n : ℕ) := Fin (Nat.log 2 n) → Equiv.Perm (Fin n)

theorem encode (G : Type*) [Group G] [Finite G] {n : ℕ} (card : Nat.card G = n) :
    ∃ c : Code n, Nonempty (G ≃* closure (Set.range c)) := by
  classical
  letI := Fintype.ofFinite G
  let e : G ≃ Fin n := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  have inj : Function.Injective f := by
    intro x y he
    have same := e.permCongrHom.injective he
    have eq : x * 1 = y * 1 := DFunLike.congr_fun same 1
    simpa using eq
  obtain ⟨S,hS,gen,_⟩ := generators G
  rw [card] at hS
  let b : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let a : Fin (Nat.log 2 n) → G := fun j =>
    if h : j.val < S.card then (b.symm ⟨j.val,h⟩).val else 1
  have sub : (S : Set G) ⊆ Set.range a := by
    intro x hx
    let j := b ⟨x,hx⟩
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hS⟩,?_⟩
    simp [a,j,j.isLt]
  have all : closure (Set.range a) = ⊤ := top_unique (gen ▸ closure_mono sub)
  have eq : f.range = closure (Set.range (f ∘ a)) := by
    rw [Set.range_comp, ← MonoidHom.map_closure,all,Subgroup.map_top]
  exact ⟨f ∘ a,⟨(MulEquiv.ofInjective inj).trans (MulEquiv.subgroupCongr eq)⟩⟩

end Arche.Lessons.Astra.ClaimsSmallGroups1.Few
