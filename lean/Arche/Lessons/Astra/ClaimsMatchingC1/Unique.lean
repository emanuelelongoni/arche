import Mathlib

namespace Arche.Lessons.Astra.ClaimsMatchingC1.Unique

open Function SimpleGraph

variable {A B : Type*}

/-- An endless walk on a finite side must repeat a person. -/
lemma repeats [Finite A] [Nonempty A] (f : A → A) :
    (periodicPts f).Nonempty := by
  let a := Classical.arbitrary A
  obtain ⟨m,n,e,ne⟩ : ∃ m n, f^[m] a = f^[n] a ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] a)
  wlog h : m < n generalizing m n
  · exact this n m e.symm ne.symm (by omega)
  refine ⟨f^[m] a, mk_mem_periodicPts (n := n-m) (by omega) ?_⟩
  change f^[n-m] (f^[m] a) = _
  rw [← iterate_add_apply,Nat.sub_add_cancel h.le,e]

/-- Match each person on a loop to the next person's candidate. All
loops of the chosen successor map may be switched at once. -/
lemma second [Finite A] [Nonempty A] (R : A → B → Prop)
    (M : A ≃ B) (hM : ∀ a, R a (M a))
    (two : ∀ a, ∃ b c, R a b ∧ R a c ∧ b ≠ c) :
    ∃ N : A ≃ B, N ≠ M ∧ ∀ a, R a (N a) := by
  classical
  have alt (a : A) : ∃ x, R a (M x) ∧ x ≠ a := by
    obtain ⟨b,c,hb,hc,ne⟩ := two a
    by_cases e : b = M a
    · refine ⟨M.symm c,by simpa,?_⟩
      intro h
      exact ne (e.trans ((congrArg M h.symm).trans (M.apply_symm_apply c)))
    · exact ⟨M.symm b,by simpa, fun h => e ((M.apply_symm_apply b).symm.trans (congrArg M h))⟩
  choose f hf using alt
  let g := fun x => if x ∈ periodicPts f then f x else x
  have h := bijOn_periodicPts f
  have inj : Injective g := by
    intro x y e
    unfold g at e
    split_ifs at e with hx hy hy
    · exact h.injOn hx hy e
    · exact False.elim (hy (e ▸ h.mapsTo hx))
    · exact False.elim (hx (e.symm ▸ h.mapsTo hy))
    · exact e
  let N := (Equiv.ofBijective g inj.bijective_of_finite).trans M
  refine ⟨N,?_,?_⟩
  · intro e
    obtain ⟨x,hx⟩ := repeats f
    have eq : M (g x) = M x := DFunLike.congr_fun e x
    exact (hf x).2 (by simpa [g,hx] using M.injective eq)
  · intro a
    change R a (M (g a))
    unfold g
    split
    · exact (hf a).1
    · exact hM a

theorem two_candidates [Finite A] [Nonempty A] (R : A → B → Prop)
    (M : A ≃ B) (hM : ∀ a, R a (M a)) :
    ((∀ a, ∃ b c, R a b ∧ R a c ∧ b ≠ c) →
      ∃ N : A ≃ B, N ≠ M ∧ ∀ a, R a (N a)) ∧
    ((∀ N : A ≃ B, (∀ a, R a (N a)) → N = M) → ∃ a, ∃! b, R a b) := by
  refine ⟨second R M hM,fun only => ?_⟩
  by_contra none
  have two (a) : ∃ b c, R a b ∧ R a c ∧ b ≠ c := by
    by_contra no
    exact none ⟨a,M a,hM a,fun b hb => by_contra fun ne => no ⟨b,M a,hb,hM a,ne⟩⟩
  obtain ⟨N,ne,hN⟩ := second R M hM two
  exact ne (only N hN)

/-- After cancelling common edges the two matchings form disjoint
cycles. A tree rules out every edge of this symmetric difference. -/
theorem tree_once [Finite A] (G : SimpleGraph A) (ht : G.IsTree)
    (M N : G.Subgraph) (hm : M.IsPerfectMatching) (hn : N.IsPerfectMatching) : M = N := by
  let D := symmDiff M.spanningCoe N.spanningCoe
  have hd : D.IsCycles := hm.symmDiff_isCycles hn
  have sub : D ≤ G := symmDiff_le_sup.trans (sup_le M.spanningCoe_le N.spanningCoe_le)
  have ac := ht.isAcyclic.anti sub
  have bot : D = ⊥ := by
    apply eq_bot_iff.mpr
    intro x y hxy
    obtain ⟨_,p,hp,_⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
      ⟨hxy, hd.reachable_deleteEdges hxy⟩
    exact False.elim (ac p hp)
  exact Subgraph.ext (hm.2.verts_eq_univ.trans hn.2.verts_eq_univ.symm)
    (Subgraph.spanningCoe_inj.mp (symmDiff_eq_bot.mp bot))

end Arche.Lessons.Astra.ClaimsMatchingC1.Unique
