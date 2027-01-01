import Mathlib

/-! Certificate of `x.grp.homs.simple-groups.12.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.OneMaximalNormal

universe u

open scoped Pointwise

namespace Exercise13

/-- A maximal normal subgroup of `G` is a normal subgroup `M ≠ G` such that no normal
subgroup `L` of `G` satisfies `M < L < G`. -/
def IsMaximalNormal {G : Type u} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ L : Subgroup G, L.Normal → M < L → L = ⊤

/-- Every proper normal subgroup of a finite group lies in a maximal normal subgroup. -/
lemma exists_isMaximalNormal_ge {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) (hN : N.Normal) (hNtop : N ≠ ⊤) :
    ∃ M : Subgroup G, IsMaximalNormal M ∧ N ≤ M := by
  suffices h : ∀ n : ℕ, ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N.index = n →
      ∃ M : Subgroup G, IsMaximalNormal M ∧ N ≤ M by
    exact h N.index N hN hNtop rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro k ih N hN hNtop hNindex
  by_cases hmax : IsMaximalNormal N
  · exact ⟨N, hmax, le_rfl⟩
  · have hex : ∃ L : Subgroup G, L.Normal ∧ N < L ∧ L ≠ ⊤ := by
      by_contra h
      apply hmax
      refine ⟨hN, hNtop, ?_⟩
      intro L hLnorm hNL
      by_contra hLtop
      exact h ⟨L, hLnorm, hNL, hLtop⟩
    obtain ⟨L, hLnorm, hNL, hLtop⟩ := hex
    have hle : N ≤ L := le_of_lt hNL
    have hrel_gt : 1 < N.relIndex L := by
      rw [Subgroup.relIndex]
      refine Subgroup.one_lt_index_of_ne_top ?_
      intro htop
      rw [Subgroup.subgroupOf_eq_top] at htop
      exact (ne_of_lt hNL) (le_antisymm hle htop)
    have hLindex_lt : L.index < N.index := by
      have hmul : N.relIndex L * L.index = N.index := Subgroup.relIndex_mul_index hle
      have hLne : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hLpos : 0 < L.index := Nat.pos_of_ne_zero hLne
      have h1 : L.index * 1 < L.index * N.relIndex L :=
        Nat.mul_lt_mul_of_pos_left hrel_gt hLpos
      rw [mul_one] at h1
      rw [mul_comm L.index (N.relIndex L)] at h1
      rwa [hmul] at h1
    rw [hNindex] at hLindex_lt
    obtain ⟨M, hMmax, hLM⟩ := ih L.index hLindex_lt L hLnorm hLtop rfl
    exact ⟨M, hMmax, hle.trans hLM⟩

/-- Two different maximal normal subgroups multiply to the whole group. -/
lemma sup_eq_top_of_isMaximalNormal {G : Type u} [Group G] {M N : Subgroup G}
    (hM : IsMaximalNormal M) (hN : IsMaximalNormal N) (hMN : M ≠ N) :
    M ⊔ N = ⊤ := by
  have hsup_normal : (M ⊔ N).Normal := by
    haveI : M.Normal := hM.1
    haveI : N.Normal := hN.1
    infer_instance
  have hlt : M < M ⊔ N := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro hsup_eq
    have hNleM : N ≤ M := by
      intro x hx
      have hx' : x ∈ M ⊔ N := mem_sup_right hx
      rwa [← hsup_eq] at hx'
    have hNltM : N < M := lt_of_le_of_ne hNleM (Ne.symm hMN)
    have hMtop : M = ⊤ := hN.2.2 M hM.1 hNltM
    exact hM.2.1 hMtop
  exact hM.2.2 (M ⊔ N) hsup_normal hlt

/-- If a subgroup supremum is the whole group, the pointwise product is the whole set. -/
lemma mul_eq_univ_of_sup_eq_top {G : Type u} [Group G] {M N : Subgroup G} [N.Normal]
    (h : M ⊔ N = ⊤) : (M : Set G) * (N : Set G) = (Set.univ : Set G) := by
  rw [← Subgroup.mul_normal M N, h, Subgroup.coe_top]

end Exercise13

theorem main : ∀ (G : Type u) [Group G] [Finite G] [Nontrivial G],
    (∃! M : Subgroup G, Exercise13.IsMaximalNormal M) ↔
      (∀ M N : Subgroup G, M.Normal → N.Normal → M ≠ ⊤ → N ≠ ⊤ →
        (M : Set G) * (N : Set G) ≠ Set.univ) := by
  intro G hG hFin hNt
  constructor
  · rintro ⟨U, hU, huniq⟩ M N hMnorm hNnorm hMtop hNtop
    obtain ⟨U₁, hU₁, hMleU₁⟩ := Exercise13.exists_isMaximalNormal_ge M hMnorm hMtop
    have hU₁eq : U₁ = U := huniq U₁ hU₁
    have hMleU : M ≤ U := by rwa [hU₁eq] at hMleU₁
    obtain ⟨U₂, hU₂, hNleU₂⟩ := Exercise13.exists_isMaximalNormal_ge N hNnorm hNtop
    have hU₂eq : U₂ = U := huniq U₂ hU₂
    have hNleU : N ≤ U := by rwa [hU₂eq] at hNleU₂
    intro hprod
    have hsub : ((M : Set G) * (N : Set G)) ⊆ (U : Set G) := by
      rintro x ⟨m, hm, n, hn, rfl⟩
      exact U.mul_mem (hMleU hm) (hNleU hn)
    have hsub' : (Set.univ : Set G) ⊆ (U : Set G) := by
      rw [← hprod]
      exact hsub
    have hUniv : (U : Set G) = Set.univ := by
      ext x
      exact ⟨fun _ => Set.mem_univ x, fun _ => hsub' (Set.mem_univ x)⟩
    exact hU.2.1 ((Subgroup.coe_eq_univ).mp hUniv)
  · intro hno
    have hbot : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
    obtain ⟨U, hUmax, _⟩ :=
      Exercise13.exists_isMaximalNormal_ge (⊥ : Subgroup G) inferInstance hbot
    refine ⟨U, hUmax, ?_⟩
    intro V hV
    by_contra hVU
    have hUV : U ≠ V := Ne.symm hVU
    have hsup : U ⊔ V = ⊤ :=
      Exercise13.sup_eq_top_of_isMaximalNormal hUmax hV hUV
    haveI : V.Normal := hV.1
    have hmul : (U : Set G) * (V : Set G) = Set.univ :=
      Exercise13.mul_eq_univ_of_sup_eq_top hsup
    exact hno U V hUmax.1 hV.1 hUmax.2.1 hV.2.1 hmul

end Arche.Lessons.EasyPieces.OneMaximalNormal
