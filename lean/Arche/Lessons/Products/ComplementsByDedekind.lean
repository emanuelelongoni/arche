import Mathlib.GroupTheory.Complement

namespace Arche.Lessons.Products.ComplementsByDedekind

open scoped Pointwise

variable {G : Type*} [Group G]

def split (N H : Subgroup G) : Prop :=
  (N : Set G) * (H : Set G) = Set.univ ∧ N ⊓ H = ⊥

-- Read Dedekind's equality inside the intermediate group.
private theorem restrictProduct (A B C : Subgroup G) (inc : A ≤ C)
    (full : (A : Set G) * (B : Set G) = Set.univ) :
    (A.subgroupOf C : Set C) * (B.subgroupOf C : Set C) = Set.univ := by
  have prod := Subgroup.mul_inf_assoc A B C inc
  rw [full, Set.univ_inter] at prod
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.mp (prod.symm ▸ x.property :
    (x : G) ∈ (A : Set G) * (↑(B ⊓ C) : Set G))
  exact Set.mem_mul.mpr ⟨⟨a, inc ha⟩, ha, ⟨b, hb.2⟩, hb.1, Subtype.ext e⟩

theorem certificate (N H : Subgroup G) [N.Normal] (c : split N H) :
    (∀ K : Subgroup G, N ≤ K →
      (N.subgroupOf K).Normal ∧ split (N.subgroupOf K) (H.subgroupOf K)) ∧
    (∀ L : Subgroup G, H ≤ L →
      (N.subgroupOf L).Normal ∧ split (N.subgroupOf L) (H.subgroupOf L)) ∧
    (∀ M : Subgroup G, ∀ [M.Normal], M ≤ N →
      let q := QuotientGroup.mk' M
      (N.map q).Normal ∧ split (N.map q) (H.map q)) := by
  have meet (C : Subgroup G) : N.subgroupOf C ⊓ H.subgroupOf C = ⊥ := by
    apply bot_unique
    intro x hx
    have both : (x : G) ∈ N ⊓ H := ⟨hx.1, hx.2⟩
    rw [c.2, Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  refine ⟨?_, ?_, ?_⟩
  · -- s1
    intro K inc
    exact ⟨inferInstance, restrictProduct N H K inc c.1, meet K⟩
  · -- s2
    intro L inc
    have hn : (H : Set G) * (N : Set G) = Set.univ :=
      (Subgroup.set_mul_normal_comm H N).trans c.1
    have prod := restrictProduct H N L inc hn
    have : (N.subgroupOf L).Normal := by
      constructor
      intro n hn' l
      exact ‹N.Normal›.conj_mem n hn' l
    rw [Subgroup.set_mul_normal_comm] at prod
    exact ⟨inferInstance, prod, meet L⟩
  · -- s3: the image of H consists of the cosets hM, i.e. HM/M.
    intro M normal inc
    let q := QuotientGroup.mk' M
    have onto := QuotientGroup.mk'_surjective M
    refine ⟨Subgroup.Normal.map ‹N.Normal› q onto, ?_, ?_⟩
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      obtain ⟨g, rfl⟩ := onto x
      obtain ⟨n, hn, h, hh, rfl⟩ := Set.mem_mul.mp (Set.eq_univ_iff_forall.mp c.1 g)
      exact Set.mem_mul.mpr ⟨q n, ⟨n, hn, rfl⟩, q h, ⟨h, hh, rfl⟩, (q.map_mul n h).symm⟩
    · apply bot_unique
      rintro x ⟨⟨n, hn, en⟩, ⟨h, hh, eh⟩⟩
      have diff : n⁻¹ * h ∈ M := QuotientGroup.eq.mp (en.trans eh.symm)
      have hN := N.mul_mem hn (inc diff)
      rw [mul_inv_cancel_left] at hN
      have both : h ∈ N ⊓ H := ⟨hN, hh⟩
      rw [c.2, Subgroup.mem_bot] at both
      rw [both, map_one] at eh
      exact Subgroup.mem_bot.mpr eh.symm

#print axioms certificate
end Arche.Lessons.Products.ComplementsByDedekind
