import Arche.Lessons.GroupSeries.FactorTools

namespace Arche.Lessons.Astra.SeriesJordanHolder1.Diamond

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Subgroup QuotientGroup

variable {G : Type*} [Group G] {M N : Subgroup G} [M.Normal] [N.Normal]

private theorem transport {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsSimpleGroup A) : IsSimpleGroup B :=
  have : Nontrivial B := e.symm.toEquiv.nontrivial
  IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective

private theorem simple : MaximalNormal M ↔ IsSimpleGroup (G ⧸ M) := by
  obtain ⟨e⟩ := factor_top_equiv M
  constructor
  · rintro ⟨hn,hp,hm⟩
    have h := (factorHas_isSimpleGroup_iff (H := ⊤) (K := M) le_top).mpr
      ⟨normal_of_normal hn,lt_top_iff_ne_top.mpr hp,fun X h _ hx =>
        hm X ⟨fun x hg g => normalIn_iff.mp hx g trivial x hg trivial⟩ h⟩
    exact transport e h.2
  · intro h
    obtain ⟨_,hlt,hm⟩ := (factorHas_isSimpleGroup_iff (H := ⊤) (K := M) le_top).mp
      ⟨inferInstance,transport e.symm h⟩
    exact ⟨inferInstance,hlt.ne,fun X hx h => hm X h le_top (normal_of_normal hx)⟩

def pair (M N : Subgroup G) [M.Normal] [N.Normal] :
    G →* (G ⧸ M) × (G ⧸ N) := (mk' M).prod (mk' N)

lemma kernel : (pair M N).ker = M ⊓ N := by
  ext x
  rw [MonoidHom.mem_ker,mem_inf]
  change ((x : G ⧸ M), (x : G ⧸ N)) = (1,1) ↔ _
  rw [Prod.mk.injEq,eq_one_iff,eq_one_iff]

/-- Here M.subgroupOf N is the intersection viewed in N. -/
def Claim (M N : Subgroup G) [M.Normal] [N.Normal] : Prop :=
  (∀ x : G, ∃ m ∈ M, ∃ n ∈ N, m*n = x) ∧
  Nonempty ((G ⧸ M) ≃* (N ⧸ M.subgroupOf N)) ∧
  Nonempty ((G ⧸ N) ≃* (M ⧸ N.subgroupOf M)) ∧
  MaximalNormal (N.subgroupOf M) ∧ MaximalNormal (M.subgroupOf N) ∧
  ∃ e : G ⧸ (M ⊓ N) ≃* ((G ⧸ M) × (G ⧸ N)), ∀ x : G, e (mk x) = pair M N x

private theorem finish (hm : MaximalNormal M) (hn : MaximalNormal N)
    (full : M ⊔ N = ⊤)
    (a : (N ⧸ M.subgroupOf N) ≃* G ⧸ M)
    (b : (M ⧸ N.subgroupOf M) ≃* G ⧸ N)
    (sur : Function.Surjective (pair M N)) : Claim M N := by
  refine ⟨fun x => mem_sup_of_normal_right.mp (full.symm ▸ mem_top x),⟨a.symm⟩,⟨b.symm⟩,
    simple.mpr (transport b.symm (simple.mp hn)),simple.mpr (transport a.symm (simple.mp hm)),
    (quotientMulEquivOfEq kernel.symm).trans (quotientKerEquivOfSurjective _ sur),fun _ => rfl⟩

omit [M.Normal] [N.Normal] in
private theorem not_le (hm : MaximalNormal M) (hn : MaximalNormal N) (ne : M ≠ N) : ¬ M ≤ N :=
  fun h => ne ((hm.2.2 N hn.1 h).resolve_right hn.2.1).symm

omit [N.Normal] in
/-- Second isomorphism when the two subgroups fill G. -/
private theorem side (h : N ⊔ M = ⊤) :
    Nonempty ((N ⧸ M.subgroupOf N) ≃* G ⧸ M) := by
  have f : Nonempty ((N ⊔ M : Subgroup G) ⧸ M.subgroupOf (N ⊔ M) ≃* G ⧸ M) := by
    rw [h]
    exact factor_top_equiv M
  exact ⟨(quotientInfEquivProdNormalQuotient N M).trans f.some⟩

theorem productIsNormalAndLarger (hm : MaximalNormal M) (hn : MaximalNormal N) (ne : M ≠ N) :
    Claim M N := by
  have full : M ⊔ N = ⊤ :=
    (hm.2.2 _ inferInstance le_sup_left).resolve_left fun h =>
      not_le hn hm ne.symm (sup_eq_left.mp h)
  refine finish hm hn full (side (by rw [sup_comm,full])).some (side full).some ?_
  rintro ⟨u,v⟩
  obtain ⟨x,rfl⟩ := mk'_surjective M u
  obtain ⟨y,rfl⟩ := mk'_surjective N v
  obtain ⟨m,hmm,n,hnn,e⟩ := mem_sup_of_normal_right.mp
    (show x⁻¹*y ∈ M ⊔ N by rw [full]; exact mem_top _)
  refine ⟨x*m,Prod.ext ?_ ?_⟩
  · change mk' M (x*m) = _
    rw [map_mul,show mk' M m = 1 from (eq_one_iff _).mpr hmm,mul_one]
  · change mk' N (x*m) = _
    rw [show x*m = y*n⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc,e,mul_inv_cancel_left],
      map_mul,map_inv,show mk' N n = 1 from (eq_one_iff _).mpr hnn,inv_one,mul_one]

private theorem restrictSide (sur : Function.Surjective (pair M N)) :
    Nonempty ((M ⧸ N.subgroupOf M) ≃* G ⧸ N) := by
  let f := (mk' N).comp M.subtype
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := sur (1,y)
    exact ⟨⟨x,(eq_one_iff _).mp (congrArg Prod.fst hx)⟩,congrArg Prod.snd hx⟩
  have e : N.subgroupOf M = f.ker := Subgroup.ext fun x => (eq_one_iff x.val).symm
  exact ⟨(quotientMulEquivOfEq e).trans (quotientKerEquivOfSurjective _ hs)⟩

theorem embedInTheProductOfQuotients (hm : MaximalNormal M) (hn : MaximalNormal N)
    (ne : M ≠ N) : Claim M N := by
  have := simple.mp hn
  have image : M.map (mk' N) = ⊤ := by
    refine (hm.1.map (mk' N) (mk'_surjective N)).eq_bot_or_eq_top.resolve_left fun h => ?_
    apply not_le hm hn ne
    intro x hx
    exact (eq_one_iff _).mp (mem_bot.mp (h ▸ mem_map_of_mem (mk' N) hx))
  have axis (q : G ⧸ N) : (1,q) ∈ (pair M N).range := by
    obtain ⟨m,h,e⟩ := (show q ∈ M.map (mk' N) by rw [image]; exact mem_top _)
    exact ⟨m,Prod.ext ((eq_one_iff _).mpr h) e⟩
  have sur : Function.Surjective (pair M N) := by
    rintro ⟨p,q⟩
    obtain ⟨x,rfl⟩ := mk'_surjective M p
    have h : (mk' M x,mk' N x) ∈ (pair M N).range := ⟨x,rfl⟩
    have t := (pair M N).range.mul_mem h (axis ((mk' N x)⁻¹*q))
    simpa using t
  have rev : Function.Surjective (pair N M) := by
    rintro ⟨q,p⟩
    obtain ⟨x,h⟩ := sur (p,q)
    exact ⟨x,congrArg Prod.swap h⟩
  have full : M ⊔ N = ⊤ := by
    have e := congrArg (Subgroup.comap (mk' N)) image
    rwa [comap_map_eq,ker_mk',comap_top] at e
  exact finish hm hn full (restrictSide rev).some (restrictSide sur).some sur

end Arche.Lessons.Astra.SeriesJordanHolder1.Diamond
