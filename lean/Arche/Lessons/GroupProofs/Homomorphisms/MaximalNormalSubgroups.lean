import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Two maximal normal subgroups

Two different maximal normal subgroups `M` and `N` satisfy `MN = G`, and then `G ⧸ (M ⊓ N)` is the
product of `G ⧸ M` and `G ⧸ N`. Surjectivity of the map into the product is proved twice.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.MaximalNormalSubgroups

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- A normal subgroup `M ≠ G` with no normal subgroup strictly between `M` and `G`. -/
def IsMaximalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ¬ ∃ L : Subgroup G, L.Normal ∧ M < L ∧ L < ⊤

/-- The cited theorem: a normal subgroup is a maximal normal subgroup exactly when the quotient by it
is simple. -/
theorem maximalNormal_iff_simple (M : Subgroup G) [M.Normal] :
    IsMaximalNormal M ↔ IsSimpleGroup (G ⧸ M) := by
  have surj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  have above : ∀ K : Subgroup (G ⧸ M), M ≤ K.comap (QuotientGroup.mk' M) := fun K x hx => by
    have : QuotientGroup.mk' M x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [mem_comap, this]
    exact K.one_mem
  constructor
  · rintro ⟨-, proper, none⟩
    have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr proper
    refine ⟨fun K normal => ?_⟩
    by_cases bottom : K.comap (QuotientGroup.mk' M) = M
    · left
      rw [← map_comap_eq_self_of_surjective surj K, bottom, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    · right
      have : K.comap (QuotientGroup.mk' M) = ⊤ := by
        by_contra ne
        exact none ⟨_, normal.comap _, lt_of_le_of_ne (above K) (Ne.symm bottom), Ne.lt_top ne⟩
      rw [← map_comap_eq_self_of_surjective surj K, this, map_top_of_surjective _ surj]
  · intro simple
    refine ⟨inferInstance, QuotientGroup.nontrivial_iff.mp inferInstance, ?_⟩
    rintro ⟨L, normal, lt, proper⟩
    have back : (L.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) = L := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left lt.le]
    have : (L.map (QuotientGroup.mk' M)).Normal := normal.map _ surj
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (L.map (QuotientGroup.mk' M)) with e | e
    · rw [e, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at back
      exact lt.ne back
    · rw [e, comap_top] at back
      exact proper.ne back.symm

/-- The second isomorphism theorem in the case `NM = G`: the projection onto `G ⧸ M`, restricted to
`N`, is surjective with kernel `M ⊓ N`. -/
theorem restricted_projection {M N D : Subgroup G} [M.Normal] [D.Normal] (hD : D = M ⊓ N)
    (whole : (N : Set G) * (M : Set G) = Set.univ) :
    ∃ e : N ⧸ D.subgroupOf N ≃* G ⧸ M, ∀ n : N, e (n : N ⧸ D.subgroupOf N) = ((n : G) : G ⧸ M) := by
  let f : N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have kernel : f.ker = D.subgroupOf N := by
    ext n
    have : f n = 1 ↔ (n : G) ∈ M := QuotientGroup.eq_one_iff (n : G)
    rw [MonoidHom.mem_ker, this, mem_subgroupOf, hD, mem_inf]
    exact ⟨fun h => ⟨h, n.2⟩, fun h => h.1⟩
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, m, hm, rfl⟩ : g ∈ (N : Set G) * (M : Set G) := whole ▸ Set.mem_univ g
    refine ⟨⟨n, hn⟩, QuotientGroup.eq.mpr ?_⟩
    simpa using hm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f surj), fun n => rfl⟩

/-- The homomorphism `g ↦ (gM, gN)`. -/
def toProduct (M N : Subgroup G) [M.Normal] [N.Normal] : G →* (G ⧸ M) × (G ⧸ N) :=
  (QuotientGroup.mk' M).prod (QuotientGroup.mk' N)

/-- The first isomorphism theorem for `g ↦ (gM, gN)`, whose kernel is `M ⊓ N`. -/
theorem product_of_surjective {M N : Subgroup G} [M.Normal] [N.Normal]
    (surj : Function.Surjective (toProduct M N)) :
    ∃ e : G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N),
      ∀ g : G, e (g : G ⧸ (M ⊓ N)) = ((g : G ⧸ M), (g : G ⧸ N)) := by
  have kernel : (toProduct M N).ker = M ⊓ N := by
    ext g
    have : toProduct M N g = 1 ↔ (g : G ⧸ M) = 1 ∧ (g : G ⧸ N) = 1 := Prod.ext_iff
    rw [MonoidHom.mem_ker, this, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff, mem_inf]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ surj), fun g => rfl⟩

/-- Proof A of surjectivity: write `a⁻¹ b = m n`; then `g = a m = b n⁻¹` lies in both cosets. -/
theorem surjective_by_solving {M N : Subgroup G} [M.Normal] [N.Normal]
    (whole : (M : Set G) * (N : Set G) = Set.univ) : Function.Surjective (toProduct M N) := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨m, hm, n, hn, eq⟩ : a⁻¹ * b ∈ (M : Set G) * (N : Set G) := whole ▸ Set.mem_univ _
  have eq : m * n = a⁻¹ * b := eq
  have same : a * m = b * n⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, eq, mul_inv_cancel_left]
  refine ⟨a * m, Prod.ext ?_ ?_⟩
  · exact QuotientGroup.mk_mul_of_mem a hm
  · change ((a * m : G) : G ⧸ N) = b
    rw [same]
    exact QuotientGroup.mk_mul_of_mem b (N.inv_mem hn)

/-- Proof B of surjectivity: the image of `N` is the first factor, the image of `M` is the second, and
the image is closed under products. -/
theorem surjective_by_factors {M N : Subgroup G} [M.Normal] [N.Normal]
    (whole : (M : Set G) * (N : Set G) = Set.univ) : Function.Surjective (toProduct M N) := by
  have whole' : (N : Set G) * (M : Set G) = Set.univ := by rw [set_mul_normal_comm, whole]
  have first : ∀ a : G, ((a : G ⧸ M), (1 : G ⧸ N)) ∈ (toProduct M N).range := by
    intro a
    obtain ⟨n, hn, m, hm, rfl⟩ : a ∈ (N : Set G) * (M : Set G) := whole' ▸ Set.mem_univ a
    exact ⟨n, Prod.ext (QuotientGroup.mk_mul_of_mem n hm).symm ((QuotientGroup.eq_one_iff n).mpr hn)⟩
  have second : ∀ b : G, ((1 : G ⧸ M), (b : G ⧸ N)) ∈ (toProduct M N).range := by
    intro b
    obtain ⟨m, hm, n, hn, rfl⟩ : b ∈ (M : Set G) * (N : Set G) := whole ▸ Set.mem_univ b
    exact ⟨m, Prod.ext ((QuotientGroup.eq_one_iff m).mpr hm) (QuotientGroup.mk_mul_of_mem m hn).symm⟩
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have := (toProduct M N).range.mul_mem (first a) (second b)
  rw [Prod.mk_mul_mk, mul_one, one_mul] at this
  exact this

/-- `grp.homs.two-maximal-normal.proof-image-contains-both-factors`: if `MN = G`, the rule
`g(M ⊓ N) ↦ (gM, gN)` is an isomorphism, because its image contains both factors. -/
theorem quotient_by_intersection (M N : Subgroup G) [M.Normal] [N.Normal]
    (whole : (M : Set G) * (N : Set G) = Set.univ) :
    ∃ e : G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N),
      ∀ g : G, e (g : G ⧸ (M ⊓ N)) = ((g : G ⧸ M), (g : G ⧸ N)) :=
  product_of_surjective (surjective_by_factors whole)

/-- `grp.homs.two-maximal-normal.proof-solve-for-an-element`: `MN` is a normal subgroup above `M` and
not equal to `M`, so it is `G`; the second isomorphism theorem gives part 2; and one element solves
for both cosets in part 3. The last statement repeats the isomorphisms for normal subgroups with
`MN = G`, without maximality. -/
theorem two_maximal_normal (M N : Subgroup G) [M.Normal] [N.Normal] :
    (IsMaximalNormal M → IsMaximalNormal N → M ≠ N →
      (M : Set G) * (N : Set G) = Set.univ ∧ (M ⊓ N).Normal ∧
      IsMaximalNormal ((M ⊓ N).subgroupOf N) ∧ IsMaximalNormal ((M ⊓ N).subgroupOf M)) ∧
    ((M : Set G) * (N : Set G) = Set.univ →
      (∃ e : N ⧸ (M ⊓ N).subgroupOf N ≃* G ⧸ M,
        ∀ n : N, e (n : N ⧸ (M ⊓ N).subgroupOf N) = ((n : G) : G ⧸ M)) ∧
      (∃ e : M ⧸ (M ⊓ N).subgroupOf M ≃* G ⧸ N,
        ∀ m : M, e (m : M ⧸ (M ⊓ N).subgroupOf M) = ((m : G) : G ⧸ N)) ∧
      ∃ e : G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N),
        ∀ g : G, e (g : G ⧸ (M ⊓ N)) = ((g : G ⧸ M), (g : G ⧸ N))) := by
  have isos : (M : Set G) * (N : Set G) = Set.univ →
      (∃ e : N ⧸ (M ⊓ N).subgroupOf N ≃* G ⧸ M,
        ∀ n : N, e (n : N ⧸ (M ⊓ N).subgroupOf N) = ((n : G) : G ⧸ M)) ∧
      (∃ e : M ⧸ (M ⊓ N).subgroupOf M ≃* G ⧸ N,
        ∀ m : M, e (m : M ⧸ (M ⊓ N).subgroupOf M) = ((m : G) : G ⧸ N)) := fun whole =>
    ⟨restricted_projection rfl (by rw [set_mul_normal_comm, whole]),
      restricted_projection (inf_comm M N) whole⟩
  refine ⟨fun hM hN ne => ?_, fun whole =>
    ⟨(isos whole).1, (isos whole).2, product_of_surjective (surjective_by_solving whole)⟩⟩
  -- Part 1. The subgroup with underlying set `MN` is normal and contains `M`.
  have normal : (M ⊔ N).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨m, hm, n, hn, rfl⟩ : x ∈ (M : Set G) * (N : Set G) := by rw [← mul_normal]; exact hx
    have : g * (m * n) * g⁻¹ = (g * m * g⁻¹) * (g * n * g⁻¹) := by group
    change g * (m * n) * g⁻¹ ∈ M ⊔ N
    rw [this]
    exact mul_mem_sup (hM.1.conj_mem m hm g) (hN.1.conj_mem n hn g)
  have top : M ⊔ N = ⊤ := by
    by_contra proper
    have same : M ⊔ N = M := by
      by_contra h
      exact hM.2.2 ⟨_, normal, lt_of_le_of_ne le_sup_left (Ne.symm h), Ne.lt_top proper⟩
    have le : N ≤ M := same ▸ le_sup_right
    exact hN.2.2 ⟨M, hM.1, lt_of_le_of_ne le (Ne.symm ne), hM.2.1.lt_top⟩
  have whole : (M : Set G) * (N : Set G) = Set.univ := by rw [← mul_normal, top, coe_top]
  -- Part 2. Simplicity passes along the isomorphisms.
  obtain ⟨⟨e, -⟩, ⟨e', -⟩⟩ := isos whole
  have simple := (maximalNormal_iff_simple M).mp hM
  have simple' := (maximalNormal_iff_simple N).mp hN
  have meet : (M ⊓ N).Normal := by
    refine ⟨fun x hx g => ?_⟩
    exact ⟨hM.1.conj_mem x hx.1 g, hN.1.conj_mem x hx.2 g⟩
  exact ⟨whole, meet,
    (maximalNormal_iff_simple ((M ⊓ N).subgroupOf N)).mpr (e.isSimpleGroup_congr.mpr simple),
    (maximalNormal_iff_simple ((M ⊓ N).subgroupOf M)).mpr (e'.isSimpleGroup_congr.mpr simple')⟩

end Arche.Lessons.GroupProofs.Homomorphisms.MaximalNormalSubgroups
