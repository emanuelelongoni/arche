import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# Dedekind's law through right cosets, and two corollaries

The law `H (K ∩ L) = HK ∩ L` for `H ≤ L` is proved by listing the right cosets of `H` inside
`HK ∩ L`. The passage of a factorisation to an intermediate subgroup, and the cancellation theorem,
are deduced from it.
-/

namespace Arche.Lessons.GroupProofs.Cosets.DedekindByCosets

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem self_mem (H : Subgroup G) (x : G) : x ∈ op x • (H : Set G) :=
  (mem_rightCoset_iff x).mpr (by rw [mul_inv_cancel]; exact H.one_mem)

private theorem mem_iff {H : Subgroup G} {x y : G} : y ∈ op x • (H : Set G) ↔ ∃ h ∈ H, h * x = y := by
  rw [mem_rightCoset_iff]
  exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨h, hh, rfl⟩; simpa using hh⟩

/-- `H (h k) = H k`. -/
private theorem coset_absorb {H : Subgroup G} {h : G} (hh : h ∈ H) (k : G) :
    op (h * k) • (H : Set G) = op k • (H : Set G) :=
  (rightCoset_eq_iff H).mpr (by simpa using H.inv_mem hh)

/-- With `x`, the whole right coset `Hx` lies in `HK ∩ L`. -/
private theorem coset_subset {H L : Subgroup G} {K : Set G} (hHL : H ≤ L) {x : G}
    (hx : x ∈ (H : Set G) * K ∩ L) : op x • (H : Set G) ⊆ (H : Set G) * K ∩ L := by
  intro y hy
  obtain ⟨h', hh', rfl⟩ := mem_iff.mp hy
  obtain ⟨⟨h, hh, k, hk, rfl⟩, hxL⟩ := hx
  exact ⟨⟨h' * h, H.mul_mem hh' hh, k, hk, mul_assoc _ _ _⟩, L.mul_mem (hHL hh') hxL⟩

/-- A coset `Hk` lies in `L` exactly when `k` does. -/
private theorem coset_subset_iff {H L : Subgroup G} (hHL : H ≤ L) (k : G) :
    op k • (H : Set G) ⊆ L ↔ k ∈ L := by
  refine ⟨fun h => h (self_mem H k), fun hk y hy => ?_⟩
  obtain ⟨h, hh, rfl⟩ := mem_iff.mp hy
  exact L.mul_mem (hHL hh) hk

/-- The first equality of Dedekind's law, for any subset `K`, by unions of right cosets. -/
private theorem law_first {H L : Subgroup G} (K : Set G) (hHL : H ≤ L) :
    (H : Set G) * (K ∩ L) = (H : Set G) * K ∩ L := by
  have union : (H : Set G) * K ∩ L = ⋃ x ∈ (H : Set G) * K ∩ L, op x • (H : Set G) :=
    Set.Subset.antisymm (fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, self_mem H x⟩)
      (Set.iUnion₂_subset fun _ hx => coset_subset hHL hx)
  have which : (⋃ x ∈ (H : Set G) * K ∩ L, op x • (H : Set G)) =
      ⋃ k ∈ {k | k ∈ K ∧ op k • (H : Set G) ⊆ L}, op k • (H : Set G) := by
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun x hx => ?_
      have hsub := (coset_subset hHL hx).trans Set.inter_subset_right
      obtain ⟨⟨h, hh, k, hk, rfl⟩, -⟩ := hx
      simp only [coset_absorb hh] at hsub ⊢
      exact Set.subset_biUnion_of_mem (u := fun k => op k • (H : Set G)) ⟨hk, hsub⟩
    · refine Set.iUnion₂_subset fun k hk => ?_
      exact Set.subset_biUnion_of_mem (u := fun k => op k • (H : Set G))
        ⟨⟨1, H.one_mem, k, hk.1, one_mul k⟩, (coset_subset_iff hHL k).mp hk.2⟩
  have index : {k | k ∈ K ∧ op k • (H : Set G) ⊆ L} = K ∩ L :=
    Set.ext fun k => and_congr_right fun _ => coset_subset_iff hHL k
  have product : (⋃ k ∈ K ∩ (L : Set G), op k • (H : Set G)) = (H : Set G) * (K ∩ L) := by
    ext y
    simp only [Set.mem_iUnion₂, mem_iff, Set.mem_mul]
    exact ⟨fun ⟨k, hk, h, hh, e⟩ => ⟨h, hh, k, hk, e⟩, fun ⟨h, hh, k, hk, e⟩ => ⟨k, hk, h, hh, e⟩⟩
  rw [union, which, index, product]

/-- The right cosets of `H` contained in a set `X`. -/
def rightCosetsIn (H : Subgroup G) (X : Set G) : Set (Set G) :=
  {C | (∃ x : G, C = op x • (H : Set G)) ∧ C ⊆ X}

/-- Atom `grp.cosets.dedekind-law.proof-unions-of-right-cosets`. `HK ∩ L` is the union of the right
cosets `Hx` with `x` in it; these are the `Hk` with `k ∈ K` and `Hk ⊆ L`, that is, with
`k ∈ K ∩ L`; their union is `H (K ∩ L)`. The second equality follows by taking inverses. The last
two clauses are the count at the end of the atom: `k ↦ Hk` matches the right cosets of `H ∩ K` in
`K ∩ L` with the right cosets of `H` inside `HK ∩ L`. -/
theorem dedekind_law (H K L : Subgroup G) (hHL : H ≤ L) :
    (H : Set G) * ((K : Set G) ∩ L) = (H : Set G) * K ∩ L ∧
    ((K : Set G) ∩ L) * (H : Set G) = (K : Set G) * H ∩ L ∧
    (∃ e : Quotient (QuotientGroup.rightRel ((H ⊓ K).subgroupOf (K ⊓ L))) ≃
        rightCosetsIn H ((H : Set G) * K ∩ L),
      ∀ k : (K ⊓ L : Subgroup G), (e (Quotient.mk _ k) : Set G) = op (k : G) • (H : Set G)) ∧
    Nat.card (rightCosetsIn H ((H : Set G) * K ∩ L)) = (H ⊓ K).relIndex (K ⊓ L) ∧
    (Finite H → Finite K →
      ((H : Set G) * K ∩ L).ncard = Nat.card H * (H ⊓ K).relIndex (K ⊓ L)) := by
  have first := law_first (K : Set G) hHL
  have second : ((K : Set G) ∩ L) * (H : Set G) = (K : Set G) * H ∩ L := by
    have := congrArg (fun X : Set G => X⁻¹) first
    simpa only [mul_inv_rev, Set.inter_inv, inv_coe_set] using this
  -- `Hk = Hk'` if and only if `k' k⁻¹ ∈ H ∩ K`, for `k, k' ∈ K ∩ L`
  have same (k k' : (K ⊓ L : Subgroup G)) :
      op (k : G) • (H : Set G) = op (k' : G) • (H : Set G) ↔
        QuotientGroup.rightRel ((H ⊓ K).subgroupOf (K ⊓ L)) k k' := by
    rw [rightCoset_eq_iff, QuotientGroup.rightRel_apply, mem_subgroupOf]
    exact ⟨fun h => ⟨h, K.mul_mem k'.2.1 (K.inv_mem k.2.1)⟩, fun h => h.1⟩
  have inside (k : (K ⊓ L : Subgroup G)) :
      op (k : G) • (H : Set G) ∈ rightCosetsIn H ((H : Set G) * K ∩ L) :=
    ⟨⟨k, rfl⟩, coset_subset hHL ⟨⟨1, H.one_mem, k, k.2.1, one_mul _⟩, k.2.2⟩⟩
  let f : Quotient (QuotientGroup.rightRel ((H ⊓ K).subgroupOf (K ⊓ L))) →
      rightCosetsIn H ((H : Set G) * K ∩ L) :=
    Quotient.lift (fun k => ⟨_, inside k⟩) fun k k' h => Subtype.ext ((same k k').mpr h)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q fun k k' h => ?_
      exact Quotient.sound ((same k k').mp (congrArg Subtype.val h))
    · rintro ⟨C, ⟨x, rfl⟩, hC⟩
      obtain ⟨⟨h, hh, k, hk, rfl⟩, -⟩ := hC (self_mem H x)
      have e : op (h * k) • (H : Set G) = op k • (H : Set G) := coset_absorb hh k
      have hkL : k ∈ L := (coset_subset_iff hHL k).mp
        (e ▸ hC.trans Set.inter_subset_right)
      exact ⟨Quotient.mk _ ⟨k, hk, hkL⟩, Subtype.ext e.symm⟩
  have count : Nat.card (rightCosetsIn H ((H : Set G) * K ∩ L)) = (H ⊓ K).relIndex (K ⊓ L) := by
    rw [← Nat.card_congr (Equiv.ofBijective f bij),
      Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
    rfl
  refine ⟨first, second, ⟨Equiv.ofBijective f bij, fun _ => rfl⟩, count, fun _ _ => ?_⟩
  -- `HK ∩ L` is the disjoint union of these cosets, each of which has `|H|` elements
  let g : (Σ C : rightCosetsIn H ((H : Set G) * K ∩ L), (C : Set G)) → ↥((H : Set G) * K ∩ L) :=
    fun p => ⟨p.2, p.1.2.2 p.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨C, ⟨x, rfl⟩, hC⟩, y, hy⟩ ⟨⟨D, ⟨x', rfl⟩, hD⟩, y', hy'⟩ h
      obtain rfl : y = y' := congrArg Subtype.val h
      obtain ⟨a, ha, rfl⟩ := mem_iff.mp hy
      obtain ⟨b, hb, hab⟩ := mem_iff.mp hy'
      have e : op x • (H : Set G) = op x' • (H : Set G) := by
        rw [← coset_absorb ha x, ← hab, coset_absorb hb]
      have aux : ∀ (C D : rightCosetsIn H ((H : Set G) * K ∩ L)) (y : G) (hC : y ∈ (C : Set G))
          (hD : y ∈ (D : Set G)), C = D →
          (⟨C, y, hC⟩ : Σ C : rightCosetsIn H ((H : Set G) * K ∩ L), (C : Set G)) = ⟨D, y, hD⟩ := by
        rintro C _ y _ _ rfl; rfl
      exact aux _ _ _ _ _ (Subtype.ext e)
    · rintro ⟨x, hx⟩
      exact ⟨⟨⟨_, ⟨x, rfl⟩, coset_subset hHL hx⟩, x, self_mem H x⟩, rfl⟩
  have size (C : rightCosetsIn H ((H : Set G) * K ∩ L)) : Nonempty ((C : Set G) ≃ H) := by
    obtain ⟨_, ⟨x, rfl⟩, _⟩ := C
    exact ⟨rightCosetEquivSubgroup x⟩
  change Nat.card ↥((H : Set G) * K ∩ L) = _
  rw [← Nat.card_congr (Equiv.ofBijective g hg),
    Nat.card_congr ((Equiv.sigmaCongrRight fun C => (size C).some).trans (Equiv.sigmaEquivProd _ _)),
    Nat.card_prod, count, mul_comm]

/-- Atom `grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation`. Dedekind's law gives
`HK ∩ L = H (K ∩ L)`, and the left side is `L` because `L ⊆ HK`; if `HK` is all of `G` this
inclusion is automatic. The last clause is read off from `H ∩ (K ∩ L) ⊆ H ∩ K = {1}`. -/
theorem dedekind_intermediate (H L : Subgroup G) (K : Set G) (hHL : H ≤ L) :
    ((L : Set G) ⊆ (H : Set G) * K → (L : Set G) = (H : Set G) * (K ∩ L)) ∧
    ((Set.univ : Set G) = (H : Set G) * K →
      (L : Set G) = (H : Set G) * (K ∩ L) ∧
      ((H : Set G) ∩ K = {1} → (H : Set G) ∩ (K ∩ L) = {1})) := by
  have main (h : (L : Set G) ⊆ (H : Set G) * K) : (L : Set G) = (H : Set G) * (K ∩ L) := by
    rw [law_first K hHL, Set.inter_eq_right.mpr h]
  refine ⟨main, fun hG => ⟨main (hG ▸ Set.subset_univ _), fun h => ?_⟩⟩
  have hK : (1 : G) ∈ K := (h.symm ▸ Set.mem_singleton (1 : G) : (1 : G) ∈ (H : Set G) ∩ K).2
  apply Set.Subset.antisymm
  · rw [← h]
    exact Set.inter_subset_inter_right _ Set.inter_subset_left
  · exact Set.singleton_subset_iff.mpr ⟨H.one_mem, hK, L.one_mem⟩

/-- Atom `grp.cosets.dedekind-cancellation.proof-apply-the-law`. From `1 ∈ K` one has
`L ⊆ LK = HK`, so `L = H (K ∩ L)` by the corollary on intermediate subgroups; this is `H (K ∩ H)`,
which lies between `H · 1` and `H H`. The first clause is for subgroups `K`, the second for subsets
`K` containing `1`. -/
theorem cancellation_by_the_law (H L : Subgroup G) (hHL : H ≤ L) :
    (∀ K : Subgroup G, H ⊓ K = L ⊓ K → (H : Set G) * K = (L : Set G) * K → H = L) ∧
    (∀ K : Set G, 1 ∈ K → (H : Set G) ∩ K = (L : Set G) ∩ K →
      (H : Set G) * K = (L : Set G) * K → H = L) := by
  have general (K : Set G) (h1 : 1 ∈ K) (hcap : (H : Set G) ∩ K = (L : Set G) ∩ K)
      (hmul : (H : Set G) * K = (L : Set G) * K) : H = L := by
    have hsub : (L : Set G) ⊆ (H : Set G) * K :=
      hmul ▸ fun x hx => ⟨x, hx, 1, h1, mul_one x⟩
    have hL := (dedekind_intermediate H L K hHL).1 hsub
    have habsorb : (H : Set G) * (K ∩ H) = H := by
      apply Set.Subset.antisymm
      · rintro _ ⟨h, hh, k, hk, rfl⟩
        exact H.mul_mem hh hk.2
      · exact fun h hh => ⟨h, hh, 1, ⟨h1, H.one_mem⟩, mul_one h⟩
    rw [Set.inter_comm K, ← hcap, Set.inter_comm, habsorb] at hL
    exact (SetLike.coe_injective hL).symm
  refine ⟨fun K hcap hmul => general K K.one_mem ?_ hmul, general⟩
  simpa only [coe_inf] using congrArg (fun X : Subgroup G => (X : Set G)) hcap

end Arche.Lessons.GroupProofs.Cosets.DedekindByCosets
