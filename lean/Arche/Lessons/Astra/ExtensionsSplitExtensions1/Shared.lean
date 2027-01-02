import Mathlib

namespace Arche.Lessons.Astra.ExtensionsSplitExtensions1.Shared

variable {N G Q : Type*} [Group N] [Group G] [Group Q] (S : GroupExtension N G Q)

open scoped Pointwise

theorem ker_complement (r : G →* N) (hr : ∀ n, r (S.inl n) = n) :
    S.inl.range.IsComplement' r.ker := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro g ⟨⟨n,rfl⟩,h⟩
    change r (S.inl n) = 1 at h
    rw [hr] at h
    exact show S.inl n = 1 by rw [h,map_one]
  · apply Set.eq_univ_of_forall
    intro g
    refine ⟨S.inl (r g),⟨_,rfl⟩,(S.inl (r g))⁻¹ * g,?_,mul_inv_cancel_left _ _⟩
    change r ((S.inl (r g))⁻¹ * g) = 1
    rw [map_mul,map_inv,hr,inv_mul_cancel]

theorem commute (K : Subgroup G) (hc : S.inl.range.IsComplement' K)
    (hn : K.Normal) (n : N) (k : K) : Commute (S.inl n) (k : G) :=
  Subgroup.commute_of_normal_of_disjoint _ _ S.normal_inl_range hn hc.disjoint _ _
    ⟨n,rfl⟩ k.property

/-- Unique factorization with the first coordinate in the original group N. -/
theorem factors (K : Subgroup G) (hc : S.inl.range.IsComplement' K) :
    Function.Bijective (fun p : N × K => S.inl p.1 * (p.2 : G)) := by
  let e := (MonoidHom.ofInjective S.inl_injective).toEquiv.prodCongr (Equiv.refl K)
  exact ((Subgroup.isComplement_iff_bijective _ _).mp hc).comp e.bijective

theorem project (K : Subgroup G) (hc : S.inl.range.IsComplement' K) (hn : K.Normal) :
    ∃ r : G →* N, (∀ n, r (S.inl n) = n) ∧ r.ker = K := by
  let e := Equiv.ofBijective _ (factors S K hc)
  let f (g : G) := (e.symm g).1
  have read (n : N) (k : K) : f (S.inl n * (k : G)) = n :=
    congrArg Prod.fst (e.symm_apply_apply (n,k))
  have one (n : N) : f (S.inl n) = n := by simpa using read n 1
  let r : G →* N := {
    toFun := f
    map_one' := by simpa using one 1
    map_mul' := by
      intro g h
      obtain ⟨⟨n,k⟩,rfl⟩ := (factors S K hc).2 g
      obtain ⟨⟨m,l⟩,rfl⟩ := (factors S K hc).2 h
      change f (S.inl n * (k : G) * (S.inl m * (l : G))) =
        f (S.inl n * (k : G)) * f (S.inl m * (l : G))
      rw [read,read,← mul_assoc,mul_assoc (S.inl n),← (commute S K hc hn m k).eq,
        ← mul_assoc,← map_mul,mul_assoc]
      exact read (n*m) (k*l) }
  refine ⟨r,one,?_⟩
  ext g
  rw [MonoidHom.mem_ker]
  change f g = 1 ↔ g ∈ K
  constructor
  · obtain ⟨⟨n,k⟩,rfl⟩ := (factors S K hc).2 g
    change f (S.inl n * (k : G)) = 1 → S.inl n * (k : G) ∈ K
    rw [read]
    rintro rfl
    simp
  · intro hg
    simpa using read 1 ⟨g,hg⟩

theorem ker_inj (r s : G →* N) (hr : ∀ n, r (S.inl n) = n) (hs : ∀ n, s (S.inl n) = n)
    (e : r.ker = s.ker) : r = s := by
  ext g
  obtain ⟨⟨n,k⟩,rfl⟩ := (factors S r.ker (ker_complement S r hr)).2 g
  have hk : (k : G) ∈ s.ker := e ▸ k.property
  change r (S.inl n * k.val) = s (S.inl n * k.val)
  rw [map_mul,map_mul,hr,hs,MonoidHom.mem_ker.mp k.property,MonoidHom.mem_ker.mp hk]

end Arche.Lessons.Astra.ExtensionsSplitExtensions1.Shared
