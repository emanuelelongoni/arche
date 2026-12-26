import Mathlib

namespace Arche.Lessons.Astra.ProductsInternalDirectProduct1.Quotients

open scoped Pointwise
open QuotientGroup

theorem multiplication {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) (meet : H ⊓ K = ⊥) :
    ∃ μ : H × K ≃* G, ∀ h k, μ (h,k) = (h : G) * (k : G) := by
  have split (g : G) : ∃ h : H, ∃ k : K, (h : G) * (k : G) = g := by
    have mem : g ∈ (H : Set G) * (K : Set G) := by rw [full]; trivial
    obtain ⟨h,hh,k,hk,e⟩ := mem
    exact ⟨⟨h,hh⟩, ⟨k,hk⟩, e⟩
  let ψ := (mk' H).prod (mk' K)
  have ker : ψ.ker = ⊥ := by
    ext x
    change (((x : G ⧸ H), (x : G ⧸ K)) = (1,1)) ↔ x ∈ (⊥ : Subgroup G)
    rw [Prod.mk.injEq, eq_one_iff, eq_one_iff, ← meet]
    rfl
  have left (h : H) (k : K) : mk' H ((h : G) * k) = mk' H k := by
    rw [map_mul, show mk' H h = 1 from (eq_one_iff _).mpr h.property, one_mul]
  have right (h : H) (k : K) : mk' K ((h : G) * k) = mk' K h := by
    rw [map_mul, show mk' K k = 1 from (eq_one_iff _).mpr k.property, mul_one]
  have onto : Function.Surjective ψ := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := mk'_surjective H a
    obtain ⟨y,rfl⟩ := mk'_surjective K b
    obtain ⟨h₁,k₁,rfl⟩ := split x
    obtain ⟨h₂,k₂,rfl⟩ := split y
    exact ⟨(h₂ : G)*k₁, Prod.ext ((left _ _).trans (left _ _).symm)
      ((right _ _).trans (right _ _).symm)⟩
  let φ := MulEquiv.ofBijective ψ ⟨ψ.ker_eq_bot_iff.mp ker, onto⟩
  let α := (mk' H).comp K.subtype
  let β := (mk' K).comp H.subtype
  have ia : α.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have m : (x : G) ∈ H ⊓ K := ⟨(eq_one_iff _).mp hx, x.property⟩
    rw [meet, Subgroup.mem_bot] at m
    exact Subgroup.mem_bot.mpr (Subtype.ext m)
  have ib : β.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have m : (x : G) ∈ H ⊓ K := ⟨x.property, (eq_one_iff _).mp hx⟩
    rw [meet, Subgroup.mem_bot] at m
    exact Subgroup.mem_bot.mpr (Subtype.ext m)
  have sa : Function.Surjective α := by
    intro x
    obtain ⟨g,rfl⟩ := mk'_surjective H x
    obtain ⟨h,k,rfl⟩ := split g
    exact ⟨k,(left h k).symm⟩
  have sb : Function.Surjective β := by
    intro x
    obtain ⟨g,rfl⟩ := mk'_surjective K x
    obtain ⟨h,k,rfl⟩ := split g
    exact ⟨h,(right h k).symm⟩
  let a := MulEquiv.ofBijective α ⟨α.ker_eq_bot_iff.mp ia, sa⟩
  let b := MulEquiv.ofBijective β ⟨β.ker_eq_bot_iff.mp ib, sb⟩
  let μ := ((MulEquiv.prodComm : H × K ≃* K × H).trans (a.prodCongr b)).trans φ.symm
  refine ⟨μ, fun h k => ?_⟩
  change φ.symm (a k,b h) = _
  exact φ.symm_apply_eq.mpr (Prod.ext (left h k).symm (right h k).symm)

end Arche.Lessons.Astra.ProductsInternalDirectProduct1.Quotients
