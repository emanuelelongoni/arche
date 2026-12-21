import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Lessons.Products.QuotientMapAsFamilyOfTorsors

set_option maxHeartbeats 2000000

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
  (s : G ⧸ N → G)

def coords (p : (G ⧸ N) × N) := p.2.val * s p.1

theorem certificate (hs : ∀ x, QuotientGroup.mk' N (s x) = x) :
    Function.Bijective (coords N s) ∧
    ((∀ x y, s (x*y) = s x * s y) ↔
      ∀ (x y : G ⧸ N) (n m : N),
        (n.val * s x) * (m.val * s y) =
          n.val * (s x * m.val * (s x)⁻¹) * s (x*y)) ∧
    ((∀ x y, s (x*y) = s x * s y) ↔
      ∃ θ : G ⧸ N →* MulAut N, ∃ e : N ⋊[θ] (G ⧸ N) ≃* G,
        ∀ p, e p = coords N s (p.right, p.left)) := by
  have proj (x : G ⧸ N) (n : N) : QuotientGroup.mk' N (coords N s (x,n)) = x := by
    have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    simp [coords, map_mul, hn, hs]
  have bij : Function.Bijective (coords N s) := by
    constructor
    · rintro ⟨x,n⟩ ⟨y,m⟩ e
      have h := (proj x n).symm.trans ((congrArg (QuotientGroup.mk' N) e).trans (proj y m))
      subst y
      have : n = m := Subtype.ext (mul_right_cancel e)
      subst m
      rfl
    · intro g
      let x := QuotientGroup.mk' N g
      have hn : g * (s x)⁻¹ ∈ N := by
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' N (g * (s x)⁻¹) = 1
        rw [map_mul, map_inv, hs]
        exact mul_inv_cancel x
      exact ⟨(x,⟨_,hn⟩), by simp [coords, mul_assoc]⟩
  refine ⟨bij, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h x y n m
    simp [h, mul_assoc]
  · intro h x y
    simpa using (h x y 1 1).symm
  · intro h
    let θ : G ⧸ N →* MulAut N := MulAut.conjNormal.comp (MonoidHom.mk' s h)
    let f : N ⋊[θ] (G ⧸ N) →* G := MonoidHom.mk' (fun p => coords N s (p.right, p.left)) (by
      intro p q
      simp [coords, θ, h, mul_assoc])
    refine ⟨θ, MulEquiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro p q hpq
      have h' := bij.1 (show coords N s (p.right, p.left) = coords N s (q.right, q.left) from hpq)
      exact SemidirectProduct.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
    · intro g
      obtain ⟨p, hp⟩ := bij.2 g
      exact ⟨⟨p.2, p.1⟩, hp⟩
  · rintro ⟨θ, e, he⟩ x y
    have h := e.map_mul (SemidirectProduct.inr x) (SemidirectProduct.inr y)
    rw [← map_mul, he, he, he] at h
    simpa [coords] using h

#print axioms certificate
end Arche.Lessons.Products.QuotientMapAsFamilyOfTorsors
