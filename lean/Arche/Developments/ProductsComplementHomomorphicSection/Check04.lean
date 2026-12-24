import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check04

set_option maxHeartbeats 2000000

-- For the wrong matches use C₂ × C₂ projected onto its first factor.
abbrev B := Fin 2
def zeroMap (_ : B) : B × B := (0,0)
def liftOne (x : B) : B × B := (x,1)

theorem certificate {G Q : Type*} [Group G] [Group Q]
    (p : G →* Q) (onto : Function.Surjective p) (H : Subgroup G) :
    ((∀ q, ∃ h ∈ H, p h = q) ↔ ∀ g, ∃ n ∈ p.ker, ∃ h ∈ H, n*h = g) ∧
    (Set.InjOn p H ↔ ∀ x ∈ H, x ∈ p.ker → x = 1) ∧
    (∀ s : Q → G, (∀ q, p (s q) = q) → Function.Injective s) ∧
    (∀ f : Q →* G, ∃ K : Subgroup G, (K : Set G) = Set.range f) ∧
    (∀ q : B, ∃ g : B × B, g.1 = q) ∧
    (∃ g h : B × B, g.1 = h.1 ∧ g ≠ h) ∧
    (Set.InjOn (@Prod.fst B B) {(0,0)} ∧
      ¬ ∃ g : B × B, g = (0,0) ∧ g.1 = 1) ∧
    ((∀ x y, zeroMap (x+y) = zeroMap x + zeroMap y) ∧
      ¬ Function.Injective zeroMap) ∧
    (∀ x, (liftOne x).1 = x ∧ liftOne x ≠ (0,0)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun _ h => Function.LeftInverse.injective h,
    fun f => ⟨f.range,rfl⟩, fun x => ⟨(x,0),rfl⟩,
    ⟨(0,0),(0,1),rfl,by decide⟩,
    ⟨fun _ h _ k _ => Eq.trans (Set.mem_singleton_iff.mp h)
      (Set.mem_singleton_iff.mp k).symm, by rintro ⟨_,rfl,h⟩; exact (by decide : (0:B) ≠ 1) h⟩,
    ⟨by decide,?_⟩, by decide⟩
  · intro sur g
    obtain ⟨h,hh,e⟩ := sur (p g)
    exact ⟨g/h, show p (g/h) = 1 by rw [map_div,e,div_self'], h,hh,div_mul_cancel _ _⟩
  · intro prod q
    obtain ⟨g,rfl⟩ := onto q
    obtain ⟨n,hn,h,hh,rfl⟩ := prod g
    change p n = 1 at hn
    exact ⟨h,hh,by rw [map_mul,hn,one_mul]⟩
  · intro inj x hx he
    exact inj hx H.one_mem (he.trans (map_one p).symm)
  · intro ker x hx y hy e
    apply div_eq_one.mp
    apply ker _ (H.div_mem hx hy)
    change p (x/y) = 1
    rw [map_div,e,div_self']
  · intro inj
    exact (by decide : (0:B) ≠ 1) (inj rfl)

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check04
