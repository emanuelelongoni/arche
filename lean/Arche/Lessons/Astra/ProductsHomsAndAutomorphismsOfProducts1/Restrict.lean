import Mathlib

namespace Arche.Lessons.Astra.ProductsHomsAndAutomorphismsOfProducts1.Restrict

variable {G H K : Type*} [Group G] [Group H] [Group K]

def restrict (φ : G × H →* K) : (G →* K) × (H →* K) :=
  (φ.comp (MonoidHom.inl G H), φ.comp (MonoidHom.inr G H))

def compatible (p : (G →* K) × (H →* K)) : Prop :=
  ∀ g h, p.1 g * p.2 h = p.2 h * p.1 g

lemma factors (φ : G × H →* K) : compatible (restrict φ) ∧
    ∀ g h, φ (g,h) = (restrict φ).1 g * (restrict φ).2 h := by
  constructor
  · intro g h
    change φ (g,1) * φ (1,h) = φ (1,h) * φ (g,1)
    rw [← map_mul,← map_mul]
    simp
  · intro g h
    change φ (g,h) = φ (g,1) * φ (1,h)
    rw [← map_mul]
    simp

def assemble (p : (G →* K) × (H →* K)) (hp : compatible p) : G × H →* K where
  toFun v := p.1 v.1 * p.2 v.2
  map_one' := by simp
  map_mul' := by
    rintro ⟨g,h⟩ ⟨x,y⟩
    change p.1 (g*x) * p.2 (h*y) = p.1 g * p.2 h * (p.1 x * p.2 y)
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (p.1 x),hp x h,mul_assoc,mul_assoc]

lemma recovers (p : (G →* K) × (H →* K)) (hp : compatible p) :
    restrict (assemble p hp) = p := by
  apply Prod.ext <;> ext <;> simp [restrict,assemble]

lemma inject : Function.Injective (restrict (G := G) (H := H) (K := K)) := by
  intro φ ψ e
  ext ⟨g,h⟩
  rw [(factors φ).2,e,← (factors ψ).2]

theorem certificate (G H K : Type*) [Group G] [Group H] [Group K] :
    (∀ φ : G × H →* K, compatible (restrict φ) ∧
      ∀ g h, φ (g,h) = (restrict φ).1 g * (restrict φ).2 h) ∧
    (∀ p : (G →* K) × (H →* K), compatible p →
      ∃ φ : G × H →* K, (∀ g h, φ (g,h) = p.1 g * p.2 h) ∧ restrict φ = p ∧
        ∀ ψ, restrict ψ = p → ψ = φ) ∧
    Set.BijOn (restrict (G := G) (H := H) (K := K)) Set.univ {p | compatible p} ∧
    (∀ (A : Type*) [CommGroup A], Function.Bijective (restrict (G := G) (H := H) (K := A))) := by
  refine ⟨factors,fun p hp => ⟨assemble p hp,fun _ _ => rfl,recovers p hp,
    fun ψ hψ => inject (hψ.trans (recovers p hp).symm)⟩,?_,?_⟩
  · exact ⟨fun φ _ => (factors φ).1,inject.injOn,fun p hp =>
      ⟨assemble p hp,Set.mem_univ _,recovers p hp⟩⟩
  · intro A _
    refine ⟨inject,fun p => ?_⟩
    have h : compatible p := fun g h => mul_comm _ _
    exact ⟨assemble p h,recovers p h⟩

end Arche.Lessons.Astra.ProductsHomsAndAutomorphismsOfProducts1.Restrict
