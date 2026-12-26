import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Fault

abbrev K := ZMod 2
abbrev V := K × K

def flat : AffineSubspace K V where
  carrier := {p | p.1 + p.2 = 1}
  smul_vsub_vadd_mem := by
    intro c p q r hp hq hr
    change p.1 + p.2 = 1 at hp
    change q.1 + q.2 = 1 at hq
    change r.1 + r.2 = 1 at hr
    change c*(p.1-q.1)+r.1 + (c*(p.2-q.2)+r.2) = 1
    linear_combination c*hp - c*hq + hr

def g : V ≃ₗ[K] V := LinearEquiv.prodComm K K K

theorem no_average_here :
    (∀ {ι W X : Type*} [AddCommGroup W] [Module K W] [AffineSpace W X]
      (s : Finset ι) (p : ι → X) (w : ι → K), s.sum w = 1 → ∀ f : X →ᵃ[K] X,
      f (s.affineCombination K p w) = s.affineCombination K (f ∘ p) w) ∧
    (1+1 : K) = 0 ∧ (1,0) ∈ flat ∧ Function.Involutive g ∧
    ∀ p ∈ flat, g p ∈ flat ∧ g p ≠ p ∧ p + g p = g p -ᵥ p ∧
      p + g p ∈ flat.direction ∧ p + g p ∉ flat := by
  refine ⟨fun s p w hw f => s.map_affineCombination p w hw f,by decide,?_,fun _ => rfl,?_⟩
  · change (1:K)+0 = 1
    simp
  rintro ⟨a,b⟩ h
  change a+b = 1 at h
  have mem : g (a,b) ∈ flat := by change b+a = 1; rwa [add_comm]
  have shift : (a,b) + g (a,b) = g (a,b) -ᵥ (a,b) := by
    change (a+b,b+a) = (b-a,a-b)
    exact (by decide : ∀ a b : K, (a+b,b+a) = (b-a,a-b)) a b
  refine ⟨mem,?_,shift,?_,?_⟩
  · exact (by decide : ∀ a b : K, a+b = 1 → (b,a) ≠ (a,b)) a b h
  · rw [shift]
    exact flat.vsub_mem_direction mem h
  · change ¬ (a+b)+(b+a) = 1
    rw [add_comm b a, h]
    decide

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Fault
