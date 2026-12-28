import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Torsor

variable {A X G : Type*} [AddCommGroup A] [AddTorsor A X] [Group G] [MulAction G X]

theorem average [Fintype G] (act : G → A →+ A)
    (compatible : ∀ (g : G) (a : A) (p : X), g • (a +ᵥ p) = act g a +ᵥ (g • p))
    (divide : Function.Bijective (fun a : A => Fintype.card G • a)) :
    (∀ x : X, ∃! c : X, ∑ g : G, (g • x -ᵥ c : A) = 0) ∧
    (∀ x c : X, ∑ g : G, (g • x -ᵥ c : A) = 0 → ∀ g : G, g • c = c) ∧
    (∃ c : X, ∀ g : G, g • c = c) := by
  have unique (x : X) : ∃! c : X, ∑ g : G, (g • x -ᵥ c : A) = 0 := by
    obtain ⟨a, ha⟩ := divide.surjective (∑ g : G, (g • x -ᵥ x : A))
    dsimp only at ha
    have translate (c : X) :
        (∑ g : G, (g • x -ᵥ c : A)) + Fintype.card G • (c -ᵥ x : A) =
        ∑ g : G, (g • x -ᵥ x : A) := by
      rw [← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
      simp
    refine ⟨a +ᵥ x, ?_, ?_⟩
    · have h := translate (a +ᵥ x)
      rw [vadd_vsub, ha] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    · intro c hc
      have e := translate c
      rw [hc, zero_add] at e
      have h : (c -ᵥ x : A) = a := divide.injective (e.trans ha.symm)
      rw [← h, vsub_vadd]
  have fixed (x c : X) (hc : ∑ g : G, (g • x -ᵥ c : A) = 0) (h : G) : h • c = c := by
    refine (unique x).unique ?_ hc
    have e (g : G) : (h*g) • x -ᵥ h • c = act h (g • x -ᵥ c : A) := by
      rw [← eq_vadd_iff_vsub_eq]
      rw [← compatible, vsub_vadd, mul_smul]
    rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => (g • x -ᵥ h • c : A))]
    simp only [Equiv.coe_mulLeft, e, ← map_sum, hc, map_zero]
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨c,hc,_⟩ := unique x
  exact ⟨unique, fixed, c, fixed x c hc⟩

theorem fixed_translates (act : G → A →+ A)
    (compatible : ∀ (g : G) (a : A) (p : X), g • (a +ᵥ p) = act g a +ᵥ (g • p))
    (c : X) (fixed : ∀ g : G, g • c = c) (a : A) :
    (∀ g : G, g • (a +ᵥ c) = a +ᵥ c) ↔ ∀ g : G, act g a = a := by
  apply forall_congr'
  intro g
  rw [compatible, fixed]
  exact ⟨fun h => by simpa using congrArg (fun p => (p -ᵥ c : A)) h,
    fun h => by rw [h]⟩

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Torsor
