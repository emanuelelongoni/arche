import Arche.Developments.NoBestClock.Claim2

set_option autoImplicit false

namespace Arche.Developments.NoBestClock.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.universal.best-quotient.no-best-clock`: a sentence "if these
equations hold, then that one holds", required of all elements, passes to subgroups and products. Words
and their values are those of the certificate of `m2`.
-/

open Arche.Developments.NoBestClock.Claim2 (Word value map_value)

/-- For all values of the letters in `G` for which all equations `v i = e` hold, `w = e` holds. -/
def HoldsIf {L I : Type*} (v : I → Word L) (w : Word L) (G : Type*) [Group G] : Prop :=
  ∀ a : L → G, (∀ i, value a (v i) = 1) → value a w = 1

/-- The claim `m5`. -/
theorem certificate {L I : Type*} (v : I → Word L) (w : Word L) :
    -- the subgroups
    (∀ (G : Type*) [Group G], HoldsIf v w G → ∀ H : Subgroup G, HoldsIf v w H) ∧
    -- the products of all families, finite, infinite or empty
    (∀ (J : Type*) (G : J → Type*) [∀ j, Group (G j)],
      (∀ j, HoldsIf v w (G j)) → HoldsIf v w (∀ j, G j)) ∧
    -- the condition of the text, that `xⁿ = e` for some `n ≥ 1` only if `x = e`, consists of such
    -- sentences, one for each `n ≥ 1`
    ∀ (G : Type*) [Group G],
      (∀ n : ℕ, 1 ≤ n → HoldsIf (fun _ : Unit => List.replicate n ((), true)) [((), true)] G) ↔
        ∀ x : G, (∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1) → x = 1 := by
  refine ⟨fun G _ h H a ha => H.subtype_injective ?_, fun J G _ h a ha => funext fun j => ?_,
    fun G _ => ⟨?_, fun h n hn a ha => ?_⟩⟩
  · rw [map_value, map_one]
    exact h _ fun i => by rw [← map_value, ha i, map_one]
  · exact (map_value (Pi.evalMonoidHom G j) a w).trans
      (h j _ fun i => by rw [← map_value, ha i, map_one])
  · rintro h x ⟨n, hn, hx⟩
    simpa [value] using h n hn (fun _ => x) fun _ => by simpa [value] using hx
  · simpa [value] using h (a ()) ⟨n, hn, by simpa [value] using ha ()⟩

end Arche.Developments.NoBestClock.Claim5
