import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in the answer to "The
matchings of a group with itself". `Equiv.Perm G` is the set of the bijections from `G` to itself.
-/

/-- `t` respects the multiplications from the right. -/
def Respects {G : Type*} [Group G] (t : G → G) : Prop := ∀ g h, t (g * h) = t g * h

/-- Such a map is the multiplication from the left by its value at `1`, and by no other element. -/
theorem left {G : Type*} [Group G] {t : G → G} (ht : Respects t) : ∃! c, ∀ g, t g = c * g := by
  refine ⟨t 1, fun g => ?_, fun c hc => ?_⟩
  · rw [← ht, one_mul]
  · rw [hc 1, mul_one]

/-- Claim `m5`, for every group. A bijection `t` with `t(gh) = t(g)h` is `g ↦ cg` for exactly one `c`; each
`g ↦ cg` is such a bijection. If `G` has three elements, there are `3` of them among the `6` bijections. -/
theorem certificate (G : Type*) [Group G] :
    (∀ t : G → G, Function.Bijective t → Respects t → ∃! c, ∀ g, t g = c * g) ∧
    (∀ c : G, Function.Bijective (fun g => c * g) ∧ Respects fun g => c * g) ∧
    (Nat.card G = 3 →
      Nat.card {t : Equiv.Perm G // Respects t} = 3 ∧ Nat.card (Equiv.Perm G) = 6) := by
  have mul : ∀ c : G, Function.Bijective (fun g => c * g) ∧ Respects fun g => c * g :=
    fun c => ⟨(Equiv.mulLeft c).bijective, fun g h => (mul_assoc c g h).symm⟩
  refine ⟨fun t _ ht => left ht, mul, fun h => ⟨?_, ?_⟩⟩
  · rw [← h]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun c : G => (⟨Equiv.mulLeft c, (mul c).2⟩ : {t : Equiv.Perm G // Respects t})) ⟨?_, ?_⟩)).symm
    · intro c d hcd
      have := congrArg (fun t : {t : Equiv.Perm G // Respects t} => t.1 1) hcd
      simpa using this
    · rintro ⟨t, ht⟩
      obtain ⟨c, hc, -⟩ := left ht
      exact ⟨c, Subtype.ext (Equiv.ext fun g => (hc g).symm)⟩
  · rw [Nat.card_congr (Nat.equivFinOfCardPos (h.trans_ne three_ne_zero)).permCongr, h,
      Nat.card_eq_fintype_card]
    decide

end Arche.Developments.AskTheIdentity.Claim5
