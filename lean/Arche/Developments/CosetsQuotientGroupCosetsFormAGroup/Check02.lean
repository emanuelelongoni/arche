import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check02

variable {G : Type*} [Group G] (N : Subgroup G)

-- Separate existence of the operation from its consequences.
def Rule (m : G ⧸ N → G ⧸ N → G ⧸ N) :=
  ∀ a b : G, m a b = ↑(a*b)

theorem certificate :
    ((∃ m, Rule N m) ↔ N.Normal) ∧
    (∀ m, Rule N m → ∀ a b c : G,
      m (m a b) c = m a (m b c) ∧
      m (↑(1 : G)) a = ↑a ∧ m a (↑(1 : G)) = ↑a ∧
      m (↑(a⁻¹)) a = ↑(1 : G) ∧ m a (↑(a⁻¹)) = ↑(1 : G)) ∧
    (∀ (T : Type*) [Group T] (f : G → T), (∀ x y, f (x*y) = f x * f y) →
      ∀ a (k : ℤ), f a ^ k = f (a ^ k)) ∧
    Nat.card (G ⧸ N) = N.index ∧ N.index * Nat.card N = Nat.card G ∧
    (∀ a b : G, (a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl, N.index_mul_card, fun _ _ => QuotientGroup.eq⟩
  · rintro ⟨m, hm⟩
    constructor
    intro h hh g
    have e : ((1 : G) : G ⧸ N) = ↑h := QuotientGroup.eq.mpr (by simpa using hh)
    have t := congrArg (fun x => m x ↑(g⁻¹)) e
    rw [hm, hm, one_mul] at t
    simpa only [inv_inv, mul_assoc] using QuotientGroup.eq.mp t
  · intro hn
    let _ := hn
    exact ⟨(· * ·), fun _ _ => rfl⟩
  · intro m hm a b c
    unfold Rule at hm
    simp only [hm, mul_assoc, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel, and_self]
  · intro T _ f hf a k
    let F : G →* T := {
      toFun := f
      map_mul' := hf
      map_one' := mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← hf, one_mul, mul_one]) }
    exact (map_zpow F a k).symm

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check02
