import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Cyclic

/-- Evaluation at the generator. Infinite order is encoded by zero, so
the same correspondence also works for the infinite cyclic source. -/
private lemma count {X : Type*} [Group X] {a : X} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    {G : Type} [Group G] (g : ∀ x : G, x^4 = 1) :
    Nat.card (X →* G) = Nat.card {x : G // x ^ Nat.gcd (orderOf a) 4 = 1} := by
  have eq (x : G) : x ^ Nat.gcd (orderOf a) 4 = 1 ↔ orderOf x ∣ orderOf a := by
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
    exact and_iff_left (orderOf_dvd_iff_pow_eq_one.mpr (g x))
  refine Nat.card_congr {
    toFun := fun f => ⟨f a, (eq _).mpr (orderOf_dvd_iff_pow_eq_one.mpr ?_)⟩
    invFun := fun x => monoidHomOfForallMemZpowers ha ((eq x.val).mp x.property)
    left_inv := fun f => (MonoidHom.eq_iff_eq_on_generator ha _ _).mpr ?_
    right_inv := fun x => Subtype.ext ?_ }
  · rw [← map_pow, pow_orderOf_eq_one, map_one]
  · exact monoidHomOfForallMemZpowers_apply_gen _ _
  · exact monoidHomOfForallMemZpowers_apply_gen _ _

private lemma single (G : Type) [Group G] : Nat.card {x : G // x ^ 1 = 1} = 1 := by
  let : Unique {x : G // x ^ 1 = 1} :=
    ⟨⟨⟨1, one_pow _⟩⟩, fun x => Subtype.ext (by simpa using x.property)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

lemma same {X : Type*} [Group X] [IsCyclic X] (G H : Type) [Group G] [Group H]
    [Finite G] [Finite H] (g : ∀ x : G, x^4 = 1) (h : ∀ y : H, y^4 = 1)
    (e : Nat.card G = Nat.card H)
    (s : Nat.card {x : G // x^2 = 1} = Nat.card {y : H // y^2 = 1}) :
    Nat.card (X →* G) = Nat.card (X →* H) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := X)
  rw [count ha g, count ha h]
  have cases4 (d : ℕ) (hd : d ∣ 4) : d = 1 ∨ d = 2 ∨ d = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases d <;> norm_num at *
  rcases cases4 _ (Nat.gcd_dvd_right (orderOf a) 4) with hd | hd | hd
  · rw [hd, single, single]
  · rwa [hd]
  · rw [hd, Nat.card_congr (Equiv.subtypeUnivEquiv g), Nat.card_congr (Equiv.subtypeUnivEquiv h), e]

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Cyclic
