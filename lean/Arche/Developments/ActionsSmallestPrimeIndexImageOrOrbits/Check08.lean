import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check08
open MulAction
variable {G : Type*} [Group G] (H : Subgroup G)

lemma squeeze {m n t : ℕ} (a : m ∣ (n - 1).factorial) (b : m ∣ t)
    (least : ∀ q : ℕ, q.Prime → q ∣ t → n ≤ q) : m = 1 := by
  by_contra ne
  have prime := Nat.minFac_prime ne
  have d := Nat.minFac_dvd m
  have small := prime.dvd_factorial.mp (d.trans a)
  have large := least _ prime (d.trans b)
  have := prime.pos
  omega

lemma baseFixed (h : H) : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  change (↑(h.val * 1) : G ⧸ H) = ↑(1 : G)
  rw [eq_comm, QuotientGroup.eq]
  simp

lemma orbitBound [H.FiniteIndex]
    (partition : ∀ a b : G ⧸ H, a ∈ orbit H b → orbit H a = orbit H b) (x : G ⧸ H) (ne : x ≠ ↑(1 : G)) :
    Nat.card (orbit H x) < H.index := by
  have miss : ((1 : G) : G ⧸ H) ∉ orbit H x := by
    intro mem
    have e := partition _ _ mem
    have hx : x ∈ orbit H ((1 : G) : G ⧸ H) := by rw [e]; exact mem_orbit_self x
    obtain ⟨h, rfl⟩ := hx
    exact ne (baseFixed H h)
  have lt := Set.ncard_lt_ncard (show orbit H x ⊂ Set.univ from
    ⟨Set.subset_univ _, fun h => miss (h (Set.mem_univ _))⟩)
  rw [Set.ncard_univ] at lt
  exact lt

lemma points [H.FiniteIndex] {t : ℕ}
    (bound : ∀ x : G ⧸ H, x ≠ ↑(1 : G) → Nat.card (orbit H x) < H.index)
    (divides : ∀ x : G ⧸ H, Nat.card (orbit H x) ∣ t)
    (least : ∀ q : ℕ, q.Prime → q ∣ t → H.index ≤ q)
    (x : G ⧸ H) : Nat.card (orbit H x) = 1 := by
  by_cases e : x = ↑(1 : G)
  · subst x
    have eq : orbit H ((1 : G) : G ⧸ H) = {↑(1 : G)} := by
      ext y
      constructor
      · rintro ⟨h, rfl⟩
        exact baseFixed H h
      · rintro (rfl : y = _)
        exact mem_orbit_self _
    rw [eq, Nat.card_unique]
  by_contra ne
  have prime := Nat.minFac_prime ne
  have d := Nat.minFac_dvd (Nat.card (orbit H x))
  have : Nonempty (orbit H x) := ⟨x, mem_orbit_self x⟩
  have pos : 0 < Nat.card (orbit H x) := Nat.card_pos
  exact (not_lt_of_ge (least _ prime (d.trans (divides x))))
    ((Nat.le_of_dvd pos d).trans_lt (bound x e))

lemma conjugate (single : ∀ x : G ⧸ H, Nat.card (orbit H x) = 1)
    (a : G) (h : H) : a⁻¹ * h.val * a ∈ H := by
  let x : G ⧸ H := ↑a
  have sub := (Nat.card_eq_one_iff_unique.mp (single x)).1
  have e := sub.elim (⟨x, mem_orbit_self x⟩ : orbit H x) ⟨h • x, h, rfl⟩
  have fix : (↑a : G ⧸ H) = ↑(h.val * a) := congrArg Subtype.val e
  rw [mul_assoc]
  exact QuotientGroup.eq.mp fix

lemma normalFromPoints (single : ∀ x : G ⧸ H, Nat.card (orbit H x) = 1) : H.Normal := by
  exact ⟨fun h hh g => by simpa using conjugate H single g⁻¹ ⟨h, hh⟩⟩

/-- The two implications exhibit the dependencies. Proof use in a text is editorial. -/
theorem certificate [Finite G]
    (lagrange : Nat.card H ∣ Nat.card G)
    (least : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → H.index ≤ q) :
    (H.normalCore.relIndex H ∣ (H.index - 1).factorial →
      H.normalCore.relIndex H ∣ Nat.card H → H.normalCore.Normal → H.Normal) ∧
    ((∀ a b : G ⧸ H, a ∈ orbit H b → orbit H a = orbit H b) →
      (∀ x : G ⧸ H, Nat.card (orbit H x) * Nat.card (stabilizer H x) = Nat.card H) →
      H.Normal) := by
  constructor
  · intro factorial tower normal
    have one := squeeze factorial (tower.trans lagrange) least
    have eq := le_antisymm (Subgroup.relIndex_eq_one.mp one) H.normalCore_le
    exact eq.symm ▸ normal
  · intro partition count
    have div (x : G ⧸ H) : Nat.card (orbit H x) ∣ Nat.card H := ⟨_, (count x).symm⟩
    exact normalFromPoints H (points H (orbitBound H partition)
      (fun x => (div x).trans lagrange) least)

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check08
