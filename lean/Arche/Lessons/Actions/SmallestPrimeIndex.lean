import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card

namespace Arche.Lessons.Actions.SmallestPrimeIndex
open MulAction
variable {G : Type*} [Group G] (H : Subgroup G)

lemma factorialBound [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1).factorial := by
  have h := H.index_normalCore_dvd_factorial_index
  rw [← Subgroup.relIndex_mul_index H.normalCore_le,
    ← Nat.mul_factorial_pred H.index_pos.ne', mul_comm _ H.index] at h
  exact Nat.dvd_of_mul_dvd_mul_left H.index_pos h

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

lemma orbitBound [H.FiniteIndex] (x : G ⧸ H) (ne : x ≠ ↑(1 : G)) :
    Nat.card (orbit H x) < H.index := by
  have miss : ((1 : G) : G ⧸ H) ∉ orbit H x := by
    intro mem
    have e := orbit_eq_iff.mpr mem
    have hx : x ∈ orbit H ((1 : G) : G ⧸ H) := by rw [e]; exact mem_orbit_self x
    obtain ⟨h, rfl⟩ := hx
    exact ne (baseFixed H h)
  have lt := Set.ncard_lt_ncard (show orbit H x ⊂ Set.univ from
    ⟨Set.subset_univ _, fun h => miss (h (Set.mem_univ _))⟩)
  rw [Set.ncard_univ] at lt
  exact lt

lemma orbitCount (x : G ⧸ H) :
    Nat.card (orbit H x) * Nat.card (stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup H x)]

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

theorem primeCore [Finite G] (_nontrivial : 1 < Nat.card G) (p : ℕ)
    (hp : p = (Nat.card G).minFac) (idx : H.index = p) : H.Normal := by
  have s1 : H.normalCore.relIndex H ∣ (p - 1).factorial := idx ▸ factorialBound H
  have s2 := (Subgroup.relIndex_dvd_card (H := H.normalCore) (K := H)).trans
    H.card_subgroup_dvd_card
  have s3 := squeeze s1 s2 (fun _ q d => hp ▸ Nat.minFac_le_of_dvd q.two_le d)
  have eq := le_antisymm (Subgroup.relIndex_eq_one.mp s3) H.normalCore_le
  -- s4
  exact eq.symm ▸ H.normalCore_normal

theorem generalCore [Finite H] [H.FiniteIndex] (_two : 2 ≤ H.index)
    (least : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → H.index ≤ q) : H.Normal := by
  have s1 := factorialBound H
  have s2 := squeeze s1 (H.normalCore.relIndex_dvd_card H) least
  -- s3
  have eq := le_antisymm (Subgroup.relIndex_eq_one.mp s2) H.normalCore_le
  exact eq.symm ▸ H.normalCore_normal

theorem primeOrbits [Finite G] (_nontrivial : 1 < Nat.card G) (p : ℕ)
    (hp : p = (Nat.card G).minFac) (idx : H.index = p) : H.Normal := by
  have s1 := orbitBound H
  have s2 (x : G ⧸ H) : Nat.card (orbit H x) ∣ Nat.card G :=
    dvd_trans (show Nat.card (orbit H x) ∣ Nat.card H from ⟨_, (orbitCount H x).symm⟩)
      H.card_subgroup_dvd_card
  have s3 := points H s1 s2 (fun _ q d => (idx.trans hp).le.trans
    (Nat.minFac_le_of_dvd q.two_le d))
  -- s4
  exact normalFromPoints H s3

theorem generalOrbits [Finite H] [H.FiniteIndex] (_two : 2 ≤ H.index)
    (least : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → H.index ≤ q) : H.Normal := by
  have s1 := orbitBound H
  have s2 (x : G ⧸ H) : Nat.card (orbit H x) ∣ Nat.card H := ⟨_, (orbitCount H x).symm⟩
  have s3 := conjugate H (points H s1 s2 least)
  -- s4
  exact ⟨fun h hh g => by simpa using s3 g⁻¹ ⟨h, hh⟩⟩

#print axioms primeCore
#print axioms generalCore
#print axioms primeOrbits
#print axioms generalOrbits

end Arche.Lessons.Actions.SmallestPrimeIndex
