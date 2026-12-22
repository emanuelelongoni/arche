import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check06
open MulAction
variable {G : Type*} [Group G] (H : Subgroup G)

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

abbrev S := Equiv.Perm (Fin 3)
def pairS : Finset S := {1, Equiv.swap 0 1}

def K : Subgroup S where
  carrier := ↑pairS
  one_mem' := show (1 : S) ∈ pairS by decide
  mul_mem' := by
    have mul : ∀ a ∈ pairS, ∀ b ∈ pairS, a * b ∈ pairS := by decide
    exact fun {a b} ha hb => mul a ha b hb
  inv_mem' := by
    have inv : ∀ a ∈ pairS, a⁻¹ ∈ pairS := by decide
    exact fun {a} ha => inv a ha

lemma indexK : K.index = 3 := by
  rw [Subgroup.index_eq_card_div, Nat.card_perm, Nat.card_fin]
  change 6 / Nat.card (↥pairS) = 3
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

lemma notNormal : ¬ K.Normal := by
  intro normal
  have bad : (Equiv.swap 0 2 : S) * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∉ pairS := by decide
  exact bad (normal.conj_mem _ (show (Equiv.swap 0 1 : S) ∈ pairS by decide) _)

theorem certificate [Finite G] :
    ((∀ h : H, h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)) ∧
      ∀ x : G ⧸ H, x ≠ ↑(1 : G) → Nat.card (orbit H x) < H.index) ∧
    ((∀ x : G ⧸ H, Nat.card (orbit H x) ∣ Nat.card H) ∧ Nat.card H ∣ Nat.card G) ∧
    ((∀ q : ℕ, q.Prime → q ∣ Nat.card G → H.index ≤ q) →
      ∀ x : G ⧸ H, Nat.card (orbit H x) = 1) ∧
    ((∀ x : G ⧸ H, Nat.card (orbit H x) = 1) → H.Normal) ∧
    (K.index = 3 ∧ ¬ ∀ x : S ⧸ K, Nat.card (orbit K x) = 1) := by
  have div (x : G ⧸ H) : Nat.card (orbit H x) ∣ Nat.card H := ⟨_, (orbitCount H x).symm⟩
  exact ⟨⟨baseFixed H, orbitBound H⟩, ⟨div, H.card_subgroup_dvd_card⟩,
    points H (orbitBound H) (fun x => (div x).trans H.card_subgroup_dvd_card),
    normalFromPoints H, indexK, fun single => notNormal (normalFromPoints K single)⟩

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check06
