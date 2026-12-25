import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # The conjugates of a proper subgroup do not cover a finite group -/

namespace Arche.Lessons.Catalogue.Actions.UnionOfConjugates

open Subgroup MulAction

variable {G : Type*} [Group G]

/-- The conjugate `gHg⁻¹`. -/
abbrev conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

/-- The union of the conjugates of `H`. -/
def union (H : Subgroup G) : Set G := ⋃ g : G, (conj g H : Set G)

lemma mem_conj {g x : G} {H : Subgroup G} : x ∈ conj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

lemma mem_union {x : G} {H : Subgroup G} : x ∈ union H ↔ ∃ g, g⁻¹ * x * g ∈ H := by
  simp only [union, Set.mem_iUnion, SetLike.mem_coe, mem_conj]

/-- The bound leaves room for an element outside the union, because the index is at least `2`. -/
lemma missed [Finite G] {H : Subgroup G} (hH : H ≠ ⊤)
    (bound : Nat.card (union H) ≤ Nat.card G - H.index + 1) :
    ∃ x : G, ∀ g : G, x ∉ conj g H := by
  by_contra all
  push Not at all
  have e : union H = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (all x)
  have two : 1 < H.index := H.one_lt_index_of_ne_top hH
  have le : H.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos H.index_dvd_card
  rw [e, Nat.card_congr (Equiv.Set.univ G)] at bound
  omega

/-- There are at most `[G : H]` conjugates: `gHg⁻¹` depends only on the coset `gH`. -/
lemma card_conjugates_le [Finite G] (H : Subgroup G) :
    Nat.card (Set.range fun g : G => conj g H) ≤ H.index := by
  choose r hr using fun K : Set.range fun g : G => conj g H => K.2
  refine Nat.card_le_card_of_injective (fun K => (r K : G ⧸ H)) fun K L h => Subtype.ext ?_
  have h' : (r K)⁻¹ * r L ∈ H := QuotientGroup.eq.mp h
  rw [← hr K, ← hr L]
  ext x
  change x ∈ conj (r K) H ↔ x ∈ conj (r L) H
  rw [mem_conj, mem_conj]
  have e : (r L)⁻¹ * x * r L =
      ((r K)⁻¹ * r L)⁻¹ * ((r K)⁻¹ * x * r K) * ((r K)⁻¹ * r L) := by group
  rw [e, H.mul_mem_cancel_right h', H.mul_mem_cancel_left (H.inv_mem h')]

/-- The union of the conjugates of a proper subgroup `H` of a finite group has at most
`|G| - [G : H] + 1` elements, so some element lies in no conjugate. Proof by counting the elements
other than the identity.
Atom: `grp.actions.union-of-conjugates.proof-count-non-identity-elements`. -/
theorem by_counting [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card (union H) ≤ Nat.card G - H.index + 1 ∧ ∃ x : G, ∀ g : G, x ∉ conj g H := by
  classical
  have := Fintype.ofFinite G
  have bound : Nat.card (union H) ≤ Nat.card G - H.index + 1 := by
    let C : Finset (Subgroup G) := Finset.univ.image fun g : G => conj g H
    let f : Subgroup G → Finset G := fun K => (K : Set G).toFinset.erase 1
    have hC : C.card ≤ H.index := by
      have e : (C : Set (Subgroup G)) = Set.range fun g : G => conj g H := by simp [C]
      have c : Nat.card (C : Set (Subgroup G)) = C.card := by simp
      rw [← c, e]
      exact card_conjugates_le H
    have hf : ∀ K ∈ C, (f K).card ≤ Nat.card H - 1 := by
      intro K hK
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hK
      have c : Nat.card (conj g H) = Nat.card H :=
        (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm
      have one : (1 : G) ∈ ((conj g H : Subgroup G) : Set G).toFinset :=
        Set.mem_toFinset.mpr (conj g H).one_mem
      rw [Finset.card_erase_of_mem one, Set.toFinset_card, ← c,
        Nat.card_eq_fintype_card]
      rfl
    have cover : (union H).toFinset ⊆ insert 1 (C.biUnion f) := by
      intro x hx
      have hU : x ∈ union H := Set.mem_toFinset.mp hx
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hU
      by_cases h1 : x = 1
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨conj g H, Finset.mem_image_of_mem _ (Finset.mem_univ g), ?_⟩)
        exact Finset.mem_erase.mpr ⟨h1, Set.mem_toFinset.mpr hg⟩
    calc Nat.card (union H) = (union H).toFinset.card := by
          rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      _ ≤ (C.biUnion f).card + 1 := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
      _ ≤ C.card * (Nat.card H - 1) + 1 :=
          Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ _ hf) 1
      _ ≤ H.index * (Nat.card H - 1) + 1 := by gcongr
      _ = Nat.card G - H.index + 1 := by
          rw [Nat.mul_sub, mul_one, H.index_mul_card]
  exact ⟨bound, missed hH bound⟩

/-- An element fixes a left coset of `H` exactly when it lies in a conjugate of `H`. -/
lemma fixes_iff {H : Subgroup G} {x : G} : (fixedBy (G ⧸ H) x).Nonempty ↔ x ∈ union H := by
  rw [mem_union]
  have key (a : G) : x • (a : G ⧸ H) = a ↔ a⁻¹ * x * a ∈ H := by
    change ((x * a : G) : G ⧸ H) = a ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | _ a => exact ⟨a, (key a).mp hq⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (key a).mpr ha⟩

/-- The same theorem by the action on the cosets: the numbers of fixed cosets add up to `|G|`, and
the identity alone fixes `[G : H]`.
Atom: `grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets`. -/
theorem by_fixed_cosets [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card (union H) ≤ Nat.card G - H.index + 1 ∧ ∃ x : G, ∀ g : G, x ∉ conj g H := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ H)
  have := Fintype.ofFinite (orbitRel.Quotient G (G ⧸ H))
  have bound : Nat.card (union H) ≤ Nat.card G - H.index + 1 := by
    -- one orbit, so the numbers of fixed cosets add up to the order of the group
    have orbits : Fintype.card (orbitRel.Quotient G (G ⧸ H)) = 1 := by
      have s : Subsingleton (orbitRel.Quotient G (G ⧸ H)) :=
        (pretransitive_iff_subsingleton_quotient G (G ⧸ H)).mp inferInstance
      have : Nonempty (orbitRel.Quotient G (G ⧸ H)) := ⟨Quotient.mk'' ((1 : G) : G ⧸ H)⟩
      exact Fintype.card_eq_one_iff_nonempty_unique.mpr ⟨Unique.mk' _⟩
    have total : ∑ g : G, Fintype.card (fixedBy (G ⧸ H) g) = Nat.card G := by
      rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, orbits, one_mul,
        Nat.card_eq_fintype_card]
    have first : Fintype.card (fixedBy (G ⧸ H) (1 : G)) = H.index := by
      rw [index_eq_card, ← Nat.card_eq_fintype_card, fixedBy_one_eq_univ]
      exact Nat.card_congr (Equiv.Set.univ _)
    have rest : ((union H).toFinset.erase 1).card ≤
        ∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (fixedBy (G ⧸ H) g) := by
      calc ((union H).toFinset.erase 1).card
          = ∑ g ∈ (union H).toFinset.erase 1, 1 := by simp
        _ ≤ ∑ g ∈ (union H).toFinset.erase 1, Fintype.card (fixedBy (G ⧸ H) g) := by
            refine Finset.sum_le_sum fun g hg => ?_
            have hU : g ∈ union H := Set.mem_toFinset.mp (Finset.mem_of_mem_erase hg)
            exact Fintype.card_pos_iff.mpr (fixes_iff.mpr hU).to_subtype
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
    have one : (1 : G) ∈ (union H).toFinset :=
      Set.mem_toFinset.mpr (mem_union.mpr ⟨1, by simp [one_mem]⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), first] at total
    have size : Nat.card (union H) = (union H).toFinset.card := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [Finset.card_erase_of_mem one] at rest
    omega
  exact ⟨bound, missed hH bound⟩

end Arche.Lessons.Catalogue.Actions.UnionOfConjugates
