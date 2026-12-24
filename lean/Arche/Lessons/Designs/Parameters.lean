import Mathlib
import Arche.Lessons.Designs.Design

namespace Arche.Lessons.Designs.Parameters
open Finset Arche.Lessons.Designs.Design
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] {t k l : ℕ}

lemma twice (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  simpa using Nat.choose_succ_right_eq n 1

lemma sum_boole_nat {A : Type} (p : A → Prop) [DecidablePred p] (S : Finset A) :
    (∑ x ∈ S, if p x then 1 else 0 : ℕ) = (S.filter p).card := by
  simp

lemma count (D : Family X J t k l) (I : Finset X) (hi : I.card ≤ t) :
    through D.block I * (k-I.card).choose (t-I.card) =
      l * (Fintype.card X-I.card).choose (t-I.card) := by
  let S := powersetCard (t-I.card) (univ \ I)
  have row (T) (h : T ∈ S) : through D.block (I ∪ T) = l := by
    obtain ⟨hs,ht⟩ := mem_powersetCard.mp h
    apply D.cover
    have hd : Disjoint I T := disjoint_left.mpr fun x hx ht' =>
      (mem_sdiff.mp (hs ht')).2 hx
    rw [card_union_of_disjoint hd, ht, Nat.add_sub_of_le hi]
  have col (j : J) : #{T ∈ S | I ∪ T ⊆ D.block j} =
      if I ⊆ D.block j then (k-I.card).choose (t-I.card) else 0 := by
    split_ifs with h
    · have eq : S.filter (fun T => I ∪ T ⊆ D.block j) =
          powersetCard (t-I.card) (D.block j \ I) := by
        ext T
        simp only [mem_filter, S, mem_powersetCard, union_subset_iff, h, true_and]
        constructor
        · exact fun ⟨⟨a,b⟩,c⟩ => ⟨fun x hx => mem_sdiff.mpr
            ⟨c hx,(mem_sdiff.mp (a hx)).2⟩, b⟩
        · exact fun ⟨a,b⟩ => ⟨⟨fun x hx => mem_sdiff.mpr
            ⟨mem_univ _,(mem_sdiff.mp (a hx)).2⟩, b⟩,fun _ hx => (mem_sdiff.mp (a hx)).1⟩
      rw [eq, card_powersetCard, card_sdiff_of_subset h, D.size]
    · simp [union_subset_iff,h]
  have total := sum_congr (s₁ := S) rfl row
  unfold through at *
  simp_rw [← sum_boole_nat] at total
  rw [sum_comm] at total
  simp_rw [sum_boole_nat, col] at total
  simpa [← sum_filter, S, card_sdiff_of_subset (subset_univ I),
    mul_comm] using total

/-- comb.designs.parameters.proof (a), including independence of the chosen set. -/
theorem parameters (D : Family X J t k l) (I : Finset X) (hi : I.card ≤ t) :
    through D.block I = l * (Fintype.card X-I.card).choose (t-I.card) /
      (k-I.card).choose (t-I.card) := by
  rw [← count D I hi, Nat.mul_div_cancel _ (Nat.choose_pos (Nat.sub_le_sub_right D.middle _))]

def rep (X : Type) [Fintype X] (k l : ℕ) := l * (Fintype.card X-1)/(k-1)

lemma point (D : Family X J 2 k l) (x : X) : through D.block {x} = rep X k l := by
  simpa [rep] using parameters D {x} (by simp)

lemma pairs (D : Family X J 2 k l) :
    Fintype.card J * k * (k-1) = l * Fintype.card X * (Fintype.card X-1) := by
  have h := count D ∅ (by simp)
  simp [through] at h
  rw [mul_assoc, ← twice, ← mul_assoc, h, mul_assoc, twice, mul_assoc]

/-- comb.designs.parameters.proof (b), with replication given by the singleton count. -/
theorem relations (D : Family X J 2 k l) :
    Fintype.card J * k = Fintype.card X * rep X k l ∧
    rep X k l * (k-1) = l * (Fintype.card X-1) := by
  have hk := D.middle
  have hv := D.upper
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have h := count D {x} (by simp)
  rw [point D] at h
  simp at h
  refine ⟨Nat.eq_of_mul_eq_mul_right (show 0 < k-1 by omega) ?_, h⟩
  rw [pairs D, mul_assoc (Fintype.card X), h]
  ring

/-- comb.designs.parameters.proof (c), the two integrality restrictions modulo six. -/
theorem residues (D : Family X J 2 3 1) :
    Fintype.card X % 6 = 1 ∨ Fintype.card X % 6 = 3 := by
  have hv := D.upper
  have h := (relations D).2
  have g := pairs D
  simp at h g
  have a : 3 ∣ Fintype.card X * (Fintype.card X-1) := by
    rw [← g]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rcases Nat.prime_three.dvd_mul.mp a with ha | ha <;> omega


/-- comb.designs.parameters.proof (a)–(c), for arbitrary finite point and index types. -/
theorem parameterLaws :
    (∀ {t k l : ℕ} (D : Family X J t k l) (I : Finset X), I.card ≤ t →
      through D.block I = l * (Fintype.card X-I.card).choose (t-I.card) /
        (k-I.card).choose (t-I.card)) ∧
    (∀ {k l : ℕ} (D : Family X J 2 k l),
      (∀ x, through D.block {x} = rep X k l) ∧
      Fintype.card J * k = Fintype.card X * rep X k l ∧
      rep X k l * (k-1) = l * (Fintype.card X-1)) ∧
    (Family X J 2 3 1 → Fintype.card X % 6 = 1 ∨ Fintype.card X % 6 = 3) :=
  ⟨fun D => parameters D,fun D => ⟨point D,relations D⟩,residues⟩

end Arche.Lessons.Designs.Parameters
