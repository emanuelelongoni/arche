import Arche.Lessons.Catalogue.Sylow.SharedS04
import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! The Sylow subgroups of `A₅`, found from its elements and not from its simplicity, and the
isomorphism of a simple group of order 60 with `A₅`. -/

namespace Arche.Lessons.Catalogue.Sylow.SharedS04AlternatingFive

open Subgroup SharedS04 Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

local notation "A5" => alternatingGroup (Fin 5)

lemma cardA5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

/-- The elements of prime order `p` in `A₅` that are single cycles, counted by cycle type. -/
lemma countCycles (p n : ℕ)
    (only : ∀ g : Equiv.Perm (Fin 5), orderOf g = p → g.cycleType = {p})
    (count : (if (({p} : Multiset ℕ).sum ≤ Fintype.card (Fin 5) ∧ ∀ a ∈ ({p} : Multiset ℕ), 2 ≤ a) ∧
        Even (({p} : Multiset ℕ).sum + Multiset.card ({p} : Multiset ℕ)) then
        (Fintype.card (Fin 5)).factorial / ((Fintype.card (Fin 5) - ({p} : Multiset ℕ).sum).factorial *
          (({p} : Multiset ℕ).prod *
            (∏ n ∈ ({p} : Multiset ℕ).toFinset, (Multiset.count n {p}).factorial))) else 0) = n) :
    {g : A5 | orderOf g = p}.ncard = n := by
  rw [← count, ← AlternatingGroup.card_of_cycleType (Fin 5) {p}, ← Set.ncard_coe_finset]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact only _ (by rw [Subgroup.orderOf_coe]; exact h)
  · intro h
    rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, h]
    simp

/-- A permutation of five points of prime order `p ≥ 3` is a single `p`-cycle. -/
lemma single (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (g : Equiv.Perm (Fin 5)) (hg : orderOf g = p) :
    g.cycleType = {p} := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := g) (by rw [hg]; exact hp)
  have s := Equiv.Perm.sum_cycleType_le g
  rw [hn, hg, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at s
  have : n = 0 := by nlinarith
  rw [hn, hg, this]
  rfl

lemma sixA5 : Nat.card (Sylow 5 A5) = 6 := by
  have c := countCycles 5 24 (single 5 (by decide) (by decide)) (by decide)
  rw [elementsOfOrder fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [cardA5]; rfl) (by decide) P] at c
  omega

lemma tenA5 : Nat.card (Sylow 3 A5) = 10 := by
  have c := countCycles 3 20 (single 3 (by decide) (by decide)) (by decide)
  rw [elementsOfOrder fun P => by
    simpa using sylowCard (p := 3) (n := 1) (m := 20) (by rw [cardA5]; rfl) (by decide) P] at c
  omega

/-- The identity and the three double transpositions that fix the last point. -/
def four : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

set_option maxRecDepth 100000 in
lemma mem_four : ∀ g : Equiv.Perm (Fin 5),
    g ∈ four ↔ (Equiv.Perm.sign g = 1 ∧ g 4 = 4 ∧ g * g = 1) := by decide

set_option maxRecDepth 100000 in
lemma four_mul : ∀ a ∈ four, ∀ b ∈ four, a * b ∈ four := by decide

lemma four_card : four.card = 4 := by decide

/-- These four elements form a subgroup of `A₅`. -/
def V : Subgroup A5 where
  carrier := {g | (g : Equiv.Perm (Fin 5)) ∈ four}
  mul_mem' {a b} ha hb := four_mul _ ha _ hb
  one_mem' := show (1 : Equiv.Perm (Fin 5)) ∈ four by decide
  inv_mem' {a} ha := by
    have h := ((mem_four _).mp ha).2.2
    change ((a : Equiv.Perm (Fin 5))⁻¹) ∈ four
    rwa [inv_eq_of_mul_eq_one_left h]

lemma cardV : Nat.card V = 4 := by
  have c : Nat.card {g : Equiv.Perm (Fin 5) // g ∈ four} = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, four_card]
  rw [← c]
  exact Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.2⟩
      invFun := fun g => ⟨⟨g.1, Equiv.Perm.mem_alternatingGroup.mpr ((mem_four _).mp g.2).1⟩, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma cardStabiliser : Nat.card (MulAction.stabilizer A5 (4 : Fin 5)) = 12 := by
  have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  have m := card_mul_index (MulAction.stabilizer A5 (4 : Fin 5))
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin, cardA5] at m
  omega

/-- The even permutations that fix the last point normalise `V`. -/
lemma stabiliser_le : MulAction.stabilizer A5 (4 : Fin 5) ≤ normalizer (V : Set A5) := by
  rw [le_normalizer_iff]
  intro s hs v hv
  have s4 : (s : Equiv.Perm (Fin 5)) 4 = 4 := hs
  have s4' : (s : Equiv.Perm (Fin 5))⁻¹ 4 = 4 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact s4.symm
  obtain ⟨-, v4, vv⟩ := (mem_four _).mp (show (v : Equiv.Perm (Fin 5)) ∈ four from hv)
  refine (mem_four _).mpr ⟨(s * v * s⁻¹).2, ?_, ?_⟩
  · change (s : Equiv.Perm (Fin 5)) ((v : Equiv.Perm (Fin 5)) ((s : Equiv.Perm (Fin 5))⁻¹ 4)) = 4
    rw [s4', v4, s4]
  · change (s : Equiv.Perm (Fin 5)) * v * (s : Equiv.Perm (Fin 5))⁻¹ *
      ((s : Equiv.Perm (Fin 5)) * v * (s : Equiv.Perm (Fin 5))⁻¹) = 1
    calc _ = (s : Equiv.Perm (Fin 5)) * (v * v) * (s : Equiv.Perm (Fin 5))⁻¹ := by group
      _ = 1 := by rw [vv]; group

/-- `V` is not normal: the five-cycle carries one of its elements outside. -/
lemma notNormal : ¬ V.Normal := by
  intro n
  let c : A5 := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have h : ((c * v * c⁻¹ : A5) : Equiv.Perm (Fin 5)) ∈ four :=
    n.conj_mem v (show (v : Equiv.Perm (Fin 5)) ∈ four by decide) c
  revert h
  decide

lemma fiveA5 : Nat.card (Sylow 2 A5) = 5 := by
  obtain ⟨S, hS⟩ := eqOfCard (p := 2) (k := 2) (G := A5)
    (sylowCard (m := 15) (by rw [cardA5]; rfl) (by decide)) V cardV
  have m := normaliserCard S
  rw [cardA5, show normalizer (S : Set A5) = normalizer (V : Set A5) by rw [← hS]; rfl] at m
  have d := card_dvd_of_le stabiliser_le
  rw [cardStabiliser] at d
  obtain ⟨k, hk⟩ := d
  have ne : Nat.card (Sylow 2 A5) ≠ 1 := by
    intro h
    exact notNormal (hS ▸ normalOfOne h S)
  rw [hk] at m
  have five : Nat.card (Sylow 2 A5) * k = 5 := by
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 12 by decide) ?_
    linarith
  exact ((Nat.dvd_prime (by decide)).mp (Dvd.intro _ five)).resolve_left ne

/-- The number of Sylow `2`-subgroups of a simple group of order `60` is five or fifteen. -/
lemma fiveOrFifteen (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
  have several := severalOfSimple (G := G) (p := 2) (hG ▸ by decide) fun P e => by
    rw [Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared.card2 hG P, hG] at e; omega
  have f := sylowDvdFactorial several
  rw [hG] at f
  exact values (p := 2) hG (by decide) (fun k => ¬ 2 ∣ k → 1 < k → 60 ∣ k.factorial → k = 5 ∨ k = 15)
      (by
        intro k hk d o _ h1 f
        have : k ∈ (List.range 61).filter (fun k => k ∣ 60 ∧ k % 2 = 1 ∧ 1 < k) :=
          List.mem_filter.mpr ⟨hk, by simpa using ⟨d, o, h1⟩⟩
        have all : (List.range 61).filter (fun k => k ∣ 60 ∧ k % 2 = 1 ∧ 1 < k) = [3, 5, 15] := by
          decide
        rw [all] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl
        · exact absurd f (by decide)
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (not_dvd_card_sylow 2 G) several f

/-- A simple group of order `60` is isomorphic to `A₅`: it has a subgroup of index `5`. -/
lemma isoA5 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nonempty (G ≃* A5) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases fiveOrFifteen G hG with five | fifteen
  · obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := G)
    have ix : (normalizer (S : Set G)).index = 5 := by rw [← S.card_eq_index_normalizer, five]
    obtain ⟨c, only⟩ :=
      Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02.fiveCosets _ ix
    obtain ⟨φ, -, -, bij⟩ :=
      Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02.insideA5 hG _ c only
    exact ⟨MulEquiv.ofBijective φ bij⟩
  · exact (Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02.certificate G
      hG).2.2.2.2.2 fifteen

end Arche.Lessons.Catalogue.Sylow.SharedS04AlternatingFive
