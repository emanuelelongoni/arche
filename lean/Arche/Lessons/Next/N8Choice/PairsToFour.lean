import Arche.Lessons.Next.N8Choice.SmallSets

/-! `set.choice.pairs-to-four.proof`: six votes for four candidates. -/

namespace Arche.Lessons.Next.N8Choice.PairsToFour

open SmallSets

universe u v

variable {S : Type u} {T : Type v}

/-- The number `v(x)` of pairs from which `x` is chosen. -/
noncomputable def votes (c : Choices 2 S) (x : S) : ℕ := Nat.card {P // (c P).1 = x}

/-- `M` is the set of the elements that are chosen most often. -/
def IsMost (c : Choices 2 S) (M : Finset S) : Prop := ∀ x, x ∈ M ↔ ∀ y, votes c y ≤ votes c x

/-- Step 1. There are six pairs, so the numbers of votes have the sum `6`. -/
lemma sum_votes [Fintype S] (hS : Nat.card S = 4) (c : Choices 2 S) : ∑ x, votes c x = 6 := by
  classical
  have six : Fintype.card {P : Finset S // P.card = 2} = 6 := by
    rw [Fintype.card_finset_len, ← Nat.card_eq_fintype_card, hS]
    rfl
  rw [← six, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv fun P => (c P).1), Nat.card_sigma]
  rfl

/-- Step 1. The set `M` exists, and it has one, two or three elements. It is not everything, since
`6` is not a multiple of `4`. -/
lemma step_one (hS : Nat.card S = 4) (c : Choices 2 S) :
    ∃ M, IsMost c M ∧ (M.card = 1 ∨ M.card = 2 ∨ M.card = 3) := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite S
  have hF : Fintype.card S = 4 := by rw [← Nat.card_eq_fintype_card, hS]
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let M := Finset.univ.filter fun x => ∀ y, votes c y ≤ votes c x
  have hM : IsMost c M := fun x => by simp [M]
  refine ⟨M, hM, ?_⟩
  have pos : 0 < M.card := by
    obtain ⟨x, hx⟩ := Finite.exists_max (votes c)
    exact Finset.card_pos.mpr ⟨x, (hM x).mpr hx⟩
  have lt : M.card < 4 := by
    rw [← hF]
    refine lt_of_le_of_ne (Finset.card_le_univ M) fun all => ?_
    have eq : ∀ x y, votes c y = votes c x := fun x y => by
      have h : ∀ z, z ∈ M := fun z => (Finset.card_eq_iff_eq_univ M).mp all ▸ Finset.mem_univ z
      exact le_antisymm ((hM x).mp (h x) y) ((hM y).mp (h y) x)
    obtain ⟨x⟩ := ‹Nonempty S›
    have sum := sum_votes hS c
    rw [Finset.sum_congr rfl fun y _ => eq x y, Finset.sum_const, Finset.card_univ, hF,
      smul_eq_mul] at sum
    omega
  omega

/-- The rule of Step 2. If `M` has one element, take it; if `M` has two elements, take the one chosen
from this pair; if `M` has three elements, take the element outside `M`. -/
def IsWinner (c : Choices 2 S) (w : S) : Prop :=
  ∃ M, IsMost c M ∧ ((M.card = 1 ∧ w ∈ M) ∨ (∃ h : M.card = 2, (c ⟨M, h⟩).1 = w) ∨
    (M.card = 3 ∧ w ∉ M))

/-- Step 2. In a set with four elements the rule names exactly one element. -/
lemma one_winner (hS : Nat.card S = 4) (c : Choices 2 S) : ∃! w, IsWinner c w := by
  classical
  obtain ⟨M, hM, size⟩ := step_one hS c
  have only : ∀ N, IsMost c N → N = M := fun N hN => Finset.ext fun x => (hN x).trans (hM x).symm
  rcases size with h | h | h
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨a, ⟨_, hM, .inl ⟨h, by simp⟩⟩, ?_⟩
    rintro b ⟨N, hN, hb⟩
    obtain rfl := only N hN
    simpa using hb
  · refine ⟨_, ⟨M, hM, .inr (.inl ⟨h, rfl⟩)⟩, ?_⟩
    rintro b ⟨N, hN, hb⟩
    obtain rfl := only N hN
    rcases hb with ⟨h', -⟩ | ⟨_, e⟩ | ⟨h', -⟩
    · omega
    · exact e.symm
    · omega
  · have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite S
    have out : (Mᶜ).card = 1 := by
      rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hS, h]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp out
    have mem : ∀ x, x ∉ M ↔ x = a := fun x => by
      rw [← Finset.mem_compl, ha, Finset.mem_singleton]
    refine ⟨a, ⟨M, hM, .inr (.inr ⟨h, (mem a).mpr rfl⟩)⟩, ?_⟩
    rintro b ⟨N, hN, hb⟩
    obtain rfl := only N hN
    rcases hb with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, e⟩
    · omega
    · omega
    · exact (mem b).mp e

/-- Step 2, part (a). The choices from all pairs `P ⊆ X i` come from the hypothesis; from then on the
rule names the element of `X i`. -/
theorem four_of_two (h : Choose.{u} 2) : Choose.{u} 4 := by
  intro I X hX
  obtain ⟨c⟩ := choices_of_family h X
  exact ⟨fun i => (one_winner (hX i) (c i)).choose⟩

/-- Step 3, part (b). Choose a pair `(x, m)` from `X i × {1, …, k}` and keep `x`. -/
theorem of_multiple {k n : ℕ} (h : Choose.{u} (k * n)) : Choose.{u} n := by
  intro I X hX
  obtain ⟨c⟩ := h I (fun i => X i × Fin k) (fun i => by
    rw [Nat.card_prod, hX i, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm])
  exact ⟨fun i => (c i).1⟩

/-- `set.choice.pairs-to-four.proof`. (a) Choices from pairs give choices from sets of four. (b)
Choices from sets with `kn` elements give choices from sets with `n` elements. So choosing from pairs
and choosing from sets of four are equally hard. -/
theorem pairs_to_four :
    (Choose.{u} 2 → Choose.{u} 4) ∧
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → Choose.{u} (k * n) → Choose.{u} n) ∧
    (Choose.{u} 2 ↔ Choose.{u} 4) :=
  ⟨four_of_two, fun _ _ _ _ => of_multiple, four_of_two, of_multiple (k := 2) (n := 2)⟩

end Arche.Lessons.Next.N8Choice.PairsToFour
