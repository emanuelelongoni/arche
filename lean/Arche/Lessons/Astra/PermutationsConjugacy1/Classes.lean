import Arche.Lessons.Permutations.Conjugacy


namespace Arche.Lessons.Astra.PermutationsConjugacy1.Classes

open Equiv Equiv.Perm Arche.Lessons.Permutations.Conjugacy
open Arche.Lessons.Permutations.OrderAndCycleType
open scoped Nat

/-- Drop factors of value one at absent lengths, retaining all fixed points. -/
lemma actual {n : ℕ} (p : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {p}) =
      ∏ i ∈ p.partition.parts.toFinset, i ^ p.partition.parts.count i *
        (p.partition.parts.count i)! := by
  let k (i : Fin n) := i.val + 1
  let f (i : ℕ) := i ^ p.partition.parts.count i * (p.partition.parts.count i)!
  have subset : p.partition.parts.toFinset ⊆ Finset.univ.image k := by
    intro i hi
    have mem := Multiset.mem_toFinset.mp hi
    have pos := p.partition.parts_pos mem
    have upper := (Multiset.le_sum_of_mem mem).trans_eq
      (p.partition.parts_sum.trans (Fintype.card_fin n))
    exact Finset.mem_image.mpr ⟨⟨i-1, by omega⟩, Finset.mem_univ _, by dsimp [k]; omega⟩
  have eq := Finset.prod_subset (f := f) subset (by
    intro i _ hi
    have h := Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi)
    simp [f, h])
  rw [Finset.prod_image (show Set.InjOn k (Finset.univ : Finset (Fin n)) from
    fun _ _ _ _ h => Fin.ext (Nat.succ.inj h))] at eq
  exact (conjugacyCentralizerCardUsingClassSize p).trans eq.symm

theorem certificate (n : ℕ) :
    (3 ≤ n → Subgroup.center (Perm (Fin n)) = ⊥) ∧
    (n ≤ 2 → (∀ a b : Perm (Fin n), a * b = b * a) ∧
      Subgroup.center (Perm (Fin n)) = ⊤) := by
  constructor
  · intro hn
    apply bot_unique
    intro p hp
    apply Subgroup.mem_bot.mpr
    let s := p.partition.parts.toFinset
    let m := fun i => p.partition.parts.count i
    have pos (i) (hi : i ∈ s) := p.partition.parts_pos (Multiset.mem_toFinset.mp hi)
    have mp (i) (hi : i ∈ s) := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
    have weight : ∑ i ∈ s, i * m i = n := orderNamedTypeMultiplicityWeightedSum p
    have full := (conjCentreIffFullCentralizerCard p).mp hp
    rw [Fintype.card_perm, Fintype.card_fin, actual] at full
    change (∏ i ∈ s, i ^ m i * (m i)!) = n ! at full
    have first := conjCentreTypeArithmetic s m pos
    have second := conjCentreCombinedFactorials s (fun i => i * m i)
    rw [weight] at second
    have only := second.2.mp (le_antisymm second.1 (full ▸ first : n ! ≤ ∏ i ∈ s, (i * m i)!))
    apply cycleType_eq_zero.mp
    by_contra nonempty
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero nonempty
    have two := two_le_of_mem_cycleType hi
    have hs : i ∈ s := by
      apply Multiset.mem_toFinset.mpr
      rw [parts_partition]
      exact Multiset.mem_add.mpr (.inl hi)
    have one : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun j hj =>
      only j hj i hs (Nat.mul_pos (pos j hj) (mp j hj)).ne'
        (Nat.mul_pos (pos i hs) (mp i hs)).ne'⟩
    rw [one, Finset.prod_singleton] at full
    rw [one, Finset.sum_singleton] at weight
    have eq := (conjCentreBlockFactorialEquality i (m i) (pos i hs) (mp i hs)).mp
      (full.trans (congrArg Nat.factorial weight.symm))
    rcases eq with h | ⟨h,h'⟩
    · omega
    · rw [h', mul_one] at weight
      omega
  · intro hn
    have all (p : Perm (Fin n)) : p ∈ Subgroup.center (Perm (Fin n)) :=
      conjCentreSmallByArithmetic p hn _ (fun i => p.partition.parts.count i)
        (fun _ hi => p.partition.parts_pos (Multiset.mem_toFinset.mp hi))
        (fun _ hi => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi))
        (orderNamedTypeMultiplicityWeightedSum p) (actual p)
    exact ⟨fun a b => Subgroup.mem_center_iff.mp (all b) a, top_unique fun p _ => all p⟩

end Arche.Lessons.Astra.PermutationsConjugacy1.Classes
