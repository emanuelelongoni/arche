import Mathlib
import Arche.Lessons.GroupSeries.UnrefinableSeries
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Finset
namespace Arche.Lessons.Astra.SeriesCompositionSeries1.Abelian

variable {A : Type*} [CommGroup A]

noncomputable def q (S : Series A) (i : ℕ) : ℕ := (tm S (i+1)).relIndex (tm S i)

private theorem simpleFactor {S : Series A} (hs : S.IsComposition) (i : ℕ) (hi : i < S.length) :
    (q S i).Prime ∧ Nonempty (Factor (tm S i) (tm S (i+1)) ≃* Multiplicative (ZMod (q S i))) := by
  obtain ⟨_, h⟩ := factorsHave_iff.mp hs i hi
  have hp : (q S i).Prime := Group.is_simple_iff_prime_card.mp h
  let : Fact (q S i).Prime := ⟨hp⟩
  have : IsCyclic (Factor (tm S i) (tm S (i+1))) := isCyclic_of_prime_card (p := q S i) rfl
  exact ⟨hp, ⟨mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl)⟩⟩

private theorem orders {S : Series A} (hs : S.IsComposition) :
    Finite A ∧ Nat.card A = ∏ i ∈ range S.length, q S i := by
  have aux (i : ℕ) (hi : i ≤ S.length) :
      Finite (tm S i) ∧ Nat.card (tm S i) = ∏ j ∈ Ico i S.length, q S j := by
    induction hi using Nat.decreasingInduction with
    | self => rw [tm_length]; exact ⟨inferInstance, by simp⟩
    | of_succ i hi ih =>
      obtain ⟨hf, he⟩ := ih
      -- Count the equal-sized cosets of the next term in this term.
      have hc : Nat.card (tm S i) = q S i * Nat.card (tm S (i+1)) := by
        rw [q, ← Subgroup.relIndex_bot_left (tm S i), ← Subgroup.relIndex_bot_left (tm S (i+1)),
          mul_comm]
        exact (Subgroup.relIndex_mul_relIndex _ _ _ bot_le (tm_antitone S i.le_succ)).symm
      exact ⟨Nat.finite_of_card_ne_zero (hc.symm ▸ mul_ne_zero (simpleFactor hs i hi).1.ne_zero
        Nat.card_pos.ne'), by rw [hc, he, prod_eq_prod_Ico_succ_bot hi]⟩
  obtain ⟨hf, he⟩ := aux 0 (Nat.zero_le _)
  rw [tm_zero] at hf he
  have h : Nat.card A = ∏ i ∈ range S.length, q S i := by simpa using he
  exact ⟨Nat.finite_of_card_ne_zero (by rw [← Subgroup.card_top]; exact Nat.card_pos.ne'), h⟩

private theorem atPrime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : ℕ) :
    (∑ i ∈ s, (f i).factorization) x = ∑ i ∈ s, (f i).factorization x :=
  map_sum (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) x) _ _

theorem abelian (A : Type*) [CommGroup A] :
    ((∃ S : Series A, S.IsComposition) ↔ Finite A) ∧
    ∀ S : Series A, S.IsComposition →
      (∀ i < S.length, (q S i).Prime ∧
        Nonempty (Factor (tm S i) (tm S (i+1)) ≃* Multiplicative (ZMod (q S i)))) ∧
      ∀ {k : ℕ} (p a : Fin k → ℕ), (∀ j, (p j).Prime) → Function.Injective p →
        Nat.card A = ∏ j, p j ^ a j →
        S.length = ∑ j, a j ∧ ∀ j, #{i ∈ range S.length | q S i = p j} = a j := by
  refine ⟨⟨fun ⟨_, hs⟩ => (orders hs).1, fun _ => exists_composition_by_descent A⟩,
    fun S hs => ⟨simpleFactor hs, ?_⟩⟩
  intro k p a hp hinj h
  have hq : ∀ i ∈ range S.length, (q S i).Prime :=
    fun i hi => (simpleFactor hs i (mem_range.mp hi)).1
  have hprod := (orders hs).2.symm.trans h
  have hc (j : Fin k) : #{i ∈ range S.length | q S i = p j} = a j := by
    have he := congrArg (fun m : ℕ => m.factorization (p j)) hprod
    rw [Nat.factorization_prod (fun i hi => (hq i hi).ne_zero), atPrime,
      Nat.factorization_prod (fun i _ => pow_ne_zero _ (hp i).ne_zero), atPrime,
      sum_eq_single j (s := univ)] at he
    · simp [(hp j).factorization_self] at he
      rw [← he, card_filter]
      refine sum_congr rfl fun i hi => ?_
      simp [(hq i hi).factorization, Finsupp.single_apply, eq_comm]
    · intro i _ hi
      rw [Nat.factorization_pow, (hp i).factorization]
      simp [hinj.ne hi]
    · simp
  refine ⟨?_, hc⟩
  have cover (i : ℕ) (hi : i ∈ range S.length) : q S i ∈ univ.image p := by
    have hd : q S i ∣ ∏ j, p j ^ a j := hprod ▸ dvd_prod_of_mem _ hi
    obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (hq i hi).prime _).mp hd
    exact mem_image.mpr ⟨j, hj, ((Nat.prime_dvd_prime_iff_eq (hq i hi) (hp j)).mp
      ((hq i hi).dvd_of_dvd_pow hd)).symm⟩
  simp only [← hc]
  rw [← sum_image hinj.injOn (f := fun x => #{i ∈ range S.length | q S i = x}),
    sum_card_fiberwise_eq_card_filter, filter_true_of_mem cover, card_range]

end Arche.Lessons.Astra.SeriesCompositionSeries1.Abelian
