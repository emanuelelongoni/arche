import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.KrullDimension
import Mathlib.Tactic

/-!
# The length of a chain of subgroups

Along a chain of subgroups of a finite group the order is the product of the indices of the steps.
So the length of the chain is at most the number of prime factors of the order, counted with
multiplicity.
-/

namespace Arche.Lessons.GroupProofs.Order.LengthsOfSubgroupChains

open scoped ArithmeticFunction.Omega

/-- `H 0 < H 1 < ⋯ < H m`, a chain of length `m`; the values beyond `m` play no part. -/
def IsChainOfLength {G : Type*} [Group G] (H : ℕ → Subgroup G) (m : ℕ) : Prop :=
  ∀ i < m, H i < H (i + 1)

variable {G : Type*} [Group G]

/-- Lagrange's theorem for one step. -/
theorem card_step {A B : Subgroup G} (h : A ≤ B) : Nat.card B = A.relIndex B * Nat.card A := by
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex ⊥ A B bot_le h).symm

/-- The step indices are not zero, as the group is finite. -/
theorem relIndex_ne_zero [Finite G] (A B : Subgroup G) : A.relIndex B ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

/-- Orders multiply along the chain, `|H m| = |H 0| ∏ [H (i + 1) : H i]`. -/
theorem card_eq_prod {H : ℕ → Subgroup G} {m : ℕ} (hH : IsChainOfLength H m) :
    Nat.card (H m) = Nat.card (H 0) * ∏ i ∈ Finset.range m, (H i).relIndex (H (i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [card_step (hH m (by omega)).le, ih fun i hi => hH i (by omega), Finset.prod_range_succ]
    ring

/-- `Ω` turns a product into a sum. -/
theorem omega_prod {f : ℕ → ℕ} (hf : ∀ i, f i ≠ 0) (m : ℕ) :
    Ω (∏ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range m, Ω (f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih,
      ArithmeticFunction.cardFactors_mul (Finset.prod_ne_zero_iff.mpr fun i _ => hf i) (hf m)]

/-- The product formula after taking `Ω`. -/
theorem omega_eq_sum [Finite G] {H : ℕ → Subgroup G} {m : ℕ} (hH : IsChainOfLength H m) :
    Ω (Nat.card (H m)) =
      Ω (Nat.card (H 0)) + ∑ i ∈ Finset.range m, Ω ((H i).relIndex (H (i + 1))) := by
  have hf : ∀ i, (H i).relIndex (H (i + 1)) ≠ 0 := fun i => relIndex_ne_zero _ _
  rw [card_eq_prod hH, ArithmeticFunction.cardFactors_mul Nat.card_pos.ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ => hf i), omega_prod hf]

/-- A strict step has index at least `2`, so `Ω` of it is at least `1`. -/
theorem one_le_omega_step [Finite G] {A B : Subgroup G} (h : A < B) : 1 ≤ Ω (A.relIndex B) := by
  rw [Nat.one_le_iff_ne_zero, Ne, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
  rintro (h0 | h1)
  · exact relIndex_ne_zero A B h0
  · exact h.not_ge (Subgroup.relIndex_eq_one.mp h1)

/-- `Ω |G| = Ω [G : A] + Ω |A|`, so `Ω |A| ≤ Ω |G|`. -/
theorem omega_card [Finite G] (A : Subgroup G) :
    Ω (Nat.card G) = Ω A.index + Ω (Nat.card A) := by
  rw [← A.index_mul_card, ArithmeticFunction.cardFactors_mul Subgroup.index_ne_zero_of_finite
    Nat.card_pos.ne']

/-- The bound. -/
theorem length_le [Finite G] {H : ℕ → Subgroup G} {m : ℕ} (hH : IsChainOfLength H m) :
    m ≤ Ω (Nat.card G) := by
  have h1 : m ≤ ∑ i ∈ Finset.range m, Ω ((H i).relIndex (H (i + 1))) := by
    simpa using Finset.card_nsmul_le_sum (Finset.range m) _ 1
      fun i hi => one_le_omega_step (hH i (Finset.mem_range.mp hi))
  have h2 := omega_eq_sum hH
  have h3 := omega_card (H m)
  omega

/-- Equality holds exactly when every inequality used is an equality. -/
theorem length_eq_iff [Finite G] {H : ℕ → Subgroup G} {m : ℕ} (hH : IsChainOfLength H m) :
    m = Ω (Nat.card G) ↔
      H 0 = ⊥ ∧ H m = ⊤ ∧ ∀ i < m, ((H i).relIndex (H (i + 1))).Prime := by
  have h1 : ∀ i ∈ Finset.range m, 1 ≤ Ω ((H i).relIndex (H (i + 1))) :=
    fun i hi => one_le_omega_step (hH i (Finset.mem_range.mp hi))
  have hs : m ≤ ∑ i ∈ Finset.range m, Ω ((H i).relIndex (H (i + 1))) := by
    simpa using Finset.card_nsmul_le_sum (Finset.range m) _ 1 h1
  have h2 := omega_eq_sum hH
  have h3 := omega_card (H m)
  constructor
  · intro hm
    have e0 : Ω (Nat.card (H 0)) = 0 := by omega
    have e1 : Ω (H m).index = 0 := by omega
    have e2 : ∑ i ∈ Finset.range m, 1 = ∑ i ∈ Finset.range m, Ω ((H i).relIndex (H (i + 1))) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one] at e0
      exact Subgroup.card_eq_one.mp (e0.resolve_left Nat.card_pos.ne')
    · rw [ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one] at e1
      exact Subgroup.index_eq_one.mp (e1.resolve_left Subgroup.index_ne_zero_of_finite)
    · exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
        ((Finset.sum_eq_sum_iff_of_le h1).mp e2 i (Finset.mem_range.mpr hi)).symm
  · rintro ⟨h0, hm, hp⟩
    rw [h0, hm, Finset.sum_congr rfl fun i hi =>
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr (hp i (Finset.mem_range.mp hi))] at h2
    simpa using h2.symm

/-- A subgroup of order `p ^ k` is the top of a chain with a member of each order `p ^ i`, `i ≤ k`:
it has a subgroup of order `p ^ (k - 1)`, and so on down. -/
theorem prime_power_chain {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ K : Subgroup G, Nat.card K = p ^ k →
      ∃ H : ℕ → Subgroup G, H k = K ∧ IsChainOfLength H k ∧ ∀ i ≤ k, Nat.card (H i) = p ^ i := by
  have := Fact.mk hp
  induction k with
  | zero =>
    exact fun K hK => ⟨fun _ => K, rfl, fun i hi => absurd hi (by omega), fun i hi => by
      rw [Nat.le_zero.mp hi, hK]⟩
  | succ k ih =>
    intro K hK
    have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hp.pos _).ne')
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) p (n := k)
      (hK ▸ pow_dvd_pow p (Nat.le_succ k))
    have hM' : Nat.card (M.map K.subtype) = p ^ k := by
      rw [Subgroup.card_map_of_injective K.subtype_injective, hM]
    obtain ⟨H, hHk, hH, hcard⟩ := ih _ hM'
    have hlt : M.map K.subtype < K := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le M) fun h => ?_
      rw [h, hK] at hM'
      exact absurd (Nat.pow_right_injective hp.two_le hM') (by omega)
    refine ⟨fun i => if i ≤ k then H i else K, by simp, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · simpa [h.le, Nat.succ_le_of_lt h] using hH i h
      · simpa [hHk] using hlt
    · by_cases h : i ≤ k
      · simpa [h] using hcard i h
      · obtain rfl : i = k + 1 := by omega
        simpa using hK

/-- The height, as the supremum of the lengths of the chains, is at most `Ω |G|`. -/
theorem krullDim_le [Finite G] : Order.krullDim (Subgroup G) ≤ Ω (Nat.card G) := by
  refine iSup_le fun s => ?_
  have h : IsChainOfLength (fun i => if h : i < s.length + 1 then s.toFun ⟨i, h⟩ else ⊤)
      s.length := by
    intro i hi
    have h1 : i < s.length + 1 := by omega
    have h2 : i + 1 < s.length + 1 := by omega
    simp only [h1, h2, dite_true]
    exact s.step ⟨i, hi⟩
  exact_mod_cast length_le h

/-- A chain of length `m` shows that the height is at least `m`. -/
theorem le_krullDim {H : ℕ → Subgroup G} {m : ℕ} (hH : IsChainOfLength H m) :
    (m : WithBot ℕ∞) ≤ Order.krullDim (Subgroup G) :=
  Order.LTSeries.length_le_krullDim
    { length := m, toFun := fun i => H i, step := fun i => hH i i.2 }

/-- Atom `grp.order.chain-length-bound.proof-indices-multiply`.
For a finite group of order `n`: a chain of subgroups of length `m` has `m ≤ Ω(n)`, the poset of
subgroups has height at most `Ω(n)`, and a chain has length `Ω(n)` exactly when it runs from the
trivial subgroup to `G` with prime step indices. For `n = p ^ k` there is a chain of length
`k = Ω(n)`, with a member of each order `p ^ i`, and the height is `Ω(n)`. The last conjunct is the
infinite descending chain of the subgroups `2 ^ i ℤ` of the integers. -/
theorem chain_length_bound :
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ (H : ℕ → Subgroup G) (m : ℕ), IsChainOfLength H m → m ≤ Ω (Nat.card G)) ∧
      Order.krullDim (Subgroup G) ≤ Ω (Nat.card G) ∧
      (∀ (H : ℕ → Subgroup G) (m : ℕ), IsChainOfLength H m →
        (m = Ω (Nat.card G) ↔
          H 0 = ⊥ ∧ H m = ⊤ ∧ ∀ i < m, ((H i).relIndex (H (i + 1))).Prime)) ∧
      ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k →
        Ω (Nat.card G) = k ∧
        (∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ H k = ⊤ ∧ IsChainOfLength H k ∧
          ∀ i ≤ k, Nat.card (H i) = p ^ i) ∧
        Order.krullDim (Subgroup G) = Ω (Nat.card G)) ∧
    (∀ i : ℕ, AddSubgroup.zmultiples ((2 : ℤ) ^ (i + 1)) < AddSubgroup.zmultiples ((2 : ℤ) ^ i)) := by
  refine ⟨fun G _ _ => ⟨fun H m => length_le, krullDim_le, fun H m => length_eq_iff, ?_⟩, ?_⟩
  · intro p k hp hG
    have hΩ : Ω (Nat.card G) = k := by
      rw [hG, ArithmeticFunction.cardFactors_apply_prime_pow hp]
    obtain ⟨H, hk, hH, hcard⟩ := prime_power_chain hp k (⊤ : Subgroup G)
      (by rw [Subgroup.card_top, hG])
    refine ⟨hΩ, ⟨H, Subgroup.card_eq_one.mp (by simpa using hcard 0 (Nat.zero_le k)), hk, hH, hcard⟩,
      le_antisymm krullDim_le ?_⟩
    rw [hΩ]
    exact le_krullDim hH
  · intro i
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
      exact pow_dvd_pow 2 (Nat.le_succ i)
    · have h2 : (2 : ℤ) ^ i ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (i + 1)) :=
        h ▸ AddSubgroup.mem_zmultiples _
      rw [Int.mem_zmultiples_iff] at h2
      exact absurd ((pow_dvd_pow_iff (by norm_num) (by decide)).mp h2) (by omega)

end Arche.Lessons.GroupProofs.Order.LengthsOfSubgroupChains
