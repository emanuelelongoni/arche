import Mathlib
import Arche.Lessons.Permutations.AutByThreeCycles

/-!
grp.permutations.aut-of-an.proof-by-orders-of-products.

The automorphisms of the alternating groups in degrees other than 6. The 3-cycles are recognised
among the elements of order 3 by the orders of products of two conjugate elements. No class is counted.
-/

namespace Arche.Lessons.Permutations.AutAnByOrdersOfProducts

open Equiv Equiv.Perm AutOfSn AutPreservingThreeCycles AutByThreeCycles

variable {n : ℕ}

/-- Step 1. The product of two 3-cycles has the order 1, 2, 3 or 5. -/
theorem productOfTwo {s t : Perm (Fin n)} (hs : s.IsThreeCycle) (ht : t.IsThreeCycle) :
    orderOf (s * t) = 1 ∨ orderOf (s * t) = 2 ∨ orderOf (s * t) = 3 ∨ orderOf (s * t) = 5 := by
  by_cases dis : Disjoint s.supportFinset t.supportFinset
  · -- no common point: the order is 3
    have d := disjoint_iff_disjoint_supportFinset.mpr dis
    rw [d.orderOf, hs.orderOf, ht.orderOf]
    decide
  -- at most five points are moved
  have five : (s * t).supportFinset.card ≤ 5 := by
    have h₁ := Finset.card_le_card (supportFinset_mul_subset s t)
    have h₂ := Finset.card_union_add_card_inter s.supportFinset t.supportFinset
    have h₃ := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp dis)
    rw [hs.card_supportFinset, ht.card_supportFinset] at h₂
    omega
  have even : sign (s * t) = 1 := by rw [map_mul, hs.sign, ht.sign, one_mul]
  rw [← sum_cycleType] at five
  rw [sign_of_cycleType] at even
  rw [← lcm_cycleType]
  have two : ∀ m ∈ (s * t).cycleType, 2 ≤ m := fun m => two_le_of_mem_cycleType
  generalize (s * t).cycleType = c at *
  have small : c.card ≤ 2 := by
    have := Multiset.card_nsmul_le_sum two
    rw [smul_eq_mul] at this
    omega
  rcases (show c.card = 0 ∨ c.card = 1 ∨ c.card = 2 by omega) with h | h | h
  · rw [Multiset.card_eq_zero.mp h]; simp
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h
    have := two a (by simp)
    simp only [Multiset.sum_singleton] at five
    interval_cases a <;> revert even <;> decide
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
    have ha := two a (by simp)
    have hb := two b (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at five
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | (revert even; decide)

/-- Step 2, the calculation. The points `a₁ a₂ a₃` and `b₁ b₂ b₃` form two cycles of `x`, and `c` is a
further point. -/
theorem longProduct {α : Type*} [DecidableEq α] {x : Perm α} {a₁ a₂ a₃ b₁ b₂ b₃ c : α}
    (d : [a₁, a₂, a₃, b₁, b₂, b₃, c].Nodup)
    (ha₁ : x a₁ = a₂) (ha₂ : x a₂ = a₃) (ha₃ : x a₃ = a₁)
    (hb₁ : x b₁ = b₂) (hb₂ : x b₂ = b₃) (hb₃ : x b₃ = b₁) :
    orderOf (x * ((swap a₁ b₁ * swap a₂ c) * x⁻¹ * (swap a₁ b₁ * swap a₂ c)⁻¹)) = 4 ∨
    orderOf (x * ((swap a₁ b₁ * swap a₂ c) * x⁻¹ * (swap a₁ b₁ * swap a₂ c)⁻¹)) = 6 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at d
  obtain ⟨j, hj⟩ : ∃ j, x c = j := ⟨_, rfl⟩
  -- the point `j` is none of the six
  have inj : ∀ p q, x p = x q → p = q := fun p q h => x.injective h
  have j₁ : j ≠ a₁ := fun h => by have := inj c a₃ (by rw [hj, ha₃, h]); grind
  have j₂ : j ≠ a₂ := fun h => by have := inj c a₁ (by rw [hj, ha₁, h]); grind
  have j₃ : j ≠ a₃ := fun h => by have := inj c a₂ (by rw [hj, ha₂, h]); grind
  have j₄ : j ≠ b₁ := fun h => by have := inj c b₃ (by rw [hj, hb₃, h]); grind
  have j₅ : j ≠ b₂ := fun h => by have := inj c b₁ (by rw [hj, hb₁, h]); grind
  have j₆ : j ≠ b₃ := fun h => by have := inj c b₂ (by rw [hj, hb₂, h]); grind
  -- the displayed equation
  have e : x * ((swap a₁ b₁ * swap a₂ c) * x⁻¹ * (swap a₁ b₁ * swap a₂ c)⁻¹) =
      (swap a₂ b₂ * swap a₃ j) * (swap a₂ c * swap a₁ b₁) := by
    rw [mul_inv_rev, swap_inv, swap_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_swap_eq_swap_mul x a₁ b₁, mul_assoc _ x (swap a₂ c), mul_swap_eq_swap_mul x a₂ c,
      ← mul_assoc, mul_inv_cancel_right, ha₁, hb₁, ha₂, hj, ← mul_assoc]
  rw [e]
  clear e
  generalize hW : (swap a₂ b₂ * swap a₃ j) * (swap a₂ c * swap a₁ b₁) = W
  have val (p : α) : W p = swap a₂ b₂ (swap a₃ j (swap a₂ c (swap a₁ b₁ p))) := by rw [← hW]; rfl
  have w₁ : W a₁ = b₁ := by rw [val]; simp only [swap_apply_def]; grind
  have w₂ : W b₁ = a₁ := by rw [val]; simp only [swap_apply_def]; grind
  have w₃ : W c = b₂ := by rw [val]; simp only [swap_apply_def]; grind
  have w₄ : W b₂ = a₂ := by rw [val]; simp only [swap_apply_def]; grind
  have w₆ (p) (h₁ : p ≠ a₁) (h₂ : p ≠ a₂) (h₃ : p ≠ a₃) (h₄ : p ≠ b₁) (h₅ : p ≠ b₂) (h₆ : p ≠ c)
      (h₇ : p ≠ j) : W p = p := by rw [val]; simp only [swap_apply_def]; grind
  by_cases jc : j = c
  · -- `x` fixes `c`: the 4-cycle `(a₂ a₃ c b₂)` and the transposition `(a₁ b₁)`
    left
    have v₁ : W a₂ = a₃ := by rw [val]; simp only [swap_apply_def]; grind
    have v₂ : W a₃ = c := by rw [val]; simp only [swap_apply_def]; grind
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · intro h
      have := DFunLike.congr_fun h a₂
      simp only [pow_one, pow_two, Perm.mul_apply, v₁, v₂, Perm.one_apply] at this
      grind
    · ext p
      change W (W (W (W p))) = p
      grind
  · -- `x` moves `c`: the 3-cycle `(a₂ b₂ c)` and the transpositions `(a₁ b₁)` and `(a₃ j)`
    right
    have v₁ : W a₂ = c := by rw [val]; simp only [swap_apply_def]; grind
    have v₂ : W a₃ = j := by rw [val]; simp only [swap_apply_def]; grind
    have v₃ : W j = a₃ := by rw [val]; simp only [swap_apply_def]; grind
    have six : W ^ 6 = 1 := by
      ext p
      change W (W (W (W (W (W p))))) = p
      grind
    have dvd := orderOf_dvd_of_pow_eq_one six
    have two : ¬ orderOf W ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro h
      have := DFunLike.congr_fun h a₂
      simp only [pow_two, Perm.mul_apply, v₁, w₃, Perm.one_apply] at this
      grind
    have three : ¬ orderOf W ∣ 3 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro h
      have := DFunLike.congr_fun h a₁
      simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, w₁, w₂, Perm.one_apply] at this
      grind
    have := Nat.le_of_dvd (by decide) dvd
    generalize orderOf W = m at *
    interval_cases m <;> revert dvd two three <;> decide

/-- Step 2. For `k ≥ 2` disjoint 3-cycles and `n ≥ 7` some product `x · g x⁻¹ g⁻¹` with even `g` has
the order 4 or 6. -/
theorem someLongProduct (hn : 7 ≤ n) {x : Perm (Fin n)} {k : ℕ} (hk : 2 ≤ k)
    (shape : x.cycleType = Multiset.replicate k 3) :
    ∃ g ∈ alternatingGroup (Fin n),
      orderOf (x * (g * x⁻¹ * g⁻¹)) = 4 ∨ orderOf (x * (g * x⁻¹ * g⁻¹)) = 6 := by
  have cube (p : Fin n) : x (x (x p)) = p := by
    have h : x ^ 3 = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [← lcm_cycleType, shape]
      exact Multiset.lcm_dvd.mpr fun m hm => by rw [Multiset.eq_of_mem_replicate hm]
    exact DFunLike.congr_fun h p
  have moved : 6 ≤ x.supportFinset.card := by
    rw [← sum_cycleType, shape, Multiset.sum_replicate, smul_eq_mul]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < x.supportFinset.card by omega)
  obtain ⟨b, hb, bn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a, x a, x (x a)}) (t := x.supportFinset) (by
      have := Finset.card_le_three (a := a) (b := x a) (c := x (x a)); omega)
  obtain ⟨c, -, cn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a, x a, x (x a), b, x b, x (x b)}) (t := Finset.univ) (by
      have := Finset.card_le_six (a := a) (b := x a) (c := x (x a)) (d := b) (e := x b)
        (f := x (x b))
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  rw [mem_supportFinset_iff] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at bn cn
  have ca := cube a
  have cb := cube b
  have d : [a, x a, x (x a), b, x b, x (x b), c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  refine ⟨swap a b * swap (x a) c, ?_, longProduct d rfl rfl ca rfl rfl cb⟩
  rw [mem_alternatingGroup, map_mul, sign_swap (by grind), sign_swap (by grind)]
  decide

/-- Step 3. For `n ≠ 6` every automorphism of `A_n` carries 3-cycles to 3-cycles. -/
theorem threeCyclesKept (six : n ≠ 6) (φ : MulAut (alternatingGroup (Fin n)))
    (s : alternatingGroup (Fin n)) (hs : (s : Perm (Fin n)).IsThreeCycle) :
    (φ s : Perm (Fin n)).IsThreeCycle := by
  have order : orderOf (φ s : Perm (Fin n)) = 3 := by
    rw [Subgroup.orderOf_coe, φ.orderOf_eq, ← Subgroup.orderOf_coe s, hs.orderOf]
  obtain ⟨k, hk, fit, shape⟩ := (primeOrderCycleType n 3 Nat.prime_three _).mp order
  by_cases one : k = 1
  · subst k; exact shape
  exfalso
  obtain ⟨g, hg, long⟩ := someLongProduct (by omega) (by omega) shape
  obtain ⟨h, hh⟩ := φ.surjective ⟨g, hg⟩
  have image : (φ (s * (h * s⁻¹ * h⁻¹)) : Perm (Fin n)) =
      (φ s : Perm (Fin n)) * (g * (φ s : Perm (Fin n))⁻¹ * g⁻¹) := by
    simp only [map_mul, map_inv, hh]; rfl
  have same : orderOf ((φ s : Perm (Fin n)) * (g * (φ s : Perm (Fin n))⁻¹ * g⁻¹)) =
      orderOf ((s : Perm (Fin n)) * ((h : Perm (Fin n)) * (s : Perm (Fin n))⁻¹ *
        (h : Perm (Fin n))⁻¹)) := by
    rw [← image, Subgroup.orderOf_coe, φ.orderOf_eq, ← Subgroup.orderOf_coe]; rfl
  have conj : ((h : Perm (Fin n)) * (s : Perm (Fin n))⁻¹ * (h : Perm (Fin n))⁻¹).IsThreeCycle := by
    rw [IsThreeCycle, cycleType_conj]; exact hs.inv
  rw [same] at long
  have short := productOfTwo hs conj
  omega

/-- grp.permutations.aut-of-an, all three parts, by
grp.permutations.aut-of-an.proof-by-orders-of-products. -/
theorem byOrdersOfProducts (n : ℕ) :
    (∀ s : Perm (Fin n), ∀ x : alternatingGroup (Fin n),
      (restriction n s x : Perm (Fin n)) = s * (x : Perm (Fin n)) * s⁻¹) ∧
    (4 ≤ n → Function.Injective (restriction n)) ∧
    (4 ≤ n → n ≠ 6 →
      Function.Bijective (restriction n) ∧
      Nat.card (MulAut (alternatingGroup (Fin n))) = n.factorial ∧
      (MulAut.conj : alternatingGroup (Fin n) →* _).range =
        (alternatingGroup (Fin n)).map (restriction n) ∧
      (MulAut.conj : alternatingGroup (Fin n) →* _).range.index = 2 ∧
      ∀ s : Perm (Fin n), s ∉ alternatingGroup (Fin n) →
        restriction n s ∉ (MulAut.conj : alternatingGroup (Fin n) →* _).range) ∧
    (Nat.card (MulAut (alternatingGroup (Fin 3))) = 2 ∧
      Function.Surjective (restriction 3) ∧ (restriction 3).ker = alternatingGroup (Fin 3) ∧
      (∀ φ : MulAut (alternatingGroup (Fin 3)), φ = 1 ∨ φ = restriction 3 (swap 0 1)) ∧
      restriction 3 (swap 0 1) generator = generator⁻¹) ∧
    (n ≤ 2 → Nat.card (alternatingGroup (Fin n)) = 1) := by
  -- Step 4
  have inj : 4 ≤ n → Function.Injective (restriction n) := alternatingConjugationInjective n
  refine ⟨restriction_apply, inj, fun hn six => ?_, ?_⟩
  · have bij : Function.Bijective (restriction n) := by
      refine ⟨inj hn, fun φ => ?_⟩
      obtain ⟨σ, hσ, -⟩ := (overlapInTwoPoints n).1 (by omega) φ (threeCyclesKept six φ)
      exact ⟨σ, MulEquiv.ext fun x => Subtype.ext (hσ x).symm⟩
    have inner : (MulAut.conj : alternatingGroup (Fin n) →* _).range =
        (alternatingGroup (Fin n)).map (restriction n) := by
      ext φ
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    refine ⟨bij, ?_, inner, ?_, fun s odd h => ?_⟩
    · rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_perm, Nat.card_fin]
    · rw [inner, Subgroup.index_map_of_bijective bij, alternatingGroup.index_eq_two]
    · rw [inner] at h
      obtain ⟨x, hx, eq⟩ := h
      exact odd (bij.1 eq ▸ hx)
  -- Step 5: the small degrees, where both proofs have the same argument
  · exact (alternatingByThreeCycles n).2.2.2

end Arche.Lessons.Permutations.AutAnByOrdersOfProducts
