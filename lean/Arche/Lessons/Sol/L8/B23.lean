import Arche.Lessons.PGroups.CountingSubspaces
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
Certificates for worked solutions: Klein four and elementary abelian groups 14 to 16,
matrix groups over small fields 01 to 05.
-/

namespace Arche.Lessons.Sol.L8.B23

open Matrix Finset
open Arche.Lessons.PGroups.CountingSubspaces
open Arche.Lessons.PGroups.ElementaryAbelianClassification
open Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms

/-! ### Exercise 14 -/

def dbl : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2]

def K : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = dbl 0 ∨ x = dbl 1 ∨ x = dbl 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : Equiv.Perm (Fin 4), (a = 1 ∨ a = dbl 0 ∨ a = dbl 1 ∨ a = dbl 2) →
        (b = 1 ∨ b = dbl 0 ∨ b = dbl 1 ∨ b = dbl 2) →
        (a * b = 1 ∨ a * b = dbl 0 ∨ a * b = dbl 1 ∨ a * b = dbl 2) := by decide
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ a : Equiv.Perm (Fin 4), (a = 1 ∨ a = dbl 0 ∨ a = dbl 1 ∨ a = dbl 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = dbl 0 ∨ a⁻¹ = dbl 1 ∨ a⁻¹ = dbl 2) := by decide
    exact fun {a} ha => h a ha

instance : DecidablePred (· ∈ K) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = dbl 0 ∨ x = dbl 1 ∨ x = dbl 2))

instance K_normal : K.Normal := ⟨by
  have h : ∀ n g : Equiv.Perm (Fin 4), n ∈ K → g * n * g⁻¹ ∈ K := by decide
  exact fun n hn g => h n g hn⟩

lemma K_card : Nat.card K = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

def act (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  if σ * dbl i * σ⁻¹ = dbl 0 then 0 else if σ * dbl i * σ⁻¹ = dbl 1 then 1 else 2

lemma act_inv : ∀ σ : Equiv.Perm (Fin 4), ∀ i, act σ⁻¹ (act σ i) = i := by decide

def θ : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) :=
  MonoidHom.mk' (fun σ => ⟨act σ, act σ⁻¹, act_inv σ, fun i => by
      simpa using act_inv σ⁻¹ i⟩) (by
    have h : ∀ a b : Equiv.Perm (Fin 4), ∀ i, act (a * b) i = act a (act b i) := by decide
    exact fun a b => Equiv.ext (h a b))

/-- x.grp.zoo.klein-four-and-elementary-abelian.14.solution -/
theorem only_normal_of_order_four :
    K.Normal ∧ Nat.card K = 4 ∧
    (K : Set (Equiv.Perm (Fin 4))) =
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2} ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), H.Normal → Nat.card H = 4 → H = K) ∧
    Nonempty (Equiv.Perm (Fin 4) ⧸ K ≃* Equiv.Perm (Fin 3)) := by
  refine ⟨K_normal, K_card, rfl, fun H hH h4 => ?_, ?_⟩
  · classical
    have big : ∀ x : Equiv.Perm (Fin 4), x ∉ K →
        4 ≤ (univ.image fun g : Equiv.Perm (Fin 4) => g * x * g⁻¹).card := by decide
    have le : H ≤ K := by
      intro x hx
      by_contra hxK
      have x1 : x ≠ 1 := fun e => hxK (e ▸ K.one_mem)
      have sub : insert 1 (univ.image fun g : Equiv.Perm (Fin 4) => g * x * g⁻¹) ⊆
          univ.filter (· ∈ H) := by
        intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · simp
        · obtain ⟨g, -, rfl⟩ := mem_image.1 hy
          simpa using hH.conj_mem x hx g
      have one : (1 : Equiv.Perm (Fin 4)) ∉
          univ.image fun g : Equiv.Perm (Fin 4) => g * x * g⁻¹ := by
        rw [mem_image]
        rintro ⟨g, -, e⟩
        exact x1 (conj_eq_one_iff.1 e)
      have c := card_le_card sub
      rw [card_insert_of_notMem one] at c
      have : (univ.filter (· ∈ H)).card = 4 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact h4
      have := big x hxK
      omega
    exact Subgroup.eq_of_le_of_card_ge le (by rw [K_card, h4])
  · have onto : Function.Surjective θ := by
      have h : ∀ τ : Equiv.Perm (Fin 3), ∃ σ : Equiv.Perm (Fin 4), ∀ i, act σ i = τ i := by decide
      intro τ
      obtain ⟨σ, hσ⟩ := h τ
      exact ⟨σ, Equiv.ext hσ⟩
    have ker : θ.ker = K := by
      have h : ∀ σ : Equiv.Perm (Fin 4), (∀ i, act σ i = i) ↔ σ ∈ K := by decide
      ext σ
      rw [MonoidHom.mem_ker, ← h σ]
      exact Equiv.ext_iff
    exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ onto)⟩

/-! ### Exercises 15 and 16 -/

section Count

variable (p : ℕ) [Fact p.Prime]

/-- The product `(p - 1)(p^2 - 1)...(p^m - 1)`. -/
def F (m : ℕ) : ℚ := ∏ j ∈ range m, ((p : ℚ) ^ (j + 1) - 1)

lemma F_ne (m : ℕ) : F p m ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ => factor_ne (p := p) (Nat.succ_ne_zero j)

omit [Fact p.Prime] in
lemma F_succ (m : ℕ) : F p (m + 1) = F p m * ((p : ℚ) ^ (m + 1) - 1) := prod_range_succ _ _

omit [Fact p.Prime] in
lemma falling (n k : ℕ) (hk : k ≤ n) :
    (∏ i ∈ range k, ((p : ℚ) ^ (n - i) - 1)) * F p (n - k) = F p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n - k = (n - (k + 1)) + 1 := by omega
    rw [← ih (by omega), prod_range_succ, mul_assoc, e, F_succ, ← e, mul_comm (F p _)]

lemma N_formula (n k : ℕ) (hk : k ≤ n) : (N p n k : ℚ) * F p k * F p (n - k) = F p n := by
  have h := ((count_independent_tuples p n).2.1 k hk).2.1
  rw [card_subgroups] at h
  have d : ∏ i ∈ range k, ((p : ℚ) ^ (k - i) - 1) = F p k := by
    have := falling p k k le_rfl
    simpa [F] using this
  rw [h, d, div_mul_cancel₀ _ (F_ne p k), falling p n k hk]

lemma N_symm (n k : ℕ) (hk : k ≤ n) : N p n k = N p n (n - k) := by
  have a := N_formula p n k hk
  have b := N_formula p n (n - k) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at b
  have : (N p n k : ℚ) = N p n (n - k) :=
    mul_right_cancel₀ (mul_ne_zero (F_ne p k) (F_ne p (n - k)))
      (by linear_combination a - b)
  exact_mod_cast this

lemma absorption (m j : ℕ) (hj : j ≤ m) :
    (N p (m + 1) (j + 1) : ℚ) * ((p : ℚ) ^ (j + 1) - 1) =
      ((p : ℚ) ^ (m + 1) - 1) * N p m j := by
  have a := N_formula p (m + 1) (j + 1) (by omega)
  have b := N_formula p m j hj
  rw [Nat.succ_sub_succ, F_succ p j, F_succ p m] at a
  apply mul_right_cancel₀ (mul_ne_zero (F_ne p j) (F_ne p (m - j)))
  linear_combination a - ((p : ℚ) ^ (m + 1) - 1) * b

/-- x.grp.zoo.klein-four-and-elementary-abelian.15.solution -/
theorem index_p_count (n : ℕ) (hn : 1 ≤ n) :
    (Nat.card {H : Subgroup (Power p n) // H.index = p} : ℚ) = ((p : ℚ) ^ n - 1) / (p - 1) ∧
    Nat.card {H : Subgroup (Power p n) // H.index = p} =
      Nat.card {H : Subgroup (Power p n) // Nat.card H = p} := by
  have hp : p.Prime := Fact.out
  have total : Nat.card (Power p n) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    simp
  have iff (H : Subgroup (Power p n)) : H.index = p ↔ Nat.card H = p ^ (n - 1) := by
    have h := H.index_mul_card
    rw [total] at h
    have e : p ^ n = p * p ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [e] at h
    constructor
    · intro hi
      rw [hi] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro hc
      rw [hc] at h
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h
  have c : Nat.card {H : Subgroup (Power p n) // H.index = p} = N p n 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight iff), card_subgroups,
      N_symm p n (n - 1) (Nat.sub_le _ _), Nat.sub_sub_self hn]
  have c' : Nat.card {H : Subgroup (Power p n) // Nat.card H = p} = N p n 1 := by
    have := card_subgroups (p := p) n 1
    rwa [pow_one] at this
  refine ⟨?_, c.trans c'.symm⟩
  rw [c, ← c']
  exact (count_independent_tuples p n).2.2

/-- The number of all subgroups of `C_p^n`. -/
noncomputable def S (n : ℕ) : ℕ := Nat.card (Subgroup (Power p n))

lemma S_sum (n : ℕ) : S p n = ∑ k ∈ range (n + 1), N p n k := by
  have hp : p.Prime := Fact.out
  have h := (count_independent_tuples p n).1
  choose f hf hc using h
  let g : Subgroup (Power p n) → Fin (n + 1) := fun W => ⟨f W, Nat.lt_succ_of_le (hf W)⟩
  unfold S
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => N p n k)]
  refine sum_congr rfl fun k _ => ?_
  rw [← card_subgroups]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun W => ?_)
  rw [hc W, (Nat.pow_right_injective hp.two_le).eq_iff, Fin.ext_iff]

lemma S_recurrence (m : ℕ) :
    (S p (m + 2) : ℚ) = 2 * S p (m + 1) + ((p : ℚ) ^ (m + 1) - 1) * S p m := by
  have cast (n : ℕ) : (S p n : ℚ) = ∑ k ∈ range (n + 1), (N p n k : ℚ) := by
    rw [S_sum]; push_cast; rfl
  have split : (S p (m + 2) : ℚ) = S p (m + 1) +
      ∑ k ∈ range (m + 2), (p : ℚ) ^ (m + 1 - k) * N p (m + 1) k := by
    have r : ∑ k ∈ range (m + 1), (N p (m + 2) (k + 1) : ℚ) =
        ∑ k ∈ range (m + 1), (N p (m + 1) (k + 1) : ℚ) +
        ∑ k ∈ range (m + 1), (p : ℚ) ^ (m + 1 - k) * N p (m + 1) k := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have := recursion (p := p) (n := m + 1) (k := k) (by have := mem_range.1 hk; omega)
      exact_mod_cast this
    rw [cast, cast, sum_range_succ' _ (m + 2), sum_range_succ _ (m + 1), r,
      sum_range_succ' (fun k => (N p (m + 1) k : ℚ)) (m + 1),
      sum_range_succ (fun k => (p : ℚ) ^ (m + 1 - k) * N p (m + 1) k) (m + 1)]
    simp only [N_zero, N_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
    ring
  have flip : ∑ k ∈ range (m + 2), (p : ℚ) ^ (m + 1 - k) * N p (m + 1) k =
      ∑ k ∈ range (m + 2), (p : ℚ) ^ k * N p (m + 1) k := by
    rw [← sum_range_reflect (fun k => (p : ℚ) ^ k * N p (m + 1) k)]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show m + 2 - 1 - k = m + 1 - k by omega, ← N_symm p (m + 1) k (by omega)]
  have last : ∑ k ∈ range (m + 2), (p : ℚ) ^ k * N p (m + 1) k =
      S p (m + 1) + ((p : ℚ) ^ (m + 1) - 1) * S p m := by
    have e : ∑ k ∈ range (m + 2), ((p : ℚ) ^ k - 1) * N p (m + 1) k =
        ((p : ℚ) ^ (m + 1) - 1) * S p m := by
      rw [sum_range_succ', cast m, mul_sum]
      simp only [pow_zero, sub_self, zero_mul, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_comm]
      exact absorption p m j (by have := mem_range.1 hj; omega)
    rw [← e, cast (m + 1), ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [split, flip, last]; ring

end Count

/-- Pascal's rule for `p = 2`, used to fill the table. -/
def G : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => G n (k + 1) + 2 ^ (n - k) * G n k

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma G_eq_zero : ∀ n k, n < k → G n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => by simp [G]
  | n + 1, k + 1, h => by
    simp [G, G_eq_zero n (k + 1) (by omega), G_eq_zero n k (by omega)]

lemma N_two : ∀ n k, k ≤ n → N 2 n k = G n k
  | n, 0, _ => by rw [N_zero]; cases n <;> rfl
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    rw [recursion (by omega), G, N_two n k (by omega)]
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [N_two n (k + 1) hk]
    · rw [G_eq_zero n (k + 1) (by omega)]
      have : N 2 n (k + 1) = 0 := by
        have : IsEmpty (Sub 2 (Vec 2 n) (k + 1)) := ⟨fun U => by
          have := U.1.finrank_le
          rw [U.2, Module.finrank_fin_fun] at this
          omega⟩
        simp [N]
      rw [this]

/-- x.grp.zoo.klein-four-and-elementary-abelian.16.solution -/
theorem subgroup_table_and_patterns :
    (∀ n ≤ 5, ∀ k ≤ n,
      Nat.card {H : Subgroup (Power 2 n) // Nat.card H = 2 ^ k} =
        ([[1], [1, 1], [1, 3, 1], [1, 7, 7, 1], [1, 15, 35, 15, 1],
          [1, 31, 155, 155, 31, 1]].getD n []).getD k 0) ∧
    (∀ n ≤ 5, Nat.card (Subgroup (Power 2 n)) = [1, 2, 5, 16, 67, 374].getD n 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∀ n k : ℕ, k ≤ n →
      Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ k} =
        Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ (n - k)}) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 →
      Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ k} =
        Nat.card {H : Subgroup (Power p (n - 1)) // Nat.card H = p ^ k} +
        p ^ (n - k) *
          Nat.card {H : Subgroup (Power p (n - 1)) // Nat.card H = p ^ (k - 1)}) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∀ n : ℕ, 1 ≤ n →
      (Nat.card (Subgroup (Power p (n + 1))) : ℤ) =
        2 * Nat.card (Subgroup (Power p n)) +
        ((p : ℤ) ^ n - 1) * Nat.card (Subgroup (Power p (n - 1)))) := by
  refine ⟨fun n hn k hk => ?_, fun n hn => ?_, fun p _ n k hk => ?_, fun p _ n k h1 h2 => ?_,
    fun p _ n hn => ?_⟩
  · rw [card_subgroups, N_two n k hk]
    have h : ∀ n < 6, ∀ k < n + 1, G n k =
        ([[1], [1, 1], [1, 3, 1], [1, 7, 7, 1], [1, 15, 35, 15, 1],
          [1, 31, 155, 155, 31, 1]].getD n []).getD k 0 := by decide
    exact h n (by omega) k (by omega)
  · change S 2 n = _
    rw [S_sum, sum_congr rfl fun k hk => N_two n k (by have := mem_range.1 hk; omega)]
    have h : ∀ n < 6, ∑ k ∈ range (n + 1), G n k = [1, 2, 5, 16, 67, 374].getD n 0 := by decide
    exact h n (by omega)
  · rw [card_subgroups, card_subgroups, N_symm p n k hk]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, card_subgroups, card_subgroups, card_subgroups,
      recursion (by omega), Nat.succ_sub_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := S_recurrence p m
    unfold S at this
    rw [Nat.add_sub_cancel]
    exact_mod_cast this

/-! ### Matrices over the field with three elements -/

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)

lemma forallM {P : M → Prop} (h : ∀ a b c d : ZMod 3, P !![a, b; c, d]) (g : M) : P g := by
  rw [eta_fin_two g]; exact h _ _ _ _

lemma order_of {G : Type*} [Monoid G] (x : G) (n : ℕ) (hn : 0 < n) (h : x ^ n = 1)
    (h' : ∀ m < n, 0 < m → x ^ m ≠ 1) : orderOf x = n :=
  (orderOf_eq_iff hn).2 ⟨h, h'⟩

/-- x.grp.zoo.matrix-groups-over-small-fields.01.solution -/
theorem orders_and_determinants :
    (orderOf (!![0, 1; 1, 1] : M) = 8 ∧ (!![0, 1; 1, 1] : M).det = -1) ∧
    (orderOf (!![1, 1; 0, -1] : M) = 2 ∧ (!![1, 1; 0, -1] : M).det = -1) ∧
    (orderOf (!![-1, 1; 0, -1] : M) = 6 ∧ (!![-1, 1; 0, -1] : M).det = 1) ∧
    (orderOf (!![1, -1; 1, 1] : M) = 8 ∧ (!![1, -1; 1, 1] : M).det = -1) := by
  refine ⟨⟨order_of _ _ (by norm_num) (by decide) (by decide), ?_⟩,
    ⟨order_of _ _ (by norm_num) (by decide) (by decide), ?_⟩,
    ⟨order_of _ _ (by norm_num) (by decide) (by decide), ?_⟩,
    ⟨order_of _ _ (by norm_num) (by decide) (by decide), ?_⟩⟩ <;>
  · rw [det_fin_two_of]; decide

/-- x.grp.zoo.matrix-groups-over-small-fields.02.solution -/
theorem det_one_trace_zero :
    (∀ g : M, (g.det = 1 ∧ g.trace = 0) ↔
      g ∈ ({!![0, 1; -1, 0], -!![0, 1; -1, 0], !![1, 1; 1, -1], -!![1, 1; 1, -1],
        !![1, -1; -1, -1], -!![1, -1; -1, -1]} : Finset M)) ∧
    ({!![0, 1; -1, 0], -!![0, 1; -1, 0], !![1, 1; 1, -1], -!![1, 1; 1, -1],
        !![1, -1; -1, -1], -!![1, -1; -1, -1]} : Finset M).card = 6 ∧
    (∀ g : M, g.det = 1 → g.trace = 0 → g ^ 2 = -1) := by
  refine ⟨forallM ?_, by decide, forallM ?_⟩
  · simp only [det_fin_two_of, trace_fin_two_of]; decide
  · simp only [det_fin_two_of, trace_fin_two_of]; decide

/-- x.grp.zoo.matrix-groups-over-small-fields.03.solution -/
theorem true_or_false :
    (∃ g : GL (Fin 2) (ZMod 3), orderOf g = 8) ∧
    (¬ ∃ g : SpecialLinearGroup (Fin 2) (ZMod 3), orderOf g = 8) ∧
    (∀ g : GL (Fin 2) (ZMod 3), orderOf g = 4 → (g : M).det = 1) := by
  refine ⟨?_, ?_, fun g hg => ?_⟩
  · refine ⟨⟨!![0, 1; 1, 1], !![-1, 1; 1, 0], by decide, by decide⟩, ?_⟩
    rw [← orderOf_units]
    exact orders_and_determinants.1.1
  · rintro ⟨g, hg⟩
    have key : ∀ x : M, x.det = 1 → x ^ 8 = 1 → x ^ 4 = 1 := by
      refine forallM ?_
      simp only [det_fin_two_of]
      decide
    have h8 := pow_orderOf_eq_one g
    rw [hg] at h8
    have h4 : g ^ 4 = 1 := by
      apply Subtype.ext
      have := congrArg Subtype.val h8
      rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one] at this ⊢
      exact key _ g.2 this
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hg] at this
    omega
  · have key : ∀ x : M, x ^ 4 = 1 → x ^ 2 ≠ 1 → x.det = 1 := by
      refine forallM ?_
      simp only [det_fin_two_of]
      decide
    rw [← orderOf_units] at hg
    refine key _ (hg ▸ pow_orderOf_eq_one _) fun h => ?_
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg] at this
    omega

/-- The line spanned by `v` is carried to itself by `g`. -/
def Fixes (g : M) (v : Fin 2 → ZMod 3) : Prop :=
  Submodule.map (toLin' g) (Submodule.span (ZMod 3) {v}) = Submodule.span (ZMod 3) {v}

lemma fixes_iff (g : M) (v : Fin 2 → ZMod 3) :
    Fixes g v ↔ ∃ z : (ZMod 3)ˣ, (z : ZMod 3) • (g *ᵥ v) = v := by
  have e : toLin' g v = g *ᵥ v := rfl
  rw [Fixes, Submodule.map_span, Set.image_singleton, e,
    Submodule.span_singleton_eq_span_singleton]
  rfl

/-- x.grp.zoo.matrix-groups-over-small-fields.04.solution -/
theorem four_lines (g : GL (Fin 2) (ZMod 3)) :
    (Fixes g ![1, 0] → Fixes g ![0, 1] →
      ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ (g : M) = !![x, 0; 0, y]) ∧
    (∀ x y : ZMod 3, (g : M) = !![x, 0; 0, y] → Fixes g ![1, 1] → x = y) ∧
    (Fixes g ![1, 0] → Fixes g ![0, 1] → Fixes g ![1, 1] → (g : M) = 1 ∨ (g : M) = -1) ∧
    ((g : M) = 1 ∨ (g : M) = -1 → ∀ v, Fixes g v) ∧
    ((Fixes g ![1, 0] ∧ Fixes g ![0, 1] ∧ Fixes g ![1, 1] ∧ Fixes g ![1, -1]) ↔
      ((g : M) = 1 ∨ (g : M) = -1)) := by
  have hdet : (g : M).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have s1 : Fixes g ![1, 0] → Fixes g ![0, 1] →
      ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ (g : M) = !![x, 0; 0, y] := by
    have key : ∀ h : M, h.det ≠ 0 →
        (∃ z : (ZMod 3)ˣ, (z : ZMod 3) • (h *ᵥ ![1, 0]) = ![1, 0]) →
        (∃ z : (ZMod 3)ˣ, (z : ZMod 3) • (h *ᵥ ![0, 1]) = ![0, 1]) →
        ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ h = !![x, 0; 0, y] := by
      refine forallM ?_
      simp only [det_fin_two_of]
      decide
    rw [fixes_iff, fixes_iff]
    exact key _ hdet
  have s2 : ∀ x y : ZMod 3, (g : M) = !![x, 0; 0, y] → Fixes g ![1, 1] → x = y := by
    have key : ∀ x y : ZMod 3,
        (∃ z : (ZMod 3)ˣ, (z : ZMod 3) • (!![x, 0; 0, y] *ᵥ ![1, 1]) = ![1, 1]) → x = y := by
      decide
    intro x y e h
    rw [fixes_iff, e] at h
    exact key x y h
  have s3 : Fixes g ![1, 0] → Fixes g ![0, 1] → Fixes g ![1, 1] →
      (g : M) = 1 ∨ (g : M) = -1 := by
    intro h1 h2 h3
    obtain ⟨x, y, hx, _, e⟩ := s1 h1 h2
    have := s2 x y e h3
    subst this
    have key : ∀ x : ZMod 3, x ≠ 0 → (!![x, 0; 0, x] : M) = 1 ∨ (!![x, 0; 0, x] : M) = -1 := by
      decide
    rw [e]; exact key x hx
  have s4 : (g : M) = 1 ∨ (g : M) = -1 → ∀ v, Fixes g v := by
    intro h v
    rw [fixes_iff]
    rcases h with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h, neg_mulVec]⟩
  exact ⟨s1, s2, s3, s4, fun h => s3 h.1 h.2.1 h.2.2.1,
    fun h => ⟨s4 h _, s4 h _, s4 h _, s4 h _⟩⟩

abbrev L := GL (Fin 2) (ZMod 3)
abbrev T := SpecialLinearGroup (Fin 2) (ZMod 3)

def u : M := !![1, 1; 0, 1]
def ui : M := !![1, -1; 0, 1]
def uL : L := ⟨u, ui, by decide, by decide⟩
def uT : T := ⟨u, by simp [u, det_fin_two_of]⟩
def d : L := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

def cent : Finset M := {1, -1, u, -u, ui, -ui}
def cl1 : Finset M := {u, !![1, 0; -1, 1], !![0, 1; -1, -1], !![-1, 1; -1, 0]}
def cl2 : Finset M := {ui, !![1, 0; 1, 1], !![0, -1; 1, -1], !![-1, -1; 1, 0]}

lemma vdet (g : L) : (g : M).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma commute_key : ∀ h : M, h.det ≠ 0 → (h * u = u * h ↔ h ∈ cent) := by
  refine forallM ?_
  simp only [det_fin_two_of]
  decide

lemma shape : ∀ h : M, h ∈ cent ↔
    ∃ α β : ZMod 3, (α = 1 ∨ α = -1) ∧ h = !![α, β; 0, α] := by
  refine forallM ?_
  decide

lemma cent_det : ∀ h ∈ cent, h.det = 1 := by
  intro h hh
  obtain ⟨α, β, hα, rfl⟩ := (shape h).1 hh
  rw [det_fin_two_of]
  rcases hα with rfl | rfl <;> simp

/-- Elements of `GL` whose matrices are those of a finset of invertible matrices. -/
lemma ncard_of_val (A : Set L) (s : Finset M) (hs : ∀ m ∈ s, m.det ≠ 0)
    (h : ∀ g : L, g ∈ A ↔ (g : M) ∈ s) : A.ncard = s.card ∧ (fun g : L => (g : M)) '' A = s := by
  have img : (fun g : L => (g : M)) '' A = s := by
    ext m
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (h g).1 hg
    · intro hm
      exact ⟨GeneralLinearGroup.mkOfDetNeZero m (hs m hm), (h _).2 hm, rfl⟩
  refine ⟨?_, img⟩
  rw [← Set.ncard_coe_finset s, ← img]
  exact (Set.ncard_image_of_injective _ Units.val_injective).symm

lemma ncard_of_valT (A : Set T) (s : Finset M) (hs : ∀ m ∈ s, m.det = 1)
    (h : ∀ g : T, g ∈ A ↔ (g : M) ∈ s) : A.ncard = s.card ∧ (fun g : T => (g : M)) '' A = s := by
  have img : (fun g : T => (g : M)) '' A = s := by
    ext m
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (h g).1 hg
    · intro hm
      exact ⟨⟨m, hs m hm⟩, (h _).2 hm, rfl⟩
  refine ⟨?_, img⟩
  rw [← Set.ncard_coe_finset s, ← img]
  exact (Set.ncard_image_of_injective A (f := fun g : T => (g : M))
    fun a b e => Subtype.ext e).symm

lemma conjL (w : L) (v : M) (hv : (w : M) = v) (s : Finset M)
    (into : ∀ k : M, k.det ≠ 0 → ∃ h ∈ s, k * v = h * k)
    (onto : ∀ h ∈ s, ∃ k : M, k.det ≠ 0 ∧ k * v = h * k) (g : L) :
    IsConj w g ↔ (g : M) ∈ s := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨h, hs, e⟩ := into c (vdet c)
    have : ((c * w * c⁻¹ : L) : M) = h := by
      rw [Units.val_mul, Units.val_mul, hv, e, mul_assoc, Units.mul_inv, mul_one]
    rwa [this]
  · intro hg
    obtain ⟨k, hk, e⟩ := onto _ hg
    refine ⟨GeneralLinearGroup.mkOfDetNeZero k hk, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hv]
    exact e

lemma conjT (w : T) (v : M) (hv : (w : M) = v) (s : Finset M)
    (into : ∀ k : M, k.det = 1 → ∃ h ∈ s, k * v = h * k)
    (onto : ∀ h ∈ s, ∃ k : M, k.det = 1 ∧ k * v = h * k) (g : T) :
    IsConj w g ↔ (g : M) ∈ s := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨h, hs, e⟩ := into c c.2
    have : ((c * w * c⁻¹ : T) : M) = h := by
      have c1 : (c : M) * ((c⁻¹ : T) : M) = 1 := by
        rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hv, e, mul_assoc, c1, mul_one]
    rwa [this]
  · intro hg
    obtain ⟨k, hk, e⟩ := onto _ hg
    let c : T := ⟨k, hk⟩
    refine ⟨c, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hv]
    exact e

/-- x.grp.zoo.matrix-groups-over-small-fields.05.solution -/
theorem unipotent_class :
    cent = {1, -1, u, -u, ui, -ui} ∧ cent.card = 6 ∧
    (∀ h : M, h ∈ cent ↔ ∃ α β : ZMod 3, (α = 1 ∨ α = -1) ∧ h = !![α, β; 0, α]) ∧
    (∀ g : L, g ∈ Subgroup.centralizer {uL} ↔ (g : M) ∈ cent) ∧
    (∀ g : T, g ∈ Subgroup.centralizer {uT} ↔ (g : M) ∈ cent) ∧
    Nat.card (Subgroup.centralizer {uL}) = 6 ∧
    Nat.card (Subgroup.centralizer {uT}) = 6 ∧
    (conjugatesOf uL).ncard = 8 ∧
    (conjugatesOf uT).ncard = 4 ∧
    ((uL⁻¹ : L) : M) = ui ∧ d * uL * d⁻¹ = uL⁻¹ ∧ (d : M).det = -1 ∧
    IsConj uL uL⁻¹ ∧ ¬ IsConj uT uT⁻¹ ∧
    (conjugatesOf uT⁻¹).ncard = 4 ∧
    (fun g : L => (g : M)) '' conjugatesOf uL =
      (fun g : T => (g : M)) '' conjugatesOf uT ∪
      (fun g : T => (g : M)) '' conjugatesOf uT⁻¹ ∧
    Disjoint ((fun g : T => (g : M)) '' conjugatesOf uT)
      ((fun g : T => (g : M)) '' conjugatesOf uT⁻¹) := by
  have cL (g : L) : g ∈ Subgroup.centralizer {uL} ↔ (g : M) ∈ cent := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← commute_key _ (vdet g)]
    change g * uL = uL * g ↔ _
    rw [← Units.val_inj]
    rfl
  have cT (g : T) : g ∈ Subgroup.centralizer {uT} ↔ (g : M) ∈ cent := by
    have : (g : M).det ≠ 0 := by rw [g.2]; exact one_ne_zero
    rw [Subgroup.mem_centralizer_singleton_iff, ← commute_key _ this]
    change g * uT = uT * g ↔ _
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have six : cent.card = 6 := by decide
  have into8 : ∀ k : M, k.det ≠ 0 → ∃ h ∈ cl1 ∪ cl2, k * u = h * k := by
    refine forallM ?_
    simp only [det_fin_two_of]
    decide
  have onto8 : ∀ h ∈ cl1 ∪ cl2, ∃ k : M, k.det ≠ 0 ∧ k * u = h * k := by
    have : ∀ h ∈ cl1 ∪ cl2, ∃ a b c d : ZMod 3, a * d - b * c ≠ 0 ∧
        !![a, b; c, d] * u = h * !![a, b; c, d] := by decide
    intro h hh
    obtain ⟨a, b, c, e, h1, h2⟩ := this h hh
    exact ⟨!![a, b; c, e], by rwa [det_fin_two_of], h2⟩
  have into1 : ∀ k : M, k.det = 1 → ∃ h ∈ cl1, k * u = h * k := by
    refine forallM ?_
    simp only [det_fin_two_of]
    decide
  have onto1 : ∀ h ∈ cl1, ∃ k : M, k.det = 1 ∧ k * u = h * k := by
    have : ∀ h ∈ cl1, ∃ a b c d : ZMod 3, a * d - b * c = 1 ∧
        !![a, b; c, d] * u = h * !![a, b; c, d] := by decide
    intro h hh
    obtain ⟨a, b, c, e, h1, h2⟩ := this h hh
    exact ⟨!![a, b; c, e], by rwa [det_fin_two_of], h2⟩
  have into2 : ∀ k : M, k.det = 1 → ∃ h ∈ cl2, k * ui = h * k := by
    refine forallM ?_
    simp only [det_fin_two_of]
    decide
  have onto2 : ∀ h ∈ cl2, ∃ k : M, k.det = 1 ∧ k * ui = h * k := by
    have : ∀ h ∈ cl2, ∃ a b c d : ZMod 3, a * d - b * c = 1 ∧
        !![a, b; c, d] * ui = h * !![a, b; c, d] := by decide
    intro h hh
    obtain ⟨a, b, c, e, h1, h2⟩ := this h hh
    exact ⟨!![a, b; c, e], by rwa [det_fin_two_of], h2⟩
  have invT : ((uT⁻¹ : T) : M) = ui := by
    rw [SpecialLinearGroup.coe_inv]
    change adjugate u = ui
    rw [u, adjugate_fin_two_of]
    decide
  have d8 : ∀ m ∈ cl1 ∪ cl2, m.det ≠ 0 := by
    have : ∀ m ∈ cl1 ∪ cl2, m 0 0 * m 1 1 - m 0 1 * m 1 0 ≠ 0 := by decide
    intro m hm; rw [det_fin_two]; exact this m hm
  have d1 : ∀ m ∈ cl1, m.det = 1 := by
    have : ∀ m ∈ cl1, m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by decide
    intro m hm; rw [det_fin_two]; exact this m hm
  have d2 : ∀ m ∈ cl2, m.det = 1 := by
    have : ∀ m ∈ cl2, m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by decide
    intro m hm; rw [det_fin_two]; exact this m hm
  have CL := ncard_of_val (conjugatesOf uL) (cl1 ∪ cl2) d8
    (fun g => conjL uL u rfl _ into8 onto8 g)
  have C1 := ncard_of_valT (conjugatesOf uT) cl1 d1 (fun g => conjT uT u rfl _ into1 onto1 g)
  have C2 := ncard_of_valT (conjugatesOf uT⁻¹) cl2 d2
    (fun g => conjT uT⁻¹ ui invT _ into2 onto2 g)
  have dj : d * uL * d⁻¹ = uL⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change !![1, 0; 0, -1] * u = ui * !![1, 0; 0, -1]
    decide
  have NL : Nat.card (Subgroup.centralizer {uL}) = 6 := by
    have := ncard_of_val (Subgroup.centralizer {uL} : Set L) cent
      (fun m hm => by rw [cent_det m hm]; exact one_ne_zero) cL
    rw [six] at this
    exact this.1
  have NT : Nat.card (Subgroup.centralizer {uT}) = 6 := by
    have := ncard_of_valT (Subgroup.centralizer {uT} : Set T) cent cent_det cT
    rw [six] at this
    exact this.1
  refine ⟨rfl, six, shape, cL, cT, NL, NT, ?_, ?_, rfl, dj, ?_, isConj_iff.2 ⟨d, dj⟩, ?_, ?_,
    ?_, ?_⟩
  · rw [CL.1]; decide
  · rw [C1.1]; decide
  · change (!![1, 0; 0, -1] : M).det = -1
    rw [det_fin_two_of]; decide
  · intro h
    have := (conjT uT u rfl _ into1 onto1 _).1 h
    rw [invT] at this
    revert this
    decide
  · rw [C2.1]; decide
  · rw [CL.2, C1.2, C2.2, coe_union]
  · rw [C1.2, C2.2, disjoint_coe]
    decide

end Arche.Lessons.Sol.L8.B23
