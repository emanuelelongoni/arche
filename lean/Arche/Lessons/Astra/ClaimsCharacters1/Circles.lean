import Mathlib

namespace Arche.Lessons.Astra.ClaimsCharacters1.Circles

open Equiv Finset
abbrev G := Perm (Fin 4)
abbrev C := {g : G // g.IsThreeCycle}

/-- The identity, the three double exchanges and the eight circles of three. -/
def state : Fin 12 → G :=
  ![1,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 0 2,
    Equiv.swap 0 1 * Equiv.swap 0 3,
    Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.swap 0 2 * Equiv.swap 0 3,
    Equiv.swap 0 2 * Equiv.swap 2 3,
    Equiv.swap 1 2 * Equiv.swap 1 3,
    Equiv.swap 1 2 * Equiv.swap 2 3]

def letter (j : Fin 8) : Fin 12 := ⟨j.val + 4, by omega⟩

/-- Index of the product still needed after removing the first letter. -/
def rest : Fin 12 → Fin 8 → Fin 12 :=
  ![![6, 7, 4, 5, 9, 8, 11, 10],
    ![9, 8, 11, 10, 6, 7, 4, 5],
    ![10, 4, 7, 9, 5, 11, 8, 6],
    ![5, 11, 8, 6, 10, 4, 7, 9],
    ![0, 9, 6, 2, 3, 10, 5, 1],
    ![8, 0, 3, 7, 11, 2, 1, 4],
    ![4, 3, 0, 11, 7, 1, 2, 8],
    ![2, 5, 10, 0, 1, 6, 9, 3],
    ![3, 10, 5, 1, 0, 9, 6, 2],
    ![11, 2, 1, 4, 8, 0, 3, 7],
    ![7, 1, 2, 8, 4, 3, 0, 11],
    ![1, 6, 9, 3, 2, 5, 10, 0]]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

lemma isCycle : ∀ j : Fin 8, (state (letter j)).IsThreeCycle := by
  simp_rw [← card_supportFinset_eq_three_iff]
  decide +kernel

lemma distinct : Function.Injective state := by
  have h : ∀ i j : Fin 12, (∀ x : Fin 4, state i x = state j x) → i = j := by
    decide +kernel
  exact fun i j e => h i j (by rw [e]; simp)

lemma step : ∀ (i : Fin 12) (j : Fin 8), state (letter j) * state (rest i j) = state i := by
  have h : ∀ (i : Fin 12) (j : Fin 8) (x : Fin 4),
      state (letter j) (state (rest i j) x) = state i x := by decide +kernel
  exact fun i j => Equiv.ext (h i j)

local instance : DecidablePred (fun g : G => g.IsThreeCycle) :=
  fun g => inferInstanceAs (Decidable (g.cycleType = {3}))

lemma howMany : Fintype.card C = 8 := by
  rw [Fintype.card_subtype]
  exact (Perm.card_of_cycleType_singleton (α := Fin 4) (n := 3) (by decide)
    (by decide)).trans (by decide)


def asCycle (j : Fin 8) : C := ⟨state (letter j), isCycle j⟩

noncomputable def letters : Fin 8 ≃ C := Equiv.ofBijective asCycle (by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by rw [howMany,Fintype.card_fin]⟩
  intro i j hij
  have h : letter i = letter j := distinct (congrArg Subtype.val hij)
  simpa [letter,Fin.ext_iff] using h)

def product {k : ℕ} (r : Fin k → C) : G :=
  (List.ofFn fun i => (r i).val).prod

def count (k : ℕ) (i : Fin 12) : ℚ :=
  ∑ r : Fin k → C, if product r = state i then 1 else 0

lemma count_step (k : ℕ) (i : Fin 12) :
    count (k+1) i = ∑ j : Fin 8, count k (rest i j) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => C)).sum_comp, Fintype.sum_prod_type,
    ← letters.sum_comp]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  have h : product ((Fin.consEquiv (fun _ : Fin (k+1) => C)) (letters j, r)) =
      state (letter j) * product r := by
    unfold product
    rw [List.ofFn_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    rfl
  rw [h, ← step i j]
  simp only [mul_right_inj]

lemma count_zero (i : Fin 12) :
    count 0 i = if i = 0 then 1 else 0 := by
  have h : (1 : G) = state i ↔ i = 0 := by
    change state 0 = state i ↔ _
    rw [distinct.eq_iff,eq_comm]
  simp [count, product, h]

lemma one_card : ∀ i : Fin 12, #{j : Fin 8 | rest i j = 0} =
    if i.val < 4 then 0 else 1 := by decide +kernel

lemma four_card : ∀ i : Fin 12, #{j : Fin 8 | (rest i j).val < 4} =
    if i.val < 4 then 0 else 4 := by decide +kernel


/-- The two transition counts are 8 to the circle class from a double
exchange or the identity, and 4 to each kind from a circle. The resulting
two-dimensional recursion has eigenvalues 8 and -4. -/
lemma closed (k : ℕ) (hk : 1 ≤ k) (i : Fin 12) :
    count k i = if i.val < 4 then (2 * 8^k + 4 * (-4)^k) / 24
                else (2 * 8^k - 2 * (-4)^k) / 24 := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    rw [count_step]
    simp only [count_zero, sum_boole, one_card]
    split <;> norm_num
  | succ k _ ih =>
    rw [count_step]
    simp_rw [ih]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h := card_filter_add_card_filter_not (s := univ) (fun j : Fin 8 => (rest i j).val < 4)
    rw [card_univ, Fintype.card_fin, four_card] at h
    rw [four_card, pow_succ, pow_succ]
    by_cases hi : i.val < 4
    · simp only [ite_eq_left hi] at h ⊢
      simp only [zero_add] at h
      rw [h]; push_cast; ring
    · simp only [ite_eq_right hi] at h ⊢
      have e : #{j : Fin 8 | ¬ (rest i j).val < 4} = 4 := by omega
      rw [e]; push_cast; ring

/-- Count ordered rows of genuine three-cycles with trivial product. -/
theorem certificate (k : ℕ) (hk : 1 ≤ k) :
    (Nat.card {r : Fin k → C // product r = 1} : ℚ) =
      (2 * 8^k + 4 * (-4)^k) / 24 := by
  have h := closed k hk 0
  rw [ite_eq_left (by decide), count, sum_boole] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

end Arche.Lessons.Astra.ClaimsCharacters1.Circles
