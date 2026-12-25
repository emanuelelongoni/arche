import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic
import Arche.Lessons.Counting.Stirling

/-!
# The two kinds of Stirling numbers

`c n k` counts the permutations of `Fin n` with `k` cycles. The recursion comes from inserting a new
element into a cycle, and the inverse relation from the uniqueness of coefficients.
-/

namespace Arche.Lessons.First.W9Series.Cycles

open Equiv Equiv.Perm Finset Polynomial
open Counting.Stirling (S Parts)

variable {α β : Type*}

/-- The number of cycles. A cycle is a class of elements which `σ` carries into each other, so an
element that stays in its place is a cycle of its own. -/
noncomputable def cyc (σ : Perm α) : ℕ := Nat.card (Quotient (SameCycle.setoid σ))

/-- The number of permutations of `n` elements with exactly `k` cycles. -/
noncomputable def c (n k : ℕ) : ℕ := Nat.card {σ : Perm (Fin n) // cyc σ = k}

/-! ### Maps that respect cycles -/

/-- If each step of `σ` stays in a cycle of `τ`, then whole cycles do. -/
lemma pass {σ : Perm α} {τ : Perm β} (g : α → β) (h : ∀ x, SameCycle τ (g x) (g (σ x)))
    {a b : α} (s : SameCycle σ a b) : SameCycle τ (g a) (g b) := by
  obtain ⟨m, rfl⟩ := s
  induction m using Int.induction_on with
  | zero => exact .refl _ _
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact ih.trans (h _)
  | pred i ih =>
    refine ih.trans (SameCycle.symm ?_)
    have := h ((σ ^ (-(i:ℤ) - 1)) a)
    rwa [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this

/-- Two maps that respect the cycles and are inverse up to cycles: the numbers of cycles agree. -/
lemma cyc_eq {σ : Perm α} {τ : Perm β} (g : α → β) (g' : β → α)
    (h : ∀ x, SameCycle τ (g x) (g (σ x))) (h' : ∀ y, SameCycle σ (g' y) (g' (τ y)))
    (l : ∀ x, SameCycle σ (g' (g x)) x) (r : ∀ y, SameCycle τ (g (g' y)) y) : cyc σ = cyc τ :=
  Nat.card_congr
    { toFun := Quotient.map g fun _ _ => pass g h
      invFun := Quotient.map g' fun _ _ => pass g' h'
      left_inv := by rintro ⟨x⟩; exact Quotient.sound (l x)
      right_inv := by rintro ⟨y⟩; exact Quotient.sound (r y) }

/-- The names of the elements do not matter. -/
lemma cyc_congr (e : α ≃ β) (σ : Perm α) : cyc (e.permCongr σ) = cyc σ :=
  cyc_eq e.symm e (fun x => ⟨1, by simp⟩) (fun x => ⟨1, by simp⟩)
    (fun x => by simpa using .refl _ _) (fun x => by simpa using .refl _ _)

lemma c_eq [Fintype α] {n : ℕ} (h : Fintype.card α = n) (k : ℕ) :
    Nat.card {σ : Perm α // cyc σ = k} = c n k := by
  let e := Fintype.equivFinOfCardEq h
  exact Nat.card_congr (e.permCongr.subtypeEquiv fun σ => by rw [cyc_congr])

/-! ### Step 1: a new element -/

/-- Insert the new element `none` into `τ`: alone, or directly behind the old element `i`. -/
def insert [DecidableEq α] : Option α → Perm α → Perm (Option α)
  | none, τ => τ.optionCongr
  | some i, τ => τ.optionCongr * swap none (some i)

section insert
variable [DecidableEq α] (τ : Perm α) (i : α)

lemma alone_new : insert none τ none = none := rfl
lemma alone_old (x : α) : insert none τ (some x) = some (τ x) := rfl

/-- The element `i` is now sent to the new one, and the new one to the old image of `i`. -/
lemma behind_i : insert (some i) τ (some i) = none := by simp [insert]
lemma behind_new : insert (some i) τ none = some (τ i) := by simp [insert]
lemma behind_old {x : α} (h : x ≠ i) : insert (some i) τ (some x) = some (τ x) := by
  simp [insert, swap_apply_of_ne_of_ne, h]

/-- In both cases `j` is the element that is sent to the new one. -/
lemma sent (j : Option α) : insert j τ j = none := by
  cases j
  · rfl
  · exact behind_i _ _

/-- From `σ` one recovers `τ` and `i`, and every `σ` arises. -/
lemma insert_bijective :
    Function.Bijective fun p : Option α × Perm α => insert p.1 p.2 := by
  constructor
  · rintro ⟨j, τ⟩ ⟨j', τ'⟩ h
    dsimp only at h
    obtain rfl : j = j' := (insert j τ).injective (by rw [sent, h, sent])
    have : τ.optionCongr = τ'.optionCongr := by
      cases j
      · exact h
      · exact mul_right_cancel h
    rw [optionCongr_injective this]
  · intro σ
    -- the element `j` is sent to the new one; take the new one out of its cycle
    have hj : σ (σ.symm none) = none := σ.apply_symm_apply none
    generalize σ.symm none = j at hj
    refine ⟨(j, removeNone (σ * swap none j)), ?_⟩
    have e : (removeNone (σ * swap none j)).optionCongr = σ * swap none j := by
      rw [map_equiv_removeNone, Perm.mul_apply, swap_apply_left, hj, swap_self]
      rfl
    cases j with
    | none => exact e.trans (by rw [swap_self]; rfl)
    | some i =>
      change (removeNone _).optionCongr * swap none (some i) = σ
      rw [e, mul_assoc, swap_mul_self, mul_one]

/-- The new element alone: one more cycle. -/
lemma cyc_alone [Finite α] : cyc (insert none τ) = cyc τ + 1 := by
  rw [cyc, cyc, ← Finite.card_option]
  -- the class of the new element, and the classes of the others
  let g : Option α → Option (Quotient (SameCycle.setoid τ)) := Option.map (Quotient.mk _)
  have step (x : Option α) : g x = g (insert none τ x) := by
    cases x with
    | none => rfl
    | some x => exact congrArg some (Quotient.sound (⟨1, by simp⟩ : SameCycle τ x (τ x)))
  have stay {a b : Option α} (s : SameCycle (insert none τ) a b) : g a = g b := by
    have := pass (τ := (1 : Perm (Option (Quotient (SameCycle.setoid τ))))) g (fun x => by rw [sameCycle_one]; exact step x) s
    rwa [sameCycle_one] at this
  refine Nat.card_congr
    { toFun := Quotient.lift g fun _ _ => stay
      invFun := fun q => q.elim (Quotient.mk _ none) (Quotient.map some fun _ _ =>
        pass some fun x => ⟨1, by rw [zpow_one, alone_old]⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨_ | x⟩ <;> rfl
  · rintro (_ | ⟨⟨x⟩⟩) <;> rfl

/-- The new element behind `i`: the number of cycles stays. -/
lemma cyc_behind : cyc (insert (some i) τ) = cyc τ := by
  have one (x : Option α) : SameCycle (insert (some i) τ) x (insert (some i) τ x) :=
    ⟨1, by rw [zpow_one]⟩
  have new : SameCycle (insert (some i) τ) (some i) none := by
    simpa only [behind_i] using one (some i)
  refine cyc_eq (fun x => x.getD i) some ?_ ?_ ?_ fun y => .refl _ _
  · rintro (_ | x)
    · rw [behind_new]; exact ⟨1, by simp⟩
    · by_cases h : x = i
      · subst h; rw [behind_i]; exact .refl _ _
      · rw [behind_old _ _ h]; exact ⟨1, by simp⟩
  · intro y
    by_cases h : y = i
    · subst h
      have := one none
      rw [behind_new] at this
      exact new.trans this
    · have := one (some y)
      rwa [behind_old _ _ h] at this
  · rintro (_ | x)
    · exact new
    · exact .refl _ _

end insert

/-- `comb.genfun.cycles.proof`, step 1: part (a). -/
theorem recursion (n k : ℕ) : c (n+1) (k+1) = c n k + n * c n (k+1) := by
  classical
  rw [← c_eq (α := Option (Fin n)) (by simp),
    ← Nat.card_congr ((Equiv.ofBijective _ insert_bijective).subtypeEquiv
      (p := fun p : Option (Fin n) × Perm (Fin n) => cyc (insert p.1 p.2) = k+1)
      fun p => Iff.rfl),
    Nat.card_congr (subtypeProdEquivSigmaSubtype fun j (τ : Perm (Fin n)) =>
      cyc (insert j τ) = k+1), Nat.card_sigma, Fintype.sum_option]
  simp only [cyc_alone, cyc_behind, Nat.add_right_cancel_iff]
  simp [c]

/-! ### Step 2: the polynomial -/

lemma c_zero_zero : c 0 0 = 1 := by
  have (σ : Perm (Fin 0)) : cyc σ = 0 := by
    have : IsEmpty (Quotient (SameCycle.setoid σ)) := ⟨by rintro ⟨x⟩; exact x.elim0⟩
    exact Nat.card_of_isEmpty
  simp [c, this]

/-- A permutation of a set with an element has a cycle. -/
lemma c_succ_zero (n : ℕ) : c (n+1) 0 = 0 := by
  have : IsEmpty {σ : Perm (Fin (n+1)) // cyc σ = 0} := by
    refine ⟨fun ⟨σ, h⟩ => ?_⟩
    have : Nonempty (Quotient (SameCycle.setoid σ)) := ⟨Quotient.mk _ 0⟩
    exact Nat.card_pos.ne' h
  exact Nat.card_of_isEmpty

/-- There are at most `n` classes in a set of `n` elements. -/
lemma classes_le {n : ℕ} (r : Setoid (Fin n)) : Nat.card (Quotient r) ≤ n := by
  simpa using Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r))

lemma c_large {n k : ℕ} (h : n < k) : c n k = 0 := by
  have : IsEmpty {σ : Perm (Fin n) // cyc σ = k} :=
    ⟨fun ⟨σ, e⟩ => by have := classes_le (SameCycle.setoid σ); rw [cyc] at e; omega⟩
  exact Nat.card_of_isEmpty

/-- `comb.genfun.cycles.proof`, step 2: part (b). -/
theorem rising (n : ℕ) :
    ∏ i ∈ range n, ((X : ℤ[X]) + C (i:ℤ)) = ∑ k ∈ range (n+1), C (c n k : ℤ) * X^k := by
  induction n with
  | zero => simp [c_zero_zero]
  | succ n ih =>
    rw [prod_range_succ, ih]
    ext k
    rw [mul_add, coeff_add]
    have co (N j : ℕ) : (∑ k ∈ range (N+1), C (c N k : ℤ) * X^k : ℤ[X]).coeff j = c N j := by
      simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
      split_ifs with h
      · rfl
      · rw [c_large (by omega)]; rfl
    rw [coeff_mul_C, co, co]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero, c_succ_zero]
      cases n with
      | zero => simp
      | succ n => simp [c_succ_zero]
    | succ k =>
      rw [coeff_mul_X, co, recursion]
      push_cast; ring

/-! ### Step 3: falling products -/

lemma falling_prod (n : ℕ) : descPochhammer ℤ n = ∏ i ∈ range n, ((X : ℤ[X]) - C (i:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, ih, prod_range_succ]; simp

lemma sign {n k : ℕ} (h : k ≤ n) : (-1 : ℤ)^n * (-1)^k = (-1)^(n-k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]; simp

/-- `comb.genfun.cycles.proof`, step 3. Put `-x` for `x` and multiply by `(-1)^n`. -/
theorem falling (n : ℕ) : ∏ i ∈ range n, ((X : ℤ[X]) - C (i:ℤ)) =
    ∑ k ∈ range (n+1), C ((-1)^(n-k) * (c n k : ℤ)) * X^k := by
  have h := congrArg (fun p : ℤ[X] => C ((-1)^n) * p.comp (-X)) (rising n)
  simp only [Polynomial.prod_comp, Polynomial.sum_comp, add_comp, mul_comp, X_comp, C_comp, X_pow_comp] at h
  have l : C ((-1:ℤ)^n) * ∏ i ∈ range n, (-(X : ℤ[X]) + C (i:ℤ)) =
      ∏ i ∈ range n, ((X : ℤ[X]) - C (i:ℤ)) := by
    rw [C_pow, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [C_neg, C_1]; ring
  rw [← l, h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← sign (Nat.lt_succ_iff.mp (mem_range.mp hk)), neg_pow (X : ℤ[X])]
  simp only [C_mul, C_pow, C_neg, C_1]; ring

/-! ### Step 4: change there and back -/

lemma S_large {k m : ℕ} (h : k < m) : S k m = 0 := by
  have : IsEmpty (Parts k m) := ⟨fun ⟨r, e⟩ => by have := classes_le r; omega⟩
  exact Nat.card_of_isEmpty

/-- The falling products have the degrees `0, 1, 2, …`. -/
noncomputable def degrees : Polynomial.Sequence ℤ where
  elems' := descPochhammer ℤ
  degree_eq' i := by
    rw [degree_eq_natDegree (monic_descPochhammer ℤ i).ne_zero, descPochhammer_natDegree]

/-- So a polynomial is a combination of them in only one way. -/
lemma unique (N : ℕ) (a b : ℕ → ℤ)
    (h : ∑ m ∈ range N, C (a m) * descPochhammer ℤ m = ∑ m ∈ range N, C (b m) * descPochhammer ℤ m)
    {m : ℕ} (hm : m < N) : a m = b m := by
  have := linearIndependent_iff'.mp degrees.linearIndependent (range N) (fun m => a m - b m) (by
    simp only [sub_smul, sum_sub_distrib, smul_eq_C_mul]
    exact sub_eq_zero.mpr h) m (mem_range.mpr hm)
  exact sub_eq_zero.mp this

/-- `comb.genfun.cycles.proof`, step 4: part (c). -/
theorem inverse (n m : ℕ) :
    ∑ k ∈ range (n+1), (-1 : ℤ)^(n-k) * c n k * S k m = if n = m then 1 else 0 := by
  let N := n + m + 1
  have power (k : ℕ) (h : k ≤ n) :
      (X : ℤ[X])^k = ∑ j ∈ range N, C (S k j : ℤ) * descPochhammer ℤ j := by
    rw [Counting.Stirling.powers k]
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [S_large (by simpa using hj)]; simp
  refine unique N (fun m => ∑ k ∈ range (n+1), (-1 : ℤ)^(n-k) * c n k * S k m)
    (fun m => if n = m then 1 else 0) ?_ (by omega)
  have right : ∑ j ∈ range N, C (if n = j then 1 else 0 : ℤ) * descPochhammer ℤ j =
      descPochhammer ℤ n := by
    rw [sum_eq_single n]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [right, falling_prod, falling]
  simp only [map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [power k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_sum]
  exact sum_congr rfl fun j _ => by rw [C_mul, mul_assoc]

/-- `comb.genfun.cycles.proof`: the parts (a), (b) and (c). -/
theorem cycles :
    (∀ n k, c (n+1) (k+1) = c n k + n * c n (k+1)) ∧
    (∀ n, ∏ i ∈ range n, ((X : ℤ[X]) + C (i:ℤ)) = ∑ k ∈ range (n+1), C (c n k : ℤ) * X^k) ∧
    ∀ n m, ∑ k ∈ range (n+1), (-1 : ℤ)^(n-k) * c n k * S k m = if n = m then 1 else 0 :=
  ⟨recursion, rising, inverse⟩

end Arche.Lessons.First.W9Series.Cycles
