import Arche.Lessons.First.W9Series.Hats
import Arche.Lessons.First.W9Series.Bell

set_option autoImplicit false

namespace Arche.Developments.NamesChange.Claim1

open Finset PowerSeries Arche.Lessons.First.W9Series
open Labelled (egf coeff_egf fact_mul_coeff eq_egf egf_mul derivative_egf)
open Bell (addBlock addBlock_bijective parts_addBlock expo coeff_expo)

/-!
Certificate for the claim `m1` of `dev.comb.genfun.labelled.names-change`, stated in the section
"A set of tables".

A partition of a finite set `N` is a `Finpartition N`: a set `P.parts` of non-empty disjoint blocks
with the union `N`. The series have rational coefficients.
-/

noncomputable section

/-- The series `∑ a_n X^n / n!`. -/
def series (a : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => (a n : ℚ) / n.factorial

/-- The series `A^k / k!`. -/
def power (A : ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ := C (1 / k.factorial : ℚ) * A ^ k

/-- The product of the numbers `a_|b|` over the blocks `b` of a partition. -/
def weight {α : Type*} [DecidableEq α] {N : Finset α} (a : ℕ → ℕ) (P : Finpartition N) : ℕ :=
  ∏ b ∈ P.parts, a #b

/-- A structure of the kind `T` on each block of a partition. -/
abbrev OnBlocks {α : Type*} [DecidableEq α] {N : Finset α} (T : Finset α → Type*)
    (P : Finpartition N) : Type _ := ∀ b : P.parts, T b.1

lemma series_eq (a : ℕ → ℕ) : series a = egf fun n => (a n : ℚ) := by
  ext n
  rw [series, coeff_mk, coeff_egf]
  simp [div_eq_mul_inv]

lemma constant {a : ℕ → ℕ} (h : a 0 = 0) : constantCoeff (series a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, series, coeff_mk, h]
  simp

/-- `(A^(k+1) / (k+1)!)' = A^k / k! · A'`. -/
lemma derivative_power (A : ℚ⟦X⟧) (k : ℕ) :
    derivative (power A (k + 1)) = power A k * derivative A := by
  have q : (1 / (k + 1).factorial : ℚ) * (k + 1 : ℕ) = 1 / k.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have p : derivative (A ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * A ^ k * derivative A := by
    rw [derivative_pow, Nat.add_sub_cancel, map_natCast]
  rw [power, power, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, p, ← q,
    map_mul]
  ring

/-- The number that belongs to `k` blocks and `n` elements, read off from the series. -/
def number (a : ℕ → ℕ) (k n : ℕ) : ℚ := n.factorial * coeff n (power (series a) k)

/-- One new element: the `j` elements that are not in its block carry `k` blocks. -/
lemma number_succ (a : ℕ → ℕ) (k n : ℕ) : number a (k + 1) (n + 1) =
    ∑ j ∈ range (n + 1), (n.choose j : ℚ) * number a k j * a (n - j + 1) := by
  have h (k : ℕ) : power (series a) k = egf (number a k) := eq_egf fun n => rfl
  have d := derivative_power (series a) k
  rw [h, h, series_eq, derivative_egf, derivative_egf, egf_mul] at d
  have := congrArg (fun F => (n.factorial : ℚ) * coeff n F) d
  simpa only [fact_mul_coeff] using this

section Partitions

variable {α : Type*} [DecidableEq α]

/-- The sum of the weights of the partitions with `k` blocks. -/
def total (a : ℕ → ℕ) (k : ℕ) (N : Finset α) : ℚ :=
  ∑ P : Finpartition N with #P.parts = k, (weight a P : ℚ)

/-- The block of the new element is new. -/
lemma new_block {s : Finset α} {x : α} (hx : x ∉ s)
    (p : Σ K : {K // K ∈ s.powerset}, Finpartition K.1) : insert x (s \ p.1.1) ∉ p.2.parts :=
  fun h => hx (mem_powerset.mp p.1.2 (p.2.le h (mem_insert_self _ _)))

lemma total_insert (a : ℕ → ℕ) (k : ℕ) {s : Finset α} {x : α} (hx : x ∉ s) :
    total a (k + 1) (insert x s) =
      ∑ K ∈ s.powerset, (a (#s - #K + 1) : ℚ) * total a k K := by
  rw [total, sum_filter, ← (Equiv.ofBijective _ (addBlock_bijective hx)).sum_comp,
    Fintype.sum_sigma, ← sum_coe_sort s.powerset]
  refine sum_congr rfl fun K _ => ?_
  rw [total, sum_filter, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have new := new_block hx ⟨K, P⟩
  have size : #(insert x (s \ K.1)) = #s - #K.1 + 1 := by
    rw [card_insert_of_notMem fun h => hx (mem_sdiff.mp h).1,
      card_sdiff_of_subset (mem_powerset.mp K.2)]
  have blocks : #(addBlock hx ⟨K, P⟩).parts = #P.parts + 1 := by
    rw [parts_addBlock, card_insert_of_notMem new]
  have product : weight a (addBlock hx ⟨K, P⟩) = a (#s - #K.1 + 1) * weight a P := by
    rw [weight, parts_addBlock, prod_insert new, size, weight]
  change (if #(addBlock hx ⟨K, P⟩).parts = k + 1 then
    (weight a (addBlock hx ⟨K, P⟩) : ℚ) else 0) = _
  simp only [blocks, product, Nat.add_right_cancel_iff, Nat.cast_mul, mul_ite, mul_zero]

/-- The empty set has one partition, without a block. -/
lemma total_empty (a : ℕ → ℕ) (k : ℕ) :
    total a k (∅ : Finset α) = if k = 0 then 1 else 0 := by
  have h (P : Finpartition (∅ : Finset α)) : P.parts = ∅ := by
    refine eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
    exact notMem_empty x (P.le hb hx)
  have one : Fintype.card (Finpartition (∅ : Finset α)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Finpartition.empty _, fun P => Finpartition.ext (by rw [h, h])⟩
  rw [total, sum_filter]
  simp only [weight, h, card_empty, prod_empty, Nat.cast_one]
  rw [sum_const, card_univ, one, one_smul]
  simp only [eq_comm]

/-- The first part of the claim, by induction on the number of blocks. -/
lemma total_eq {a : ℕ → ℕ} (h : a 0 = 0) (k : ℕ) :
    ∀ N : Finset α, number a k #N = total a k N := by
  induction k with
  | zero =>
    intro N
    rcases N.eq_empty_or_nonempty with rfl | hN
    · rw [total_empty]
      simp [number, power]
    · have none : total a 0 N = 0 := by
        rw [total, filter_eq_empty_iff.mpr, sum_empty]
        intro P _ hP
        obtain ⟨x, hx⟩ := hN
        obtain ⟨b, hb, -⟩ := P.exists_mem hx
        exact notMem_empty b (card_eq_zero.mp hP ▸ hb)
      rw [none]
      simp [number, power, coeff_one, hN.ne_empty]
  | succ k ih =>
    intro N
    induction N using Finset.induction_on with
    | empty =>
      rw [total_empty, number, power, card_empty, coeff_zero_eq_constantCoeff_apply, map_mul,
        map_pow, constant h]
      simp
    | insert x s hx _ =>
      rw [total_insert a k hx, card_insert_of_notMem hx, number_succ,
        sum_congr rfl fun K (_ : K ∈ s.powerset) =>
          congrArg ((a (#s - #K + 1) : ℚ) * ·) (ih K).symm,
        sum_powerset_apply_card (fun j => (a (#s - j + 1) : ℚ) * number a k j)]
      refine sum_congr rfl fun j _ => ?_
      rw [nsmul_eq_mul]
      ring

/-- The partitions with `k` blocks and a structure on each block. -/
lemma structures (T : Finset α → Type*) [∀ s, Finite (T s)] {a : ℕ → ℕ}
    (hT : ∀ s, Nat.card (T s) = a #s) {N : Finset α} (P : Finpartition N) :
    Nat.card (OnBlocks T P) = weight a P := by
  rw [Nat.card_pi, weight, ← prod_coe_sort P.parts]
  exact prod_congr rfl fun b _ => hT b.1

/-- A partition of a set with `n` elements has at most `n` blocks. -/
lemma sum_total (a : ℕ → ℕ) (N : Finset α) :
    ∑ k ∈ range (#N + 1), total a k N = ∑ P : Finpartition N, (weight a P : ℚ) :=
  sum_fiberwise_of_maps_to (fun P _ => mem_range_succ_iff.mpr P.card_parts_le_card) _

end Partitions

/-! ### Circles -/

/-- `(n-1)!` circles on `n ≥ 1` elements, and none on the empty set. -/
def circles (n : ℕ) : ℕ := if n = 0 then 0 else (n - 1).factorial

lemma coeff_circles {n : ℕ} (h : 1 ≤ n) : coeff n (series circles) = 1 / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [series, coeff_mk, circles, ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel,
    Nat.factorial_succ]
  push_cast
  field_simp

lemma derivative_circles : derivative (series circles) = (1 - X : ℚ⟦X⟧)⁻¹ := by
  rw [Hats.geometric]
  ext n
  rw [coeff_derivative, coeff_circles (by omega), coeff_mk]
  push_cast
  field_simp

lemma exp_circles : expo (series circles) = (1 - X : ℚ⟦X⟧)⁻¹ := by
  have h0 := constant (a := circles) rfl
  have unit : (1 - X : ℚ⟦X⟧)⁻¹ * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, Bell.derivative_expo h0, derivative_circles, map_sub, derivative_one,
      derivative_X, smul_eq_mul, smul_eq_mul]
    linear_combination expo (series circles) * unit
  · rw [map_mul, Bell.constantCoeff_expo h0]
    simp

/-- The claim `m1`. -/
theorem certificate :
    -- partitions into `k` blocks, for every set `N`
    (∀ a : ℕ → ℕ, a 0 = 0 → ∀ (k : ℕ) {α : Type*} [DecidableEq α] (N : Finset α),
      ((#N).factorial : ℚ) * coeff #N (C (1 / k.factorial : ℚ) * series a ^ k) =
        ∑ P : Finpartition N with #P.parts = k, ((∏ b ∈ P.parts, a #b : ℕ) : ℚ)) ∧
    -- this is the number of partitions into `k` blocks with a structure on each block
    (∀ a : ℕ → ℕ, a 0 = 0 → ∀ (k : ℕ) {α : Type*} [DecidableEq α] (T : Finset α → Type*)
      [∀ s, Finite (T s)], (∀ s, Nat.card (T s) = a #s) → ∀ N : Finset α,
      ((#N).factorial : ℚ) * coeff #N (C (1 / k.factorial : ℚ) * series a ^ k) =
        Nat.card (Σ P : {P : Finpartition N // #P.parts = k}, OnBlocks T P.1)) ∧
    -- `exp(A)` is the sum of `A^k / k!`: at each place only finitely many of them are not zero
    (∀ a : ℕ → ℕ, a 0 = 0 → ∀ n M : ℕ, n < M →
      coeff n ((exp ℚ).subst (series a)) =
        ∑ k ∈ range M, coeff n (C (1 / k.factorial : ℚ) * series a ^ k)) ∧
    -- all partitions
    (∀ a : ℕ → ℕ, a 0 = 0 → ∀ {α : Type*} [DecidableEq α] (N : Finset α),
      ((#N).factorial : ℚ) * coeff #N ((exp ℚ).subst (series a)) =
        ∑ P : Finpartition N, ((∏ b ∈ P.parts, a #b : ℕ) : ℚ)) ∧
    -- circles
    (∀ a : ℕ → ℕ, a 0 = 0 → (∀ n, 1 ≤ n → a n = (n - 1).factorial) →
      (exp ℚ).subst (series a) = (1 - X : ℚ⟦X⟧)⁻¹ ∧
      coeff 0 (series a) = 0 ∧ ∀ n, 1 ≤ n → coeff n (series a) = 1 / n) := by
  have sums (a : ℕ → ℕ) (h : a 0 = 0) (n M : ℕ) (hM : n < M) :
      coeff n ((exp ℚ).subst (series a)) = ∑ k ∈ range M, coeff n (power (series a) k) := by
    have := coeff_expo (constant h) hM
    rwa [Bell.partialExp, map_sum] at this
  refine ⟨fun a h k α _ N => total_eq h k N, fun a h k α _ T _ hT N => ?_, sums,
    fun a h α _ N => ?_, fun a h h' => ?_⟩
  · refine (total_eq h k N).trans ?_
    rw [Nat.card_sigma, total, Nat.cast_sum]
    simp only [structures T hT]
    exact (sum_subtype _ (fun P => by simp) _)
  · rw [sums a h _ _ (Nat.lt_succ_self _), mul_sum]
    refine Eq.trans ?_ (sum_total a N)
    exact sum_congr rfl fun k _ => total_eq h k N
  · obtain rfl : a = circles := by
      funext n
      rcases n with _ | n
      · exact h
      · rw [h' _ (by omega), circles, ite_eq_right n.succ_ne_zero]
    refine ⟨exp_circles, ?_, fun n hn => coeff_circles hn⟩
    rw [coeff_zero_eq_constantCoeff_apply, constant h]

end

end Arche.Developments.NamesChange.Claim1
