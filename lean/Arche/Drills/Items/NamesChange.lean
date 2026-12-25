import Arche.Lessons.First.W9Series.Bell
import Arche.Lessons.First.W9Series.Cycles
import Mathlib.Data.List.Permutation

set_option autoImplicit false

namespace Arche.Drills.Items.NamesChange

open Finset
open Arche.Lessons.First.W9Series
open Arche.Lessons.First.W9Series.Labelled (egf fact_mul_coeff eq_egf egf_mul derivative_egf
  exp_eq_egf Divided card_divided)
open Arche.Lessons.First.W9Series.Bell (B addBlock addBlock_bijective outside_addBlock)

/-!
Certificates for the drills of `library/drills/dev.comb.genfun.labelled.names-change.yaml`.

From the lessons: `egf f` is the exponential series of the numbers `f n`, and `B n` is the number of
partitions of a set with `n` elements. A way to sit at tables is a partition (`Finpartition`) of the set
of the guests; its `parts` are the tables. A queue is a list.
-/

/-! ### Do the things have names? -/

section Share

variable {α : Type*}

/-- The possible first parts when the things in `M` are divided into a first and a second part. Things
that cannot be told apart are equal members of `M`. -/
def firstParts (M : Multiset α) : Set (Multiset α) := {A | ∃ B, A + B = M}

/-- The possible sets of people in the first queue when those in `M` form two queues. -/
def firstQueues (M : Multiset α) : Set (Multiset α) :=
  {A | ∃ l r : List α, (l : Multiset α) = A ∧ ((l ++ r : List α) : Multiset α) = M}

/-- The number of things in the first part already says which they are. -/
def NumberSuffices (S : Set (Multiset α)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A.card = B.card → A = B

/-- `n` different things. -/
def different (n : ℕ) : Multiset (Fin n) := (univ : Finset (Fin n)).val

/-- `n` equal things. -/
def equal (n : ℕ) : Multiset Unit := Multiset.replicate n ()

/-- For each of the four options and each `n`: one must also say which things go into the first part. -/
def mustSayWhich (n : ℕ) : Fin 4 → Prop :=
  ![¬ NumberSuffices (firstParts (different n)), ¬ NumberSuffices (firstParts (equal n)),
    ¬ NumberSuffices (firstQueues (different n)), ¬ NumberSuffices (firstParts (equal n))]

lemma firstQueues_eq (M : Multiset α) : firstQueues M = firstParts M := by
  ext A
  constructor
  · rintro ⟨l, r, rfl, h⟩
    exact ⟨r, by simpa using h⟩
  · rintro ⟨B, h⟩
    exact ⟨A.toList, B.toList, by simp, by simpa [← Multiset.coe_add] using h⟩

lemma mem_firstParts {M A : Multiset α} : A ∈ firstParts M ↔ A ≤ M := by
  rw [Multiset.le_iff_exists_add]
  exact exists_congr fun B => eq_comm

lemma count_different (n k : ℕ) :
    Nat.card {A // A ∈ firstParts (different n) ∧ A.card = k} = n.choose k := by
  classical
  rw [Nat.subtype_card (Multiset.powersetCard k (different n)).toFinset fun A => by
      rw [Multiset.mem_toFinset, Multiset.mem_powersetCard, mem_firstParts],
    Multiset.toFinset_card_of_nodup (show (different n).Nodup from univ.nodup).powersetCard]
  simp [different]

lemma equal_suffices (n : ℕ) : NumberSuffices (firstParts (equal n)) := by
  intro A _ B _ h
  have all (C : Multiset Unit) : C = Multiset.replicate C.card () :=
    Multiset.eq_replicate_card.2 fun _ _ => rfl
  rw [all A, all B, h]

lemma count_equal {n k : ℕ} (h : k ≤ n) :
    Nat.card {A // A ∈ firstParts (equal n) ∧ A.card = k} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun A B => Subtype.ext (equal_suffices n _ A.2.1 _ B.2.1 (A.2.2.trans B.2.2.symm))⟩,
    ⟨⟨equal k, mem_firstParts.2 (Multiset.replicate_mono () h), by simp [equal]⟩⟩⟩

lemma different_not {n : ℕ} (h : 2 ≤ n) : ¬ NumberSuffices (firstParts (different n)) := by
  intro s
  have mem (i : Fin n) : {i} ∈ firstParts (different n) :=
    mem_firstParts.2 (Multiset.singleton_le.2 (mem_univ i))
  have := s _ (mem ⟨0, by omega⟩) _ (mem ⟨1, by omega⟩) rfl
  simp at this

/-- Drill `dev.comb.genfun.labelled.names-change/which-have-names`. For `n ≥ 2` one must also say which
things go into the first part for the options `0` (books) and `2` (people in two queues), and only for
these. With `k` things in the first part there are `n.choose k` choices of different things, also for the
people in the first queue, and exactly one of equal things. For fewer than two things the number always
suffices. -/
theorem which_have_names :
    (∀ n, 2 ≤ n → ∀ i, mustSayWhich n i ↔ i = 0 ∨ i = 2) ∧
    (∀ n, n < 2 → ∀ i, ¬ mustSayWhich n i) ∧
    (∀ n k, Nat.card {A // A ∈ firstParts (different n) ∧ A.card = k} = n.choose k) ∧
    (∀ n k, Nat.card {A // A ∈ firstQueues (different n) ∧ A.card = k} = n.choose k) ∧
    (∀ n k, k ≤ n → Nat.card {A // A ∈ firstParts (equal n) ∧ A.card = k} = 1) := by
  refine ⟨fun n h i => ?_, fun n h i => ?_, count_different,
    fun n k => by rw [firstQueues_eq, count_different], fun n k => count_equal⟩
  · fin_cases i <;> simp [mustSayWhich, firstQueues_eq, equal_suffices, different_not h]
  · have few : NumberSuffices (firstParts (different n)) := by
      intro A _ B _ e
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      rcases A.empty_or_exists_mem with rfl | ⟨a, -⟩
      · exact (Multiset.card_eq_zero.1 e.symm).symm
      · have all (C : Multiset (Fin n)) : C = Multiset.replicate C.card a :=
          Multiset.eq_replicate_card.2 fun _ _ => Subsingleton.elim _ _
        rw [all A, all B, e]
    fin_cases i <;> simp [mustSayWhich, firstQueues_eq, equal_suffices, few]

end Share

/-! ### Queues -/

section Queues

open PowerSeries

variable {α : Type*}

/-- All people of `N` stand in a queue. -/
abbrev Queue (N : Finset α) : Type _ := {l : List α // (l : Multiset α) = N.val}

/-- All people of `N` stand in two queues, a first and a second. Either may be empty. -/
abbrev TwoQueues (N : Finset α) : Type _ :=
  {p : List α × List α // ((p.1 ++ p.2 : List α) : Multiset α) = N.val}

/-- Some people of `N`, perhaps none or all, stand in a queue. -/
abbrev SomeQueue (N : Finset α) : Type _ := {l : List α // l.Nodup ∧ ∀ x ∈ l, x ∈ N}

variable [DecidableEq α]

lemma card_queue (N : Finset α) : Nat.card (Queue N) = (#N).factorial := by
  rw [Nat.subtype_card N.toList.permutations.toFinset fun l => by
      rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, coe_toList],
    List.toFinset_card_of_nodup (List.nodup_permutations _ N.nodup_toList),
    List.length_permutations, length_toList]

instance (N : Finset α) : Finite (Queue N) :=
  Nat.finite_of_card_ne_zero (by rw [card_queue]; exact Nat.factorial_ne_zero _)

omit [DecidableEq α] in
/-- Cut one queue at one of the `n + 1` places. -/
lemma cut_bijective (N : Finset α) : Function.Bijective
    fun p : TwoQueues N => ((⟨p.1.1 ++ p.1.2, p.2⟩, ⟨p.1.1.length, by
      have := congrArg Multiset.card p.2
      simp at this
      omega⟩) : Queue N × Fin (#N + 1)) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ e
    simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := List.append_inj e.1 e.2
    rfl
  · rintro ⟨⟨l, h⟩, k, hk⟩
    have c : l.length = #N := by rw [← Multiset.coe_card, h, card_val]
    refine ⟨⟨(l.take k, l.drop k), by simpa using h⟩, ?_⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq, List.take_append_drop, true_and,
      List.length_take]
    omega

lemma card_twoQueues (N : Finset α) :
    Nat.card (TwoQueues N) = (#N).factorial * (#N + 1) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (cut_bijective N)), Nat.card_prod, card_queue,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Some stand in a queue: a part where nothing is to be chosen, and a part in a queue. -/
def someEquiv (N : Finset α) : Divided (fun _ => Unit) Queue N ≃ SomeQueue N where
  toFun p := ⟨p.2.2.1, by
    have h := p.2.2.2
    refine ⟨by rw [← Multiset.coe_nodup, h]; exact p.1.1.2.nodup, fun x hx => ?_⟩
    rw [← Multiset.mem_coe, h] at hx
    rw [← p.1.2.2]
    exact mem_union_right _ hx⟩
  invFun l := ⟨⟨(N \ l.1.toFinset, l.1.toFinset), sdiff_disjoint,
    sdiff_union_of_subset fun x hx => l.2.2 x (List.mem_toFinset.1 hx)⟩, (),
    ⟨l.1, by simp [List.toFinset_val, l.2.1.dedup]⟩⟩
  left_inv := by
    rintro ⟨⟨⟨A, C⟩, d, u⟩, ⟨⟩, ⟨l, h⟩⟩
    dsimp only at d u h
    obtain rfl : l.toFinset = C := by
      ext x
      rw [List.mem_toFinset, ← Multiset.mem_coe, h, mem_val]
    subst u
    have : (A ∪ l.toFinset) \ l.toFinset = A := union_sdiff_cancel_right d
    simp only
    congr! 3
  right_inv l := rfl

/-- The number of queues of some of `n` people. -/
def someNumber (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k * 1 * (n - k).factorial

lemma card_someQueue (N : Finset α) : Nat.card (SomeQueue N) = someNumber #N := by
  rw [← Nat.card_congr (someEquiv N)]
  exact card_divided _ _ (fun _ => 1) Nat.factorial (fun _ => by simp) card_queue N

/-- If the structures are orders, the series is `1 / (1 - X)`. -/
lemma order_series : (egf fun n => (n.factorial : ℚ)) * (1 - X) = 1 := by
  have : (egf fun n => (n.factorial : ℚ)) = PowerSeries.mk 1 := by
    ext n
    rw [Labelled.coeff_egf, coeff_mk]
    simp [Nat.factorial_ne_zero]
  rw [this]
  exact mk_one_mul_one_sub_eq_one ℚ

lemma two_series : (egf fun n => ((n.factorial * (n + 1) : ℕ) : ℚ)) = mk fun n => (n + 1 : ℚ) := by
  ext n
  rw [Labelled.coeff_egf, coeff_mk]
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  change _ * (1 / (n.factorial : ℚ)) = _
  field_simp

lemma two_series_mul : (egf fun n => (n.factorial : ℚ)) * (egf fun n => (n.factorial : ℚ)) =
    egf fun n => ((n.factorial * (n + 1) : ℕ) : ℚ) := by
  rw [egf_mul]
  congr 1
  funext n
  rw [sum_congr rfl fun k hk => show _ = (n.factorial : ℚ) by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.1 hk)]
  simp [mul_comm]

/-- Drill `dev.comb.genfun.labelled.names-change/two-queues`. Four people form a queue at each of two doors
in `120` ways, and there are `16` ways to say who goes to which door; a door may stay without people. For
the general number `n` of people these are `n! (n + 1)` and `2 ^ n`. The series of the explanation: an
order has `1 / (1 - X)`, two of them have its square, which is `∑ (n + 1) X ^ n`, and without order the
series is `exp(X) exp(X) = exp(2X)`. -/
theorem two_queues :
    Nat.card (TwoQueues (univ : Finset (Fin 4))) = 120 ∧ Nat.card (Fin 4 → Bool) = 16 ∧
    Nat.factorial 4 * 5 = 120 ∧ 2 ^ 4 = 16 ∧
    (∀ N : Finset α, Nat.card (Queue N) = (#N).factorial ∧
      Nat.card (TwoQueues N) = (#N).factorial * (#N + 1) ∧ Nat.card (N → Bool) = 2 ^ #N) ∧
    (egf fun n => (Nat.card (Queue (univ : Finset (Fin n))) : ℚ)) * (1 - X) = 1 ∧
    (egf fun n => (Nat.card (TwoQueues (univ : Finset (Fin n))) : ℚ)) * (1 - X) ^ 2 = 1 ∧
    (egf fun n => (Nat.card (TwoQueues (univ : Finset (Fin n))) : ℚ)) = mk (fun n => (n + 1 : ℚ)) ∧
    (egf fun n => (Nat.card (Fin n → Bool) : ℚ)) = exp ℚ * exp ℚ ∧
    exp ℚ * exp ℚ = rescale 2 (exp ℚ) := by
  have two : exp ℚ * exp ℚ = egf fun n => (2 ^ n : ℚ) := by
    rw [exp_eq_egf, egf_mul]
    congr 1
    funext n
    simp only [mul_one]
    exact_mod_cast Nat.sum_range_choose n
  simp only [card_queue, card_twoQueues, card_univ, Fintype.card_fin]
  refine ⟨rfl, by simp, rfl, rfl, fun N => ⟨trivial, trivial, by simp⟩, order_series, ?_, two_series,
    ?_, ?_⟩
  · rw [← two_series_mul]
    linear_combination (egf (fun n => (n.factorial : ℚ)) * (1 - X) + 1) * order_series
  · rw [two]
    simp
  · rw [two]
    ext n
    rw [Labelled.coeff_egf, coeff_rescale, coeff_exp]

/-- The number of structures on `N` that each of the four options names. -/
noncomputable def option (N : Finset α) : Fin 4 → ℕ :=
  ![Nat.card (Queue N), Nat.card (Queue N × N), Nat.card (SomeQueue N), Nat.card (TwoQueues N)]

/-- The exponential series of an option. -/
noncomputable def optionSeries (i : Fin 4) : ℚ⟦X⟧ :=
  egf fun n => (option (univ : Finset (Fin n)) i : ℚ)

lemma option_eq (N : Finset α) : option N =
    ![(#N).factorial, (#N).factorial * #N, someNumber #N, (#N).factorial * (#N + 1)] := by
  simp only [option, card_queue, card_twoQueues, card_someQueue, Nat.card_prod]
  simp

/-- Drill `dev.comb.genfun.labelled.names-change/read-a-series`. The series `F` with `F (1 - X) = exp(X)` is
that of option `2`, where some people stand in a queue, and of no other option. The numbers of each option
depend only on the number of people. Option `2` divides the people into a part without a choice and a part
in a queue, and its numbers begin with `1, 2, 5, 16`; for two people the queues are the five that the
explanation lists. On the others: option `0` has the series `1 / (1 - X)`, option `1` has `4` ways for two
people, not `5`, and option `3` has the product of two factors `1 / (1 - X)`. -/
theorem read_a_series :
    (∀ i, optionSeries i * (1 - X) = exp ℚ ↔ i = 2) ∧
    (∀ N : Finset α, option N = option (univ : Finset (Fin #N))) ∧
    (∀ N : Finset α, Nonempty (SomeQueue N ≃ Divided (fun _ => Unit) Queue N)) ∧
    (∀ n : Fin 4, option (univ : Finset (Fin n)) 2 = ![1, 2, 5, 16] n) ∧
    (∀ l : List (Fin 2), l.Nodup ↔ l ∈ [[], [0], [1], [0, 1], [1, 0]]) ∧
    optionSeries 0 * (1 - X) = 1 ∧
    option (univ : Finset (Fin 2)) 1 = 4 ∧ Nat.factorial 2 * coeff 2 (optionSeries 2) = 5 ∧
    optionSeries 3 = optionSeries 0 * optionSeries 0 ∧ optionSeries 3 * (1 - X) ^ 2 = 1 := by
  have s0 : optionSeries 0 = egf fun n => (n.factorial : ℚ) := by
    simp [optionSeries, option_eq]
  have s3 : optionSeries 3 = egf fun n => ((n.factorial * (n + 1) : ℕ) : ℚ) := by
    simp [optionSeries, option_eq]
  have s2 : optionSeries 2 = exp ℚ * egf fun n => (n.factorial : ℚ) := by
    rw [exp_eq_egf, egf_mul]
    simp [optionSeries, option_eq, someNumber]
  have good : optionSeries 2 * (1 - X) = exp ℚ := by
    rw [s2, mul_assoc, order_series, mul_one]
  have at2 (i : Fin 4) : Nat.factorial 2 * coeff 2 (optionSeries i) = ![2, 4, 5, 6] i := by
    rw [optionSeries, fact_mul_coeff, option_eq]
    fin_cases i <;> simp [someNumber, sum_range_succ]
  refine ⟨fun i => ⟨fun h => ?_, by rintro rfl; exact good⟩, fun N => ?_,
    fun N => ⟨(someEquiv N).symm⟩, fun n => ?_, fun l => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_,
    by simpa using at2 2, by rw [s0, s3, two_series_mul], ?_⟩
  · have e : optionSeries i = optionSeries 2 := by
      linear_combination (egf fun n => (n.factorial : ℚ)) * (h - good) -
        (optionSeries i - optionSeries 2) * order_series
    have := at2 i
    rw [e, at2 2] at this
    fin_cases i <;> simp at this ⊢
  · rw [option_eq, option_eq, card_univ, Fintype.card_fin]
  · rw [option_eq, card_univ, Fintype.card_fin]
    fin_cases n <;> decide
  · have len := h.length_le_card
    rw [Fintype.card_fin] at len
    match l, len with
    | [], _ => simp
    | [a], _ => revert a; decide
    | [a, b], _ => revert a b; decide
  · fin_cases h <;> decide
  · rw [s0, order_series]
  · rw [option_eq]; rfl
  · rw [s3, ← two_series_mul]
    linear_combination (egf (fun n => (n.factorial : ℚ)) * (1 - X) + 1) * order_series

end Queues

/-! ### Partitions, sorted by the piece of one element -/

section Weights

variable {R : Type*} [CommSemiring R]

/-- Add up over all partitions of `s` the product of `f` over the sizes of the blocks. -/
def weight {α : Type*} [DecidableEq α] (f : ℕ → R) (s : Finset α) : R :=
  ∑ P : Finpartition s, ∏ b ∈ P.parts, f #b

lemma exists_total (f : ℕ → R) : ∃ t : ℕ → R, ∀ n, t n = weight f (univ : Finset (Fin n)) :=
  ⟨_, fun _ => rfl⟩

/-- The same for the first `n` numbers. It is chosen by its property, so that the kernel never lists all
partitions. -/
noncomputable def total (f : ℕ → R) : ℕ → R := (exists_total f).choose

lemma total_def (f : ℕ → R) (n : ℕ) : total f n = weight f (univ : Finset (Fin n)) :=
  (exists_total f).choose_spec n

lemma weight_empty {α : Type*} [DecidableEq α] (f : ℕ → R) : weight f (∅ : Finset α) = 1 := by
  have : Unique (Finpartition (∅ : Finset α)) := inferInstanceAs (Unique (Finpartition ⊥))
  rw [weight, Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl, prod_empty]

lemma weight_insert {α : Type*} [DecidableEq α] (f : ℕ → R) {s : Finset α} {a : α} (ha : a ∉ s) :
    weight f (insert a s) = ∑ K ∈ s.powerset, f (#s - #K + 1) * weight f K := by
  rw [weight, ← (Equiv.ofBijective _ (addBlock_bijective ha)).sum_comp, Fintype.sum_sigma,
    ← sum_coe_sort s.powerset]
  refine sum_congr rfl fun K _ => ?_
  rw [weight, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have new : insert a (s \ K.1) ∉ P.parts := fun h =>
    ha (mem_powerset.1 K.2 (P.le h (mem_insert_self _ _)))
  rw [Equiv.ofBijective_apply, Bell.parts_addBlock, prod_insert new,
    card_insert_of_notMem fun h => ha (mem_sdiff.1 h).1, card_sdiff_of_subset (mem_powerset.1 K.2)]

lemma weight_eq (f : ℕ → R) : ∀ (n : ℕ) {α : Type} [DecidableEq α] (s : Finset α), #s = n →
    weight f s = total f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · intro α _ s hs
      obtain rfl := card_eq_zero.1 hs
      rw [total_def, univ_eq_empty, weight_empty, weight_empty]
    · have key {β : Type} [DecidableEq β] (t : Finset β) (ht : #t = n + 1) : weight f t =
          ∑ k ∈ range (n + 1), n.choose k • (f (n - k + 1) * total f k) := by
        obtain ⟨a, s, ha, rfl, hs⟩ := card_eq_succ.1 ht
        rw [weight_insert f ha, sum_congr rfl fun K hK => by
            rw [ih _ (Nat.lt_succ_of_le (hs ▸ card_le_card (mem_powerset.1 hK))) K rfl],
          sum_powerset_apply_card (fun k => f (#s - k + 1) * total f k), hs]
      intro α _ s hs
      rw [key s hs, total_def, key univ (by simp)]

lemma total_zero (f : ℕ → R) : total f 0 = 1 := by
  rw [total_def, univ_eq_empty, weight_empty]

/-- Take away the block of one element. -/
lemma total_succ (f : ℕ → R) (n : ℕ) :
    total f (n + 1) = ∑ k ∈ range (n + 1), n.choose k • (f (n - k + 1) * total f k) := by
  have h : insert (Fin.last n) (univ.erase (Fin.last n)) = univ := insert_erase (mem_univ _)
  have c : #(univ.erase (Fin.last n)) = n := by simp
  rw [total_def, ← h, weight_insert f (notMem_erase _ _), sum_congr rfl fun K _ => by
    rw [weight_eq f _ K rfl], sum_powerset_apply_card (fun k => f (_ - k + 1) * total f k), c]

open Polynomial in
/-- Count the partitions in which all blocks have a size in `w`, by a number `h` added up over the
blocks. -/
lemma count_parts {n : ℕ} (w : ℕ → Prop) [DecidablePred w] (h : ℕ → ℕ) (k : ℕ) :
    Nat.card {P : Finpartition (univ : Finset (Fin n)) //
      (∀ b ∈ P.parts, w #b) ∧ ∑ b ∈ P.parts, h #b = k} =
      (total (fun m => if w m then (X : ℕ[X]) ^ h m else 0) n).coeff k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, total_def, weight, finsetSum_coeff]
  refine sum_congr rfl fun P _ => ?_
  by_cases a : ∀ b ∈ P.parts, w #b
  · rw [prod_congr rfl fun b hb => ite_eq_left (a b hb), prod_pow_eq_pow_sum, coeff_X_pow]
    simp only [eq_comm (a := k), and_iff_right a]
  · rw [ite_eq_right fun x => a x.1]
    push Not at a
    obtain ⟨b, hb, nb⟩ := a
    rw [prod_eq_zero hb (ite_eq_right nb), coeff_zero]

open PowerSeries in
/-- A set of pieces: if the pieces have the exponential series `A`, the sets of pieces have `exp(A)`. -/
lemma set_of_pieces (f : ℕ → ℚ) (h0 : f 0 = 0) : egf (total f) = (exp ℚ).subst (egf f) := by
  have c0 : constantCoeff (egf f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Labelled.coeff_egf, h0, zero_mul]
  have dF : derivative (egf (total f)) = derivative (egf f) * egf (total f) := by
    rw [derivative_egf, derivative_egf, mul_comm, egf_mul]
    congr 1
    funext n
    rw [total_succ]
    exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring
  have dG := Bell.derivative_expo c0
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Labelled.coeff_egf, total_zero]
      have := Bell.constantCoeff_expo c0
      rw [← coeff_zero_eq_constantCoeff_apply] at this
      refine .trans ?_ this.symm
      simp
    · have a := congrArg (coeff n) dF
      have b := congrArg (coeff n) dG
      rw [coeff_derivative, coeff_mul] at a b
      have : (n + 1 : ℚ) ≠ 0 := by positivity
      refine mul_right_cancel₀ this (a.trans (.trans ?_ b.symm))
      refine sum_congr rfl fun p hp => ?_
      rw [ih p.2 (Nat.lt_succ_of_le (by have := mem_antidiagonal.1 hp; omega))]
      rfl

end Weights

/-! ### What is it made of? -/

section Pairs

open PowerSeries

/-- The numbers of partitions into pairs, or into pairs and single ones. -/
lemma count_all {n : ℕ} (w : ℕ → Prop) [DecidablePred w] :
    Nat.card {P : Finpartition (univ : Finset (Fin n)) // ∀ b ∈ P.parts, w #b} =
      total (fun m => if w m then 1 else 0) n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, total_def, weight]
  exact sum_congr rfl fun P _ => by
    rw [prod_ite_zero, prod_const_one]
    congr

lemma cast_total (w : ℕ → Prop) [DecidablePred w] (n : ℕ) :
    ((total (fun m => if w m then 1 else 0) n : ℕ) : ℚ) =
      total (fun m => if w m then 1 else 0) n := by
  simp [total_def, weight]

/-- The partitions of six into single ones and pairs, by the number of pairs. -/
lemma six_by_pairs : total (fun m => if m = 1 ∨ m = 2 then
    (Polynomial.X : Polynomial ℕ) ^ (if m = 2 then 1 else 0) else 0) 6 =
    1 + 15 * Polynomial.X + 45 * Polynomial.X ^ 2 + 15 * Polynomial.X ^ 3 := by
  simp [total_succ, total_zero, sum_range_succ, Nat.choose]
  ring

/-- Drill `dev.comb.genfun.labelled.names-change/pairs-and-singles`. A way to form pairs is a partition of
the set of the people. For six people there are `15` with pairs only and `76` with pairs and single ones;
with `0, 1, 2, 3` pairs there are `1, 15, 45, 15`. The series of the explanation hold for every number of
people: one pair has `X²/2`, the sets of pairs have `exp(X²/2)` with the coefficient `1 / (2³ · 3!)` at
`X⁶`, and with single ones the series is `exp(X + X²/2)`. -/
theorem pairs_and_singles :
    Nat.card {P : Finpartition (univ : Finset (Fin 6)) // ∀ b ∈ P.parts, #b = 2} = 15 ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 6)) // ∀ b ∈ P.parts, #b = 1 ∨ #b = 2} = 76 ∧
    (∀ P : Finpartition (univ : Finset (Fin 6)), (∀ b ∈ P.parts, #b = 2) → #P.parts = 3) ∧
    (∀ j : Fin 4, Nat.card {P : Finpartition (univ : Finset (Fin 6)) //
      (∀ b ∈ P.parts, #b = 1 ∨ #b = 2) ∧ #{b ∈ P.parts | #b = 2} = j} = ![1, 15, 45, 15] j) ∧
    1 + 15 + 45 + 15 = 76 ∧
    (egf fun n => (Nat.card {P : Finpartition (univ : Finset (Fin n)) // ∀ b ∈ P.parts, #b = 2} : ℚ)) =
      (exp ℚ).subst (C (1 / 2 : ℚ) * X ^ 2) ∧
    coeff 6 ((exp ℚ).subst (C (1 / 2 : ℚ) * X ^ 2 : ℚ⟦X⟧) : ℚ⟦X⟧) = 1 / (2 ^ 3 * Nat.factorial 3) ∧
    (Nat.factorial 6 : ℚ) * (1 / (2 ^ 3 * Nat.factorial 3)) = 15 ∧
    (egf fun n => (Nat.card {P : Finpartition (univ : Finset (Fin n)) //
      ∀ b ∈ P.parts, #b = 1 ∨ #b = 2} : ℚ)) = (exp ℚ).subst (X + C (1 / 2 : ℚ) * X ^ 2) := by
  have pairs : Nat.card {P : Finpartition (univ : Finset (Fin 6)) // ∀ b ∈ P.parts, #b = 2} = 15 := by
    rw [count_all fun m => m = 2]
    simp [total_succ, total_zero, sum_range_succ, Nat.choose]
  have p1 : (egf fun n => (Nat.card {P : Finpartition (univ : Finset (Fin n)) //
      ∀ b ∈ P.parts, #b = 2} : ℚ)) = (exp ℚ).subst (C (1 / 2 : ℚ) * X ^ 2) := by
    simp only [count_all fun m => m = 2, cast_total]
    rw [show (fun n => total (fun m => if m = 2 then (1 : ℚ) else 0) n) = total _ from rfl,
      set_of_pieces _ (by simp)]
    congr 1
    ext n
    rw [Labelled.coeff_egf, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h; simp [Nat.factorial]
    · simp
  refine ⟨pairs, ?_, fun P h => ?_, fun j => ?_, rfl, p1, ?_, by norm_num [Nat.factorial], ?_⟩
  · rw [count_all fun m => m = 1 ∨ m = 2]
    simp [total_succ, total_zero, sum_range_succ, Nat.choose]
  · have := P.sum_card_parts
    rw [sum_congr rfl h] at this
    simp at this
    omega
  · have := count_parts (n := 6) (fun m => m = 1 ∨ m = 2) (fun m => if m = 2 then 1 else 0) j
    simp only [← card_filter] at this
    rw [this]
    rw [six_by_pairs]
    fin_cases j <;> simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow]
  · rw [← p1, Labelled.coeff_egf, pairs]
    norm_num [Nat.factorial]
  · simp only [count_all fun m => m = 1 ∨ m = 2, cast_total]
    rw [show (fun n => total (fun m => if m = 1 ∨ m = 2 then (1 : ℚ) else 0) n) = total _ from rfl,
      set_of_pieces _ (by simp)]
    congr 1
    ext n
    rw [Labelled.coeff_egf, map_add, coeff_C_mul, coeff_X_pow, coeff_X]
    rcases n with _ | _ | _ | n <;> simp [Nat.factorial]

end Pairs

/-! ### One more person -/

section Blocks

/-- Sort the partitions of `s` and a new element `a` by the number of those who are not with `a`. -/
lemma card_outside {α : Type} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s) (k : ℕ) :
    Nat.card {P : Finpartition (insert a s) // #(insert a s \ P.part a) = k} = (#s).choose k * B k := by
  rw [Nat.card_congr ((Equiv.ofBijective _ (addBlock_bijective ha)).subtypeEquiv
      (p := fun p => #p.1.1 = k) fun p => by
        rw [Equiv.ofBijective_apply, ← outside_addBlock ha p]).symm,
    Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  have each (K : {K // K ∈ s.powerset}) : (∑ _P : Finpartition K.1, if #K.1 = k then 1 else 0) =
      B #K.1 * if #K.1 = k then 1 else 0 := by
    rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Bell.card_partitions _ _ rfl]
  rw [sum_congr rfl fun K _ => each K,
    sum_coe_sort s.powerset fun K => B #K * if #K = k then 1 else 0,
    sum_powerset_apply_card fun j => B j * if j = k then 1 else 0]
  simp only [mul_ite, mul_one, mul_zero, smul_eq_mul, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

/-- Drill `dev.comb.genfun.labelled.names-change/five-guests`. The guests are `0, …, 4`, and `4` is the fifth.
For `0, …, 4` guests there are `1, 1, 2, 5, 15` ways, for five there are `52`, and in `15` of them the
fifth guest sits alone. Sorted by the number of those who do not sit with the fifth guest there are
`1 · 1, 4 · 1, 6 · 2, 4 · 5, 1 · 15` ways, and the fifth guest sits alone exactly if all four others are
among those. -/
theorem five_guests :
    (∀ n : Fin 5, Nat.card (Finpartition (univ : Finset (Fin n))) = ![1, 1, 2, 5, 15] n) ∧
    Nat.card (Finpartition (univ : Finset (Fin 5))) = 52 ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 5)) // {4} ∈ P.parts} = 15 ∧
    (∀ k : Fin 5, Nat.card {P : Finpartition (univ : Finset (Fin 5)) // #(univ \ P.part 4) = k} =
      ![1 * 1, 4 * 1, 6 * 2, 4 * 5, 1 * 15] k) ∧
    1 * 1 + 4 * 1 + 6 * 2 + 4 * 5 + 1 * 15 = 52 ∧
    (∀ P : Finpartition (univ : Finset (Fin 5)),
      {4} ∈ P.parts ↔ univ \ P.part 4 = ({0, 1, 2, 3} : Finset (Fin 5))) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, -⟩ := Bell.values
  have sorted (k : ℕ) : Nat.card {P : Finpartition (univ : Finset (Fin 5)) //
      #(univ \ P.part 4) = k} = Nat.choose 4 k * B k := by
    have h : insert (4 : Fin 5) ((univ : Finset (Fin 5)).erase 4) = univ := insert_erase (mem_univ _)
    have := card_outside (s := univ.erase (4 : Fin 5)) (a := 4) (notMem_erase _ _) k
    rwa [h, show #(univ.erase (4 : Fin 5)) = 4 from rfl] at this
  have alone (P : Finpartition (univ : Finset (Fin 5))) : {4} ∈ P.parts ↔ P.part 4 = {4} :=
    ⟨fun h => P.part_eq_of_mem h (mem_singleton_self _),
      fun h => h ▸ P.part_mem.2 (mem_univ _)⟩
  have four (P : Finpartition (univ : Finset (Fin 5))) :
      {4} ∈ P.parts ↔ #(univ \ P.part 4) = 4 := by
    rw [alone]
    have m := P.mem_part (mem_univ 4)
    generalize P.part 4 = A at m ⊢
    revert A
    decide
  refine ⟨fun n => ?_, b5, ?_, fun k => ?_, rfl, fun P => ?_⟩
  · fin_cases n <;> [exact b0; exact b1; exact b2; exact b3; exact b4]
  · simp only [four, sorted, b4]
    rfl
  · rw [sorted]
    fin_cases k <;> simp [b0, b1, b2, b3, b4, Nat.choose]
  · rw [alone]
    have m := P.mem_part (mem_univ 4)
    generalize P.part 4 = A at m ⊢
    revert A
    decide

/-- The ways in which the people of `β` stand in one circle: each points to the next one clockwise, and
from everybody one comes to everybody. -/
abbrev Circle (β : Type*) : Type _ := {σ : Equiv.Perm β // ∀ x y, σ.SameCycle x y}

/-- The number of circles of `n` people. -/
noncomputable def circles (n : ℕ) : ℕ := Nat.card (Circle (Fin n))

lemma card_circle (β : Type*) [Fintype β] : Nat.card (Circle β) = circles (Fintype.card β) := by
  let e := Fintype.equivFin β
  refine Nat.card_congr (e.permCongr.subtypeEquiv fun σ => ?_)
  have h (x y : β) : (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
    have p (i : ℤ) : (e.permCongr σ ^ i) (e x) = e ((σ ^ i) x) := by
      have := map_zpow e.permCongrHom σ i
      change e.permCongr (σ ^ i) = e.permCongr σ ^ i at this
      rw [← this]
      simp
    simp only [Equiv.Perm.SameCycle, p, e.injective.eq_iff]
  constructor
  · intro a x y
    simpa using (h (e.symm x) (e.symm y)).2 (a _ _)
  · exact fun a x y => (h x y).1 (a _ _)

lemma few_circles : circles 1 = 1 ∧ circles 2 = 1 ∧ circles 3 = 2 := by
  simp only [circles, Nat.card_eq_fintype_card]
  decide

/-- Partitions into exactly `k` blocks with sizes in `w`. -/
lemma count_blocks {n : ℕ} (w : ℕ → Prop) [DecidablePred w] (k : ℕ) :
    Nat.card {P : Finpartition (univ : Finset (Fin n)) // (∀ b ∈ P.parts, w #b) ∧ #P.parts = k} =
      (total (fun m => if w m then (Polynomial.X : Polynomial ℕ) else 0) n).coeff k := by
  simpa using count_parts (n := n) w (fun _ => 1) k

/-- Partitions into exactly `k` blocks. -/
lemma count_blocks' {n : ℕ} (k : ℕ) :
    Nat.card {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k} =
      (total (fun _ => (Polynomial.X : Polynomial ℕ)) n).coeff k := by
  simpa using count_blocks (n := n) (fun _ => True) k

/-- The partitions of four by the number of blocks. -/
lemma four_by_blocks : total (fun _ => (Polynomial.X : Polynomial ℕ)) 4 = Polynomial.X +
    7 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simp [total_succ, total_zero, sum_range_succ, Nat.choose]
  ring

/-- The partitions of four into circles by the number of circles. -/
lemma four_by_circles : total (fun m => Polynomial.C (circles m) * Polynomial.X) 4 =
    Polynomial.C (circles 4) * Polynomial.X + 11 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by
  obtain ⟨c1, c2, c3⟩ := few_circles
  simp [total_succ, total_zero, sum_range_succ, Nat.choose, c1, c2, c3]
  ring

/-- Partitions into exactly `k` blocks, with a circle on each block. -/
lemma count_circles (n k : ℕ) :
    Nat.card (Σ P : {P : Finpartition (univ : Finset (Fin n)) // #P.parts = k},
      ∀ b : P.1.parts, Circle b.1) =
      (total (fun m => Polynomial.C (circles m) * Polynomial.X) n).coeff k := by
  have each (P : Finpartition (univ : Finset (Fin n))) :
      (∏ b ∈ P.parts, (Polynomial.C (circles #b) * Polynomial.X)).coeff k =
        if #P.parts = k then ∏ b ∈ P.parts, circles #b else 0 := by
    rw [prod_mul_distrib, prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [Nat.card_sigma, total_def, weight, Polynomial.finsetSum_coeff, sum_congr rfl fun P _ => each P,
    ← sum_filter,
    sum_subtype _ (p := fun P : Finpartition (univ : Finset (Fin n)) => #P.parts = k) (by simp)]
  refine sum_congr rfl fun P _ => ?_
  rw [Nat.card_pi, ← prod_coe_sort P.1.parts fun b => circles #b]
  exact Fintype.prod_congr _ _ fun b => by rw [card_circle, Fintype.card_coe]

/-- Drill `dev.comb.genfun.labelled.names-change/two-tables-two-circles`. There are `7` partitions of four
people into exactly two groups, and `11` ways if in addition each group stands in a circle. The `11` ways
are also the permutations of four things with exactly two cycles. The steps of the explanation: `16` ways to
share out, `14` of them with nobody missing on either side, `4` partitions with the sizes `3` and `1` and
`3` with the sizes `2` and `2`; three people form a circle in `2` ways, one or two in one way. -/
theorem two_tables_two_circles :
    Nat.card {P : Finpartition (univ : Finset (Fin 4)) // #P.parts = 2} = 7 ∧
    Nat.card (Σ P : {P : Finpartition (univ : Finset (Fin 4)) // #P.parts = 2},
      ∀ b : P.1.parts, Circle b.1) = 11 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // Cycles.cyc σ = 2} = 11 ∧
    Nat.card (Fin 4 → Bool) = 16 ∧ #{f : Fin 4 → Bool | Function.Surjective f} = 14 ∧
    (16 - 2) / 2 = 7 ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 4)) //
      #P.parts = 2 ∧ ∃ b ∈ P.parts, ∃ c ∈ P.parts, #b = 3 ∧ #c = 1} = 4 ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 4)) //
      #P.parts = 2 ∧ ∀ b ∈ P.parts, #b = 2} = 3 ∧
    Nat.card (Circle (Fin 3)) = 2 ∧ Nat.card (Circle (Fin 2)) = 1 ∧ Nat.card (Circle (Fin 1)) = 1 ∧
    4 * 2 + 3 = 11 := by
  obtain ⟨c1, c2, c3⟩ := few_circles
  refine ⟨?_, ?_, ?_, by simp, by decide, rfl, ?_, ?_, c3, c2, c1, rfl⟩
  · rw [count_blocks', four_by_blocks]
    simp [Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  · have t : (total (fun m => Polynomial.C (circles m) * Polynomial.X) 4).coeff 2 = 11 := by
      rw [four_by_circles]
      simp [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
    rw [count_circles, t]
  · change Cycles.c 4 2 = 11
    simp [Cycles.recursion, Cycles.c_zero_zero, Cycles.c_succ_zero, Cycles.c_large]
  · have same (P : Finpartition (univ : Finset (Fin 4))) :
        (#P.parts = 2 ∧ ∃ b ∈ P.parts, ∃ c ∈ P.parts, #b = 3 ∧ #c = 1) ↔
          (∀ b ∈ P.parts, #b = 1 ∨ #b = 3) ∧ #P.parts = 2 := by
      rw [and_comm]
      refine and_congr_left fun h => ?_
      have total := P.sum_card_parts
      obtain ⟨x, y, xy, e⟩ := card_eq_two.1 h
      rw [e, sum_pair xy, card_univ, Fintype.card_fin] at total
      simp only [e, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp,
        forall_eq]
      omega
    simp only [same]
    rw [count_blocks fun m => m = 1 ∨ m = 3]
    have : total (fun m => if m = 1 ∨ m = 3 then (Polynomial.X : Polynomial ℕ) else 0) 4 =
        4 * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
      simp [total_succ, total_zero, sum_range_succ, Nat.choose]
      ring
    rw [this]
    simp [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  · simp only [and_comm (a := #_ = 2)]
    rw [count_blocks fun m => m = 2]
    have : total (fun m => if m = 2 then (Polynomial.X : Polynomial ℕ) else 0) 4 =
        3 * Polynomial.X ^ 2 := by
      simp [total_succ, total_zero, sum_range_succ, Nat.choose]
      ring
    rw [this]
    simp [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]

/-- Drill `dev.comb.genfun.labelled.names-change/cube-in-falling-products`. The equation holds for all real
`x` exactly if `u = 3` and `v = 1`, and `x = 1` and `x = 2` alone already force this. These are the
numbers of partitions of three things into two blocks and into one. -/
theorem cube_in_falling_products :
    (∀ u v : ℝ, (∀ x : ℝ, x ^ 3 = x * (x - 1) * (x - 2) + u * (x * (x - 1)) + v * x) ↔
      u = 3 ∧ v = 1) ∧
    (∀ u v : ℝ, (∀ x ∈ ({1, 2} : Set ℝ),
      x ^ 3 = x * (x - 1) * (x - 2) + u * (x * (x - 1)) + v * x) → u = 3 ∧ v = 1) ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 3)) // #P.parts = 2} = 3 ∧
    Nat.card {P : Finpartition (univ : Finset (Fin 3)) // #P.parts = 1} = 1 := by
  have few (u v : ℝ) (h : ∀ x ∈ ({1, 2} : Set ℝ),
      x ^ 3 = x * (x - 1) * (x - 2) + u * (x * (x - 1)) + v * x) : u = 3 ∧ v = 1 := by
    have a := h 1 (by simp)
    have b := h 2 (by simp)
    constructor <;> linarith
  have t : total (fun _ => (Polynomial.X : Polynomial ℕ)) 3 =
      Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp [total_succ, total_zero, sum_range_succ, Nat.choose]
    ring
  refine ⟨fun u v => ⟨fun h => few u v fun x _ => h x, ?_⟩, few, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩ x
    ring
  · rw [count_blocks', t]
    simp [Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
  · rw [count_blocks', t]
    simp [Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]

end Blocks

end Arche.Drills.Items.NamesChange
