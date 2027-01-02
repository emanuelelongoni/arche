import Arche.Lessons.Next.N12Independence.Product

/-!
# Two dice and the sum seven, and a coin for events which exclude each other

The sides of a die are the elements `i` of `Fin 6`, and the side `i` shows the number `i + 1`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.SumSeven
open Shared
open scoped ENNReal

variable {Ω : Type} (p : Space Ω) (red white : Ω → Fin 6)

/-- The number shown by a side. -/
def number (i : Fin 6) : ℕ := i + 1

/-- The event that the sum is `n`. -/
def Sum (n : ℕ) : Set Ω := {ω | number (red ω) + number (white ω) = n}

/-- Exactly one number on the white die completes `i` to seven, the number `7 - i`. -/
theorem completes (i j : Fin 6) : number i + number j = 7 ↔ j = i.rev := by
  revert i j; decide

/-- The number six cannot be completed to six, each smaller number in exactly one way. -/
theorem to_six : (∀ j, number 5 + number j ≠ 6) ∧
    ∀ i, i ≠ 5 → ∃ c, ∀ j, number i + number j = 6 ↔ j = c := by decide

/-- If only `c` completes `i` to `n`, the chance of the sum `n` in the column `i` is that of `c`. -/
theorem in_column (ind : Indep p red white) {n : ℕ} {i c : Fin 6}
    (h : ∀ j, number i + number j = n ↔ j = c) (hi : 0 < P p {ω | red ω = i}) :
    Shared.cond p (Sum red white n) {ω | red ω = i} = P p {ω | white ω = c} := by
  have : Sum red white n ∩ {ω | red ω = i} = {ω | red ω = i ∧ white ω = c} := by
    ext ω
    simp only [Sum, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨rfl, (h _).mp a⟩
    · rintro ⟨rfl, a⟩; exact ⟨(h _).mpr a, rfl⟩
  rw [Shared.cond, this, ind i c, mul_comm, ENNReal.mul_div_cancel_right hi.ne' (P_ne_top p _)]

/-- The red die and the event "the sum is seven", as a variable with two values. -/
def Free : Prop := Indep p red ((Sum red white 7).indicator fun _ => (1 : ℝ))

theorem value_one (A : Set Ω) : {ω | A.indicator (fun _ => (1 : ℝ)) ω = 1} = A := by
  classical
  ext ω; by_cases h : ω ∈ A <;> simp [h]

theorem value_zero (A : Set Ω) : {ω | A.indicator (fun _ => (1 : ℝ)) ω = 0} = Aᶜ := by
  classical
  ext ω; by_cases h : ω ∈ A <;> simp [h]

/-- If an event has the same chance `q` in all columns of `X`, it is independent of `X`. -/
theorem free_of_columns {S : Type} (X : Ω → S) (A : Set Ω) (q : ℝ≥0∞)
    (h : ∀ s, 0 < P p {ω | X ω = s} → Shared.cond p A {ω | X ω = s} = q) :
    Indep p X (A.indicator fun _ => (1 : ℝ)) := by
  classical
  apply Product.b_a
  -- the chance of the complement in a column
  have compl (s : S) (hs : 0 < P p {ω | X ω = s}) : Shared.cond p Aᶜ {ω | X ω = s} = 1 - q := by
    have sum : Shared.cond p A {ω | X ω = s} + Shared.cond p Aᶜ {ω | X ω = s} = 1 := by
      rw [Shared.cond, Shared.cond, ← ENNReal.add_div, Set.inter_comm A, Set.inter_comm Aᶜ, ← Set.sdiff_eq,
        P_split, ENNReal.div_self hs.ne' (P_ne_top p _)]
    rw [h s hs] at sum
    have hq : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_self_add)
    exact ENNReal.eq_sub_of_add_eq hq (by rw [add_comm, sum])
  intro t s s' hs hs'
  by_cases t1 : t = 1
  · subst t1; rw [value_one, h s hs, h s' hs']
  by_cases t0 : t = 0
  · subst t0; rw [value_zero, compl s hs, compl s' hs']
  · have : {ω | A.indicator (fun _ => (1 : ℝ)) ω = t} = ∅ := by
      ext ω; by_cases e : ω ∈ A <;> simp [e, Ne.symm t1, Ne.symm t0]
    simp [this, Shared.cond, P_empty]

/-- The section "Seven": the white die is fair, the red one is arbitrary. -/
theorem seven (ind : Indep p red white) (fair : ∀ j, P p {ω | white ω = j} = 6⁻¹) :
    (∀ i, 0 < P p {ω | red ω = i} → Shared.cond p (Sum red white 7) {ω | red ω = i} = 6⁻¹) ∧
    Free p red white ∧
    ∀ i, Shared.cond p {ω | red ω = i} (Sum red white 7) = P p {ω | red ω = i} := by
  have col (i : Fin 6) (hi : 0 < P p {ω | red ω = i}) :
      Shared.cond p (Sum red white 7) {ω | red ω = i} = 6⁻¹ := by
    rw [in_column p red white ind (completes i) hi, fair]
  have free : Free p red white := free_of_columns p red _ _ col
  refine ⟨col, free, fun i => ?_⟩
  have joint (i : Fin 6) : P p {ω | red ω = i ∧ ω ∈ Sum red white 7} =
      P p {ω | red ω = i} * 6⁻¹ := by
    have : {ω | red ω = i ∧ ω ∈ Sum red white 7} = {ω | red ω = i ∧ white ω = i.rev} := by
      ext ω
      simp only [Sum, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, a⟩; exact ⟨rfl, (completes _ _).mp a⟩
      · rintro ⟨rfl, a⟩; exact ⟨rfl, (completes _ _).mpr a⟩
    rw [this, ind, fair]
  -- the sum seven has the chance 1/6
  have whole : P p (Sum red white 7) = 6⁻¹ := by
    rw [← P_pieces p red, tsum_congr joint, ENNReal.tsum_mul_right, P_values, one_mul]
  have e := free i 1
  rw [Set.ofPred_and, value_one] at e
  rw [Shared.cond, e, ENNReal.mul_div_cancel_right (by rw [whole]; simp) (P_ne_top p _)]

/-- The section "Six". The side `5` shows the number six. -/
theorem six (ind : Indep p red white) (fair : ∀ j, P p {ω | white ω = j} = 6⁻¹) :
    Shared.cond p (Sum red white 6) {ω | red ω = 5} = 0 ∧
    (∀ i, i ≠ 5 → 0 < P p {ω | red ω = i} →
      Shared.cond p (Sum red white 6) {ω | red ω = i} = 6⁻¹) ∧
    ((∀ i, P p {ω | red ω = i} = 6⁻¹) → 0 < P p (Sum red white 6) ∧
      P p {ω | red ω = 5} = 6⁻¹ ∧ Shared.cond p {ω | red ω = 5} (Sum red white 6) = 0) := by
  have none : Sum red white 6 ∩ {ω | red ω = 5} = ∅ := by
    ext ω
    simp only [Sum, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, b⟩
    exact to_six.1 (white ω) (b ▸ a)
  refine ⟨by rw [Shared.cond, none, P_empty, ENNReal.zero_div], fun i hi pos => ?_, fun r => ⟨?_, r 5, ?_⟩⟩
  · obtain ⟨c, hc⟩ := to_six.2 i hi
    rw [in_column p red white ind hc pos, fair]
  · -- for example one and five
    refine lt_of_lt_of_le ?_ (P_mono p (A := {ω | red ω = 0 ∧ white ω = 4}) ?_)
    · rw [ind, r, fair]; exact ENNReal.mul_pos (by simp) (by simp)
    · rintro ω ⟨a, b⟩
      simp only [Sum, Set.mem_ofPred_eq, a, b]
      decide
  · rw [Shared.cond, Set.inter_comm, none, P_empty, ENNReal.zero_div]

/-- The section "Where the reason lies": the red die is fair, the white one is arbitrary. The text
says "only if"; the converse holds too. -/
theorem reason (ind : Indep p red white) (fair : ∀ i, P p {ω | red ω = i} = 6⁻¹) :
    (∀ i, Shared.cond p (Sum red white 7) {ω | red ω = i} = P p {ω | white ω = i.rev}) ∧
    (Free p red white ↔ ∀ j k, P p {ω | white ω = j} = P p {ω | white ω = k}) := by
  have pos (i : Fin 6) : 0 < P p {ω | red ω = i} := by rw [fair]; simp
  have col (i : Fin 6) := in_column p red white ind (completes i) (pos i)
  refine ⟨col, fun free j k => ?_, fun h => ?_⟩
  · have same := Product.a_b p red _ free 1 j.rev k.rev (pos _) (pos _)
    rw [value_one, col, col, Fin.rev_rev, Fin.rev_rev] at same
    exact same
  · exact free_of_columns p red _ (P p {ω | white ω = 0}) fun i _ => by rw [col, h]

/-- `prob.independence.eg-sum-seven`. -/
theorem sum_seven (ind : Indep p red white) :
    ((∀ j, P p {ω | white ω = j} = 6⁻¹) →
      (∀ i, ∃! j, number i + number j = 7) ∧
      (∀ i, 0 < P p {ω | red ω = i} → Shared.cond p (Sum red white 7) {ω | red ω = i} = 6⁻¹) ∧
      Free p red white ∧
      (∀ i, Shared.cond p {ω | red ω = i} (Sum red white 7) = P p {ω | red ω = i}) ∧
      Shared.cond p (Sum red white 6) {ω | red ω = 5} = 0 ∧
      (∀ i, i ≠ 5 → 0 < P p {ω | red ω = i} →
        Shared.cond p (Sum red white 6) {ω | red ω = i} = 6⁻¹) ∧
      ((∀ i, P p {ω | red ω = i} = 6⁻¹) → 0 < P p (Sum red white 6) ∧
        P p {ω | red ω = 5} = 6⁻¹ ∧ Shared.cond p {ω | red ω = 5} (Sum red white 6) = 0)) ∧
    ((∀ i, P p {ω | red ω = i} = 6⁻¹) →
      (∀ i, Shared.cond p (Sum red white 7) {ω | red ω = i} = P p {ω | white ω = i.rev}) ∧
      (Free p red white ↔ ∀ j k, P p {ω | white ω = j} = P p {ω | white ω = k})) := by
  refine ⟨fun fair => ?_, reason p red white ind⟩
  obtain ⟨a, b, c⟩ := seven p red white ind fair
  exact ⟨fun i => ⟨i.rev, (completes i _).mpr rfl, fun j h => (completes i j).mp h⟩, a, b, c,
    six p red white ind fair⟩

/-! ## Events which exclude each other -/

/-- The claim `prob.independence.false-disjoint`. -/
def Claim : Prop := ∀ (Ω : Type) [Countable Ω] (p : Space Ω) (A B : Set Ω),
  A ∩ B = ∅ → IndepEvents p A B

/-- A fair coin; `true` is heads. -/
def coin : Space Bool where
  w _ := 2⁻¹
  total := by rw [tsum_bool, ENNReal.inv_two_add_inv_two]

/-- `prob.independence.false-disjoint.witness`: heads and tails. -/
theorem heads_and_tails :
    ({true} ∩ {false} : Set Bool) = ∅ ∧ P coin ({true} ∩ {false}) = 0 ∧
    P coin {true} * P coin {false} = 4⁻¹ ∧ ¬ IndepEvents coin {true} {false} ∧ ¬ Claim := by
  have empty : ({true} ∩ {false} : Set Bool) = ∅ := by ext b; cases b <;> simp
  have left : P coin ({true} ∩ {false}) = 0 := by rw [empty, P_empty]
  have right : P coin {true} * P coin {false} = 4⁻¹ := by
    rw [P_single, P_single]
    change (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have dep : ¬ IndepEvents coin {true} {false} := by
    rw [indepEvents_iff, left, right]
    exact fun h => ENNReal.inv_ne_zero.mpr (by finiteness) h.symm
  exact ⟨empty, left, right, dep, fun h => dep (h Bool coin _ _ empty)⟩

/-- The section "What is true" of the same atom. -/
theorem what_is_true (A B : Set Ω) (h : A ∩ B = ∅) :
    IndepEvents p A B ↔ P p A = 0 ∨ P p B = 0 := by
  rw [indepEvents_iff, h, P_empty, eq_comm, mul_eq_zero]

end Arche.Lessons.Next.N12Independence.SumSeven
