import Arche.Lessons.CertFour.PermSign.ParityReduces
import Arche.Lessons.CertFour.PermSign.AdjacentLength

set_option autoImplicit false

/-! `grp.permutations.sign-of-a-cycle`: a cycle of length `k` has sign `(-1)^(k-1)`. The cycle
`(a₁ a₂ ⋯ a_k)` is Mathlib's `List.formPerm [a₁, …, a_k]`, for distinct entries. -/

namespace Arche.Lessons.CertFour.PermSign.SignOfCycle

open Equiv Equiv.Perm Finset Shared ParityReduces

/-- The theorem on the points `X`: the sign of a cycle, its parity, transpositions and 3-cycles. -/
def Statement (X : Type*) [DecidableEq X] : Prop :=
  (∀ l : List X, l ≠ [] → l.Nodup → sgn l.formPerm = (-1) ^ (l.length - 1) ∧
    (Odd l.length → EvenPerm l.formPerm) ∧ (Even l.length → OddPerm l.formPerm)) ∧
  (∀ a b : X, a ≠ b → OddPerm (swap a b)) ∧
  (∀ a b c : X, [a, b, c].Nodup → EvenPerm [a, b, c].formPerm)

variable {X : Type*} [DecidableEq X]

/-- The remarks on parity follow from the formula. -/
lemma of_formula [Fintype X]
    (h : ∀ l : List X, l ≠ [] → l.Nodup → sgn l.formPerm = (-1) ^ (l.length - 1)) : Statement X := by
  have even : ∀ l : List X, l ≠ [] → l.Nodup → Odd l.length → EvenPerm l.formPerm := by
    intro l ne nd o
    have : Even (l.length - 1) := by rw [Nat.odd_iff] at o; rw [Nat.even_iff]; omega
    rw [evenPerm_iff, ← sgn_eq_sign, h l ne nd, this.neg_one_pow]
  have odd : ∀ l : List X, l ≠ [] → l.Nodup → Even l.length → OddPerm l.formPerm := by
    intro l ne nd e
    have pos := List.length_pos_iff.mpr ne
    have : Odd (l.length - 1) := by rw [Nat.even_iff] at e; rw [Nat.odd_iff]; omega
    rw [oddPerm_iff, ← sgn_eq_sign, h l ne nd, this.neg_one_pow]
  refine ⟨fun l ne nd => ⟨h l ne nd, even l ne nd, odd l ne nd⟩, fun a b ab => ?_, fun a b c nd => ?_⟩
  · simpa using odd [a, b] (by simp) (by simpa using ab) (by simp)
  · exact even _ (by simp) nd ⟨1, rfl⟩

/-! ### First proof -/

/-- `(a a₂ ⋯ a_k) = (a a_k) ⋯ (a a₃)(a a₂)`. -/
lemma formPerm_eq (a : X) (l : List X) (h : (a :: l).Nodup) :
    (a :: l).formPerm = (l.reverse.map (swap a)).prod := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    have rot : (a :: (l ++ [b])) ~r (b :: a :: l) := by
      simpa using (List.isRotated_append (l := a :: l) (l' := [b]))
    rw [List.formPerm_eq_of_isRotated h rot, List.formPerm_cons_cons,
      ih (h.sublist (by simp)), List.reverse_append, swap_comm b a]
    simp

/-- Source: grp.permutations.sign-of-a-cycle.proof-write-the-cycle-as-transpositions. -/
theorem byTranspositions (n : ℕ) : Statement (Fin n) := by
  refine of_formula fun l ne nd => ?_
  match l, ne, nd with
  | a :: l, _, nd =>
    have trans : Transpositions (l.reverse.map (swap a)) := by
      intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      exact ⟨a, b, fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_reverse.mp hb), rfl⟩
    rw [formPerm_eq a l nd, sgn_prod part_two_known trans]
    simp

/-! ### Second proof -/

/-- Conjugate permutations have the same sign. -/
lemma sgn_conj [Fintype X] (π σ : Perm X) : sgn (π * σ * π⁻¹) = sgn σ := by
  have two : PartTwo X := part_two_known
  rw [sgn_mul two, sgn_mul two, mul_right_comm, ← sgn_mul two, mul_inv_cancel, sgn_one, one_mul]

/-- The row `2 3 ⋯ k 1 k+1 ⋯ n` has the inversions `(i, k)` with `i < k` and no others. -/
lemma inv_standard {n : ℕ} (k : Fin n) : inv k.cycleRange = k.val := by
  have : inversions k.cycleRange = (Iio k).image fun i => (i, k) := by
    have : NeZero n := ⟨fun h => by subst h; exact k.elim0⟩
    ext ⟨p, q⟩
    simp only [mem_inversions, mem_image, mem_Iio, Prod.mk.injEq]
    have val : ∀ i : Fin n, (k.cycleRange i).val =
        if i < k then i.val + 1 else if i = k then 0 else i.val := by
      intro i
      split_ifs with h1 h2
      · exact Fin.coe_cycleRange_of_lt h1
      · rw [h2, Fin.cycleRange_self]; rfl
      · rw [Fin.cycleRange_of_gt (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))]
    rw [Fin.lt_def (a := k.cycleRange q), val, val]
    simp only [Fin.lt_def, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h2 <;> first | omega | exact ⟨p, by omega, by simp, by omega⟩
    · rintro ⟨i, h1, h2, h3⟩
      constructor
      · omega
      · split_ifs <;> omega
  rw [inv, this, card_image_of_injective _ fun i j h => congrArg Prod.fst h, Fin.card_Iio]

/-- Source: grp.permutations.sign-of-a-cycle.proof-count-the-inversions-of-a-standard-cycle. -/
theorem byInversions (n : ℕ) : Statement (Fin n) := by
  refine of_formula fun l ne nd => ?_
  have pos := List.length_pos_iff.mpr ne
  have le : l.length ≤ n := by simpa using nd.length_le_card
  let k : Fin n := ⟨l.length - 1, by omega⟩
  -- the cycle is conjugate to the standard one, because both have the same cycle type
  have conj : IsConj k.cycleRange l.formPerm := by
    have : NeZero n := ⟨by omega⟩
    by_cases one : l.length = 1
    · have k0 : k = 0 := Fin.ext (by simp [k, one])
      rw [k0, Fin.cycleRange_zero, (List.formPerm_eq_one_iff l nd).mpr one.le]
    · have k0 : k ≠ 0 := fun h => by
        have := congrArg Fin.val h
        simp [k] at this
        omega
      have two : 2 ≤ l.length := by omega
      rw [isConj_iff_cycleType_eq, Fin.cycleType_cycleRange k0,
        (List.isCycle_formPerm nd two).cycleType,
        List.supportFinset_formPerm_of_nodup l nd (by rintro x rfl; simp at one),
        List.toFinset_card_of_nodup nd]
      congr 1
      simp only [k]
      omega
  obtain ⟨π, h⟩ := isConj_iff.mp conj
  -- the standard cycle is a product of `inv = k - 1` adjacent transpositions
  obtain ⟨w, adj, prod, length⟩ := AdjacentLength.exists_word k.cycleRange
  rw [← h, sgn_conj, ← prod, sgn_prod part_two_known fun t ht => (adj t ht).isSwap, length,
    inv_standard]

/-! ### The same formula for a permutation that is one cycle, and for the cycle of a point -/

/-- The cycle of `σ` through a moved point `x` has sign `(-1)^(k-1)` for its length `k`. -/
lemma sgn_cycleOf [Fintype X] (formula : Statement X) (σ : Perm X) {x : X} (h : σ x ≠ x) :
    sgn (σ.cycleOf x) = (-1) ^ ((σ.cycleOf x).supportFinset.card - 1) := by
  have := (formula.1 (toList σ x) (by
    rw [Ne, toList_eq_nil_iff, mem_supportFinset_iff]; exact not_not.mpr h) (nodup_toList σ x)).1
  rwa [formPerm_toList, Equiv.Perm.length_toList] at this

end Arche.Lessons.CertFour.PermSign.SignOfCycle
