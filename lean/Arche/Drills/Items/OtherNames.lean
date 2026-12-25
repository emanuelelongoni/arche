import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OtherNames

/-!
Certificates for the drills of
`library/drills/dev.grp.permutations.conjugacy-is-cycle-type.other-names.yaml`.

Products of permutations are read from the right to the left. The points `1, …, n` of a drill are
the elements `0, …, n - 1` of `Fin n` here, so every number in a cycle, and every value of a
permutation, is one smaller than in the drill. `[a, b, c].formPerm` is the cycle that sends `a` to
`b`, `b` to `c` and `c` to `a`. The shape of a permutation `σ`, the lengths of its cycles with fixed
points counted, is `σ.partition.parts`.
-/

open Equiv Equiv.Perm

/-- Carrying a cycle along a bijection `e` renames its entries by `e`. -/
theorem permCongr_formPerm {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    ∀ l : List X, e.permCongr l.formPerm = (l.map e).formPerm
  | [] => by ext y; simp [Equiv.permCongr_apply]
  | [x] => by ext y; simp [Equiv.permCongr_apply]
  | x :: y :: l => by
    have ih := permCongr_formPerm e (y :: l)
    rw [List.formPerm_cons_cons, Equiv.permCongr_mul, ih, List.map_cons, List.map_cons,
      List.map_cons, List.formPerm_cons_cons]
    congr 1
    ext z
    simp [Equiv.permCongr_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq, apply_ite e]

/-- Conjugating a cycle by `σ` renames its entries by `σ`, on any set of points. -/
theorem conj_formPerm {X : Type*} [DecidableEq X] (σ : Perm X) (l : List X) :
    σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm := by
  rw [← permCongr_formPerm]
  ext x
  simp

/-- `rename-a-product`: for `σ = (1 2 3 4 5)` and `τ = (1 3)(2 5 4)`, `σ τ σ⁻¹` is `(2 4)(1 5 3)`,
which is `(2 4)(3 1 5)`, and it is none of the other three options. The second option is `σ⁻¹ τ σ`.
The third has the inverse of the cycle of length `3`. The fourth is `τ`, and `σ τ σ⁻¹ = τ` would
mean that `σ` and `τ` commute, which they do not. Point `i` of the drill is `i - 1` here. -/
theorem rename_a_product (σ τ : Perm (Fin 5)) (hσ : σ = [0, 1, 2, 3, 4].formPerm)
    (hτ : τ = [0, 2].formPerm * [1, 4, 3].formPerm) :
    σ * τ * σ⁻¹ = [1, 3].formPerm * [0, 4, 2].formPerm ∧
    σ * τ * σ⁻¹ = [1, 3].formPerm * [2, 0, 4].formPerm ∧
    (σ * τ * σ⁻¹ ≠ [1, 4].formPerm * [0, 3, 2].formPerm ∧
      σ⁻¹ * τ * σ = [1, 4].formPerm * [0, 3, 2].formPerm) ∧
    (σ * τ * σ⁻¹ ≠ [1, 3].formPerm * [0, 2, 4].formPerm ∧
      ([0, 2, 4].formPerm : Perm (Fin 5)) = [0, 4, 2].formPerm⁻¹) ∧
    (σ * τ * σ⁻¹ ≠ [0, 2].formPerm * [1, 4, 3].formPerm ∧
      (σ * τ * σ⁻¹ = τ ↔ σ * τ = τ * σ) ∧ σ * τ ≠ τ * σ) := by
  subst hσ hτ
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, mul_inv_eq_iff_eq_mul, ?_⟩ <;> decide

/-- `which-side`: for `σ = (1 2 3 4)` and `τ = (1 2)`, `σ τ σ⁻¹` exchanges `2` and `3` and
`σ⁻¹ τ σ` exchanges `1` and `4`, and no other numbers fit in the two rows. Also `σ` sends `1` to `2`
and `2` to `3`, and `σ⁻¹` sends `1` to `4` and `2` to `1`. Point `i` of the drill is `i - 1`
here. -/
theorem which_side (σ τ : Perm (Fin 4)) (hσ : σ = [0, 1, 2, 3].formPerm)
    (hτ : τ = [0, 1].formPerm) :
    (∀ a, σ * τ * σ⁻¹ = swap 1 a ↔ a = 2) ∧ (∀ a, σ⁻¹ * τ * σ = swap 0 a ↔ a = 3) ∧
    σ 0 = 1 ∧ σ 1 = 2 ∧ σ⁻¹ 0 = 3 ∧ σ⁻¹ 1 = 0 := by
  subst hσ hτ
  decide

/-- `cycles-that-overlap`: for `τ = (1 2 3)(3 4)`, whose two cycles are not disjoint, and every
permutation `σ` of the four points, `σ τ σ⁻¹ = (σ(1) σ(2) σ(3))(σ(3) σ(4))`. The reason: in every
group `σ c d σ⁻¹ = (σ c σ⁻¹)(σ d σ⁻¹)`, and conjugating any one cycle by `σ` renames its entries, so
a product of any two cycles on any set, disjoint or not, is renamed entry by entry. The last part
concerns the order of products: if the factor on the left acted first, `σ τ σ⁻¹` would be what is
written `σ⁻¹ (3 4)(1 2 3) σ` here, and the statement would fail for some `σ`. Point `i` of the drill
is `i - 1` here. -/
theorem cycles_that_overlap :
    (∀ σ : Perm (Fin 4), σ * ([0, 1, 2].formPerm * [2, 3].formPerm) * σ⁻¹ =
      [σ 0, σ 1, σ 2].formPerm * [σ 2, σ 3].formPerm) ∧
    (¬ ([0, 1, 2].formPerm : Perm (Fin 4)).Disjoint [2, 3].formPerm) ∧
    (∀ (G : Type*) [Group G] (s c d : G), s * (c * d) * s⁻¹ = (s * c * s⁻¹) * (s * d * s⁻¹)) ∧
    (∀ (X : Type*) [DecidableEq X] (σ : Perm X) (l m : List X),
      σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm ∧
      σ * (l.formPerm * m.formPerm) * σ⁻¹ = (l.map σ).formPerm * (m.map σ).formPerm) ∧
    (¬ ∀ σ : Perm (Fin 4), σ⁻¹ * ([2, 3].formPerm * [0, 1, 2].formPerm) * σ =
      [σ 2, σ 3].formPerm * [σ 0, σ 1, σ 2].formPerm) := by
  refine ⟨fun σ => ?_, ?_, fun G _ s c d => by group,
    fun X _ σ l m => ⟨conj_formPerm σ l, ?_⟩, by decide +kernel⟩
  · rw [← conj_mul, conj_formPerm, conj_formPerm]
    rfl
  · unfold Equiv.Perm.Disjoint
    decide
  · rw [← conj_mul, conj_formPerm, conj_formPerm]

/-- `conjugate-pairs`: in the group of all permutations of six points the first, the fourth and the
fifth pair are conjugate, the second and the third are not. The shapes of all the permutations are
listed. In the fourth pair `(1 2)(2 3) = (1 2 3)`, in the fifth the second permutation is the
inverse of the first, in the second pair both have order `2`, and in the third both have
order `4`. Point `i` of the drill is `i - 1` here. -/
theorem conjugate_pairs :
    IsConj ([0, 1, 2].formPerm * [3, 4].formPerm : Perm (Fin 6))
      ([1, 3].formPerm * [0, 5, 4].formPerm) ∧
    ¬ IsConj ([0, 1].formPerm * [2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6))
      [0, 1].formPerm ∧
    ¬ IsConj ([0, 1, 2, 3].formPerm : Perm (Fin 6))
      ([0, 1, 2, 3].formPerm * [4, 5].formPerm) ∧
    IsConj ([0, 1].formPerm * [1, 2].formPerm : Perm (Fin 6)) [3, 4, 5].formPerm ∧
    IsConj ([0, 1, 2].formPerm : Perm (Fin 6)) [0, 2, 1].formPerm ∧
    (([0, 1, 2].formPerm * [3, 4].formPerm : Perm (Fin 6)).partition.parts = {3, 2, 1} ∧
      ([1, 3].formPerm * [0, 5, 4].formPerm : Perm (Fin 6)).partition.parts = {3, 2, 1}) ∧
    (([0, 1].formPerm * [2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)).partition.parts =
        {2, 2, 2} ∧
      ([0, 1].formPerm : Perm (Fin 6)).partition.parts = {2, 1, 1, 1, 1} ∧
      orderOf ([0, 1].formPerm * [2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)) = 2 ∧
      orderOf ([0, 1].formPerm : Perm (Fin 6)) = 2) ∧
    (([0, 1, 2, 3].formPerm : Perm (Fin 6)).partition.parts = {4, 1, 1} ∧
      ([0, 1, 2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)).partition.parts = {4, 2} ∧
      orderOf ([0, 1, 2, 3].formPerm : Perm (Fin 6)) = 4 ∧
      orderOf ([0, 1, 2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)) = 4) ∧
    (([0, 1].formPerm * [1, 2].formPerm : Perm (Fin 6)) = [0, 1, 2].formPerm ∧
      ([0, 1, 2].formPerm : Perm (Fin 6)).partition.parts = {3, 1, 1, 1} ∧
      ([3, 4, 5].formPerm : Perm (Fin 6)).partition.parts = {3, 1, 1, 1}) ∧
    (([0, 2, 1].formPerm : Perm (Fin 6)) = [0, 1, 2].formPerm⁻¹ ∧
      ([0, 2, 1].formPerm : Perm (Fin 6)).partition.parts = {3, 1, 1, 1}) := by
  simp only [isConj_iff_cycleType_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | decide +kernel
    | (rw [orderOf_eq_iff (by norm_num)]; decide +kernel)

/-- `read-off-the-renaming`: for `τ = (1 5 2)(3 4)` and `ρ = (4 1 3)(2 5)` there is exactly one
permutation `σ` of the five points with `σ τ σ⁻¹ = ρ`, `σ(1) = 4` and `σ(3) = 5`, and it has
`σ(5) = 1`, `σ(2) = 3` and `σ(4) = 2`. Points and values are one smaller here than in the drill. -/
theorem read_off_the_renaming (τ ρ : Perm (Fin 5))
    (hτ : τ = [0, 4, 1].formPerm * [2, 3].formPerm)
    (hρ : ρ = [3, 0, 2].formPerm * [1, 4].formPerm) :
    (∃! σ : Perm (Fin 5), σ * τ * σ⁻¹ = ρ ∧ σ 0 = 3 ∧ σ 2 = 4) ∧
    (∀ σ : Perm (Fin 5), σ * τ * σ⁻¹ = ρ → σ 0 = 3 → σ 2 = 4 →
      σ 4 = 0 ∧ σ 1 = 2 ∧ σ 3 = 1) := by
  have key : ∀ σ : Perm (Fin 5), σ * τ * σ⁻¹ = ρ → σ 0 = 3 → σ 2 = 4 →
      σ 4 = 0 ∧ σ 1 = 2 ∧ σ 3 = 1 := by
    subst hτ hρ
    decide +kernel
  have ex : ∃ σ : Perm (Fin 5), σ * τ * σ⁻¹ = ρ ∧ σ 0 = 3 ∧ σ 2 = 4 := by
    subst hτ hρ
    decide +kernel
  refine ⟨?_, key⟩
  obtain ⟨σ, h, h0, h2⟩ := ex
  refine ⟨σ, ⟨h, h0, h2⟩, ?_⟩
  rintro π ⟨p, p0, p2⟩
  obtain ⟨h4, h1, h3⟩ := key σ h h0 h2
  obtain ⟨p4, p1, p3⟩ := key π p p0 p2
  ext i
  fin_cases i <;> simp_all

/-- Naming the points anew keeps the lengths of the cycles. -/
theorem cycleType_permCongr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (σ : Perm X) : (e.permCongr σ).cycleType = σ.cycleType := by
  let f : X ≃ Subtype (fun _ : Y => True) :=
    e.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  rw [← cycleType_extendDomain f (g := σ)]
  congr 1

/-- Naming the points anew keeps the shape. -/
theorem parts_permCongr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (σ : Perm X) : (e.permCongr σ).partition.parts = σ.partition.parts := by
  rw [parts_partition, parts_partition, ← sum_cycleType, ← sum_cycleType, cycleType_permCongr,
    Fintype.card_congr e]

/-- Two permutations of a finite set have the same shape exactly when the lengths of their cycles
other than the fixed points agree. -/
theorem parts_eq_iff {X : Type*} [Fintype X] [DecidableEq X] (σ τ : Perm X) :
    σ.partition.parts = τ.partition.parts ↔ σ.cycleType = τ.cycleType := by
  rw [← isConj_iff_cycleType_eq, partition_eq_of_isConj, Nat.Partition.ext_iff]

/-- The seven ways to write `5` as a sum of positive whole numbers, where the order does not
count. -/
def sumsToFive : Finset (Multiset ℕ) :=
  {{5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1}, {1, 1, 1, 1, 1}}

/-- The shapes of the permutations of five points are the seven sums. -/
theorem shapes_of_five : (Finset.univ.image fun σ : Perm (Fin 5) => σ.partition.parts) =
    sumsToFive := by
  decide +kernel

/-- `classes-of-five`: the group of all permutations of a set with five points has `7` classes of
conjugate elements. Two permutations are conjugate exactly when they have the same shape. A list of
numbers, the order not counted, is a shape exactly when its members are positive and have the
sum `5`, and there are exactly seven such lists, those of the explanation. -/
theorem classes_of_five :
    (∀ (X : Type*) [Fintype X] [DecidableEq X], Fintype.card X = 5 →
      Nat.card (ConjClasses (Perm X)) = 7 ∧
      (∀ σ τ : Perm X, IsConj σ τ ↔ σ.partition.parts = τ.partition.parts) ∧
      (∀ s : Multiset ℕ, (∃ σ : Perm X, σ.partition.parts = s) ↔ (∀ n ∈ s, 0 < n) ∧ s.sum = 5)) ∧
    (∀ s : Multiset ℕ, ((∀ n ∈ s, 0 < n) ∧ s.sum = 5) ↔ s ∈ sumsToFive) ∧
    sumsToFive.card = 7 := by
  have hcard : sumsToFive.card = 7 := by decide
  have fin5 : ∀ s : Multiset ℕ,
      (∃ σ : Perm (Fin 5), σ.partition.parts = s) ↔ s ∈ sumsToFive := by
    intro s
    rw [← shapes_of_five]
    simp
  have sums : ∀ s : Multiset ℕ, ((∀ n ∈ s, 0 < n) ∧ s.sum = 5) ↔ s ∈ sumsToFive := by
    intro s
    constructor
    · rintro ⟨hpos, hsum⟩
      have hsplit : s.filter (2 ≤ ·) + s.filter (¬ 2 ≤ ·) = s := Multiset.filter_add_not _ s
      have hones : s.filter (¬ 2 ≤ ·) = Multiset.replicate (s.filter (¬ 2 ≤ ·)).card 1 := by
        rw [Multiset.eq_replicate_card]
        intro n hn
        obtain ⟨hn, h2⟩ := Multiset.mem_filter.1 hn
        have := hpos n hn
        omega
      have hsum' : (s.filter (2 ≤ ·)).sum + (s.filter (¬ 2 ≤ ·)).card = 5 := by
        have h := congrArg Multiset.sum hsplit
        rw [Multiset.sum_add, hsum, hones] at h
        simpa using h
      obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (α := Fin 5) (m := s.filter (2 ≤ ·))).2
        ⟨by rw [Fintype.card_fin]; omega, fun a ha => (Multiset.mem_filter.1 ha).2⟩
      refine (fin5 s).1 ⟨σ, ?_⟩
      rw [parts_partition, ← sum_cycleType, hσ, Fintype.card_fin]
      conv_rhs => rw [← hsplit, hones]
      congr 2
      omega
    · intro hs
      obtain ⟨σ, rfl⟩ := (fin5 s).2 hs
      exact ⟨fun n hn => σ.partition.parts_pos hn, by simpa using σ.partition.parts_sum⟩
  refine ⟨?_, sums, hcard⟩
  intro X _ _ hX
  let e : Fin 5 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  have hconj : ∀ σ τ : Perm X, IsConj σ τ ↔ σ.partition.parts = τ.partition.parts := by
    intro σ τ
    rw [parts_eq_iff, isConj_iff_cycleType_eq]
  have hocc : ∀ s : Multiset ℕ, (∃ σ : Perm X, σ.partition.parts = s) ↔ s ∈ sumsToFive := by
    intro s
    rw [← fin5]
    constructor
    · rintro ⟨σ, h⟩
      exact ⟨e.symm.permCongr σ, (parts_permCongr _ _).trans h⟩
    · rintro ⟨σ, h⟩
      exact ⟨e.permCongr σ, (parts_permCongr _ _).trans h⟩
  refine ⟨?_, hconj, fun s => (hocc s).trans (sums s).symm⟩
  let F : ConjClasses (Perm X) → sumsToFive :=
    Quotient.lift (fun σ => ⟨σ.partition.parts, (hocc _).1 ⟨σ, rfl⟩⟩)
      fun σ τ h => Subtype.ext ((hconj σ τ).1 h)
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨σ⟩ ⟨τ⟩ h
      exact Quotient.sound ((hconj σ τ).2 (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨σ, h⟩ := (hocc s).2 hs
      exact ⟨ConjClasses.mk σ, Subtype.ext h⟩
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- A set with five points has as many permutations of a given shape as `Fin 5`. -/
theorem card_shape {X : Type*} [Fintype X] [DecidableEq X] (e : Fin 5 ≃ X) (s : Multiset ℕ) :
    Nat.card {τ : Perm X // τ.partition.parts = s} =
      Fintype.card {τ : Perm (Fin 5) // τ.partition.parts = s} := by
  refine Eq.trans ?_ Nat.card_eq_fintype_card
  exact (Nat.card_congr (e.permCongr.subtypeEquiv fun σ => by rw [parts_permCongr])).symm

/-- The fillings `f` of the five places that turn the pattern `p` into `τ` are as many as the
permutations of the places that commute with `p`, if `p` and `τ` have the same shape. -/
theorem card_fillings {X : Type*} [Fintype X] [DecidableEq X] (e : Fin 5 ≃ X) (p : Perm (Fin 5))
    (τ : Perm X) (h : τ.partition.parts = p.partition.parts) :
    Nat.card {f : Fin 5 ≃ X // f.permCongr p = τ} =
      Fintype.card {g : Perm (Fin 5) // g * p = p * g} := by
  have h' : IsConj p (e.symm.permCongr τ) := by
    rw [isConj_iff_cycleType_eq, ← parts_eq_iff, parts_permCongr, h]
  obtain ⟨c, hc⟩ := isConj_iff.1 h'
  have h0 : (c.trans e).permCongr p = τ := by
    have : e.permCongr (c * p * c⁻¹) = τ := by
      rw [hc]
      ext x
      simp [Equiv.permCongr_apply]
    rw [← this]
    ext x
    simp [Equiv.permCongr_apply]
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr ((Equiv.equivCongr (Equiv.refl _) (c.trans e)).subtypeEquiv fun g => ?_)
  have h1 : (Equiv.equivCongr (Equiv.refl _) (c.trans e) g).permCongr p =
      (c.trans e).permCongr (g * p * g⁻¹) := by
    ext x
    simp [Equiv.permCongr_apply]
  rw [h1, ← mul_inv_eq_iff_eq_mul]
  conv_rhs => rw [← h0]
  rw [(c.trans e).permCongr.injective.eq_iff]

/-- `shapes-in-s5`: a set with five points has `15` permutations of the shape `2, 2, 1`, `20` of the
shape `3, 2` and `24` of the shape `5`. The reason of the explanation: a filling `f` puts the five
points into the five places of the brackets, there are `120` fillings, each spells a permutation of
the shape, and each permutation of the shape is spelled by exactly `8`, `6` and `5` of them. -/
theorem shapes_in_s5 (X : Type*) [Fintype X] [DecidableEq X] (hX : Fintype.card X = 5) :
    Nat.card {τ : Perm X // τ.partition.parts = {2, 2, 1}} = 15 ∧
    Nat.card {τ : Perm X // τ.partition.parts = {3, 2}} = 20 ∧
    Nat.card {τ : Perm X // τ.partition.parts = {5}} = 24 ∧
    Nat.card (Fin 5 ≃ X) = 120 ∧
    ((∀ f : Fin 5 ≃ X, ([f 0, f 1].formPerm * [f 2, f 3].formPerm * [f 4].formPerm).partition.parts
        = {2, 2, 1}) ∧
      ∀ τ : Perm X, τ.partition.parts = {2, 2, 1} → Nat.card {f : Fin 5 ≃ X //
        [f 0, f 1].formPerm * [f 2, f 3].formPerm * [f 4].formPerm = τ} = 8) ∧
    ((∀ f : Fin 5 ≃ X, ([f 0, f 1, f 2].formPerm * [f 3, f 4].formPerm).partition.parts
        = {3, 2}) ∧
      ∀ τ : Perm X, τ.partition.parts = {3, 2} → Nat.card {f : Fin 5 ≃ X //
        [f 0, f 1, f 2].formPerm * [f 3, f 4].formPerm = τ} = 6) ∧
    ((∀ f : Fin 5 ≃ X, [f 0, f 1, f 2, f 3, f 4].formPerm.partition.parts = {5}) ∧
      ∀ τ : Perm X, τ.partition.parts = {5} → Nat.card {f : Fin 5 ≃ X //
        [f 0, f 1, f 2, f 3, f 4].formPerm = τ} = 5) := by
  let e : Fin 5 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  have s1 : ∀ f : Fin 5 ≃ X, [f 0, f 1].formPerm * [f 2, f 3].formPerm * [f 4].formPerm =
      f.permCongr ([0, 1].formPerm * [2, 3].formPerm * [4].formPerm) := fun f => by
    simp only [Equiv.permCongr_mul, permCongr_formPerm, List.map_cons, List.map_nil]
  have s2 : ∀ f : Fin 5 ≃ X, [f 0, f 1, f 2].formPerm * [f 3, f 4].formPerm =
      f.permCongr ([0, 1, 2].formPerm * [3, 4].formPerm) := fun f => by
    simp only [Equiv.permCongr_mul, permCongr_formPerm, List.map_cons, List.map_nil]
  have s3 : ∀ f : Fin 5 ≃ X, [f 0, f 1, f 2, f 3, f 4].formPerm =
      f.permCongr [0, 1, 2, 3, 4].formPerm := fun f => by
    simp only [permCongr_formPerm, List.map_cons, List.map_nil]
  have p1 : ([0, 1].formPerm * [2, 3].formPerm * [4].formPerm : Perm (Fin 5)).partition.parts =
      {2, 2, 1} := by decide +kernel
  have p2 : ([0, 1, 2].formPerm * [3, 4].formPerm : Perm (Fin 5)).partition.parts = {3, 2} := by
    decide +kernel
  have p3 : ([0, 1, 2, 3, 4].formPerm : Perm (Fin 5)).partition.parts = {5} := by decide +kernel
  simp only [s1, s2, s3, parts_permCongr, card_shape e]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    ⟨fun _ => p1, fun τ h => ?_⟩, ⟨fun _ => p2, fun τ h => ?_⟩, ⟨fun _ => p3, fun τ h => ?_⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, Fintype.card_fin]
    rfl
  · rw [card_fillings e _ τ (h.trans p1.symm)]
    decide +kernel
  · rw [card_fillings e _ τ (h.trans p2.symm)]
    decide +kernel
  · rw [card_fillings e _ τ (h.trans p3.symm)]
    decide +kernel

/-- `how-many-commute`: `6`, `8` and `12` permutations of the five points commute with `(1 2 3)(4 5)`,
`(1 2)(3 4)` and `(1 2)`. To commute with `τ` is to rename `τ` into itself. Those that commute with
`(1 2 3)(4 5)` are the products of a power of `(1 2 3)` and a power of `(4 5)`; with `(1 2)(3 4)`,
the products of powers of `(1 2)`, of `(3 4)` and of the exchange `(1 3)(2 4)` of the two cycles;
with `(1 2)`, the products of a power of `(1 2)` and a permutation that fixes `1` and `2`. So all of
the first kind are powers of `(1 2 3)(4 5)`, while `(1 2)` commutes with `(1 2)(3 4)` and is not a
power of it. Point `i` of the drill is `i - 1` here. -/
theorem how_many_commute :
    Fintype.card {σ : Perm (Fin 5) // σ * ([0, 1, 2].formPerm * [3, 4].formPerm) =
      ([0, 1, 2].formPerm * [3, 4].formPerm) * σ} = 6 ∧
    Fintype.card {σ : Perm (Fin 5) // σ * ([0, 1].formPerm * [2, 3].formPerm) =
      ([0, 1].formPerm * [2, 3].formPerm) * σ} = 8 ∧
    Fintype.card {σ : Perm (Fin 5) // σ * [0, 1].formPerm = [0, 1].formPerm * σ} = 12 ∧
    (∀ (G : Type*) [Group G] (s t : G), s * t * s⁻¹ = t ↔ s * t = t * s) ∧
    (∀ σ : Perm (Fin 5), σ * ([0, 1, 2].formPerm * [3, 4].formPerm) =
        ([0, 1, 2].formPerm * [3, 4].formPerm) * σ ↔
      ∃ (i : Fin 3) (j : Fin 2), σ = [0, 1, 2].formPerm ^ (i : ℕ) * [3, 4].formPerm ^ (j : ℕ)) ∧
    (∀ σ : Perm (Fin 5), σ * ([0, 1].formPerm * [2, 3].formPerm) =
        ([0, 1].formPerm * [2, 3].formPerm) * σ ↔
      ∃ i j k : Fin 2, σ = [0, 1].formPerm ^ (i : ℕ) * [2, 3].formPerm ^ (j : ℕ) *
        ([0, 2].formPerm * [1, 3].formPerm) ^ (k : ℕ)) ∧
    (∀ σ : Perm (Fin 5), σ * [0, 1].formPerm = [0, 1].formPerm * σ ↔
      ∃ i : Fin 2, ∃ ρ : Perm (Fin 5), (ρ 0 = 0 ∧ ρ 1 = 1) ∧ σ = [0, 1].formPerm ^ (i : ℕ) * ρ) ∧
    (∀ σ : Perm (Fin 5), σ * ([0, 1, 2].formPerm * [3, 4].formPerm) =
        ([0, 1, 2].formPerm * [3, 4].formPerm) * σ →
      ∃ i : Fin 6, σ = ([0, 1, 2].formPerm * [3, 4].formPerm) ^ (i : ℕ)) ∧
    ([0, 1].formPerm : Perm (Fin 5)) ∉
      Subgroup.zpowers ([0, 1].formPerm * [2, 3].formPerm : Perm (Fin 5)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun G _ s t => mul_inv_eq_iff_eq_mul, by decide +kernel, by decide +kernel, fun σ => ?_,
    by decide +kernel, ?_⟩
  · constructor
    · intro h
      have key : ∀ σ : Perm (Fin 5), σ * [0, 1].formPerm = [0, 1].formPerm * σ →
          ∃ i : Fin 2, (([0, 1].formPerm ^ (i : ℕ))⁻¹ * σ : Perm (Fin 5)) 0 = 0 ∧
            (([0, 1].formPerm ^ (i : ℕ))⁻¹ * σ : Perm (Fin 5)) 1 = 1 := by decide +kernel
      obtain ⟨i, hi⟩ := key σ h
      exact ⟨i, _, hi, by group⟩
    · rintro ⟨i, ρ, hρ, rfl⟩
      have key : ∀ ρ : Perm (Fin 5), ρ 0 = 0 ∧ ρ 1 = 1 →
          ρ * [0, 1].formPerm = [0, 1].formPerm * ρ := by decide +kernel
      rw [mul_assoc, key ρ hρ, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']
  · rw [Subgroup.mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have h2 : ([0, 1].formPerm * [2, 3].formPerm : Perm (Fin 5)) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hk
      revert hk
      decide
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk
      revert hk
      decide

/-- `S R S⁻¹` fixes the new name `S x` of a point exactly when `R` fixes `x`. -/
theorem fixed_conj {X : Type*} (R S : Perm X) (x : X) :
    (S * R * S⁻¹) (S x) = S x ↔ R x = x := by
  simp

/-- `same-for-every-s`: let `P`, `Q`, `S` be permutations of any set, `P' = S P S⁻¹` and
`Q' = S Q S⁻¹`. Then `P' Q' = S (P Q) S⁻¹`. The number of points that `P'` fixes is that of `P`, the
order of `P' Q'` is that of `P Q`, and `P'` and `Q'` commute exactly when `P` and `Q` do. So these
three are the same for every `S`. The set of points that `P' Q'` fixes is the image under `S` of the
set of those that `P Q` fixes. For the `26` letters the other two options do depend on `S`: for every
letter `A` there are `P`, `S` and `T` such that `S P S⁻¹` and `T P T⁻¹` send `A` to different
letters, and there are `P`, `Q`, `S` and `T` for which the sets of fixed letters of the two products
are different. -/
theorem same_for_every_s :
    (∀ (X : Type*) (P Q S : Perm X),
      (S * P * S⁻¹) * (S * Q * S⁻¹) = S * (P * Q) * S⁻¹ ∧
      Nat.card {x // (S * P * S⁻¹) x = x} = Nat.card {x // P x = x} ∧
      orderOf ((S * P * S⁻¹) * (S * Q * S⁻¹)) = orderOf (P * Q) ∧
      ((S * P * S⁻¹) * (S * Q * S⁻¹) = (S * Q * S⁻¹) * (S * P * S⁻¹) ↔ P * Q = Q * P) ∧
      {x | ((S * P * S⁻¹) * (S * Q * S⁻¹)) x = x} = S '' {x | (P * Q) x = x}) ∧
    (∀ A : Fin 26, ∃ P S T : Perm (Fin 26), (S * P * S⁻¹) A ≠ (T * P * T⁻¹) A) ∧
    (∃ P Q S T : Perm (Fin 26), {x | ((S * P * S⁻¹) * (S * Q * S⁻¹)) x = x} ≠
      {x | ((T * P * T⁻¹) * (T * Q * T⁻¹)) x = x}) := by
  refine ⟨fun X P Q S => ?_, fun A => ?_, ?_⟩
  · have hm : (S * P * S⁻¹) * (S * Q * S⁻¹) = S * (P * Q) * S⁻¹ := by group
    have hm' : (S * Q * S⁻¹) * (S * P * S⁻¹) = S * (Q * P) * S⁻¹ := by group
    refine ⟨hm, ?_, ?_, ?_, ?_⟩
    · exact (Nat.card_congr (S.subtypeEquiv fun x => (fixed_conj P S x).symm)).symm
    · rw [hm]
      exact MulEquiv.orderOf_eq (MulAut.conj S) (P * Q)
    · rw [hm, hm', mul_left_inj, mul_right_inj]
    · rw [hm]
      ext x
      obtain ⟨y, rfl⟩ := S.surjective x
      rw [S.injective.mem_set_image]
      exact fixed_conj (P * Q) S y
  · refine ⟨swap A (A + 1), 1, swap (A + 1) (A + 2), ?_⟩
    revert A
    decide +kernel
  · refine ⟨swap 0 1, 1, 1, swap 1 2, fun h => ?_⟩
    have := Set.ext_iff.1 h 1
    simp only [Set.mem_ofPred_eq] at this
    revert this
    decide +kernel

end Arche.Drills.Items.OtherNames
