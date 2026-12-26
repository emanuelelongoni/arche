import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Finite groups in which every square is the identity

Certificate for the proof by doubling: if `H` is a subgroup and `c` lies outside it, then `H ∪ cH` is a
subgroup with twice as many elements, and repeating this names every element once as a product over a
subset of the chosen elements.
-/

open scoped symmDiff

namespace Arche.Lessons.GroupProofs.Foundations.TrivialSquaresDoubling

/-- Part 1: a group in which every square is the identity is commutative. -/
theorem commute_of_squares {G : Type*} [Group G] (sq : ∀ x : G, x ^ 2 = 1) (a b : G) :
    a * b = b * a := by
  have own (x : G) : x = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two, sq x])
  rw [own (a * b), mul_inv_rev, ← own a, ← own b]

/-- The commutative group structure that part 1 gives, with the multiplication of `G`. -/
abbrev commGroupOfSquares {G : Type*} [Group G] (sq : ∀ x : G, x ^ 2 = 1) : CommGroup G :=
  { ‹Group G› with mul_comm := commute_of_squares sq }

/-- The product `a_I` of the `a i` with `i ∈ I`; it needs no order of the factors, by part 1. -/
def subsetProduct {G : Type*} [Group G] (sq : ∀ x : G, x ^ 2 = 1) {k : ℕ} (a : Fin k → G)
    (I : Finset (Fin k)) : G :=
  letI := commGroupOfSquares sq
  ∏ i ∈ I, a i

/-- Every element of `G` is `a_I` for exactly one set `I` of indices. -/
def NamesUniquely {G : Type*} [Group G] (sq : ∀ x : G, x ^ 2 = 1) {k : ℕ} (a : Fin k → G) : Prop :=
  ∀ x : G, ∃! I : Finset (Fin k), subsetProduct sq a I = x

section Commutative

variable {A : Type*} [CommGroup A]

/-- The doubling step: `H ∪ cH` is closed under products, since `A` is commutative and `c ^ 2 = 1`. -/
def double (sq : ∀ x : A, x ^ 2 = 1) (H : Subgroup A) (c : A) : Subgroup A where
  carrier := (H : Set A) ∪ (fun h => c * h) '' (H : Set A)
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    rintro x y (hx | ⟨h, hh, rfl⟩) (hy | ⟨h', hh', rfl⟩)
    · exact Or.inl (H.mul_mem hx hy)
    · exact Or.inr ⟨x * h', H.mul_mem hx hh', mul_left_comm c x h'⟩
    · exact Or.inr ⟨h * y, H.mul_mem hh hy, (mul_assoc c h y).symm⟩
    · refine Or.inl ?_
      have e : (c * h) * (c * h') = h * h' := by
        rw [mul_mul_mul_comm, ← pow_two, sq c, one_mul]
      change (c * h) * (c * h') ∈ H
      rw [e]
      exact H.mul_mem hh hh'
  inv_mem' := by
    intro x hx
    rwa [← eq_inv_of_mul_eq_one_left (show x * x = 1 by rw [← pow_two, sq x])]

/-- `H` and `cH` are disjoint when `c` lies outside `H`. -/
theorem translate_not_mem {H : Subgroup A} {c : A} (hc : c ∉ H) {h : A} (hh : h ∈ H) :
    c * h ∉ H := by
  intro mem
  exact hc (by simpa using H.mul_mem mem (H.inv_mem hh))

/-- `H ∪ cH` has twice as many elements as `H`. -/
theorem card_double [Finite A] (sq : ∀ x : A, x ^ 2 = 1) (H : Subgroup A) {c : A} (hc : c ∉ H) :
    Nat.card (double sq H c) = 2 * Nat.card H := by
  have disj : Disjoint (H : Set A) ((fun h => c * h) '' (H : Set A)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ mem ⟨h, hh, rfl⟩
    exact translate_not_mem hc hh mem
  change ((H : Set A) ∪ (fun h => c * h) '' (H : Set A)).ncard = 2 * (H : Set A).ncard
  rw [Set.ncard_union_eq disj, Set.ncard_image_of_injective _ (mul_right_injective c), two_mul]

/-- The claim of part 2 for one subgroup: its elements are the `a_I`, each for exactly one `I`. -/
def Names (H : Subgroup A) {k : ℕ} (a : Fin k → A) : Prop :=
  (∀ I : Finset (Fin k), ∏ i ∈ I, a i ∈ H) ∧
    ∀ x ∈ H, ∃! I : Finset (Fin k), ∏ i ∈ I, a i = x

/-- A set of indices below `k + 1` either misses the last index or contains it. -/
theorem subset_cases {k : ℕ} (J : Finset (Fin (k + 1))) :
    ∃ I : Finset (Fin k), J = I.map Fin.castSuccEmb ∨
      J = insert (Fin.last k) (I.map Fin.castSuccEmb) := by
  classical
  refine ⟨Finset.univ.filter fun i => i.castSucc ∈ J, ?_⟩
  by_cases h : Fin.last k ∈ J
  · right
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [h, Fin.castSucc_ne_last]
  · left
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [h, Fin.castSucc_ne_last]

theorem last_not_mem {k : ℕ} (I : Finset (Fin k)) : Fin.last k ∉ I.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

theorem prod_old {k : ℕ} (a : Fin k → A) (c : A) (I : Finset (Fin k)) :
    ∏ i ∈ I.map Fin.castSuccEmb, (Fin.snoc a c : Fin (k + 1) → A) i = ∏ i ∈ I, a i := by
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => Fin.snoc_castSucc (α := fun _ => A) c a i

theorem prod_new {k : ℕ} (a : Fin k → A) (c : A) (I : Finset (Fin k)) :
    ∏ i ∈ insert (Fin.last k) (I.map Fin.castSuccEmb), (Fin.snoc a c : Fin (k + 1) → A) i =
      c * ∏ i ∈ I, a i := by
  rw [Finset.prod_insert (last_not_mem I), prod_old]
  congr 1
  exact Fin.snoc_last (α := fun _ => A) c a

/-- The induction step of the claim: the subsets without the new index name `H`, the subsets with it
name `cH`, and no element is named by a subset of each kind. -/
theorem names_double (sq : ∀ x : A, x ^ 2 = 1) {H : Subgroup A} {k : ℕ} {a : Fin k → A}
    (ha : Names H a) {c : A} (hc : c ∉ H) :
    Names (double sq H c) (Fin.snoc a c : Fin (k + 1) → A) := by
  refine ⟨fun J => ?_, ?_⟩
  · obtain ⟨I, rfl | rfl⟩ := subset_cases J
    · rw [prod_old]
      exact Or.inl (ha.1 I)
    · rw [prod_new]
      exact Or.inr ⟨_, ha.1 I, rfl⟩
  · rintro x (hx | ⟨h, hh, rfl⟩)
    · obtain ⟨I, hI, unique⟩ := ha.2 x hx
      refine ⟨I.map Fin.castSuccEmb, (prod_old a c I).trans hI, fun J hJ => ?_⟩
      obtain ⟨I', rfl | rfl⟩ := subset_cases J
      · rw [unique I' ((prod_old a c I').symm.trans hJ)]
      · have hJ' := (prod_new a c I').symm.trans hJ
        exact absurd (hJ' ▸ hx) (translate_not_mem hc (ha.1 I'))
    · obtain ⟨I, hI, unique⟩ := ha.2 h hh
      refine ⟨insert (Fin.last k) (I.map Fin.castSuccEmb), ?_, fun J hJ => ?_⟩
      · change _ = c * h
        rw [prod_new, hI]
      · obtain ⟨I', rfl | rfl⟩ := subset_cases J
        · have hJ' : ∏ i ∈ I', a i = c * h := (prod_old a c I').symm.trans hJ
          exact absurd (hJ' ▸ ha.1 I') (translate_not_mem hc hh)
        · have hJ' : c * ∏ i ∈ I', a i = c * h := (prod_new a c I').symm.trans hJ
          rw [unique I' (mul_left_cancel hJ')]

/-- The construction stops: otherwise there would be subgroups with `2 ^ j` elements for every `j`. -/
theorem exists_names_top [Finite A] (sq : ∀ x : A, x ^ 2 = 1) :
    ∃ (k : ℕ) (a : Fin k → A), Names (⊤ : Subgroup A) a := by
  by_contra never
  have chain (j : ℕ) : ∃ (H : Subgroup A) (a : Fin j → A), Names H a ∧ Nat.card H = 2 ^ j := by
    induction j with
    | zero =>
      refine ⟨⊥, Fin.elim0, ⟨fun I => ?_, fun x hx => ⟨∅, ?_, fun I _ => ?_⟩⟩, by simp⟩
      · rw [Finset.eq_empty_of_isEmpty I, Finset.prod_empty]
        exact Subgroup.one_mem _
      · exact Finset.prod_empty.trans (Subgroup.mem_bot.mp hx).symm
      · exact Finset.eq_empty_of_isEmpty I
    | succ j ih =>
      obtain ⟨H, a, names, card⟩ := ih
      have proper : H ≠ ⊤ := by
        rintro rfl
        exact never ⟨j, a, names⟩
      obtain ⟨c, hc⟩ : ∃ c, c ∉ H := by
        by_contra! all
        exact proper (eq_top_iff.mpr fun x _ => all x)
      exact ⟨double sq H c, Fin.snoc a c, names_double sq names hc, by
        rw [card_double sq H hc, card, pow_succ, mul_comm]⟩
  obtain ⟨H, -, -, card⟩ := chain (Nat.card A)
  have small : Nat.card H ≤ Nat.card A := Subgroup.card_le_card_group H
  rw [card] at small
  exact absurd small (not_le.mpr Nat.lt_two_pow_self)

/-- Part 4: an index in exactly one of `I`, `J` contributes once, an index in both contributes a
square. -/
theorem prod_mul_prod (sq : ∀ x : A, x ^ 2 = 1) {k : ℕ} (a : Fin k → A) (I J : Finset (Fin k)) :
    (∏ i ∈ I, a i) * ∏ i ∈ J, a i = ∏ i ∈ I ∆ J, a i := by
  classical
  have spread (S : Finset (Fin k)) : ∏ i ∈ S, a i = ∏ i, if i ∈ S then a i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [spread I, spread J, spread (I ∆ J), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;>
    simp [Finset.mem_symmDiff, hI, hJ, ← pow_two, sq (a i)]

end Commutative

section Main

variable {G : Type*} [Group G]

theorem subsetProduct_mul (sq : ∀ x : G, x ^ 2 = 1) {k : ℕ} (a : Fin k → G)
    (I J : Finset (Fin k)) :
    subsetProduct sq a I * subsetProduct sq a J = subsetProduct sq a (I ∆ J) :=
  letI := commGroupOfSquares sq
  prod_mul_prod sq a I J

theorem exists_namesUniquely [Finite G] (sq : ∀ x : G, x ^ 2 = 1) :
    ∃ (k : ℕ) (a : Fin k → G), NamesUniquely sq a := by
  let := commGroupOfSquares sq
  obtain ⟨k, a, names⟩ := exists_names_top sq
  exact ⟨k, a, fun x => names.2 x (Subgroup.mem_top x)⟩

/-- The bijection `I ↦ a_I` from the subsets onto the group. -/
theorem bijective_subsetProduct {sq : ∀ x : G, x ^ 2 = 1} {k : ℕ} {a : Fin k → G}
    (h : NamesUniquely sq a) : Function.Bijective (subsetProduct sq a) :=
  Function.bijective_iff_existsUnique _ |>.mpr h

theorem card_of_namesUniquely {sq : ∀ x : G, x ^ 2 = 1} {k : ℕ} {a : Fin k → G}
    (h : NamesUniquely sq a) : Nat.card G = 2 ^ k := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_subsetProduct h)), Nat.card_eq_fintype_card,
    Fintype.card_finset, Fintype.card_fin]

/-- Matching names is an isomorphism. -/
theorem iso_of_names {G' : Type*} [Group G'] {sq : ∀ x : G, x ^ 2 = 1} {sq' : ∀ x : G', x ^ 2 = 1}
    {k : ℕ} {a : Fin k → G} {a' : Fin k → G'} (h : NamesUniquely sq a) (h' : NamesUniquely sq' a') :
    ∃ f : G ≃* G', ∀ I, f (subsetProduct sq a I) = subsetProduct sq' a' I := by
  let e := Equiv.ofBijective _ (bijective_subsetProduct h)
  let e' := Equiv.ofBijective _ (bijective_subsetProduct h')
  have value (I : Finset (Fin k)) : (e.symm.trans e') (subsetProduct sq a I) =
      subsetProduct sq' a' I := congrArg e' (e.symm_apply_apply I)
  refine ⟨{ e.symm.trans e' with map_mul' := fun x y => ?_ }, value⟩
  obtain ⟨I, rfl⟩ := (bijective_subsetProduct h).surjective x
  obtain ⟨J, rfl⟩ := (bijective_subsetProduct h).surjective y
  change (e.symm.trans e') _ = (e.symm.trans e') _ * (e.symm.trans e') _
  rw [subsetProduct_mul, value, value, value, subsetProduct_mul]

/-- `grp.foundations.exponent-two-order.proof-each-new-generator-doubles`.
Starting from the trivial subgroup, each element outside the subgroup reached so far doubles it, and the
subsets of the chosen elements name the elements once each. The order, the rule `a_I a_J = a_{I ∆ J}`
and the isomorphism that matches names follow. -/
theorem trivial_squares_theorem (G : Type*) [Group G] [Finite G] (sq : ∀ x : G, x ^ 2 = 1) :
    (∀ a b : G, a * b = b * a) ∧
    (∃ (k : ℕ) (a : Fin k → G), NamesUniquely sq a) ∧
    ((∀ (k : ℕ) (a : Fin k → G), NamesUniquely sq a → Nat.card G = 2 ^ k) ∧
      (∃ k : ℕ, Nat.card G = 2 ^ k) ∧
      ∀ (k l : ℕ) (a : Fin k → G) (b : Fin l → G),
        NamesUniquely sq a → NamesUniquely sq b → k = l) ∧
    (∀ (k : ℕ) (a : Fin k → G), NamesUniquely sq a → ∀ I J : Finset (Fin k),
      subsetProduct sq a I * subsetProduct sq a J = subsetProduct sq a (I ∆ J)) ∧
    ∀ (G' : Type*) [Group G'] [Finite G'], (∀ x : G', x ^ 2 = 1) →
      (Nonempty (G ≃* G') ↔ Nat.card G = Nat.card G') := by
  obtain ⟨k, a, ha⟩ := exists_namesUniquely sq
  refine ⟨commute_of_squares sq, ⟨k, a, ha⟩, ⟨fun _ _ h => card_of_namesUniquely h,
    ⟨k, card_of_namesUniquely ha⟩, fun k l a b h h' => ?_⟩,
    fun _ a _ I J => subsetProduct_mul sq a I J, ?_⟩
  · exact Nat.pow_right_injective le_rfl
      ((card_of_namesUniquely h).symm.trans (card_of_namesUniquely h'))
  · intro G' _ _ sq'
    refine ⟨fun ⟨f⟩ => Nat.card_congr f.toEquiv, fun same => ?_⟩
    obtain ⟨k', a', ha'⟩ := exists_namesUniquely sq'
    obtain rfl : k = k' := Nat.pow_right_injective le_rfl
      ((card_of_namesUniquely ha).symm.trans (same.trans (card_of_namesUniquely ha')))
    obtain ⟨f, -⟩ := iso_of_names ha ha'
    exact ⟨f⟩

end Main

end Arche.Lessons.GroupProofs.Foundations.TrivialSquaresDoubling
