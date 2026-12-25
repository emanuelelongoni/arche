import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatIsReached

/-!
Certificates for the drills of `library/drills/dev.lin.spaces.span.what-is-reached.yaml`.

Vector spaces, subspaces and spans are Mathlib's `Module` over a `Field`, `Submodule` and
`Submodule.span`; the sum `U + W` of two subspaces is `U ⊔ W`, and `Submodule.mem_sup` says that its
elements are the vectors `u + w`. The spaces `K²` and `K³` are `K × K` and `K × K × K`.
-/

/-! ### Within reach or not -/

/-- A state of the five lamps: `true` is lit. The lamp with the number `n` is the place `n - 1`. -/
abbrev Lamps : Type := Fin 5 → Bool

/-- The lamp `j` is the lamp `i` or one of its neighbours in the row. -/
def Near (i j : Fin 5) : Prop := (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1

instance (i j : Fin 5) : Decidable (Near i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Pressing the button of the lamp `i` changes this lamp and its neighbours. -/
def press (s : Lamps) (i : Fin 5) : Lamps := fun j => if Near i j then !s j else s j

/-- The state after the buttons in the list are pressed one after the other, all lamps being dark at
first. -/
def after (l : List (Fin 5)) : Lamps := l.foldl press fun _ => false

/-- The state in which exactly the lamps with the numbers in `S` are lit. -/
def lit (S : Finset ℕ) : Lamps := fun j => decide ((j : ℕ) + 1 ∈ S)

/-- The number of lit lamps among the lamps `1, 2, 4, 5`. -/
def count (s : Lamps) : ℕ := (Finset.univ.filter fun j : Fin 5 => j ≠ 2 ∧ s j = true).card

/-- Each button changes exactly two of the lamps `1, 2, 4, 5`. -/
theorem changes_two (s : Lamps) (i : Fin 5) :
    (Finset.univ.filter fun j : Fin 5 => j ≠ 2 ∧ press s i j ≠ s j).card = 2 := by
  have h : ∀ j, press s i j ≠ s j ↔ Near i j := by
    intro j
    by_cases h : Near i j <;> simp [press, h]
  simp only [h]
  clear h
  revert i
  decide

theorem count_press : ∀ (s : Lamps) (i : Fin 5), Even (count s) → Even (count (press s i)) := by
  decide +kernel

theorem count_after (l : List (Fin 5)) : Even (count (after l)) := by
  have key : ∀ (l : List (Fin 5)) (s : Lamps), Even (count s) → Even (count (l.foldl press s)) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons i l ih => exact fun s h => ih _ (count_press s i h)
  exact key l _ (by decide)

/-- Drill `dev.lin.spaces.span.what-is-reached/row-of-lamps`. Only `3`, exactly `1` and `5`, and all five
can be lit, by the presses that the explanation names. Only `1`, and exactly `2` and `3`, cannot, however
many buttons are pressed and in whatever order. Each button changes exactly two of the lamps
`1, 2, 4, 5`, so the number of lit lamps among these stays even; in the two states out of reach it is
`1`. -/
theorem row_of_lamps :
    (∃ l, after l = lit {3}) ∧
    (¬ ∃ l, after l = lit {1}) ∧
    (∃ l, after l = lit {1, 5}) ∧
    (∃ l, after l = lit {1, 2, 3, 4, 5}) ∧
    (¬ ∃ l, after l = lit {2, 3}) ∧
    (after [0, 1] = lit {3} ∧ after [0, 2, 3] = lit {1, 5} ∧ after [1, 4] = lit {1, 2, 3, 4, 5}) ∧
    (∀ (s : Lamps) (i : Fin 5),
      (Finset.univ.filter fun j : Fin 5 => j ≠ 2 ∧ press s i j ≠ s j).card = 2) ∧
    (∀ l, Even (count (after l))) ∧
    (count (lit {1}) = 1 ∧ count (lit {2, 3}) = 1) := by
  have a : after [0, 1] = lit {3} := by decide
  have b : after [0, 2, 3] = lit {1, 5} := by decide
  have c : after [1, 4] = lit {1, 2, 3, 4, 5} := by decide
  have d : count (lit {1}) = 1 := by decide
  have e : count (lit {2, 3}) = 1 := by decide
  refine ⟨⟨_, a⟩, ?_, ⟨_, b⟩, ⟨_, c⟩, ?_, ⟨a, b, c⟩, changes_two, count_after, d, e⟩
  · rintro ⟨l, h⟩
    have := count_after l
    rw [h, d] at this
    exact absurd this (by decide)
  · rintro ⟨l, h⟩
    have := count_after l
    rw [h, e] at this
    exact absurd this (by decide)

/-- The three vectors `(1, 2, 0)`, `(0, 1, 1)` and `(1, 0, -2)` with rational entries. -/
def three : Set (ℚ × ℚ × ℚ) := {(1, 2, 0), (0, 1, 1), (1, 0, -2)}

/-- The linear map `(x, y, z) ↦ ax + by + cz`. -/
def form (a b c : ℚ) : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ where
  toFun p := a * p.1 + b * p.2.1 + c * p.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- A linear map shows that `v` is not a combination of the vectors of `S`: it is zero on `S` and not
on `v`. -/
def IsWitness {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] K) (S : Set V)
    (v : V) : Prop :=
  (∀ s ∈ S, T s = 0) ∧ T v ≠ 0

/-- What a witness is good for: `v` is not a combination. If a map is not zero on some vector of `S`, then
it takes every value on the combinations, so its values cannot tell `v` from all of them. -/
theorem witness_use {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] K) (S : Set V)
    (v : V) :
    (IsWitness T S v → v ∉ Submodule.span K S) ∧
    ((∃ s ∈ S, T s ≠ 0) → ∀ r : K, ∃ u ∈ Submodule.span K S, T u = r) := by
  constructor
  · rintro ⟨h0, h1⟩ hv
    have : Submodule.span K S ≤ LinearMap.ker T := Submodule.span_le.2 h0
    exact h1 (this hv)
  · rintro ⟨s, hs, h⟩ r
    refine ⟨(r / T s) • s, Submodule.smul_mem _ _ (Submodule.subset_span hs), ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ r h]

/-- Drill `dev.lin.spaces.span.what-is-reached/find-the-witness`. The map `2x - y + z` is zero on the three
vectors, and so on all their combinations, and has the value `2` at `(1, 1, 1)`, so `(1, 1, 1)` is not a
combination. The maps `x + y + z` and `2x - y` are not zero on the first and on the second vector. They
show nothing: each of them has at some combination the same value as at `(1, 1, 1)`. -/
theorem find_the_witness :
    ¬ IsWitness (form 1 1 1) three (1, 1, 1) ∧
    IsWitness (form 2 (-1) 1) three (1, 1, 1) ∧
    ¬ IsWitness (form 2 (-1) 0) three (1, 1, 1) ∧
    ((1, 1, 1) : ℚ × ℚ × ℚ) ∉ Submodule.span ℚ three ∧
    (∀ u ∈ Submodule.span ℚ three, form 2 (-1) 1 u = 0) ∧
    form 2 (-1) 1 (1, 1, 1) = 2 ∧
    form 1 1 1 (1, 2, 0) ≠ 0 ∧ form 2 (-1) 0 (0, 1, 1) ≠ 0 ∧
    (∃ u ∈ Submodule.span ℚ three, form 1 1 1 u = form 1 1 1 (1, 1, 1)) ∧
    (∃ u ∈ Submodule.span ℚ three, form 2 (-1) 0 u = form 2 (-1) 0 (1, 1, 1)) := by
  have m1 : ((1, 2, 0) : ℚ × ℚ × ℚ) ∈ three := by simp [three]
  have m2 : ((0, 1, 1) : ℚ × ℚ × ℚ) ∈ three := by simp [three]
  have n1 : form 1 1 1 (1, 2, 0) ≠ 0 := by norm_num [form]
  have n2 : form 2 (-1) 0 (0, 1, 1) ≠ 0 := by norm_num [form]
  have w : IsWitness (form 2 (-1) 1) three (1, 1, 1) := by
    constructor
    · rintro s (rfl | rfl | rfl) <;> norm_num [form]
    · norm_num [form]
  exact ⟨fun h => n1 (h.1 _ m1), w, fun h => n2 (h.1 _ m2), (witness_use _ _ _).1 w,
    fun u hu => (Submodule.span_le.2 w.1 : _ ≤ LinearMap.ker (form 2 (-1) 1)) hu,
    by norm_num [form], n1, n2, (witness_use _ _ 0).2 ⟨_, m1, n1⟩ _,
    (witness_use _ _ 0).2 ⟨_, m2, n2⟩ _⟩

/-- The span of `(1, 2)` and `(3, 1)` in `K²`. -/
def reached (K : Type*) [Field K] : Submodule K (K × K) := Submodule.span K {(1, 2), (3, 1)}

/-- Over any field the two vectors span everything if and only if `5 ≠ 0`. -/
theorem reached_iff (K : Type*) [Field K] : reached K = ⊤ ↔ (5 : K) ≠ 0 := by
  constructor
  · intro h h5
    have hle : reached K ≤ LinearMap.ker (2 • LinearMap.fst K K K - LinearMap.snd K K K) := by
      refine Submodule.span_le.2 ?_
      rintro s (rfl | rfl)
      · simp
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, nsmul_eq_mul]
        push_cast
        linear_combination h5
    have : ((0, 1) : K × K) ∈ reached K := h ▸ Submodule.mem_top
    have := hle this
    simp at this
  · intro h5
    refine eq_top_iff.2 fun p _ => ?_
    refine Submodule.mem_span_pair.2
      ⟨(3 * p.2 - p.1) / 5, (2 * p.1 - p.2) / 5, ?_⟩
    ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      field_simp
      ring

/-- In a field with `q` elements `q = 0`. -/
theorem card_zero (K : Type*) [Field K] (q : ℕ) (h : Nat.card K = q) (hq : q ≠ 0) : (q : K) = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (h ▸ hq)
  have := Fintype.ofFinite K
  rw [← h, Nat.card_eq_fintype_card]
  exact Nat.cast_card_eq_zero K

/-- There are fields with two, with three and with five elements: the remainders by these primes. -/
theorem fields_exist : ∀ q ∈ ({2, 3, 5} : Finset ℕ), ∃ (K : Type) (_ : Field K), Nat.card K = q := by
  intro q hq
  have : Fact q.Prime := ⟨by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num⟩
  exact ⟨ZMod q, inferInstance, Nat.card_zmod q⟩

/-- Drill `dev.lin.spaces.span.what-is-reached/which-fields`. The vectors `(1, 2)` and `(3, 1)` span all of
`K²` for the rational numbers and for every field with two or with three elements, and not for a field with
five elements. Over any field they do if and only if `5 ≠ 0`; three times the first minus the second is
`(0, 5)`, and from `(0, 1)` one gets `(1, 0)`. In a field with five elements `5 = 0` and
`(3, 1) = 3 · (1, 2)`; the second vector adds nothing, and five of the twenty-five vectors are reached. -/
theorem which_fields :
    reached ℚ = ⊤ ∧
    (∀ (K : Type*) [Field K], Nat.card K = 2 → reached K = ⊤) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 3 → reached K = ⊤) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 5 → reached K ≠ ⊤) ∧
    (∀ (K : Type*) [Field K], (reached K = ⊤ ↔ (5 : K) ≠ 0) ∧
      (3 : K) • ((1, 2) : K × K) - (3, 1) = (0, 5) ∧
      ((1, 2) : K × K) - (2 : K) • (0, 1) = (1, 0)) ∧
    (∀ (K : Type*) [Field K], Nat.card K = 5 →
      (5 : K) = 0 ∧ ((3, 1) : K × K) = (3 : K) • (1, 2) ∧
        reached K = Submodule.span K {(1, 2)} ∧ Nat.card (reached K) = 5 ∧
        Nat.card (K × K) = 25) := by
  refine ⟨(reached_iff ℚ).2 (by norm_num), fun K _ h => (reached_iff K).2 fun h5 => ?_,
    fun K _ h => (reached_iff K).2 fun h5 => ?_, fun K _ h e => ?_, fun K _ => ⟨reached_iff K, ?_, ?_⟩,
    fun K _ h => ?_⟩
  · have h2 := card_zero K 2 h (by norm_num)
    push_cast at h2
    exact one_ne_zero (α := K) (by linear_combination h5 - 2 * h2)
  · have h3 := card_zero K 3 h (by norm_num)
    push_cast at h3
    exact one_ne_zero (α := K) (by linear_combination 2 * h3 - h5)
  · have h5 := card_zero K 5 h (by norm_num)
    push_cast at h5
    exact (reached_iff K).1 e h5
  · ext <;> simp
    ring
  · ext <;> simp
  · have h5 := card_zero K 5 h (by norm_num)
    push_cast at h5
    have hm : ((3, 1) : K × K) = (3 : K) • (1, 2) := by
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul]
        linear_combination -h5
    have hs : reached K = Submodule.span K {(1, 2)} := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by simp))
      rintro s (rfl | rfl)
      · exact Submodule.mem_span_singleton_self _
      · rw [hm]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    refine ⟨h5, hm, hs, ?_, by rw [Nat.card_prod, h]⟩
    have hne : ((1, 2) : K × K) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
    rw [hs, ← h]
    exact (Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton K _ _ hne).toEquiv).symm

/-! ### Without a single sum -/

/-- Drill `dev.lin.spaces.span.what-is-reached/rules-for-spans`. In every vector space over the rational
numbers the first two claims hold for all sets `S` and `T`. The other two are false in every such space
that has a vector `v ≠ 0`: the sets `{v}` and `{2v}` have the same span and nothing in common, and the span
of what they have in common is `{0}`; and from `{v, 2v}`, which has two elements, one may leave out either
vector without changing the span. -/
theorem rules_for_spans (V : Type*) [AddCommGroup V] [Module ℚ V] :
    (∀ S T : Set V, S ⊆ Submodule.span ℚ T → T ⊆ Submodule.span ℚ S →
      Submodule.span ℚ S = Submodule.span ℚ T) ∧
    (∀ S T : Set V, Submodule.span ℚ S ≤ Submodule.span ℚ T → S ⊆ Submodule.span ℚ T) ∧
    (Nontrivial V →
      ¬ ∀ S T : Set V, Submodule.span ℚ (S ∩ T) = Submodule.span ℚ S ⊓ Submodule.span ℚ T) ∧
    (Nontrivial V →
      ¬ ∀ S : Set V, ∀ v ∈ S, Submodule.span ℚ (S \ {v}) < Submodule.span ℚ S) ∧
    (∀ v : V, v ≠ 0 →
      Submodule.span ℚ {v} = Submodule.span ℚ {(2 : ℚ) • v} ∧
      ({v} : Set V) ∩ {(2 : ℚ) • v} = ∅ ∧
      Submodule.span ℚ (({v} : Set V) ∩ {(2 : ℚ) • v}) = ⊥ ∧
      Submodule.span ℚ {v} ≠ ⊥ ∧
      Submodule.span ℚ (({v, (2 : ℚ) • v} : Set V) \ {v}) = Submodule.span ℚ {v, (2 : ℚ) • v} ∧
      Submodule.span ℚ (({v, (2 : ℚ) • v} : Set V) \ {(2 : ℚ) • v}) =
        Submodule.span ℚ {v, (2 : ℚ) • v}) := by
  have key : ∀ v : V, v ≠ 0 →
      Submodule.span ℚ {v} = Submodule.span ℚ {(2 : ℚ) • v} ∧
      ({v} : Set V) ∩ {(2 : ℚ) • v} = ∅ ∧
      Submodule.span ℚ (({v} : Set V) ∩ {(2 : ℚ) • v}) = ⊥ ∧
      Submodule.span ℚ {v} ≠ ⊥ ∧
      Submodule.span ℚ (({v, (2 : ℚ) • v} : Set V) \ {v}) = Submodule.span ℚ {v, (2 : ℚ) • v} ∧
      Submodule.span ℚ (({v, (2 : ℚ) • v} : Set V) \ {(2 : ℚ) • v}) =
        Submodule.span ℚ {v, (2 : ℚ) • v} := by
    intro v hv
    have ne : v ≠ (2 : ℚ) • v := by
      intro h
      rw [two_smul] at h
      exact hv (by simpa using h)
    have line : Submodule.span ℚ {v} = Submodule.span ℚ {(2 : ℚ) • v} :=
      (Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℚ) two_ne_zero) v).symm
    have empty : ({v} : Set V) ∩ {(2 : ℚ) • v} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h⟩
      exact ne h
    have both : Submodule.span ℚ {v, (2 : ℚ) • v} = Submodule.span ℚ {v} := by
      rw [Submodule.span_insert, ← line, sup_idem]
    have d1 : ({v, (2 : ℚ) • v} : Set V) \ {v} = {(2 : ℚ) • v} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, ne.symm⟩
    have d2 : ({v, (2 : ℚ) • v} : Set V) \ {(2 : ℚ) • v} = {v} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · rintro rfl
        exact ⟨Or.inl rfl, ne⟩
    refine ⟨line, empty, by rw [empty, Submodule.span_empty], ?_, by rw [d1, both, line],
      by rw [d2, both]⟩
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact hv
  refine ⟨fun S T h k => le_antisymm (Submodule.span_le.2 h) (Submodule.span_le.2 k),
    fun S T h => Submodule.subset_span.trans h, fun _ h => ?_, fun _ h => ?_, key⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨line, -, bot, nbot, -⟩ := key v hv
    have := h {v} {(2 : ℚ) • v}
    rw [bot, ← line, inf_idem] at this
    exact nbot this.symm
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨-, -, -, -, same, -⟩ := key v hv
    exact (h {v, (2 : ℚ) • v} v (by simp)).ne same

/-! ### One way or several -/

/-- The ways to write `v` as `u + w` with `u` in `U` and `w` in `W`. -/
def Ways {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V) (v : V) : Type _ :=
  {p : V × V // p.1 ∈ U ∧ p.2 ∈ W ∧ p.1 + p.2 = v}

/-- From one way one gets every other exactly once, by moving a vector `d` of `U ∩ W` across:
`v = (u + d) + (w - d)`. -/
def move {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V) (v : V)
    (p : Ways U W v) : (U ⊓ W : Submodule K V) ≃ Ways U W v where
  toFun d := ⟨(p.1.1 + d, p.1.2 - d), U.add_mem p.2.1 d.2.1, W.sub_mem p.2.2.1 d.2.2, by
    refine Eq.trans ?_ p.2.2.2
    change p.1.1 + d + (p.1.2 - d) = p.1.1 + p.1.2
    abel⟩
  invFun q := ⟨q.1.1 - p.1.1, U.sub_mem q.2.1 p.2.1, by
    have e : q.1.1 - p.1.1 = p.1.2 - q.1.2 := by
      rw [sub_eq_sub_iff_add_eq_add, q.2.2.2, add_comm p.1.2, p.2.2.2]
    rw [e]
    exact W.sub_mem p.2.2.1 q.2.2.1⟩
  left_inv d := by simp
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · have h := q.2.2.2.trans p.2.2.2.symm
      change p.1.2 - (q.1.1 - p.1.1) = q.1.2
      rw [sub_sub_eq_add_sub, add_comm p.1.2, ← h, add_sub_cancel_left]

/-- The set of all `(x, y, 0)` in `K³`. -/
def flatU (K : Type*) [Field K] : Submodule K (K × K × K) where
  carrier := {p | ∃ x y : K, p = (x, y, 0)}
  zero_mem' := ⟨0, 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by simp⟩
  smul_mem' := by
    rintro r _ ⟨x, y, rfl⟩
    exact ⟨r * x, r * y, by simp⟩

/-- The set of all `(0, y, z)` in `K³`. -/
def flatW (K : Type*) [Field K] : Submodule K (K × K × K) where
  carrier := {p | ∃ y z : K, p = (0, y, z)}
  zero_mem' := ⟨0, 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by simp⟩
  smul_mem' := by
    rintro r _ ⟨x, y, rfl⟩
    exact ⟨r * x, r * y, by simp⟩

/-- The common vectors are the `(0, y, 0)`. -/
theorem mem_common (K : Type*) [Field K] (p : K × K × K) :
    p ∈ flatU K ⊓ flatW K ↔ ∃ y : K, p = (0, y, 0) := by
  constructor
  · rintro ⟨⟨x, y, rfl⟩, ⟨y', z, h⟩⟩
    have : x = 0 := congrArg Prod.fst h
    exact ⟨y, by rw [this]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨0, y, rfl⟩, ⟨y, 0, rfl⟩⟩

/-- There are as many common vectors as elements of `K`. -/
theorem card_common (K : Type*) [Field K] :
    Nat.card (flatU K ⊓ flatW K : Submodule K (K × K × K)) = Nat.card K := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun y : K => (⟨(0, y, 0), (mem_common K _).2 ⟨y, rfl⟩⟩ :
      (flatU K ⊓ flatW K : Submodule K (K × K × K)))) ⟨?_, ?_⟩)).symm
  · intro y y' h
    simpa using h
  · rintro ⟨p, hp⟩
    obtain ⟨y, rfl⟩ := (mem_common K p).1 hp
    exact ⟨y, rfl⟩

/-- The parts of `(a, b, c)` are `(a, y, 0)` and `(0, b - y, c)`. -/
theorem parts (K : Type*) [Field K] (a b c : K) (u w : K × K × K) :
    (u ∈ flatU K ∧ w ∈ flatW K ∧ u + w = (a, b, c)) ↔
      ∃ y : K, u = (a, y, 0) ∧ w = (0, b - y, c) := by
  constructor
  · rintro ⟨⟨x, y, rfl⟩, ⟨y', z, rfl⟩, h⟩
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨y, rfl, by simp⟩
  · rintro ⟨y, rfl, rfl⟩
    exact ⟨⟨a, y, rfl⟩, ⟨b - y, c, rfl⟩, by simp⟩

/-- Every vector of `K³` can be written in as many ways as `K` has elements. -/
theorem number (K : Type*) [Field K] (a b c : K) :
    Nat.card (Ways (flatU K) (flatW K) (a, b, c)) = Nat.card K := by
  rw [← card_common K]
  exact (Nat.card_congr (move _ _ _
    ⟨((a, 0, 0), (0, b - 0, c)), (parts K a b c _ _).2 ⟨0, rfl, rfl⟩⟩)).symm

/-- Drill `dev.lin.spaces.span.what-is-reached/how-many-ways`. For every field `K` with three elements
there are `3` ways for `(1, 1, 1)` and `3` ways for `(0, 0, 0)`. The common vectors are the `(0, y, 0)`,
and there are three of them. The parts of `(1, 1, 1)` are `(1, y, 0)` and `(0, 1 - y, 1)`, and those of `0`
are `(0, y, 0)` and `(0, -y, 0)`. For any two subspaces of any vector space, every vector of `U + W` can be
written in as many ways as `U ∩ W` has elements, and from one way one gets every other by moving a common
vector across. -/
theorem how_many_ways :
    (∀ (K : Type*) [Field K], Nat.card K = 3 →
      Nat.card (Ways (flatU K) (flatW K) (1, 1, 1)) = 3 ∧
      Nat.card (Ways (flatU K) (flatW K) (0, 0, 0)) = 3 ∧
      Nat.card (flatU K ⊓ flatW K : Submodule K (K × K × K)) = 3) ∧
    (∀ (K : Type*) [Field K],
      (∀ p, p ∈ flatU K ⊓ flatW K ↔ ∃ y : K, p = (0, y, 0)) ∧
      (∀ u w : K × K × K, (u ∈ flatU K ∧ w ∈ flatW K ∧ u + w = (1, 1, 1)) ↔
        ∃ y : K, u = (1, y, 0) ∧ w = (0, 1 - y, 1)) ∧
      (∀ u w : K × K × K, (u ∈ flatU K ∧ w ∈ flatW K ∧ u + w = (0, 0, 0)) ↔
        ∃ y : K, u = (0, y, 0) ∧ w = (0, -y, 0))) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      (∀ v ∈ U ⊔ W, Nat.card (Ways U W v) = Nat.card (U ⊓ W : Submodule K V)) ∧
      (∀ u ∈ U, ∀ w ∈ W, ∀ u' ∈ U, ∀ w' ∈ W, u + w = u' + w' →
        ∃! d, d ∈ U ⊓ W ∧ u' = u + d ∧ w' = w - d)) := by
  refine ⟨fun K _ h => ⟨by rw [number, h], by rw [number, h], by rw [card_common, h]⟩,
    fun K _ => ⟨mem_common K, parts K 1 1 1, fun u w => ?_⟩, fun K V _ _ _ U W => ⟨?_, ?_⟩⟩
  · simpa using parts K 0 0 0 u w
  · intro v hv
    obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.1 hv
    exact (Nat.card_congr (move U W v ⟨(u, w), hu, hw, h⟩)).symm
  · intro u hu w hw u' hu' w' hw' h
    have e : u' - u = w - w' := by
      rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
    refine ⟨u' - u, ⟨⟨U.sub_mem hu' hu, ?_⟩, by abel, by rw [e]; abel⟩, ?_⟩
    · rw [e]
      exact W.sub_mem hw hw'
    · rintro d ⟨-, rfl, -⟩
      abel

/-- Every vector `u + w + x`, with `u` in `U`, `w` in `W` and `x` in `X`, can be written so in only one
way. -/
def OnlyOneWay {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W X : Submodule K V) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, ∀ x ∈ X, ∀ u' ∈ U, ∀ w' ∈ W, ∀ x' ∈ X,
    u + w + x = u' + w' + x' → u = u' ∧ w = w' ∧ x = x'

/-- The line of the multiples of `v`. -/
abbrev line {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : V) : Submodule K V :=
  Submodule.span K {v}

/-- Over every field any two of the lines of `(1, 0)`, `(0, 1)` and `(1, 1)` have only `0` in common. -/
theorem lines_meet (K : Type*) [Field K] :
    line ((1, 0) : K × K) ⊓ line (0, 1) = (⊥ : Submodule K (K × K)) ∧
    line ((1, 0) : K × K) ⊓ line (1, 1) = (⊥ : Submodule K (K × K)) ∧
    line ((0, 1) : K × K) ⊓ line (1, 1) = (⊥ : Submodule K (K × K)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine (Submodule.eq_bot_iff _).2 ?_
    rintro p ⟨h, k⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 k
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have : a = 0 := by
      first | exact e1.symm | exact e1.symm.trans e2 | exact e2.symm.trans e1
    simp [this]

/-- Drill `dev.lin.spaces.span.what-is-reached/three-lines`. The answer is no, over every field: any two of
the lines of `(1, 0)`, `(0, 1)` and `(1, 1)` in the plane have only `0` in common, and
`(1, 0) + (0, 1) + (0, 0) = (0, 0) + (0, 0) + (1, 1)`. Any three different lines through `0` in a plane
do it as well. The writing is unique if and only if each of the three subspaces has only `0` in common with
the sum of the other two. -/
theorem three_lines :
    (∀ (K : Type*) [Field K], ∃ U W X : Submodule K (K × K),
      U = line (1, 0) ∧ W = line (0, 1) ∧ X = line (1, 1) ∧
      U ⊓ W = ⊥ ∧ U ⊓ X = ⊥ ∧ W ⊓ X = ⊥ ∧ ¬ OnlyOneWay U W X) ∧
    (∀ (K : Type*) [Field K],
      ((1, 0) : K × K) + (0, 1) + (0, 0) = (0, 0) + (0, 0) + (1, 1) ∧ ((1, 0) : K × K) ≠ (0, 0)) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W X : Submodule K V),
      Module.finrank K V = 2 → Module.finrank K U = 1 → Module.finrank K W = 1 →
      Module.finrank K X = 1 → U ≠ W → U ≠ X → W ≠ X →
      U ⊓ W = ⊥ ∧ U ⊓ X = ⊥ ∧ W ⊓ X = ⊥ ∧ ¬ OnlyOneWay U W X) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W X : Submodule K V),
      OnlyOneWay U W X ↔ U ⊓ (W ⊔ X) = ⊥ ∧ W ⊓ (U ⊔ X) = ⊥ ∧ X ⊓ (U ⊔ W) = ⊥) := by
  refine ⟨fun K _ => ?_, fun K _ => ⟨by simp, by simp⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := lines_meet K
    refine ⟨_, _, _, rfl, rfl, rfl, h1, h2, h3, fun h => ?_⟩
    have := h (1, 0) (Submodule.mem_span_singleton_self _) (0, 1) (Submodule.mem_span_singleton_self _)
      0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      (1, 1) (Submodule.mem_span_singleton_self _) (by simp)
    simpa using this.1
  · intro K V _ _ _ U W X hV hU hW hX hUW hUX hWX
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    have meet : ∀ A B : Submodule K V, Module.finrank K A = 1 → Module.finrank K B = 1 → A ≠ B →
        A ⊓ B = ⊥ := by
      intro A B hA hB hAB
      by_contra hne
      have pos : 0 < Module.finrank K (A ⊓ B : Submodule K V) := by
        rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
        exact hne
      have eA := Submodule.eq_of_le_of_finrank_le (inf_le_left : A ⊓ B ≤ A) (by omega)
      have eB := Submodule.eq_of_le_of_finrank_le (inf_le_right : A ⊓ B ≤ B) (by omega)
      exact hAB (eA.symm.trans eB)
    refine ⟨meet U W hU hW hUW, meet U X hU hX hUX, meet W X hW hX hWX, fun h => ?_⟩
    have top : W ⊔ X = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have := Submodule.finrank_sup_add_finrank_inf_eq W X
      rw [meet W X hW hX hWX, finrank_bot] at this
      omega
    obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 (by
      rintro rfl
      simp at hU)
    obtain ⟨w, hw, x, hx, e⟩ := Submodule.mem_sup.1 (top ▸ Submodule.mem_top : u ∈ W ⊔ X)
    exact hu0 (h u hu 0 W.zero_mem 0 X.zero_mem 0 U.zero_mem w hw x hx (by simp [e])).1
  · intro K V _ _ _ U W X
    constructor
    · intro h
      refine ⟨(Submodule.eq_bot_iff _).2 ?_, (Submodule.eq_bot_iff _).2 ?_,
        (Submodule.eq_bot_iff _).2 ?_⟩
      · rintro v ⟨hv, k⟩
        obtain ⟨w, hw, x, hx, e⟩ := Submodule.mem_sup.1 k
        exact (h v hv 0 W.zero_mem 0 X.zero_mem 0 U.zero_mem w hw x hx (by simp [e])).1
      · rintro v ⟨hv, k⟩
        obtain ⟨u, hu, x, hx, e⟩ := Submodule.mem_sup.1 k
        exact (h 0 U.zero_mem v hv 0 X.zero_mem u hu 0 W.zero_mem x hx (by simp [e])).2.1
      · rintro v ⟨hv, k⟩
        obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 k
        exact (h 0 U.zero_mem 0 W.zero_mem v hv u hu w hw 0 X.zero_mem (by simp [e])).2.2
    · rintro ⟨h1, h2, h3⟩ u hu w hw x hx u' hu' w' hw' x' hx' e
      have v : u = u' + w' + x' - x - w := by rw [← e]; abel
      have a : u - u' = 0 := (Submodule.eq_bot_iff _).1 h1 _ ⟨U.sub_mem hu hu', Submodule.mem_sup.2
        ⟨w' - w, W.sub_mem hw' hw, x' - x, X.sub_mem hx' hx, by rw [v]; abel⟩⟩
      have b : w - w' = 0 := (Submodule.eq_bot_iff _).1 h2 _ ⟨W.sub_mem hw hw', Submodule.mem_sup.2
        ⟨u' - u, U.sub_mem hu' hu, x' - x, X.sub_mem hx' hx, by rw [v]; abel⟩⟩
      have c : x - x' = 0 := (Submodule.eq_bot_iff _).1 h3 _ ⟨X.sub_mem hx hx', Submodule.mem_sup.2
        ⟨u' - u, U.sub_mem hu' hu, w' - w, W.sub_mem hw' hw, by rw [v]; abel⟩⟩
      exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b, sub_eq_zero.1 c⟩

/-! ### Where does it break? -/

/-- Drill `dev.lin.spaces.span.what-is-reached/meet-and-sum`. The first line holds for all subspaces `U`,
`W` and `X` of every vector space. The second does not follow from it: over every field, for the lines of
`(1, 1)`, `(1, 0)` and `(0, 1)`, the vector `(1, 1) = (1, 0) + (0, 1)` lies in `U`, and neither part does.
These lines also refute the claim. The third line follows from the first two, and the last from the third.
If `W` is contained in `U`, then `w` and `x` lie in `U`, and the claim is true. -/
theorem meet_and_sum :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W X : Submodule K V),
      (∀ v, v ∈ U → v ∈ W ⊔ X → ∃ w ∈ W, ∃ x ∈ X, v = w + x ∧ w + x ∈ U) ∧
      (∀ w ∈ W, ∀ x ∈ X, w ∈ U ∧ x ∈ U → w ∈ U ⊓ W ∧ x ∈ U ⊓ X) ∧
      (∀ w x, w ∈ U ⊓ W ∧ x ∈ U ⊓ X → w + x ∈ (U ⊓ W) ⊔ (U ⊓ X)) ∧
      (W ≤ U → (∀ w ∈ W, ∀ x ∈ X, w + x ∈ U → w ∈ U ∧ x ∈ U ∧ x = (w + x) - w) ∧
        ∀ v, v ∈ U → v ∈ W ⊔ X → v ∈ (U ⊓ W) ⊔ (U ⊓ X))) ∧
    (∀ (K : Type*) [Field K], ∃ U W X : Submodule K (K × K),
      U = line (1, 1) ∧ W = line (1, 0) ∧ X = line (0, 1) ∧
      (∃ w ∈ W, ∃ x ∈ X, w = (1, 0) ∧ x = (0, 1) ∧ w + x = (1, 1) ∧ w + x ∈ U ∧ w ∉ U ∧ x ∉ U) ∧
      ¬ ∀ v, v ∈ U → v ∈ W ⊔ X → v ∈ (U ⊓ W) ⊔ (U ⊓ X)) := by
  refine ⟨fun K V _ _ _ U W X => ⟨?_, fun w hw x hx h => ⟨⟨h.1, hw⟩, h.2, hx⟩,
    fun w x h => Submodule.add_mem_sup h.1 h.2, fun hWU => ?_⟩, fun K _ => ?_⟩
  · intro v hv h
    obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨w, hw, x, hx, rfl, hv⟩
  · have parts : ∀ w ∈ W, ∀ x ∈ X, w + x ∈ U → w ∈ U ∧ x ∈ U ∧ x = (w + x) - w := by
      intro w hw x _ h
      have e : x = (w + x) - w := by abel
      exact ⟨hWU hw, e ▸ U.sub_mem h (hWU hw), e⟩
    refine ⟨parts, fun v hv h => ?_⟩
    obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨hw', hx', -⟩ := parts w hw x hx hv
    exact Submodule.add_mem_sup ⟨hw', hw⟩ ⟨hx', hx⟩
  · obtain ⟨-, h2, h3⟩ := lines_meet K
    have s : ((1, 0) : K × K) + (0, 1) = (1, 1) := by simp
    have mU : ((1, 1) : K × K) ∈ (line (1, 1) : Submodule K (K × K)) :=
      Submodule.mem_span_singleton_self _
    have mW : ((1, 0) : K × K) ∈ (line (1, 0) : Submodule K (K × K)) :=
      Submodule.mem_span_singleton_self _
    have mX : ((0, 1) : K × K) ∈ (line (0, 1) : Submodule K (K × K)) :=
      Submodule.mem_span_singleton_self _
    refine ⟨_, _, _, rfl, rfl, rfl, ⟨_, mW, _, mX, rfl, rfl, s, s ▸ mU, fun h => ?_, fun h => ?_⟩,
      fun h => ?_⟩
    · have := (Submodule.eq_bot_iff _).1 h2 _ ⟨mW, h⟩
      simp at this
    · have := (Submodule.eq_bot_iff _).1 h3 _ ⟨mX, h⟩
      simp at this
    · have := h (1, 1) mU (s ▸ Submodule.add_mem_sup mW mX)
      rw [inf_comm, h2, inf_comm, h3, sup_idem, Submodule.mem_bot] at this
      simp at this

end Arche.Drills.Items.WhatIsReached
