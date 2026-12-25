import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.cauchy.rotating-tuples`. The points
`1, 2, 3, …` of a drill are `0, 1, 2, …` here, and permutations are composed from right to left. -/

set_option autoImplicit false

namespace Arche.Drills.Items.RotatingTuples

/-! ### Partners -/

/-- An element is its own inverse exactly when it is `e` or has order `2`. -/
theorem own_inverse_iff {G : Type*} [Group G] (a : G) : a = a⁻¹ ↔ a = 1 ∨ orderOf a = 2 := by
  rw [eq_inv_iff_mul_eq_one, ← sq]
  constructor
  · intro h
    by_cases h1 : a = 1
    · exact Or.inl h1
    · exact Or.inr (orderOf_eq_prime h h1)
  · rintro (rfl | h)
    · simp
    · rw [← h, pow_orderOf_eq_one]

/-- The number of solutions of `x ^ p = e` is one more than the number of elements of order `p`. -/
theorem card_solutions {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime] :
    Nat.card {x : G // x ^ p = 1} = Nat.card {x : G // orderOf x = p} + 1 := by
  have e : {x : G | x ^ p = 1} = insert 1 {x : G | orderOf x = p} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro h
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (orderOf_eq_prime h h1)
    · rintro (rfl | h)
      · simp
      · rw [← h, pow_orderOf_eq_one]
  have h1 : (1 : G) ∉ {x : G | orderOf x = p} := fun h => by
    have h : orderOf (1 : G) = p := h
    rw [orderOf_one] at h
    exact hp.out.one_lt.ne h
  have := Set.ncard_insert_of_notMem h1 (Set.toFinite _)
  rw [← e] at this
  exact this

/-- The elements that are not their own inverses go off in pairs. -/
theorem even_not_own (G : Type*) [Group G] [Finite G] : Even (Nat.card {a : G // a ≠ a⁻¹}) := by
  classical
  let _ := Fintype.ofFinite G
  let f : {a : G // a ≠ a⁻¹} → {a : G // a ≠ a⁻¹} :=
    fun a => ⟨a.1⁻¹, fun h => a.2 (by simpa using h.symm)⟩
  have hf : Function.Involutive f := fun a => Subtype.ext (inv_inv a.1)
  have h0 : IsEmpty (Function.fixedPoints f) := ⟨fun a => a.1.2 (congrArg Subtype.val a.2).symm⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1)
    (funext fun a => hf a)
  rw [Fintype.card_eq_zero (α := Function.fixedPoints f)] at h
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  exact h

/-- The elements with `a = a⁻¹` are `e` and the elements of order `2`. -/
theorem card_own (G : Type*) [Group G] [Finite G] :
    Nat.card {a : G // a = a⁻¹} = Nat.card {a : G // orderOf a = 2} + 1 := by
  rw [← card_solutions 2]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by rw [eq_inv_iff_mul_eq_one, sq])

/-- In a group of even order the number of elements with `a = a⁻¹` is even. -/
theorem even_own (G : Type*) [Group G] [Finite G] (h : Even (Nat.card G)) :
    Even (Nat.card {a : G // a = a⁻¹}) := by
  classical
  have split : Nat.card {a : G // a = a⁻¹} + Nat.card {a : G // a ≠ a⁻¹} = Nat.card G := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun a : G => a = a⁻¹)
  rw [← split] at h
  exact (Nat.even_add.1 h).2 (even_not_own G)

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/odd-or-even`. In every finite group with an even
number of elements the number of elements of order `2` is odd. The elements that are not their own
inverses are even in number (in every finite group); in a group of even order so are those with
`a = a⁻¹`; and these are `e` and the elements of order `2`, one more than the latter. -/
theorem odd_or_even :
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → Odd (Nat.card {a : G // orderOf a = 2})) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card {a : G // a ≠ a⁻¹})) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → Even (Nat.card {a : G // a = a⁻¹})) ∧
    (∀ (G : Type*) [Group G] (a : G), a = a⁻¹ ↔ a = 1 ∨ orderOf a = 2) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      Nat.card {a : G // a = a⁻¹} = Nat.card {a : G // orderOf a = 2} + 1) := by
  refine ⟨fun G _ _ h => ?_, even_not_own, even_own, fun G _ a => own_inverse_iff a, card_own⟩
  have := even_own G h
  rw [card_own G, Nat.even_add_one] at this
  exact Nat.not_even_iff_odd.1 this

/-! ### What may be moved? -/

/-- With `a = e` and `d = (bc)⁻¹` the products `acbd` and `dcba` are not `e` if `bc ≠ cb`. -/
theorem refuted (G : Type*) [Group G] (b c : G) (h : b * c ≠ c * b) :
    1 * b * c * (b * c)⁻¹ = 1 ∧
    1 * c * b * (b * c)⁻¹ = c * b * (b * c)⁻¹ ∧ c * b * (b * c)⁻¹ ≠ 1 ∧
    (b * c)⁻¹ * c * b * 1 = c⁻¹ * b⁻¹ * c * b ∧ c⁻¹ * b⁻¹ * c * b ≠ 1 := by
  refine ⟨by group, by group, fun e => h (mul_inv_eq_one.1 e).symm, by group, fun e => h ?_⟩
  have : (b * c)⁻¹ * (c * b) = 1 := by rw [← e]; group
  exact inv_mul_eq_one.1 this

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/what-may-move`. In every group, from `abcd = e`
follow `bcda = e`, `cdab = e` and `d⁻¹c⁻¹b⁻¹a⁻¹ = e` (options 0, 2 and 4), and `bcd = a⁻¹`. The
equalities `acbd = e` and `dcba = e` (options 1 and 3) do not follow. In every group they both fail for
`a = e`, any `b` and `c` that do not commute, and `d = (bc)⁻¹`; and there are such `b` and `c` in
`S₃`. -/
theorem what_may_move :
    (∀ (G : Type*) [Group G] (a b c d : G), a * b * c * d = 1 →
      b * c * d = a⁻¹ ∧ b * c * d * a = 1 ∧ c * d * a * b = 1 ∧ d⁻¹ * c⁻¹ * b⁻¹ * a⁻¹ = 1) ∧
    (¬ ∀ (G : Type) [Group G] (a b c d : G), a * b * c * d = 1 → a * c * b * d = 1) ∧
    (¬ ∀ (G : Type) [Group G] (a b c d : G), a * b * c * d = 1 → d * c * b * a = 1) ∧
    (∀ (G : Type*) [Group G] (b c : G), b * c ≠ c * b →
      1 * b * c * (b * c)⁻¹ = 1 ∧
      1 * c * b * (b * c)⁻¹ = c * b * (b * c)⁻¹ ∧ c * b * (b * c)⁻¹ ≠ 1 ∧
      (b * c)⁻¹ * c * b * 1 = c⁻¹ * b⁻¹ * c * b ∧ c⁻¹ * b⁻¹ * c * b ≠ 1) ∧
    (∃ b c : Equiv.Perm (Fin 3), b * c ≠ c * b) := by
  have ex : ∃ b c : Equiv.Perm (Fin 3), b * c ≠ c * b :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  obtain ⟨b, c, h⟩ := ex
  obtain ⟨h1, h2, h3, h4, h5⟩ := refuted _ b c h
  refine ⟨fun G _ a b c d h => ?_, fun H => h3 (h2.symm.trans (H _ 1 b c _ h1)),
    fun H => h5 (h4.symm.trans (H _ 1 b c _ h1)), refuted, ⟨b, c, h⟩⟩
  have e : b * c * d = a⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, mul_eq_one_comm]
    simpa only [mul_assoc] using h
  refine ⟨e, by rw [e, inv_mul_cancel], ?_, ?_⟩
  · have : c * d = b⁻¹ * a⁻¹ := by rw [← e]; group
    rw [this]; group
  · have : d⁻¹ * c⁻¹ * b⁻¹ * a⁻¹ = (a * b * c * d)⁻¹ := by group
    rw [this, h, inv_one]

/-! ### Count the rings -/

/-- The `5`-tuples of elements of `G` with product `e`. -/
def Ring5 (G : Type*) [Group G] : Type _ := {t : Fin 5 → G // t 0 * t 1 * t 2 * t 3 * t 4 = 1}

/-- Turning by one place: the first entry goes to the end. -/
def turn {G : Type*} [Group G] (t : Ring5 G) : Ring5 G :=
  ⟨![t.1 1, t.1 2, t.1 3, t.1 4, t.1 0], by
    have h := t.2
    have e : t.1 1 * t.1 2 * t.1 3 * t.1 4 = (t.1 0)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_eq_one_comm]
      simpa only [mul_assoc] using h
    change t.1 1 * t.1 2 * t.1 3 * t.1 4 * t.1 0 = 1
    rw [e, inv_mul_cancel]⟩

/-- The family of `t`: everything that one gets from `t` by turning again and again. -/
def family {G : Type*} [Group G] (t : Ring5 G) : Set (Ring5 G) := {s | ∃ k : ℕ, s = turn^[k] t}

/-- The families of the tuples that change when they are turned. -/
def Families (G : Type*) [Group G] : Type _ :=
  {F : Set (Ring5 G) // ∃ t : Ring5 G, turn t ≠ t ∧ F = family t}

theorem turn_five {G : Type*} [Group G] (t : Ring5 G) : turn^[5] t = t := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem turn_injective {G : Type*} [Group G] : Function.Injective (turn (G := G)) := by
  intro s t h
  have e : turn^[4] (turn s) = turn^[4] (turn t) := by rw [h]
  exact (turn_five s).symm.trans (e.trans (turn_five t))

/-- The first four entries are free, and the last is determined. -/
def freeEntries (G : Type*) [Group G] : Ring5 G ≃ (Fin 4 → G) where
  toFun t := ![t.1 0, t.1 1, t.1 2, t.1 3]
  invFun u := ⟨![u 0, u 1, u 2, u 3, (u 0 * u 1 * u 2 * u 3)⁻¹], mul_inv_cancel _⟩
  left_inv t := by
    apply Subtype.ext
    have h : t.1 4 = (t.1 0 * t.1 1 * t.1 2 * t.1 3)⁻¹ := eq_inv_of_mul_eq_one_right t.2
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h.symm
  right_inv u := by funext i; fin_cases i <;> rfl

instance {G : Type*} [Group G] [Finite G] : Finite (Ring5 G) := Finite.of_equiv _ (freeEntries G).symm

/-- A tuple does not change exactly when all its entries are the same `a`, and then `a ^ 5 = e`. -/
theorem fixed_iff {G : Type*} [Group G] (t : Ring5 G) :
    turn t = t ↔ ∃ a : G, a ^ 5 = 1 ∧ t.1 = fun _ => a := by
  constructor
  · intro h
    have h' : ∀ i, (turn t).1 i = t.1 i := fun i => by rw [h]
    have h0 : t.1 1 = t.1 0 := h' 0
    have h1 : t.1 2 = t.1 1 := h' 1
    have h2 : t.1 3 = t.1 2 := h' 2
    have h3 : t.1 4 = t.1 3 := h' 3
    have hp := t.2
    rw [h3, h2, h1, h0] at hp
    refine ⟨t.1 0, by simpa only [pow_succ, pow_zero, one_mul] using hp, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h0
    · exact h1.trans h0
    · exact h2.trans (h1.trans h0)
    · exact h3.trans (h2.trans (h1.trans h0))
  · rintro ⟨a, -, h⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [turn, h]

/-- The tuples that do not change correspond to the solutions of `a ^ 5 = e`. -/
theorem card_fixed (G : Type*) [Group G] :
    Nat.card {t : Ring5 G // turn t = t} = Nat.card {a : G // a ^ 5 = 1} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun a : {a : G // a ^ 5 = 1} =>
    (⟨⟨fun _ => a.1, by simpa only [pow_succ, pow_zero, one_mul] using a.2⟩, (fixed_iff _).2 ⟨a.1, a.2, rfl⟩⟩ :
      {t : Ring5 G // turn t = t})) ⟨fun a b h => ?_, fun t => ?_⟩)).symm
  · exact Subtype.ext (congrFun (congrArg (fun t => t.1.1) h) 0)
  · obtain ⟨a, ha, h⟩ := (fixed_iff t.1).1 t.2
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext h.symm)⟩

theorem mem_family_self {G : Type*} [Group G] (t : Ring5 G) : t ∈ family t := ⟨0, rfl⟩

theorem iterate_mod {G : Type*} [Group G] (t : Ring5 G) (k : ℕ) : turn^[k % 5] t = turn^[k] t :=
  Function.IsPeriodicPt.iterate_mod_apply (turn_five t) k

theorem family_eq {G : Type*} [Group G] {s t : Ring5 G} (h : s ∈ family t) : family s = family t := by
  obtain ⟨k, rfl⟩ := h
  ext u
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, (Function.iterate_add_apply _ _ _ _).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m + 4 * k, ?_⟩
    have e : m % 5 = (m + 4 * k + k) % 5 := by omega
    rw [← Function.iterate_add_apply, ← iterate_mod t m, e, iterate_mod]

/-- Because `5` is a prime, the family of a tuple that changes has exactly five members. -/
theorem family_card {G : Type*} [Group G] {t : Ring5 G} (h : turn t ≠ t) :
    Nat.card (family t) = 5 := by
  have hm : Function.minimalPeriod turn t = 5 :=
    Function.minimalPeriod_eq_prime (hp := ⟨by norm_num⟩) (turn_five t) h
  have bij : Function.Bijective fun k : Fin 5 => (⟨turn^[k] t, k, rfl⟩ : family t) := by
    constructor
    · intro i j hij
      have hij : turn^[i] t = turn^[j] t := congrArg Subtype.val hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (by simp [hm]) (by simp [hm]) hij)
    · rintro ⟨_, k, rfl⟩
      exact ⟨⟨k % 5, Nat.mod_lt _ (by norm_num)⟩, Subtype.ext (iterate_mod t k)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_fin]

theorem changes_of_mem {G : Type*} [Group G] {s t : Ring5 G} (ht : turn t ≠ t) (h : s ∈ family t) :
    turn s ≠ s := by
  obtain ⟨k, rfl⟩ := h
  intro e
  rw [← Function.iterate_succ_apply' turn, Function.iterate_succ_apply] at e
  exact ht (turn_injective.iterate k e)

/-- The tuples that change are five times as many as their families. -/
theorem card_changing (G : Type*) [Group G] [Finite G] :
    Nat.card {t : Ring5 G // turn t ≠ t} = 5 * Nat.card (Families G) := by
  classical
  have e : {t : Ring5 G // turn t ≠ t} ≃ Σ F : Families G, F.1 :=
    { toFun := fun t => ⟨⟨family t.1, t.1, t.2, rfl⟩, t.1, mem_family_self _⟩
      invFun := fun x => ⟨x.2.1, by
        obtain ⟨⟨_, t, ht, rfl⟩, s, hs⟩ := x
        exact changes_of_mem ht hs⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨_, t, ht, rfl⟩, s, hs⟩
        have h := family_eq hs
        refine Sigma.ext (Subtype.ext h) ?_
        exact (Subtype.heq_iff_coe_eq fun x => (Set.ext_iff.1 h x)).2 rfl }
  have : Finite (Families G) := Subtype.finite
  let _ := Fintype.ofFinite (Families G)
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => 5)]
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
  · rintro ⟨_, t, ht, rfl⟩ -
    exact family_card ht

/-- Two corners of the pentagon, numbered `0, …, 4` in their order, are neighbours. -/
def Neighbours (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance (i j : Fin 5) : Decidable (Neighbours i j) := by unfold Neighbours; infer_instance

/-- The symmetries of the pentagon, as the permutations of its corners that carry neighbours, and only
neighbours, to neighbours. -/
def Pentagon : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {s | ∀ i j, Neighbours (s i) (s j) ↔ Neighbours i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {a b} ha hb i j => (ha (b i) (b j)).trans (hb i j)
  inv_mem' := fun {a} ha i j => by
    have h := ha (a⁻¹ i) (a⁻¹ j)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
    exact h.symm

instance : DecidablePred (· ∈ Pentagon) := fun s =>
  inferInstanceAs (Decidable (∀ i j, Neighbours (s i) (s j) ↔ Neighbours i j))

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/rings-in-a-pentagon`. For the ten symmetries of the
pentagon there are `10000` tuples `(a₁, …, a₅)` with product `e`; `5` do not change when they are
turned; the others form `1999` families, and each family has five members. The solutions of `a⁵ = e`
are the five rotations, and for each of the other symmetries `a⁵ = a ≠ e`. In every group the first four
entries are free, the tuples that do not change are the `(a, a, a, a, a)` with `a⁵ = e`, and every
other family has five members. -/
theorem rings_in_a_pentagon :
    (Nat.card Pentagon = 10 ∧ Nat.card (Ring5 Pentagon) = 10000 ∧
      Nat.card {t : Ring5 Pentagon // turn t = t} = 5 ∧ Nat.card (Families Pentagon) = 1999 ∧
      Nat.card {t : Ring5 Pentagon // turn t ≠ t} = 9995) ∧
    (Nat.card {a : Pentagon // ∃ k, ∀ i, a.1 i = i + k} = 5 ∧
      (∀ a : Pentagon, a ^ 5 = 1 ↔ ∃ k, ∀ i, a.1 i = i + k) ∧
      ∀ a : Pentagon, (¬ ∃ k, ∀ i, a.1 i = i + k) → a ^ 5 = a ∧ a ≠ 1) ∧
    (∀ (G : Type*) [Group G],
      (∀ u : Fin 4 → G, ∃! t : Ring5 G, t.1 0 = u 0 ∧ t.1 1 = u 1 ∧ t.1 2 = u 2 ∧ t.1 3 = u 3) ∧
      (∀ t : Ring5 G, turn t = t ↔ ∃ a : G, a ^ 5 = 1 ∧ t.1 = fun _ => a) ∧
      ∀ F : Families G, Nat.card F.1 = 5) := by
  have ten : Nat.card Pentagon = 10 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have rot : Nat.card {a : Pentagon // ∃ k, ∀ i, a.1 i = i + k} = 5 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have sol : ∀ a : Pentagon, a ^ 5 = 1 ↔ ∃ k, ∀ i, a.1 i = i + k := by decide +kernel
  have ref : ∀ a : Pentagon, (¬ ∃ k, ∀ i, a.1 i = i + k) → a ^ 5 = a ∧ a ≠ 1 := by decide +kernel
  have all : Nat.card (Ring5 Pentagon) = 10000 := by
    rw [Nat.card_congr (freeEntries _), Nat.card_fun, ten, Nat.card_fin]; norm_num
  have fix : Nat.card {t : Ring5 Pentagon // turn t = t} = 5 := by
    exact (card_fixed _).trans ((Nat.card_congr (Equiv.subtypeEquivRight sol)).trans rot)
  have split : Nat.card {t : Ring5 Pentagon // turn t = t} +
      Nat.card {t : Ring5 Pentagon // turn t ≠ t} = Nat.card (Ring5 Pentagon) := by
    classical
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun t : Ring5 Pentagon => turn t = t)
  have ch := card_changing Pentagon
  refine ⟨⟨ten, all, fix, by omega, by omega⟩, ⟨rot, sol, ref⟩, fun G _ => ⟨fun u => ?_, fixed_iff, ?_⟩⟩
  · refine ⟨(freeEntries G).symm u, ⟨rfl, rfl, rfl, rfl⟩, fun t ht => ?_⟩
    rw [Equiv.eq_symm_apply]
    obtain ⟨h0, h1, h2, h3⟩ := ht
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro ⟨_, t, ht, rfl⟩
    exact family_card ht

/-! ### Which orders are forced? -/

/-- The group `A₄`. -/
abbrev A4 := alternatingGroup (Fin 4)

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/which-orders-must-occur`. Every group with `12`
elements has an element of order `2` and one of order `3` (options 0 and 1). It is not true that every
such group has an element of order `4`, `6` or `12` (options 2, 3 and 4): `A₄` has none. Its twelve
elements are `e`, three products of two disjoint swaps, of order `2`, and eight cycles of length three, of
order `3`. There are groups with `12` elements that do have an element of order `4`, `6` or `12`: the
cyclic ones. -/
theorem which_orders_must_occur :
    (∀ (G : Type*) [Group G], Nat.card G = 12 → (∃ x : G, orderOf x = 2) ∧ ∃ x : G, orderOf x = 3) ∧
    (∀ m ∈ [4, 6, 12], ¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ x : G, orderOf x = m) ∧
    (Nat.card A4 = 12 ∧ (∀ x : A4, orderOf x ≠ 4 ∧ orderOf x ≠ 6 ∧ orderOf x ≠ 12) ∧
      (∀ x : A4, x = 1 ∨ (x.1.cycleType = {2, 2} ∧ orderOf x = 2) ∨ (x.1.IsThreeCycle ∧ orderOf x = 3)) ∧
      Nat.card {x : A4 // x.1.cycleType = {2, 2}} = 3 ∧ Nat.card {x : A4 // x.1.IsThreeCycle} = 8) ∧
    (∀ m ∈ [4, 6, 12], ∃ x : Multiplicative (ZMod 12), orderOf x = m) := by
  have c12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have two : Nat.card {x : A4 // x.1.cycleType = {2, 2}} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have three : Nat.card {x : A4 // x.1.cycleType = {3}} = 8 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have kinds : ∀ x : A4, x = 1 ∨ x.1.cycleType = {2, 2} ∨ x.1.cycleType = {3} := by decide +kernel
  have kinds' : ∀ x : A4, x = 1 ∨ (x.1.cycleType = {2, 2} ∧ orderOf x = 2) ∨
      (x.1.IsThreeCycle ∧ orderOf x = 3) := by
    intro x
    rcases kinds x with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, h]; decide
    · exact Or.inr (Or.inr ⟨h, by rw [← Subgroup.orderOf_coe]; exact Equiv.Perm.IsThreeCycle.orderOf h⟩)
  have no : ∀ x : A4, orderOf x ≠ 4 ∧ orderOf x ≠ 6 ∧ orderOf x ≠ 12 := by
    intro x
    rcases kinds' x with rfl | ⟨-, h⟩ | ⟨-, h⟩
    · simp
    · omega
    · omega
  refine ⟨fun G _ h => ?_, fun m hm H => ?_, ⟨c12, no, kinds', two, three⟩, fun m hm => ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact ⟨exists_prime_orderOf_dvd_card' 2 (by omega), exists_prime_orderOf_dvd_card' 3 (by omega)⟩
  · obtain ⟨x, hx⟩ := H A4 c12
    have := no x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · have gen : ∀ k : ℕ, k ∣ 12 → k ≠ 0 →
        orderOf (Multiplicative.ofAdd ((k : ℕ) : ZMod 12)) = 12 / k := by
      intro k hk h0
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe k (by norm_num), Nat.gcd_eq_right hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨_, gen 3 (by norm_num) (by norm_num)⟩
    · exact ⟨_, gen 2 (by norm_num) (by norm_num)⟩
    · exact ⟨_, gen 1 (by norm_num) (by norm_num)⟩

/-! ### Elements and subgroups -/

/-- A subgroup with `p` elements is generated by each of its elements except `e`, and these have order
`p`. -/
theorem generated {G : Type*} [Group G] (p : ℕ) [hp : Fact p.Prime] (H : Subgroup G)
    (h : Nat.card H = p) (x : G) (hx : x ∈ H) (h1 : x ≠ 1) :
    orderOf x = p ∧ Subgroup.zpowers x = H := by
  have : Finite H := Nat.finite_of_card_ne_zero (h ▸ hp.out.ne_zero)
  have o : orderOf x = p := by
    have hd : orderOf x ∣ p := by
      rw [← h, ← Subgroup.orderOf_mk x hx]; exact orderOf_dvd_natCard _
    exact ((Nat.dvd_prime hp.out).1 hd).resolve_left (by rwa [orderOf_eq_one_iff])
  exact ⟨o, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hx) (by rw [Nat.card_zpowers, o, h])⟩

/-- For a prime `p`, each element of order `p` lies in one subgroup with `p` elements, and each such
subgroup holds `p - 1` of them. -/
theorem packets_general (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime] :
    (∀ H : Subgroup G, Nat.card H = p → Nat.card {x : G // x ∈ H ∧ orderOf x = p} = p - 1) ∧
    Nat.card {x : G // orderOf x = p} = (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  have one : ∀ H : Subgroup G, Nat.card H = p → Nat.card {x : G // x ∈ H ∧ orderOf x = p} = p - 1 := by
    intro H h
    have e : {x : G | x ∈ H ∧ orderOf x = p} = (H : Set G) \ {1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun ⟨a, b⟩ => ⟨a, ?_⟩, fun ⟨a, b⟩ => ⟨a, (generated p H h x a b).1⟩⟩
      rintro rfl
      rw [orderOf_one] at b
      exact hp.out.one_lt.ne b
    change Set.ncard {x : G | x ∈ H ∧ orderOf x = p} = p - 1
    rw [e, Set.ncard_sdiff_singleton_of_mem H.one_mem]
    exact congrArg (· - 1) h
  refine ⟨one, ?_⟩
  have e : {x : G // orderOf x = p} ≃
      Σ H : {H : Subgroup G // Nat.card H = p}, {x : G // x ∈ H.1 ∧ orderOf x = p} :=
    { toFun := fun x => ⟨⟨Subgroup.zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩, x.1,
        Subgroup.mem_zpowers x.1, x.2⟩
      invFun := fun y => ⟨y.2.1, y.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨H, h⟩, x, hx, o⟩
        have h1 : x ≠ 1 := by
          rintro rfl
          rw [orderOf_one] at o
          exact hp.out.one_lt.ne o
        obtain rfl := (generated p H h x hx h1).2
        rfl }
  let _ := Fintype.ofFinite {H : Subgroup G // Nat.card H = p}
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun H _ => one H.1 H.2,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- The powers of an automorphism `f` with `fⁿ = 1`, as a homomorphism from the cyclic group with `n`
elements. -/
def powersOf {N : Type*} [Group N] (n : ℕ) [NeZero n] (f : MulAut N) (h : f ^ n = 1) :
    Multiplicative (ZMod n) →* MulAut N where
  toFun i := f ^ i.toAdd.val
  map_one' := by simp
  map_mul' i j := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h).symm

/-- Doubling in the integers modulo `7`. -/
def double : MulAut (Multiplicative (ZMod 7)) where
  toFun x := x ^ 2
  invFun x := x ^ 4
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- A group with `21` elements. -/
abbrev G21 := Multiplicative (ZMod 7) ⋊[powersOf 3 double (by ext x; revert x; decide)]
  Multiplicative (ZMod 3)

/-- The group with eight elements in which every square is `e`. -/
abbrev E8 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- An automorphism of order `7` of that group. -/
def seven : MulAut E8 where
  toFun x := .ofAdd (x.toAdd.2.2, x.toAdd.1 + x.toAdd.2.2, x.toAdd.2.1)
  invFun x := .ofAdd (x.toAdd.2.1 + x.toAdd.1, x.toAdd.2.2, x.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- A group with `56` elements. -/
abbrev G56 := E8 ⋊[powersOf 7 seven (by ext x : 1; revert x; decide)] Multiplicative (ZMod 7)

instance {N H : Type*} [Group N] [Group H] (f : H →* MulAut N) [Fintype N] [Fintype H] :
    Fintype (N ⋊[f] H) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/packets`. In every finite group with `24` elements of
order `5` there are `6` subgroups of order `5`; with `14` elements of order `3` there are `7` subgroups of
order `3`; with `8` subgroups of order `7` there are `48` elements of order `7`. For every prime `p`, each
element except `e` of a subgroup with `p` elements has order `p` and generates it, there are `p - 1` of
them, and two different such subgroups share only `e`. The three hypotheses are met: by `A₅`, by a group
with `21` elements and by a group with `56` elements. The congruences of the explanation hold. -/
theorem packets :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card {x : G // orderOf x = 5} = 24 →
      Nat.card {H : Subgroup G // Nat.card H = 5} = 6) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card {x : G // orderOf x = 3} = 14 →
      Nat.card {H : Subgroup G // Nat.card H = 3} = 7) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card {H : Subgroup G // Nat.card H = 7} = 8 →
      Nat.card {x : G // orderOf x = 7} = 48) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime →
      (∀ H : Subgroup G, Nat.card H = p → (∀ x ∈ H, x ≠ 1 → orderOf x = p ∧ Subgroup.zpowers x = H) ∧
        Nat.card {x : G // x ∈ H ∧ orderOf x = p} = p - 1) ∧
      ∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H ≠ K → ∀ x ∈ H, x ∈ K → x = 1) ∧
    (Nat.card {x : alternatingGroup (Fin 5) // orderOf x = 5} = 24 ∧
      Nat.card {x : G21 // orderOf x = 3} = 14 ∧ Nat.card {H : Subgroup G56 // Nat.card H = 7} = 8) ∧
    (6 % 5 = 1 ∧ 7 % 3 = 1 ∧ 8 % 7 = 1) := by
  have c5 : Nat.card {x : alternatingGroup (Fin 5) // x ^ 5 = 1} = 25 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have c3 : Nat.card {x : G21 // x ^ 3 = 1} = 15 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c7 : Nat.card {x : G56 // x ^ 7 = 1} = 49 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have p3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have p5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨fun G _ _ h => ?_, fun G _ _ h => ?_, fun G _ _ h => ?_, fun G _ _ p hp => ?_, ⟨?_, ?_, ?_⟩,
    by decide⟩
  · have := (packets_general G 5).2; omega
  · have := (packets_general G 3).2; omega
  · have := (packets_general G 7).2; omega
  · have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun H h => ⟨generated p H h, (packets_general G p).1 H h⟩, fun H K hH hK ne x xH xK => ?_⟩
    by_contra h1
    exact ne ((generated p H hH x xH h1).2.symm.trans (generated p K hK x xK h1).2)
  · have := card_solutions (G := alternatingGroup (Fin 5)) 5
    omega
  · have := card_solutions (G := G21) 3
    omega
  · have := card_solutions (G := G56) 7
    have := (packets_general G56 7).2
    omega

/-! ### From the elements to the order -/

/-- Drill `dev.grp.actions.cauchy.rotating-tuples/only-two-primes`. In a finite group with `x¹² = e` for
every `x`, every prime that divides the number of elements is `2` or `3`: it is the order of an element,
and so it divides `12`. The number of elements need not divide `12`, and it can be every power of
`2`. -/
theorem only_two_primes :
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, x ^ 12 = 1) → ∀ q : ℕ, q.Prime → q ∣ Nat.card G →
      (∃ x : G, orderOf x = q) ∧ q ∣ 12 ∧ (q = 2 ∨ q = 3)) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = 2 ^ n ∧ ∀ x : G, x ^ 12 = 1) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], (∀ x : G, x ^ 12 = 1) → Nat.card G ∣ 12) := by
  have big : ∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 2 ^ n ∧ ∀ x : G, x ^ 12 = 1 := by
    intro n
    refine ⟨Fin n → Multiplicative (ZMod 2), inferInstance, inferInstance, ?_, fun x => ?_⟩
    · rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]; rfl
    · funext i
      have : ∀ y : Multiplicative (ZMod 2), y ^ 12 = 1 := by decide
      exact this (x i)
  refine ⟨fun G _ _ h q hq hd => ?_, big, fun H => ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
    have d : q ∣ 12 := hx ▸ orderOf_dvd_of_pow_eq_one (h x)
    refine ⟨⟨x, hx⟩, d, ?_⟩
    have : q ∣ 2 * 2 * 3 := d
    rcases hq.dvd_mul.1 this with h | h
    · rcases hq.dvd_mul.1 h with h | h <;>
        exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h)
  · obtain ⟨G, _, _, c, h⟩ := big 3
    have := H G h
    rw [c] at this
    revert this; decide

end Arche.Drills.Items.RotatingTuples
