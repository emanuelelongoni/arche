import Arche.Lessons.Modules.FreeCoordinates
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ExactlyOneWay

/-!
Certificates for the drills of `library/drills/dev.mod.free.basis.exactly-one-way.yaml`.

A family of elements of an `R`-module `M` is a map `b : I → M`. A family of coefficients of which all but
finitely many are `0` is an element `c` of `I →₀ R`, and `combination b c` is the finite sum of all `c i • b i`.
`Generates R b`, `Independent R b` and `IsBasis R b` are defined from these combinations. An abelian group is a
module over `ℤ` by the usual multiples. The pairs of integers are `ℤ × ℤ`.
-/

open Arche.Lessons.Modules.FreeCoordinates

/-! ### Families with one and with two members -/

section Small

variable (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Every element of `M` is a combination of the family in exactly one way. -/
def OneWay {I : Type*} (b : I → M) : Prop := ∀ x, ∃! c : I →₀ R, combination b c = x

/-- "In exactly one way" means that the family is a basis. -/
theorem oneWay_iff {I : Type*} (b : I → M) : OneWay R b ↔ IsBasis R b := (coordinates b).2.2.1.symm

/-- The coefficients of a family with two members. -/
noncomputable def pairCoeff : R × R ≃ (Fin 2 →₀ R) :=
  (finTwoArrowEquiv R).symm.trans Finsupp.equivFunOnFinite.symm

variable {R}

theorem combination_two (u v : M) (p : R × R) :
    combination ![u, v] (pairCoeff R p) = p.1 • u + p.2 • v := by
  rw [padded _ _ Finset.univ (Finset.subset_univ _), Fin.sum_univ_two]
  rfl

theorem oneWay_two (u v : M) :
    OneWay R ![u, v] ↔ ∀ x, ∃! p : R × R, p.1 • u + p.2 • v = x :=
  forall_congr' fun x => ((pairCoeff R).existsUnique_congr fun {p} => by
    rw [combination_two]).symm

theorem independent_two (u v : M) :
    Independent R ![u, v] ↔ ∀ a b : R, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  constructor
  · intro h a b hab
    have h1 := h (pairCoeff R (a, b)) ((combination_two u v (a, b)).trans hab)
    exact ⟨DFunLike.congr_fun h1 0, DFunLike.congr_fun h1 1⟩
  · intro h c hc
    obtain ⟨p, rfl⟩ := (pairCoeff R).surjective c
    rw [combination_two] at hc
    obtain ⟨h1, h2⟩ := h _ _ hc
    ext i
    fin_cases i
    · exact h1
    · exact h2

/-- The coefficient of a family with one member. -/
noncomputable def oneCoeff (R : Type*) [Ring R] : R ≃ (Unit →₀ R) where
  toFun r := Finsupp.single () r
  invFun c := c ()
  left_inv r := by simp
  right_inv c := by ext; simp

theorem combination_single {I : Type*} (b : I → M) (i : I) (r : R) :
    combination b (Finsupp.single i r) = r • b i := by
  rw [combination, Finsupp.sum_single_index (by rw [zero_smul])]

theorem oneWay_one (u : M) : OneWay R (fun _ : Unit => u) ↔ ∀ x, ∃! r : R, r • u = x :=
  forall_congr' fun x => ((oneCoeff R).existsUnique_congr fun {r} => by
    rw [show oneCoeff R r = Finsupp.single () r from rfl, combination_single]).symm

/-- A member of an independent family is killed by `0` only. -/
theorem not_killed {I : Type*} {b : I → M} (hb : Independent R b) (i : I) {r : R}
    (h : r • b i = 0) : r = 0 :=
  Finsupp.single_eq_zero.1 (hb _ ((combination_single b i r).trans h))

/-- A family without members generates only `0`. -/
theorem nonempty_of_generates {I : Type*} {b : I → M} (hb : Generates R b) {x : M} (hx : x ≠ 0) :
    Nonempty I := by
  by_contra hI
  rw [not_nonempty_iff] at hI
  obtain ⟨c, rfl⟩ := hb x
  apply hx
  rw [Subsingleton.elim c 0]
  simp [combination]

end Small

/-! ### At least one, at most one -/

/-- Drill `dev.mod.free.basis.exactly-one-way/bases-of-pairs`. The first and the third family reach every pair
of integers in exactly one way, and the second and the fourth do not. "In exactly one way" is the same as being a
basis. Also proved are the steps of the explanation: how the first and the third family reach `(1, 0)` and
`(0, 1)`; that two pairs of which neither is a rational multiple of the other are independent, and that this
applies to both families; that the second family reaches exactly the pairs with an even second entry; and that
`(1, 0) + (0, 1) - (1, 1) = (0, 0)`. -/
theorem bases_of_pairs :
    (OneWay ℤ ![((2, 1) : ℤ × ℤ), (1, 1)] ∧ ¬ OneWay ℤ ![((1, 0) : ℤ × ℤ), (0, 2)] ∧
      OneWay ℤ ![((2, 3) : ℤ × ℤ), (3, 5)] ∧ ¬ OneWay ℤ ![((1, 0) : ℤ × ℤ), (0, 1), (1, 1)]) ∧
    (∀ (I : Type*) (b : I → ℤ × ℤ), OneWay ℤ b ↔ IsBasis ℤ b) ∧
    (((1, 0) : ℤ × ℤ) = (2, 1) - (1, 1) ∧ ((0, 1) : ℤ × ℤ) = (1, 1) - (1, 0) ∧
      ((1, 0) : ℤ × ℤ) = (5 : ℤ) • (2, 3) - (3 : ℤ) • (3, 5) ∧
      ((0, 1) : ℤ × ℤ) = (2 : ℤ) • (3, 5) - (3 : ℤ) • (2, 3)) ∧
    (let Multiple : ℤ × ℤ → ℤ × ℤ → Prop := fun u v => ∃ q : ℚ, (u.1 : ℚ) = q * v.1 ∧ (u.2 : ℚ) = q * v.2
     (∀ u v, ¬ Multiple u v → ¬ Multiple v u → Independent ℤ ![u, v]) ∧
      (¬ Multiple (2, 1) (1, 1) ∧ ¬ Multiple (1, 1) (2, 1)) ∧
      ¬ Multiple (2, 3) (3, 5) ∧ ¬ Multiple (3, 5) (2, 3)) ∧
    (∀ x y : ℤ, (∃ c : Fin 2 →₀ ℤ, combination ![((1, 0) : ℤ × ℤ), (0, 2)] c = (x, y)) ↔ Even y) ∧
    ((1, 0) + (0, 1) - (1, 1) : ℤ × ℤ) = (0, 0) := by
  have reach : ∀ x y : ℤ,
      (∃ c : Fin 2 →₀ ℤ, combination ![((1, 0) : ℤ × ℤ), (0, 2)] c = (x, y)) ↔ Even y := by
    intro x y
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨p, rfl⟩ := (pairCoeff ℤ).surjective c
      rw [combination_two] at hc
      have h2 : p.1 * 0 + p.2 * 2 = y := congrArg Prod.snd hc
      exact ⟨p.2, by omega⟩
    · rintro ⟨k, rfl⟩
      refine ⟨pairCoeff ℤ (x, k), ?_⟩
      rw [combination_two]
      ext <;> simp [mul_two]
  refine ⟨⟨(oneWay_two _ _).2 ?_, fun h => ?_, (oneWay_two _ _).2 ?_, fun h => ?_⟩,
    fun I b => oneWay_iff ℤ b, by decide, ⟨fun u v h1 h2 => (independent_two u v).2 ?_, ?_⟩,
    reach, by decide⟩
  · rintro ⟨x, y⟩
    refine ⟨(x - y, 2 * y - x), ?_, ?_⟩
    · change ((x - y) * 2 + (2 * y - x) * 1, (x - y) * 1 + (2 * y - x) * 1) = (x, y)
      ext <;> ring
    · rintro ⟨a, b⟩ h
      have h1 : a * 2 + b * 1 = x := congrArg Prod.fst h
      have h2 : a * 1 + b * 1 = y := congrArg Prod.snd h
      ext
      · change a = x - y
        omega
      · change b = 2 * y - x
        omega
  · obtain ⟨c, hc, _⟩ := h (0, 1)
    exact absurd ((reach 0 1).1 ⟨c, hc⟩) (by decide)
  · rintro ⟨x, y⟩
    refine ⟨(5 * x - 3 * y, 2 * y - 3 * x), ?_, ?_⟩
    · change ((5 * x - 3 * y) * 2 + (2 * y - 3 * x) * 3,
        (5 * x - 3 * y) * 3 + (2 * y - 3 * x) * 5) = (x, y)
      ext <;> ring
    · rintro ⟨a, b⟩ h
      have h1 : a * 2 + b * 3 = x := congrArg Prod.fst h
      have h2 : a * 3 + b * 5 = y := congrArg Prod.snd h
      ext
      · change a = 5 * x - 3 * y
        omega
      · change b = 2 * y - 3 * x
        omega
  · -- `(1, 1)` is the third member, and it is the sum of the first two
    have h1 : combination ![((1, 0) : ℤ × ℤ), (0, 1), (1, 1)] (Finsupp.single 2 (1 : ℤ)) = (1, 1) :=
      combination_unit _ 2
    have h2 : combination ![((1, 0) : ℤ × ℤ), (0, 1), (1, 1)]
        (Finsupp.single 0 (1 : ℤ) + Finsupp.single 1 1) = (1, 1) := by
      have h := combination_common ![((1, 0) : ℤ × ℤ), (0, 1), (1, 1)]
        (Finsupp.single 0 (1 : ℤ)) (Finsupp.single 1 1) (1 : ℤ) 1
      rw [combination_unit, combination_unit, one_smul, one_smul] at h
      exact h
    have h3 := DFunLike.congr_fun ((h (1, 1)).unique h1 h2) 2
    simp at h3
  · intro a b hab
    have e1 : a * u.1 + b * v.1 = 0 := congrArg Prod.fst hab
    have e2 : a * u.2 + b * v.2 = 0 := congrArg Prod.snd hab
    have f1 : (a * u.1 + b * v.1 : ℚ) = 0 := by exact_mod_cast e1
    have f2 : (a * u.2 + b * v.2 : ℚ) = 0 := by exact_mod_cast e2
    constructor
    · by_contra ha
      have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      refine h1 ⟨-b / a, ?_, ?_⟩ <;> field_simp <;> linarith
    · by_contra hb
      have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      refine h2 ⟨-a / b, ?_, ?_⟩ <;> field_simp <;> linarith
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    · rintro ⟨q, h1, h2⟩
      norm_num at h1 h2
      linarith

/-- Drill `dev.mod.free.basis.exactly-one-way/coordinates-in-a-new-basis`. The pairs `u = (2, 1)` and
`v = (1, 1)` are a basis of the pairs of integers. The equation `(5, 1) = au + bv` has the one solution `a = 4`,
`b = -3`, and `(0, 1) = cu + dv` has the one solution `c = -1`, `d = 2`. The equations of the entries are those of
the explanation. -/
theorem coordinates_in_a_new_basis :
    let u : ℤ × ℤ := (2, 1)
    let v : ℤ × ℤ := (1, 1)
    IsBasis ℤ ![u, v] ∧
    (∀ a b : ℤ, (5, 1) = a • u + b • v ↔ a = 4 ∧ b = -3) ∧
    (∀ c d : ℤ, (0, 1) = c • u + d • v ↔ c = -1 ∧ d = 2) ∧
    ∀ a b x y : ℤ, (x, y) = a • u + b • v ↔ 2 * a + b = x ∧ a + b = y := by
  intro u v
  have key : ∀ a b x y : ℤ, (x, y) = a • u + b • v ↔ 2 * a + b = x ∧ a + b = y := by
    intro a b x y
    change (x, y) = (a * 2 + b * 1, a * 1 + b * 1) ↔ _
    rw [Prod.mk.injEq]
    omega
  refine ⟨(oneWay_iff ℤ _).1 bases_of_pairs.{0}.1.1, fun a b => ?_, fun c d => ?_, key⟩
  · rw [key]; omega
  · rw [key]; omega

/-! ### Where does the proof stop? -/

/-- Drill `dev.mod.free.basis.exactly-one-way/largest-independent`. The first two lines are correct: for every
`x ≠ 2` the family `2, x` is not independent, with `a = x` and `b = -2` as one possibility, and `b ≠ 0` whenever
`a · 2 + b · x = 0` and `a`, `b` are not both `0`. The third line does not follow, for `x = 3`, `a = 3`, `b = -2`
satisfy all that was said and `3` is no integer multiple of `2`; the coefficient `-a/b` is right among the
fractions. The last line follows from the third. The claim itself is false, though `2` is independent. In a
vector space over a field a vector `b ≠ 0` generates everything if every family `b, x` with `x ≠ b` is dependent. -/
theorem largest_independent :
    (∀ x : ℤ, x ≠ 2 → ¬ Independent ℤ ![(2 : ℤ), x] ∧
      (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a * 2 + b * x = 0) ∧ x * 2 + -2 * x = 0) ∧
    (∀ x a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → a * 2 + b * x = 0 → b ≠ 0) ∧
    ((¬ ∀ x a b : ℤ, x ≠ 2 → (a ≠ 0 ∨ b ≠ 0) → a * 2 + b * x = 0 → b ≠ 0 → ∃ k : ℤ, x = k * 2) ∧
      ((3 : ℤ) * 2 - 2 * 3 = 0 ∧ ¬ ∃ k : ℤ, 3 = k * 2) ∧
      ∀ x a b : ℤ, b ≠ 0 → a * 2 + b * x = 0 → (x : ℚ) = -a / b * 2) ∧
    ((∀ x : ℤ, x ≠ 2 → ∃ k : ℤ, x = k * 2) → ∀ x : ℤ, ∃ k : ℤ, x = k * 2) ∧
    (Independent ℤ (fun _ : Unit => (2 : ℤ)) ∧ ¬ Generates ℤ (fun _ : Unit => (2 : ℤ))) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (b : V), b ≠ 0 →
      (∀ x : V, x ≠ b → ¬ Independent K ![b, x]) → ∀ x : V, ∃ k : K, x = k • b) := by
  have three : ¬ ∃ k : ℤ, 3 = k * 2 := by rintro ⟨k, hk⟩; omega
  refine ⟨fun x _ => ⟨fun h => ?_, ⟨x, -2, Or.inr (by decide), by ring⟩, by ring⟩,
    fun x a b hab h hb => ?_,
    ⟨fun h => three (h 3 3 (-2) (by decide) (by decide) (by decide) (by decide)),
      ⟨by decide, three⟩, fun x a b hb h => ?_⟩, fun h x => ?_, ⟨fun c hc => ?_, fun h => ?_⟩,
    fun K V _ _ _ b hb h x => ?_⟩
  · have := ((independent_two _ _).1 h x (-2) (by simp [mul_comm])).2
    omega
  · subst hb
    omega
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have h' : (a * 2 + b * x : ℚ) = 0 := by exact_mod_cast h
    field_simp
    linarith
  · by_cases hx : x = 2
    · exact ⟨1, by omega⟩
    · exact h x hx
  · obtain ⟨r, rfl⟩ := (oneCoeff ℤ).surjective c
    have h1 : r * 2 = 0 := (combination_single _ () r).symm.trans hc
    rw [show r = 0 by omega]
    exact Finsupp.single_zero ()
  · obtain ⟨c, hc⟩ := h 3
    obtain ⟨r, rfl⟩ := (oneCoeff ℤ).surjective c
    have h1 : r * 2 = 3 := (combination_single _ () r).symm.trans hc
    omega
  · by_cases hx : x = b
    · exact ⟨1, by rw [one_smul, hx]⟩
    · have h1 := h x hx
      rw [independent_two] at h1
      push Not at h1
      obtain ⟨r, s, hrs, hne⟩ := h1
      have hs : s ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at hrs
        rcases smul_eq_zero.1 hrs with hr | hb0
        · exact hne hr rfl
        · exact hb hb0
      refine ⟨-r / s, ?_⟩
      have h2 : s • x = (-r) • b := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrs
      rw [div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hs]

/-! ### Two values decide -/

/-- Drill `dev.mod.free.basis.exactly-one-way/known-on-a-basis`. Every `f` from the pairs of integers to the
integers with `f(p + q) = f(p) + f(q)`, `f(2, 1) = 5` and `f(1, 1) = 3` has the values `2`, `1`, `-1` and `0` at
`(1, 0)`, `(0, 1)`, `(-1, 1)` and `(3, -6)`, and is `f(x, y) = 2x + y`. This `f` has the stated properties. -/
theorem known_on_a_basis :
    (∀ f : ℤ × ℤ → ℤ, (∀ p q, f (p + q) = f p + f q) → f (2, 1) = 5 → f (1, 1) = 3 →
      (f (1, 0) = 2 ∧ f (0, 1) = 1 ∧ f (-1, 1) = -1 ∧ f (3, -6) = 0) ∧
      ∀ x y, f (x, y) = 2 * x + y) ∧
    ((1, 0) : ℤ × ℤ) = (2, 1) - (1, 1) ∧
    ∃ f : ℤ × ℤ → ℤ, (∀ p q, f (p + q) = f p + f q) ∧ f (2, 1) = 5 ∧ f (1, 1) = 3 := by
  refine ⟨fun f hf h1 h2 => ?_, by decide, fun p => 2 * p.1 + p.2, fun p q => ?_, by decide,
    by decide⟩
  · have a : f (1, 0) = 2 := by
      have := hf (1, 0) (1, 1)
      rw [show ((1, 0) + (1, 1) : ℤ × ℤ) = (2, 1) by decide, h1, h2] at this
      omega
    have b : f (0, 1) = 1 := by
      have := hf (1, 0) (0, 1)
      rw [show ((1, 0) + (0, 1) : ℤ × ℤ) = (1, 1) by decide, h2, a] at this
      omega
    have all : ∀ x y, f (x, y) = 2 * x + y := by
      intro x y
      let F : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' f hf
      have e : ((x, y) : ℤ × ℤ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      have h : F (x, y) = x * f (1, 0) + y * f (0, 1) := by
        rw [e, map_add, map_zsmul, map_zsmul]; rfl
      rw [a, b] at h
      exact h.trans (by ring)
    exact ⟨⟨a, b, by rw [all]; norm_num, by rw [all]; norm_num⟩, all⟩
  · change 2 * (p.1 + q.1) + (p.2 + q.2) = _
    ring

/-- The sequence `e_n`, with `1` in place `n` and `0` elsewhere. -/
def e (n : ℕ) : ℕ → ℤ := fun k => if k = n then 1 else 0

/-- The entries of a combination of the `e_n` are its coefficients. -/
theorem combination_e (c : ℕ →₀ ℤ) : combination e c = ⇑c := by
  funext k
  rw [combination, Finsupp.sum, Finset.sum_apply]
  simp only [e, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finsupp.mem_support_iff]
  by_cases h : c k = 0 <;> simp [h]

/-- The group of the sequences with only finitely many entries different from `0`. -/
def finiteSequences : AddSubgroup (ℕ → ℤ) where
  carrier := {a | {n | a n ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (ha.union hb).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [Pi.add_apply, h.1, h.2, add_zero])
  neg_mem' {a} ha := ha.subset fun n hn h => hn (by rw [Pi.neg_apply, h, neg_zero])

theorem e_mem (n : ℕ) : e n ∈ finiteSequences :=
  (Set.finite_singleton n).subset fun k hk => by
    by_contra h
    exact hk (ite_eq_right h)

/-- Drill `dev.mod.free.basis.exactly-one-way/all-sequences`. In the group of all sequences of integers the
family of the `e_n` is independent and does not generate, and so the three other options are wrong. The entries
of a combination are its coefficients, so it is `0` from some place on, and `1, 1, 1, …` is not a combination. In
the group of the sequences with only finitely many entries different from `0` the family is a basis. -/
theorem all_sequences :
    ((¬ IsBasis ℤ e) ∧ (Independent ℤ e ∧ ¬ Generates ℤ e) ∧
      (¬ (Generates ℤ e ∧ ¬ Independent ℤ e)) ∧ ¬ (¬ Independent ℤ e ∧ ¬ Generates ℤ e)) ∧
    ((∀ (c : ℕ →₀ ℤ) (n : ℕ), combination e c n = c n) ∧
      (∀ c : ℕ →₀ ℤ, ∃ N : ℕ, ∀ n, N ≤ n → combination e c n = 0) ∧
      ¬ ∃ c : ℕ →₀ ℤ, combination e c = fun _ => 1) ∧
    ((∀ a : ℕ → ℤ, a ∈ finiteSequences ↔ {n | a n ≠ 0}.Finite) ∧
      IsBasis ℤ fun n => (⟨e n, e_mem n⟩ : finiteSequences)) := by
  have zero : ∀ c : ℕ →₀ ℤ, ∃ N : ℕ, ∀ n, N ≤ n → combination e c n = 0 := by
    intro c
    refine ⟨c.support.sup id + 1, fun n hn => ?_⟩
    rw [combination_e]
    by_contra h
    have : n ≤ c.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    omega
  have ones : ¬ ∃ c : ℕ →₀ ℤ, combination e c = fun _ => 1 := by
    rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := zero c
    exact one_ne_zero ((congrFun hc N).symm.trans (hN N le_rfl))
  have indep : Independent ℤ e := fun c hc => DFunLike.coe_injective ((combination_e c).symm.trans hc)
  have gen : ¬ Generates ℤ e := fun h => ones (h _)
  have inside : ∀ c : ℕ →₀ ℤ,
      (combination (fun n => (⟨e n, e_mem n⟩ : finiteSequences)) c).1 = ⇑c := fun c =>
    (map_combination finiteSequences.subtype.toIntLinearMap c).trans (combination_e c)
  refine ⟨⟨fun h => gen h.1, ⟨indep, gen⟩, fun h => h.2 indep, fun h => h.1 indep⟩,
    ⟨fun c n => congrFun (combination_e c) n, zero, ones⟩, fun a => Iff.rfl, fun a => ?_,
    fun c hc => DFunLike.coe_injective ((inside c).symm.trans (congrArg Subtype.val hc))⟩
  have ha : {n | a.1 n ≠ 0}.Finite := a.2
  refine ⟨Finsupp.onFinset ha.toFinset a.1 fun n hn => ha.mem_toFinset.2 hn, Subtype.ext ?_⟩
  exact inside _

/-! ### What do the relations leave? -/

/-- The abelian group with the generators `x`, `y` and the relations `r.1 x + r.2 y = 0` and
`s.1 x + s.2 y = 0`: the pairs of integers divided by the subgroup that `r` and `s` generate. -/
abbrev Given (r s : ℤ × ℤ) := (ℤ × ℤ) ⧸ AddSubgroup.closure {r, s}

/-- The generator `x`. -/
def genX (r s : ℤ × ℤ) : Given r s := QuotientAddGroup.mk (1, 0)

/-- The generator `y`. -/
def genY (r s : ℤ × ℤ) : Given r s := QuotientAddGroup.mk (0, 1)

/-- The additive map of pairs of integers that sends `(1, 0)` to `u` and `(0, 1)` to `v`. -/
def values {A : Type*} [AddCommGroup A] (u v : A) : ℤ × ℤ →+ A :=
  AddMonoidHom.mk' (fun p => p.1 • u + p.2 • v) fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem mk_eq (r s : ℤ × ℤ) (a b : ℤ) :
    (QuotientAddGroup.mk (a, b) : Given r s) = a • genX r s + b • genY r s := by
  rw [genX, genY, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
  congr 1
  ext <;> simp

/-- The given relations hold, and wherever they hold there is exactly one additive map with the prescribed values
at `x` and `y`. So no relation holds in `Given r s` except those that follow. -/
theorem given_universal (r s : ℤ × ℤ) :
    (r.1 • genX r s + r.2 • genY r s = 0 ∧ s.1 • genX r s + s.2 • genY r s = 0) ∧
    ∀ (A : Type*) [AddCommGroup A] (u v : A), r.1 • u + r.2 • v = 0 → s.1 • u + s.2 • v = 0 →
      ∃! f : Given r s →+ A, f (genX r s) = u ∧ f (genY r s) = v := by
  refine ⟨⟨?_, ?_⟩, fun A _ u v hr hs => ?_⟩
  · rw [← mk_eq]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inl rfl))
  · rw [← mk_eq]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr rfl))
  · have h : AddSubgroup.closure {r, s} ≤ (values u v).ker := by
      rw [AddSubgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact hr
      · exact hs
    refine ⟨QuotientAddGroup.lift _ (values u v) h, ⟨?_, ?_⟩, ?_⟩
    · change (1 : ℤ) • u + (0 : ℤ) • v = u
      simp
    · change (0 : ℤ) • u + (1 : ℤ) • v = v
      simp
    · rintro f ⟨h1, h2⟩
      refine AddMonoidHom.ext fun g => ?_
      obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
      change _ = a • u + b • v
      rw [mk_eq, map_add, map_zsmul, map_zsmul, h1, h2]

/-- If `u`, `v` generate `A` and satisfy the two relations and only what follows from them, then `Given r s` is
isomorphic to `A`, with `x ↦ u` and `y ↦ v`. -/
theorem given_iso {A : Type*} [AddCommGroup A] {r s : ℤ × ℤ} (u v : A)
    (surj : ∀ a : A, ∃ m n : ℤ, m • u + n • v = a)
    (hr : r.1 • u + r.2 • v = 0) (hs : s.1 • u + s.2 • v = 0)
    (ker : ∀ a b : ℤ, a • u + b • v = 0 → ∃ m n : ℤ, m • r + n • s = (a, b)) :
    ∃ f : Given r s ≃+ A, f (genX r s) = u ∧ f (genY r s) = v := by
  obtain ⟨f, ⟨h1, h2⟩, _⟩ := (given_universal r s).2 A u v hr hs
  have val : ∀ a b : ℤ, f (QuotientAddGroup.mk (a, b)) = a • u + b • v := fun a b => by
    rw [mk_eq, map_add, map_zsmul, map_zsmul, h1, h2]
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun g hg => ?_, fun a => ?_⟩,
    h1, h2⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    rw [val] at hg
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_closure_pair.2 (ker a b hg))
  · obtain ⟨m, n, rfl⟩ := surj a
    exact ⟨QuotientAddGroup.mk (m, n), val m n⟩

/-- If the relations are exactly the pairs `(a, b)` for which `n` divides `a + bt`, then the group is `ℤ/n` with
`x ↦ 1` and `y ↦ t`. For `n = 0` this is `ℤ`, and `Nat.card` is `0`. -/
theorem given_cyclic {n : ℕ} {r s : ℤ × ℤ} (t : ℤ) (hr : (n : ℤ) ∣ r.1 + r.2 * t)
    (hs : (n : ℤ) ∣ s.1 + s.2 * t)
    (ker : ∀ a b : ℤ, (n : ℤ) ∣ a + b * t → ∃ m k : ℤ, m • r + k • s = (a, b)) :
    Nat.card (Given r s) = n ∧ (∀ g : Given r s, ∃ k : ℤ, g = k • genX r s) ∧
      genY r s = t • genX r s ∧ ∀ k : ℤ, k • genX r s = 0 ↔ (n : ℤ) ∣ k := by
  have key : ∀ a b : ℤ, a • (1 : ZMod n) + b • (t : ZMod n) = 0 ↔ (n : ℤ) ∣ a + b * t := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨f, h1, h2⟩ := given_iso (r := r) (s := s) (1 : ZMod n) (t : ZMod n)
    (fun a => by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨k, 0, by simp⟩)
    ((key _ _).2 hr) ((key _ _).2 hs) fun a b h => ker a b ((key a b).1 h)
  refine ⟨by rw [Nat.card_congr f.toEquiv, Nat.card_zmod], fun g => ?_, f.injective ?_, fun k => ?_⟩
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (f g)
    refine ⟨k, f.injective ?_⟩
    rw [map_zsmul, h1, ← hk, zsmul_one]
  · rw [map_zsmul, h1, h2, zsmul_one]
  · rw [← f.injective.eq_iff, map_zsmul, h1, map_zero, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Drill `dev.mod.free.basis.exactly-one-way/count-from-relations`. The groups with the generators `x`, `y` and
the stated relations have `6`, `3`, `4` and `3` elements. A relation is written as `ax + by = 0` and given by
`(a, b)`. That no other relations hold except those that follow is the last statement: into every abelian group
in which two elements satisfy the relations there is exactly one additive map that takes `x` and `y` to them. In
the first group each element is `ax + by` for exactly one `a` in `0, 1` and one `b` in `0, 1, 2`. In the other three
`x` generates, and `y` is `-x`, `2x` and `2x`. There `kx = 0` holds exactly for the `k` divisible by `3` in the second
group, by `4` in the third and by `3` in the fourth. -/
theorem count_from_relations :
    (Nat.card (Given (2, 0) (0, 3)) = 6 ∧ Nat.card (Given (1, 1) (3, 0)) = 3 ∧
      Nat.card (Given (2, -1) (0, 2)) = 4 ∧ Nat.card (Given (1, -2) (2, -1)) = 3) ∧
    (∀ g : Given (2, 0) (0, 3), ∃! p : Fin 2 × Fin 3,
      g = (p.1 : ℕ) • genX _ _ + (p.2 : ℕ) • genY _ _) ∧
    ((∀ g : Given (1, 1) (3, 0), ∃ k : ℤ, g = k • genX _ _) ∧
      genY (1, 1) (3, 0) = (-1 : ℤ) • genX _ _ ∧
      ∀ k : ℤ, k • genX (1, 1) (3, 0) = 0 ↔ 3 ∣ k) ∧
    ((∀ g : Given (2, -1) (0, 2), ∃ k : ℤ, g = k • genX _ _) ∧
      genY (2, -1) (0, 2) = (2 : ℤ) • genX _ _ ∧
      ∀ k : ℤ, k • genX (2, -1) (0, 2) = 0 ↔ 4 ∣ k) ∧
    ((∀ g : Given (1, -2) (2, -1), ∃ k : ℤ, g = k • genX _ _) ∧
      genY (1, -2) (2, -1) = (2 : ℤ) • genX _ _ ∧
      ∀ k : ℤ, k • genX (1, -2) (2, -1) = 0 ↔ 3 ∣ k) ∧
    (∀ r s : ℤ × ℤ,
      (r.1 • genX r s + r.2 • genY r s = 0 ∧ s.1 • genX r s + s.2 • genY r s = 0) ∧
      ∀ (A : Type*) [AddCommGroup A] (u v : A), r.1 • u + r.2 • v = 0 → s.1 • u + s.2 • v = 0 →
        ∃! f : Given r s →+ A, f (genX r s) = u ∧ f (genY r s) = v) := by
  obtain ⟨f, h1, h2⟩ := given_iso (r := (2, 0)) (s := (0, 3)) ((1, 0) : ZMod 2 × ZMod 3) (0, 1)
    (by
      rintro ⟨a, b⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
      exact ⟨m, n, by ext <;> simp⟩)
    (by decide) (by decide)
    (by
      intro a b h
      have ha : (a : ZMod 2) = 0 := by simpa using congrArg Prod.fst h
      have hb : (b : ZMod 3) = 0 := by simpa using congrArg Prod.snd h
      obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 ha
      obtain ⟨n, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb
      exact ⟨m, n, by ext <;> simp [mul_comm]⟩)
  have c2 := given_cyclic (n := 3) (r := (1, 1)) (s := (3, 0)) (-1) (by decide) (by decide)
    fun a b ⟨k, hk⟩ => ⟨b, k, Prod.ext (by simp; omega) (by simp)⟩
  have c3 := given_cyclic (n := 4) (r := (2, -1)) (s := (0, 2)) 2 (by decide) (by decide)
    fun a b ⟨k, hk⟩ => ⟨2 * k - b, k, by ext <;> simp <;> omega⟩
  have c4 := given_cyclic (n := 3) (r := (1, -2)) (s := (2, -1)) 2 (by decide) (by decide)
    fun a b ⟨k, hk⟩ => ⟨-k, 2 * k - b, by ext <;> simp <;> omega⟩
  refine ⟨⟨?_, c2.1, c3.1, c4.1⟩, fun g => ?_, c2.2, c3.2, c4.2, given_universal⟩
  · rw [Nat.card_congr f.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  · have key : ∀ w : ZMod 2 × ZMod 3, ∃ p : Fin 2 × Fin 3,
        w = (p.1 : ℕ) • (1, 0) + (p.2 : ℕ) • (0, 1) ∧
          ∀ q : Fin 2 × Fin 3, w = (q.1 : ℕ) • (1, 0) + (q.2 : ℕ) • (0, 1) → q = p := by decide
    refine (existsUnique_congr fun p => ?_).1 (key (f g))
    rw [← f.injective.eq_iff, map_add, map_nsmul, map_nsmul, h1, h2]

/-- Drill `dev.mod.free.basis.exactly-one-way/test-the-relation`. There is an additive map with the given values in
the first and the last case, `f(a) = 5a` and `f(a) =` the class of `a` modulo `5`, and none in the second and the third. For every additive
map `f` from `ℤ` to an abelian group `f(a) = a f(1)` and `3f(4) = 2f(6)`. The second choice violates this equation.
The third satisfies it, but `2` is not `4` times an integer. The combinations of `4` and `6` are the even
integers, and `1` is not among them. -/
theorem test_the_relation :
    ((∃ f : ℤ → ℤ, (∀ a b, f (a + b) = f a + f b) ∧ f 4 = 20 ∧ f 6 = 30) ∧
      (¬ ∃ f : ℤ → ℤ, (∀ a b, f (a + b) = f a + f b) ∧ f 4 = 4 ∧ f 6 = 5) ∧
      (¬ ∃ f : ℤ → ℤ, (∀ a b, f (a + b) = f a + f b) ∧ f 4 = 2 ∧ f 6 = 3) ∧
      ∃ f : ℤ → ZMod 5, (∀ a b, f (a + b) = f a + f b) ∧ f 4 = 4 ∧ f 6 = 1) ∧
    (∀ (A : Type*) [AddCommGroup A] (f : ℤ → A), (∀ a b, f (a + b) = f a + f b) →
      (∀ a, f a = a • f 1) ∧ (3 : ℤ) • f 4 = (2 : ℤ) • f 6) ∧
    ((3 : ℤ) * 4 ≠ 2 * 5 ∧ (3 : ℤ) * 2 = 2 * 3 ∧ ¬ ∃ c : ℤ, 4 * c = 2) ∧
    ((∀ n : ℤ, (∃ a b : ℤ, a * 4 + b * 6 = n) ↔ Even n) ∧ ¬ ∃ a b : ℤ, a * 4 + b * 6 = 1) ∧
    (∀ f : ℤ → ℤ, (∀ a b, f (a + b) = f a + f b) → f 4 = 20 → ∀ a, f a = 5 * a) ∧
    (∀ f : ℤ → ZMod 5, (∀ a b, f (a + b) = f a + f b) → f 4 = 4 → f 6 = 1 → ∀ a : ℤ, f a = a) := by
  have mult : ∀ (A : Type _) [AddCommGroup A] (f : ℤ → A), (∀ a b, f (a + b) = f a + f b) →
      ∀ a, f a = a • f 1 := fun A _ f hf a => by
    have h := map_zsmul (AddMonoidHom.mk' f hf) a 1
    rw [zsmul_one, Int.cast_id] at h
    exact h
  have multZ : ∀ f : ℤ → ℤ, (∀ a b, f (a + b) = f a + f b) → ∀ a, f a = a * f 1 := fun f hf a => by
    have h := map_zsmul (AddMonoidHom.mk' f hf) a 1
    rw [zsmul_one, Int.cast_id] at h
    exact h
  refine ⟨⟨⟨fun a => 5 * a, mul_add 5, by decide, by decide⟩, ?_, ?_,
      ⟨fun a => a, Int.cast_add, by decide, by decide⟩⟩,
    fun A _ f hf => ⟨mult A f hf, ?_⟩, ⟨by decide, by decide, ?_⟩, ⟨fun n => ⟨?_, ?_⟩, ?_⟩,
    fun f hf h4 a => ?_, fun f hf h4 h6 a => ?_⟩
  · rintro ⟨f, hf, h4, h6⟩
    have := multZ f hf 4
    have := multZ f hf 6
    omega
  · rintro ⟨f, hf, h4, h6⟩
    have := multZ f hf 4
    omega
  · rw [mult A f hf 4, mult A f hf 6, smul_smul, smul_smul]
    norm_num
  · rintro ⟨c, hc⟩
    omega
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * 2 + b * 3, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, k, by ring⟩
  · rintro ⟨a, b, h⟩
    omega
  · have h1 := multZ f hf 4
    rw [multZ f hf a, show f 1 = 5 by omega, mul_comm]
  · have h5 : ∀ a : ℤ, f a = a * f 1 := fun a => by
      have h := map_zsmul (AddMonoidHom.mk' f hf) a 1
      rw [zsmul_one, Int.cast_id, zsmul_eq_mul] at h
      exact h
    have h := h5 6
    rw [h6, show ((6 : ℤ) : ZMod 5) = 1 by decide, one_mul] at h
    rw [h5 a, ← h, mul_one]

/-! ### Is there a basis? -/

/-- The subgroup of the even integers. -/
def evens : AddSubgroup ℤ where
  carrier := {x | Even x}
  zero_mem' := Even.zero
  add_mem' := Even.add
  neg_mem' := Even.neg

/-- The subgroup of all pairs `(x, y)` of integers with `x + y` even. -/
def evenSum : AddSubgroup (ℤ × ℤ) where
  carrier := {v | Even (v.1 + v.2)}
  zero_mem' := Even.zero
  add_mem' {v w} hv hw := by
    change Even (v.1 + w.1 + (v.2 + w.2))
    rw [add_add_add_comm]
    exact Even.add hv hw
  neg_mem' {v} hv := by
    change Even (-v.1 + -v.2)
    rw [← neg_add]
    exact Even.neg hv

/-- Any two fractions are dependent over the integers. -/
theorem fractions_dependent (x y : ℚ) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • x + n • y = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by rw [hy]; simp⟩
  · refine ⟨y.num * x.den, -(x.num * y.den), Or.inl ?_, ?_⟩
    · exact mul_ne_zero (Rat.num_ne_zero.2 hy) (by exact_mod_cast x.den_ne_zero)
    · have hx : (x.den : ℚ) * x = x.num := by rw [mul_comm]; exact Rat.mul_den_eq_num x
      have hy : (y.den : ℚ) * y = y.num := by rw [mul_comm]; exact Rat.mul_den_eq_num y
      rw [zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      linear_combination (y.num : ℚ) * hx - (x.num : ℚ) * hy

/-- Drill `dev.mod.free.basis.exactly-one-way/groups-with-a-basis`. The even integers have the basis `2`, and the
pairs with `x + y` even have the basis `(1, 1), (1, -1)`, with the coefficients `(x + y)/2` and `(x - y)/2`. The
integers modulo `6` and the fractions have no basis, whatever the index set. In `ℤ/6` everything is killed by `6`.
Any two fractions are dependent, and for `b ≠ 0` the fraction `b/2` is not an integer multiple of `b`. The empty
family is a basis of every group with the one element `0`. -/
theorem groups_with_a_basis :
    (IsBasis ℤ (fun _ : Unit => (⟨2, ⟨1, rfl⟩⟩ : evens)) ∧
      (∀ (I : Type*) (b : I → ZMod 6), ¬ IsBasis ℤ b) ∧
      (∀ (I : Type*) (b : I → ℚ), ¬ IsBasis ℤ b) ∧
      IsBasis ℤ ![(⟨(1, 1), ⟨1, rfl⟩⟩ : evenSum), ⟨(1, -1), ⟨0, rfl⟩⟩]) ∧
    ((∀ x : ℤ, x ∈ evens ↔ Even x) ∧ ∀ x y : ℤ, (x, y) ∈ evenSum ↔ Even (x + y)) ∧
    (∀ x y : ℤ, Even (x + y) → ∃ m n : ℤ, 2 * m = x + y ∧ 2 * n = x - y ∧
      (x, y) = m • ((1, 1) : ℤ × ℤ) + n • ((1, -1) : ℤ × ℤ)) ∧
    (∀ a : ZMod 6, (6 : ℤ) • a = 0) ∧
    ((∀ x y : ℚ, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • x + n • y = 0) ∧
      ∀ b : ℚ, b ≠ 0 → ¬ ∃ k : ℤ, b / 2 = k • b) ∧
    (∀ (M : Type*) [AddCommGroup M], (∀ x : M, x = 0) → IsBasis ℤ (fun i : Empty => (i.elim : M))) := by
  have six : ∀ a : ZMod 6, (6 : ℤ) • a = 0 := by decide
  have half : ∀ b : ℚ, b ≠ 0 → ¬ ∃ k : ℤ, b / 2 = k • b := by
    rintro b hb ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have h1 : (2 * k : ℚ) = 1 := mul_right_cancel₀ hb (by linarith)
    have h2 : 2 * k = 1 := by exact_mod_cast h1
    omega
  refine ⟨⟨(oneWay_iff ℤ _).1 ((oneWay_one _).2 ?_), fun I b hb => ?_, fun I b hb => ?_,
      (oneWay_iff ℤ _).1 ((oneWay_two _ _).2 ?_)⟩, ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    fun x y ⟨k, hk⟩ => ⟨k, x - k, by omega, by omega, ?_⟩, six, ⟨fractions_dependent, half⟩,
    fun M _ h => ((coordinates _).2.2.2.2.2 inferInstance).2 h⟩
  · rintro ⟨x, k, rfl⟩
    refine ⟨k, Subtype.ext ?_, fun r hr => ?_⟩
    · change k * 2 = k + k
      ring
    · have h : r * 2 = k + k := congrArg Subtype.val hr
      omega
  · obtain ⟨i⟩ := nonempty_of_generates hb.1 (show (1 : ZMod 6) ≠ 0 by decide)
    exact absurd (not_killed hb.2 i (six (b i))) (by decide)
  · obtain ⟨i⟩ := nonempty_of_generates hb.1 (one_ne_zero (α := ℚ))
    have hi : b i ≠ 0 := fun h =>
      one_ne_zero (α := ℤ) (not_killed hb.2 i (by rw [h, smul_zero]))
    have only : ∀ j, j = i := by
      intro j
      by_contra hji
      obtain ⟨m, n, hmn, h⟩ := fractions_dependent (b j) (b i)
      have h0 := hb.2 (Finsupp.single j m + Finsupp.single i n) (by
        have e := combination_common b (Finsupp.single j (1 : ℤ)) (Finsupp.single i 1) m n
        rw [combination_unit, combination_unit, Finsupp.smul_single, Finsupp.smul_single,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e
        exact e.trans h)
      have hj := DFunLike.congr_fun h0 j
      have hi := DFunLike.congr_fun h0 i
      simp [hji, Ne.symm hji] at hj hi
      exact hmn.elim (fun h => h hj) fun h => h hi
    obtain ⟨c, hc⟩ := hb.1 (b i / 2)
    have hs : c = Finsupp.single i (c i) := by
      ext j
      rw [only j, Finsupp.single_eq_same]
    rw [hs, combination_single] at hc
    exact half _ hi ⟨_, hc.symm⟩
  · rintro ⟨⟨x, y⟩, k, hk⟩
    have hk' : x + y = k + k := hk
    refine ⟨(k, x - k), Subtype.ext ?_, ?_⟩
    · change (k * 1 + (x - k) * 1, k * 1 + (x - k) * -1) = (x, y)
      ext
      · change k * 1 + (x - k) * 1 = x
        ring
      · change k * 1 + (x - k) * -1 = y
        omega
    · rintro ⟨a, b⟩ h
      have h' := congrArg Subtype.val h
      have h1 : a * 1 + b * 1 = x := congrArg Prod.fst h'
      have h2 : a * 1 + b * -1 = y := congrArg Prod.snd h'
      ext
      · change a = k
        omega
      · change b = x - k
        omega
  · ext
    · change x = k * 1 + (x - k) * 1
      ring
    · change y = k * 1 + (x - k) * -1
      omega

/-- The submodule `{0, 3}` of the ring `ℤ/6`. -/
def zeroThree : Submodule (ZMod 6) (ZMod 6) where
  carrier := {0, 3}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    revert a b
    change ∀ a b : ZMod 6, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → a + b = 0 ∨ a + b = 3
    decide
  smul_mem' r {a} ha := by
    revert r a
    change ∀ r a : ZMod 6, (a = 0 ∨ a = 3) → r * a = 0 ∨ r * a = 3
    decide

/-- Over the ring `ℤ/6` a finite module with a basis has a finite basis, with `n` elements say, and then it has
`6ⁿ` elements. -/
theorem card_of_basis {M I : Type*} [AddCommGroup M] [Module (ZMod 6) M] [Finite M] {b : I → M}
    (hb : IsBasis (ZMod 6) b) : Finite I ∧ Nat.card M = 6 ^ Nat.card I := by
  have bij : Function.Bijective (combination b : (I →₀ ZMod 6) → M) :=
    Function.bijective_iff_existsUnique _ |>.2 ((oneWay_iff _ b).2 hb)
  have fin : Finite (I →₀ ZMod 6) := Finite.of_injective _ bij.1
  have finI : Finite I := Finite.of_injective (fun i => (Finsupp.single i 1 : I →₀ ZMod 6))
    (Finsupp.single_left_injective (show (1 : ZMod 6) ≠ 0 by decide))
  refine ⟨finI, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_congr Finsupp.equivFunOnFinite,
    Nat.card_fun, Nat.card_zmod]

/-- Drill `dev.mod.free.basis.exactly-one-way/sizes-of-free-modules`. A finite module over `ℤ/6` with a basis of
`n` elements has `6ⁿ` elements, and every `n` occurs. So `1`, `6` and `36` are possible, and `2` and `12` are not.
There are modules with `2` and with `12` elements: `{0, 3}` inside the ring, and the pairs of an element of the ring
and one of `{0, 3}`. They have no basis. -/
theorem sizes_of_free_modules :
    (let Possible : ℕ → Prop := fun k => ∃ (M I : Type) (_ : AddCommGroup M) (_ : Module (ZMod 6) M)
        (b : I → M), Finite M ∧ IsBasis (ZMod 6) b ∧ Nat.card M = k
     (Possible 1 ∧ ¬ Possible 2 ∧ Possible 6 ∧ ¬ Possible 12 ∧ Possible 36) ∧
      ∀ k, Possible k ↔ ∃ n, k = 6 ^ n) ∧
    (∀ (M I : Type*) [AddCommGroup M] [Module (ZMod 6) M] [Finite M] (b : I → M),
      IsBasis (ZMod 6) b → Finite I ∧ Nat.card M = 6 ^ Nat.card I) ∧
    ((∀ x, x ∈ zeroThree ↔ x = 0 ∨ x = 3) ∧ Nat.card zeroThree = 2 ∧
      Nat.card (ZMod 6 × zeroThree) = 12 ∧
      (∀ (I : Type*) (b : I → zeroThree), ¬ IsBasis (ZMod 6) b) ∧
      ∀ (I : Type*) (b : I → ZMod 6 × zeroThree), ¬ IsBasis (ZMod 6) b) := by
  have two : ∀ n : ℕ, 2 ≠ 6 ^ n := by
    rintro (_ | n) h
    · norm_num at h
    · rw [pow_succ] at h
      omega
  have twelve : ∀ n : ℕ, 12 ≠ 6 ^ n := by
    rintro (_ | n) h
    · norm_num at h
    · rw [pow_succ] at h
      exact two n (by omega)
  have c2 : Nat.card zeroThree = 2 :=
    (Nat.card_coe_set_eq _).trans (Set.ncard_pair (a := (0 : ZMod 6)) (b := 3) (by decide))
  have c12 : Nat.card (ZMod 6 × zeroThree) = 12 := by rw [Nat.card_prod, Nat.card_zmod, c2]
  have iff : ∀ k, (∃ (M I : Type) (_ : AddCommGroup M) (_ : Module (ZMod 6) M)
      (b : I → M), Finite M ∧ IsBasis (ZMod 6) b ∧ Nat.card M = k) ↔ ∃ n, k = 6 ^ n := by
    intro k
    constructor
    · rintro ⟨M, I, _, _, b, _, hb, rfl⟩
      exact ⟨_, (card_of_basis hb).2⟩
    · rintro ⟨n, rfl⟩
      refine ⟨Fin n → ZMod 6, Fin n, inferInstance, inferInstance, unitColumn, inferInstance,
        standard.1, ?_⟩
      rw [(card_of_basis (standard (R := ZMod 6) (n := n)).1).2, Nat.card_fin]
  refine ⟨⟨⟨(iff 1).2 ⟨0, rfl⟩, fun h => ?_, (iff 6).2 ⟨1, rfl⟩, fun h => ?_, (iff 36).2 ⟨2, rfl⟩⟩,
      iff⟩, fun M I _ _ _ b hb => card_of_basis hb, fun _ => Iff.rfl, c2, c12, fun I b hb => ?_,
    fun I b hb => ?_⟩
  · obtain ⟨n, hn⟩ := (iff 2).1 h
    exact two n hn
  · obtain ⟨n, hn⟩ := (iff 12).1 h
    exact twelve n hn
  · exact two _ (c2.symm.trans (card_of_basis hb).2)
  · exact twelve _ (c12.symm.trans (card_of_basis hb).2)

end Arche.Drills.Items.ExactlyOneWay
