import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AnyValues

/-!
Certificates for the drills of `library/drills/dev.lin.bases.maps.any-values.yaml`.

The plane over a field `K` is `K × K`, and a linear map from it to the numbers is a `K`-linear map
`K × K →ₗ[K] K`. Where nothing else is said, `K` is any field of characteristic zero, so the rational,
the real and the complex numbers are all covered.
-/

open Polynomial Submodule

section General

variable {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

/-- On an independent family, finite or infinite, the values of a linear map can be chosen freely. -/
theorem exists_map_of_independent {v : ι → V} (hv : LinearIndependent K v) (w : ι → Y) :
    ∃ T : V →ₗ[K] Y, ∀ i, T (v i) = w i := by
  obtain ⟨T, hT⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr K w)
  refine ⟨T, fun i => ?_⟩
  have h := LinearMap.congr_fun hT (Module.Basis.span hv i)
  rw [Module.Basis.constr_basis] at h
  simpa [Module.Basis.span_apply] using h

/-- For every choice of values on a basis there is exactly one linear map. -/
theorem existsUnique_map (b : Module.Basis ι K V) (w : ι → Y) :
    ∃! T : V →ₗ[K] Y, ∀ i, T (b i) = w i :=
  ⟨b.constr K w, fun i => b.constr_basis K w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩

/-- A linear map is injective exactly when the images of a basis are independent. -/
theorem injective_iff_images (b : Module.Basis ι K V) (T : V →ₗ[K] Y) :
    Function.Injective T ↔ LinearIndependent K fun i => T (b i) := by
  refine ⟨fun h => b.linearIndependent.map' T (LinearMap.ker_eq_bot.2 h), fun h => ?_⟩
  have e : ∀ v, T v = Finsupp.linearCombination K (fun i => T (b i)) (b.repr v) := by
    intro v
    conv_lhs => rw [← b.linearCombination_repr v]
    rw [Finsupp.apply_linearCombination]
    rfl
  intro x y hxy
  rw [e, e] at hxy
  exact b.repr.injective (h hxy)

end General

/-! ### From a few values to all -/

/-- Drill `dev.lin.bases.maps.any-values/two-values`. Every linear map `T` from the plane to the numbers
with `T(1,1) = 5` and `T(1,-1) = -2` has `T(3,1) = 8` and `T(0,2) = 7`, and there is exactly one such
map. The two combinations of the explanation are proved too. -/
theorem two_values (K : Type*) [Field K] [CharZero K] :
    (∀ T : K × K →ₗ[K] K, T (1, 1) = 5 → T (1, -1) = -2 → T (3, 1) = 8 ∧ T (0, 2) = 7) ∧
    (∃! T : K × K →ₗ[K] K, T (1, 1) = 5 ∧ T (1, -1) = -2) ∧
    ((3, 1) : K × K) = (2 : K) • (1, 1) + (1 : K) • (1, -1) ∧
    ((0, 2) : K × K) = (1, 1) - (1, -1) := by
  have e1 : ((3, 1) : K × K) = (2 : K) • (1, 1) + (1 : K) • (1, -1) := by ext <;> norm_num
  have e2 : ((0, 2) : K × K) = (1, 1) - (1, -1) := by ext <;> norm_num
  refine ⟨fun T h1 h2 => ⟨?_, ?_⟩, ?_, e1, e2⟩
  · rw [e1, map_add, map_smul, map_smul, h1, h2]; norm_num
  · rw [e2, map_sub, h1, h2]; norm_num
  · refine ⟨(3 / 2 : K) • LinearMap.fst K K K + (7 / 2 : K) • LinearMap.snd K K K,
      ⟨by simp; norm_num, by simp; norm_num⟩, ?_⟩
    rintro T ⟨h1, h2⟩
    refine LinearMap.ext fun v => ?_
    have ev : v = ((v.1 + v.2) / 2) • ((1, 1) : K × K) + ((v.1 - v.2) / 2) • ((1, -1) : K × K) := by
      ext <;> simp <;> ring
    conv_lhs => rw [ev, map_add, map_smul, map_smul, h1, h2]
    simp
    ring

/-- `1` and `√2` are independent over the rational numbers. -/
theorem independent_one_sqrt_two : LinearIndependent ℚ ![(1 : ℝ), √2] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  simp only [Rat.smul_def, mul_one] at h
  have ht : t = 0 := by
    by_contra ht
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    refine irrational_sqrt_two ⟨-s / t, ?_⟩
    push_cast
    field_simp
    linarith
  subst ht
  simpa using h

/-- Drill `dev.lin.bases.maps.any-values/respects-sums`. Every function `f` on the real numbers with
`f(x + y) = f(x) + f(y)`, `f(1) = 2` and `f(√2) = 5` has `f(3/2) = 3` and `f(1 + √8) = 12`. It respects
multiples by rational numbers, and it is not of the form `f(x) = cx`. There is such a function. -/
theorem respects_sums :
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → f 1 = 2 → f √2 = 5 →
      (f (3 / 2) = 3 ∧ f (1 + √8) = 12) ∧
      (∀ (r : ℚ) (x : ℝ), f (r * x) = r * f x) ∧ ¬ ∃ c : ℝ, ∀ x, f x = c * x) ∧
    √8 = 2 * √2 ∧
    (∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ f 1 = 2 ∧ f √2 = 5) := by
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  refine ⟨fun f hf h1 h2 => ?_, h8, ?_⟩
  · have hr : ∀ (r : ℚ) (x : ℝ), f (r * x) = r * f x := by
      intro r x
      have := map_rat_smul (AddMonoidHom.mk' f hf) r x
      simpa [Rat.smul_def] using this
    refine ⟨⟨?_, ?_⟩, hr, ?_⟩
    · have := hr (3 / 2) 1
      push_cast at this
      rw [mul_one, h1] at this
      rw [this]; norm_num
    · have := hr 2 √2
      push_cast at this
      rw [hf, h8, this, h1, h2]; norm_num
    · rintro ⟨c, hc⟩
      have c2 : c = 2 := by rw [hc] at h1; linarith
      rw [hc, c2] at h2
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · obtain ⟨T, hT⟩ := exists_map_of_independent independent_one_sqrt_two ![(2 : ℝ), 5]
    exact ⟨T, map_add T, hT 0, hT 1⟩

/-- Drill `dev.lin.bases.maps.any-values/how-many-maps`. The scalars are a field with no elements but `0`
and `1`; then `1 + 1 = 0`. For every space `V` with a basis of two vectors and every space `Y` with `8`
vectors there are `64` linear maps from `V` to `Y`, and `42` of them are injective. The steps of the
explanation follow: every choice of two values belongs to exactly one linear map; the map is injective
exactly when the two values are independent; this means that the first is not `0` and the second is not a
multiple of the first; there are `7` vectors except `0`; and if `y` is one of them, then the vectors that
are not multiples of `y` are those different from `0` and from `y`, and there are `6`. -/
theorem how_many_maps {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (hK : ∀ a : K, a = 0 ∨ a = 1) (b : Module.Basis (Fin 2) K V)
    (hY : Nat.card Y = 8) :
    (Nat.card (V →ₗ[K] Y) = 64 ∧ Nat.card {T : V →ₗ[K] Y // Function.Injective T} = 42) ∧
    (1 + 1 : K) = 0 ∧
    (∀ w : Fin 2 → Y, ∃! T : V →ₗ[K] Y, ∀ i, T (b i) = w i) ∧
    (∀ T : V →ₗ[K] Y, Function.Injective T ↔ LinearIndependent K fun i => T (b i)) ∧
    (∀ w : Fin 2 → Y, LinearIndependent K w ↔ w 0 ≠ 0 ∧ ∀ a : K, w 1 ≠ a • w 0) ∧
    Nat.card {y : Y // y ≠ 0} = 7 ∧
    (∀ y : Y, y ≠ 0 → (∀ z : Y, (∀ a : K, z ≠ a • y) ↔ z ≠ 0 ∧ z ≠ y) ∧
      Nat.card {z : Y // ∀ a : K, z ≠ a • y} = 6) := by
  classical
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype Y := Fintype.ofFinite Y
  have hY' : Fintype.card Y = 8 := by rw [← Nat.card_eq_fintype_card, hY]
  have mult : ∀ y z : Y, (∀ a : K, z ≠ a • y) ↔ z ≠ 0 ∧ z ≠ y := by
    intro y z
    refine ⟨fun h => ⟨by simpa using h 0, by simpa using h 1⟩, fun h a => ?_⟩
    rcases hK a with rfl | rfl
    · simpa using h.1
    · simpa using h.2
  have indep : ∀ w : Fin 2 → Y, LinearIndependent K w ↔ w 0 ≠ 0 ∧ ∀ a : K, w 1 ≠ a • w 0 := by
    intro w
    have e : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    constructor
    · intro h
      have h0 := h.ne_zero 0
      rw [e, LinearIndependent.pair_iff' h0] at h
      exact ⟨h0, fun a => (h a).symm⟩
    · rintro ⟨h0, h⟩
      rw [e, LinearIndependent.pair_iff' h0]
      exact fun a => (h a).symm
  let E : (V →ₗ[K] Y) ≃ Y × Y := (b.constr K).symm.toEquiv.trans (finTwoArrowEquiv Y)
  have hE : ∀ T, E T = (T (b 0), T (b 1)) := fun T => rfl
  have inj : ∀ T : V →ₗ[K] Y, Function.Injective T ↔
      ((E T).1 ≠ 0 ∧ (E T).2 ≠ 0 ∧ (E T).2 ≠ (E T).1) := by
    intro T
    rw [injective_iff_images b, indep, mult, hE]
  have count : Nat.card {p : Y × Y // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1} = 42 := by
    let g : Y ≃ Fin 8 := Fintype.equivFinOfCardEq hY'
    have h8 : ∀ z : Fin 8,
        Fintype.card {p : Fin 8 × Fin 8 // p.1 ≠ z ∧ p.2 ≠ z ∧ p.2 ≠ p.1} = 42 := by decide
    rw [← h8 (g 0), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((g.prodCongr g).subtypeEquiv fun p => by simp)
  refine ⟨⟨?_, ?_⟩, ?_, existsUnique_map b, injective_iff_images b, indep, ?_,
    fun y hy => ⟨mult y, ?_⟩⟩
  · rw [Nat.card_congr E, Nat.card_prod, hY]
  · rw [Nat.card_congr (E.subtypeEquiv
      (q := fun p : Y × Y => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1) inj), count]
  · rcases hK (1 + 1) with h | h
    · exact h
    · simp at h
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hY', Fintype.card_subtype_eq]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (mult y)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have : (Finset.univ.filter fun z : Y => z ≠ 0 ∧ z ≠ y) = (Finset.univ.erase 0).erase y := by
      ext z; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simpa using hy), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, hY']

/-- The situation of `how_many_maps` occurs: the scalars `ZMod 2`, the plane over them, and the space of
triples, which has `8` vectors. -/
theorem how_many_maps_occurs :
    (∀ a : ZMod 2, a = 0 ∨ a = 1) ∧ Nonempty (Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2)) ∧
    Nat.card (Fin 3 → ZMod 2) = 8 :=
  ⟨by decide, ⟨Pi.basisFun _ _⟩, by simp⟩

/-! ### Which values are allowed? -/

/-- Drill `dev.lin.bases.maps.any-values/allowed-values`. There is a linear map from the plane to the
numbers with the values `1, 3, 2` at `(1,2), (2,1), (1,-1)`, one with `0, 0, 0` and one with
`3, 1, -2`; there is none with `1, 1, 1` and none with `2, 1, 1`. In general there is one exactly when
the third value is the second minus the first. The vectors satisfy `(2,1) - (1,2) = (1,-1)`, and for any
two values at `(1,2)` and `(2,1)` there is exactly one map, because these two are a basis: every vector
is a combination of them in exactly one way. -/
theorem allowed_values (K : Type*) [Field K] [CharZero K] :
    let Allowed := fun r s t : K => ∃ T : K × K →ₗ[K] K, T (1, 2) = r ∧ T (2, 1) = s ∧ T (1, -1) = t
    (Allowed 1 3 2 ∧ ¬ Allowed 1 1 1 ∧ Allowed 0 0 0 ∧ Allowed 3 1 (-2) ∧ ¬ Allowed 2 1 1) ∧
    (∀ r s t, Allowed r s t ↔ t = s - r) ∧
    ((2, 1) : K × K) - (1, 2) = (1, -1) ∧
    (∀ r s : K, ∃! T : K × K →ₗ[K] K, T (1, 2) = r ∧ T (2, 1) = s) ∧
    (∀ v : K × K, ∃! c : K × K, c.1 • ((1, 2) : K × K) + c.2 • ((2, 1) : K × K) = v) := by
  intro Allowed
  have rel : ((2, 1) : K × K) - (1, 2) = (1, -1) := by ext <;> norm_num
  have name : ∀ v : K × K, ((2 * v.2 - v.1) / 3) • ((1, 2) : K × K) +
      ((2 * v.1 - v.2) / 3) • ((2, 1) : K × K) = v := by
    intro v; ext <;> simp <;> ring
  have free : ∀ r s : K, ∃! T : K × K →ₗ[K] K, T (1, 2) = r ∧ T (2, 1) = s := by
    intro r s
    refine ⟨((2 * s - r) / 3) • LinearMap.fst K K K + ((2 * r - s) / 3) • LinearMap.snd K K K,
      ⟨by simp; ring, by simp; ring⟩, ?_⟩
    rintro T ⟨h1, h2⟩
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← name v, map_add, map_smul, map_smul, h1, h2]
    simp
    ring
  have key : ∀ r s t, Allowed r s t ↔ t = s - r := by
    intro r s t
    constructor
    · rintro ⟨T, h1, h2, h3⟩
      rw [← h3, ← rel, map_sub, h1, h2]
    · rintro rfl
      obtain ⟨T, ⟨h1, h2⟩, -⟩ := free r s
      exact ⟨T, h1, h2, by rw [← rel, map_sub, h1, h2]⟩
  refine ⟨?_, key, rel, free, fun v => ⟨((2 * v.2 - v.1) / 3, (2 * v.1 - v.2) / 3), name v, ?_⟩⟩
  · simp only [key]
    norm_num
  · rintro ⟨c, d⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp at h1 h2
    ext
    · simp only [← h1, ← h2]; ring
    · simp only [← h1, ← h2]; ring

/-- Drill `dev.lin.bases.maps.any-values/agree-on-spanning`. Over any field, two linear maps from `V` to
`Y` with the same value at every vector of a set that spans `V` are equal. The set may be infinite and
dependent. The reason: every vector is a combination of vectors of the set, and every linear map sends it
to the same combination of the values. The last part is the last sentence of the explanation: if `Y` has a
vector other than `0`, then all choices of values on a family are possible exactly when the family is
independent. -/
theorem agree_on_spanning {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] :
    (∀ s : Set V, span K s = ⊤ → ∀ S T : V →ₗ[K] Y, (∀ x ∈ s, S x = T x) → S = T) ∧
    (∀ s : Set V, span K s = ⊤ → ∀ v : V, ∃ c : V →₀ K, (c.support : Set V) ⊆ s ∧
      ∑ x ∈ c.support, c x • x = v ∧
      ∀ T : V →ₗ[K] Y, T v = ∑ x ∈ c.support, c x • T x) ∧
    (∀ (ι : Type*) (v : ι → V), Nontrivial Y →
      ((∀ w : ι → Y, ∃ T : V →ₗ[K] Y, ∀ i, T (v i) = w i) ↔ LinearIndependent K v)) := by
  classical
  refine ⟨fun s hs S T h => LinearMap.ext_on hs h, fun s hs v => ?_, fun ι v hY => ⟨fun h => ?_,
    exists_map_of_independent⟩⟩
  · obtain ⟨c, hc, hv⟩ := mem_span_set.1 (hs ▸ mem_top : v ∈ span K s)
    refine ⟨c, hc, hv, fun T => ?_⟩
    rw [← hv, Finsupp.sum, map_sum]
    simp only [map_smul]
  · obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    rw [linearIndependent_iff']
    intro t c hc k hk
    obtain ⟨T, hT⟩ := h (Pi.single k y)
    have := congrArg T hc
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem k hk] at this
    · rw [map_smul, hT, Pi.single_eq_same] at this
      exact (smul_eq_zero.1 this).resolve_right hy
    · intro i _ hi
      rw [map_smul, hT, Pi.single_eq_of_ne hi, smul_zero]

/-! ### What becomes of the basis? -/

/-- Polynomials that are not `0` and whose degrees are all different are independent. -/
theorem independent_of_degrees {ι : Type*} (w : ι → ℚ[X]) (h0 : ∀ i, w i ≠ 0)
    (hd : Function.Injective fun i => (w i).natDegree) : LinearIndependent ℚ w := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hsum := degree_sum_eq_of_disjoint (fun j => g j • w j) s (by
    rintro j ⟨-, hj⟩ k ⟨-, hk⟩ hjk h
    have gj : g j ≠ 0 := fun e => hj (by simp [e])
    have gk : g k ≠ 0 := fun e => hk (by simp [e])
    have h' := natDegree_eq_of_degree_eq h
    rw [natDegree_smul _ gj, natDegree_smul _ gk] at h'
    exact hjk (hd h'))
  rw [hg, degree_zero] at hsum
  have hle := Finset.le_sup (f := fun j => degree (g j • w j)) hi
  rw [← hsum, le_bot_iff, degree_eq_bot] at hle
  exact (smul_ne_zero hgi (h0 i)) hle

/-- Drill `dev.lin.bases.maps.any-values/powers-to-where`. Any values at `1, x, x², …` belong to exactly
one linear map from the space of all polynomials with rational coefficients to itself. The maps with
`xⁿ ↦ xⁿ + xⁿ⁺¹`, `xⁿ ↦ 2ⁿxⁿ` and `xⁿ ↦ (x + 1)ⁿ` are injective; those with `xⁿ ↦ xⁿ - 1` and `xⁿ ↦ 1`
are not. The steps of the explanation follow: a map is injective exactly when the images of the powers are
independent; polynomials that are not `0` and have different degrees are independent; `xⁿ + xⁿ⁺¹` has the
degree `n + 1`, while `2ⁿxⁿ`, which is `(2x)ⁿ`, and `(x + 1)ⁿ` have the degree `n`, and none of them is
`0`; so the three families are independent. The second map sends `1`, which is not `0`, to `0`, and the
last sends `x - 1`, which is not `0`, to `0`. -/
theorem powers_to_where :
    (∀ w : ℕ → ℚ[X], ∃! T : ℚ[X] →ₗ[ℚ] ℚ[X], ∀ n, T (X ^ n) = w n) ∧
    ((∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n, T (X ^ n) = X ^ n + X ^ (n + 1)) → Function.Injective T) ∧
      (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n, T (X ^ n) = X ^ n - 1) →
        ¬ Function.Injective T ∧ T 1 = 0) ∧
      (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n, T (X ^ n) = (2 : ℚ[X]) ^ n * X ^ n) → Function.Injective T) ∧
      (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n, T (X ^ n) = (X + 1) ^ n) → Function.Injective T) ∧
      (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n, T (X ^ n) = 1) →
        ¬ Function.Injective T ∧ T (X - 1) = 0)) ∧
    (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X],
      Function.Injective T ↔ LinearIndependent ℚ fun n : ℕ => T (X ^ n)) ∧
    (∀ w : ℕ → ℚ[X], (∀ n, w n ≠ 0) → (∀ m n, m ≠ n → (w m).natDegree ≠ (w n).natDegree) →
      LinearIndependent ℚ w) ∧
    (∀ n : ℕ, (X ^ n + X ^ (n + 1) : ℚ[X]) ≠ 0 ∧ (X ^ n + X ^ (n + 1) : ℚ[X]).natDegree = n + 1) ∧
    (∀ n : ℕ, (2 ^ n * X ^ n : ℚ[X]) = (2 * X) ^ n ∧ ((2 * X) ^ n : ℚ[X]) ≠ 0 ∧
      ((2 * X) ^ n : ℚ[X]).natDegree = n) ∧
    (∀ n : ℕ, ((X + 1) ^ n : ℚ[X]) ≠ 0 ∧ ((X + 1) ^ n : ℚ[X]).natDegree = n) ∧
    (LinearIndependent ℚ (fun n : ℕ => (X ^ n + X ^ (n + 1) : ℚ[X])) ∧
      LinearIndependent ℚ (fun n : ℕ => ((2 * X) ^ n : ℚ[X])) ∧
      LinearIndependent ℚ (fun n : ℕ => ((X + 1) ^ n : ℚ[X]))) ∧
    (1 : ℚ[X]) ≠ 0 ∧ (X - 1 : ℚ[X]) ≠ 0 := by
  have hb : ∀ n, basisMonomials ℚ n = X ^ n := fun n => by simp [← X_pow_eq_monomial]
  have hinj : ∀ T : ℚ[X] →ₗ[ℚ] ℚ[X],
      Function.Injective T ↔ LinearIndependent ℚ fun n : ℕ => T (X ^ n) := by
    intro T
    rw [injective_iff_images (basisMonomials ℚ) T]
    simp only [hb]
  have hdeg : ∀ w : ℕ → ℚ[X], (∀ n, w n ≠ 0) →
      (∀ m n, m ≠ n → (w m).natDegree ≠ (w n).natDegree) → LinearIndependent ℚ w :=
    fun w h0 hd => independent_of_degrees w h0 fun m n h => by_contra fun hmn => hd m n hmn h
  have hX1 : (X + 1 : ℚ[X]) ≠ 0 := X_add_C_ne_zero (1 : ℚ)
  have d1 : ∀ n : ℕ, (X ^ n + X ^ (n + 1) : ℚ[X]) ≠ 0 ∧
      (X ^ n + X ^ (n + 1) : ℚ[X]).natDegree = n + 1 := by
    intro n
    have e : (X ^ n + X ^ (n + 1) : ℚ[X]) = X ^ n * (X + 1) := by ring
    rw [e, natDegree_mul (pow_ne_zero n X_ne_zero) hX1, natDegree_X_pow, ← C_1, natDegree_X_add_C]
    exact ⟨mul_ne_zero (pow_ne_zero n X_ne_zero) (C_1 (R := ℚ) ▸ hX1), rfl⟩
  have d2 : ∀ n : ℕ, (2 ^ n * X ^ n : ℚ[X]) = (2 * X) ^ n ∧ ((2 * X) ^ n : ℚ[X]) ≠ 0 ∧
      ((2 * X) ^ n : ℚ[X]).natDegree = n := by
    intro n
    refine ⟨(mul_pow _ _ _).symm, pow_ne_zero n (mul_ne_zero two_ne_zero X_ne_zero), ?_⟩
    rw [natDegree_pow, show (2 * X : ℚ[X]) = C 2 * X by rw [map_ofNat], natDegree_C_mul_X _ two_ne_zero,
      mul_one]
  have d3 : ∀ n : ℕ, ((X + 1) ^ n : ℚ[X]) ≠ 0 ∧ ((X + 1) ^ n : ℚ[X]).natDegree = n := by
    intro n
    refine ⟨pow_ne_zero n hX1, ?_⟩
    rw [natDegree_pow, ← C_1, natDegree_X_add_C, mul_one]
  have i1 := hdeg _ (fun n => (d1 n).1) fun m n h => by
    rw [(d1 m).2, (d1 n).2]; omega
  have i2 := hdeg _ (fun n => (d2 n).2.1) fun m n h => by
    rwa [(d2 m).2.2, (d2 n).2.2]
  have i3 := hdeg _ (fun n => (d3 n).1) fun m n h => by
    rwa [(d3 m).2, (d3 n).2]
  have hX : (X - 1 : ℚ[X]) ≠ 0 := X_sub_C_ne_zero (1 : ℚ)
  refine ⟨fun w => ?_, ⟨fun T h => ?_, fun T h => ?_, fun T h => ?_, fun T h => ?_,
    fun T h => ?_⟩, hinj, hdeg, d1, d2, d3, ⟨i1, i2, i3⟩, one_ne_zero, hX⟩
  · simpa only [hb] using existsUnique_map (basisMonomials ℚ) w
  · rw [hinj]; simpa only [h] using i1
  · have h0 : T 1 = 0 := by simpa using h 0
    exact ⟨fun hT => one_ne_zero (hT (h0.trans (map_zero T).symm)), h0⟩
  · rw [hinj]; simpa only [h, (d2 _).1] using i2
  · rw [hinj]; simpa only [h] using i3
  · have h0 : T (X - 1) = 0 := by
      have h1 := h 1
      have h2 := h 0
      rw [pow_one] at h1
      rw [pow_zero] at h2
      rw [map_sub, h1, h2, sub_self]
    exact ⟨fun hT => hX (hT (h0.trans (map_zero T).symm)), h0⟩

end Arche.Drills.Items.AnyValues
