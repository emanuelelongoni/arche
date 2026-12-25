import Arche.Drills.Items.RoomToDivide
import Arche.Lessons.First.W7Embeddings.EgCount
import Arche.Lessons.First.W7Embeddings.FalseExtend
import Arche.Lessons.First.W7Embeddings.Factorial
import Arche.Lessons.First.W7Symmetry.HowMany
import Arche.Lessons.First.W7Symmetry.Square
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.fld.embeddings.splitting-unique.no-preferred-root.yaml`.

`K⟮a⟯` is the smallest field that contains `K` and `a`, `E →ₐ[K] Ω` is the set of the embeddings of
`E` into `Ω` over `K`, and `E ≃ₐ[K] Ω` that of the isomorphisms over `K`. `finrank K L` is `[L : K]`;
in Mathlib it is `0` for an infinite dimension.
-/

namespace Arche.Drills.Items.NoPreferredRoot

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Drills.Items.RoomToDivide (cbrt cbrt_cube)
open W7Extensions.SamePolynomial (ω)
open Complex (I)

universe u v w

noncomputable section

/-! ### Embeddings are roots -/

/-- The embeddings of `K(a)` over `K` are as many as the roots of the minimal polynomial. -/
theorem card_embeddings {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E] {a : E}
    (ha : IsIntegral K a) (Ω : Type w) [Field Ω] [Algebra K Ω] :
    Nat.card (K⟮a⟯ →ₐ[K] Ω) = {x : Ω | aeval x (minpoly K a) = 0}.ncard := by
  rw [Nat.card_congr (algHomAdjoinIntegralEquiv K ha)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [mem_aroots, and_iff_right (minpoly.ne_zero ha)]
    rfl)

theorem minpoly_fourth {F : Type v} [Field F] [Algebra ℚ F] {r : F} (hr : r ^ 4 = 2) :
    IsIntegral ℚ r ∧ minpoly ℚ r = X ^ 4 - C 2 := by
  have hm : (X ^ 4 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have h0 : aeval r (X ^ 4 - C 2 : ℚ[X]) = 0 := by simp [hr]
  exact ⟨⟨_, hm, h0⟩,
    (minpoly.eq_of_irreducible_of_monic FourthRoot.quartic_irreducible h0 hm).symm⟩

theorem ns_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨q, hq⟩
  nlinarith [mul_self_nonneg q]

theorem minpoly_I : IsIntegral ℚ I ∧ minpoly ℚ I = X ^ 2 + 1 := by
  obtain ⟨h1, h2, -⟩ := OneRoot.square ns_neg_one (s := I) (by simp)
  exact ⟨h1.isIntegral, by rw [h2]; simp⟩

/-- Exactly two real numbers have the fourth power `2`. -/
theorem real_fourth {r : ℝ} (h0 : 0 < r) (hr : r ^ 4 = 2) (x : ℝ) : x ^ 4 = 2 ↔ x = r ∨ x = -r := by
  constructor
  · intro hx
    have h : (x ^ 2) ^ 2 = (r ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul, hx, hr]
    have h2 : x ^ 2 = r ^ 2 := (sq_eq_sq₀ (sq_nonneg x) (sq_nonneg r)).1 h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
  · rintro (rfl | rfl)
    · exact hr
    · rw [← hr]; ring

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/count-embeddings`. The four numbers
are `4, 2, 1, 0`, for the positive real `r` with `r⁴ = 2` and the real `c` with `c³ = 2`; there are
such numbers. Then the explanation: embeddings over `K` are counted by the roots of the minimal
polynomial in the target, the three minimal polynomials, and the number of their roots there. -/
theorem count_embeddings :
    (∀ r c : ℝ, 0 < r → r ^ 4 = 2 → c ^ 3 = 2 →
      (Nat.card (ℚ⟮r⟯ →ₐ[ℚ] ℂ) = 4 ∧ Nat.card (ℚ⟮r⟯ →ₐ[ℚ] ℝ) = 2 ∧
        Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℚ⟮c⟯) = 1 ∧ Nat.card (ℚ⟮I⟯ →ₐ[ℚ] ℝ) = 0) ∧
      (minpoly ℚ r = X ^ 4 - C 2 ∧ minpoly ℚ c = X ^ 3 - C 2 ∧ minpoly ℚ I = X ^ 2 + 1) ∧
      {z : ℂ | z ^ 4 = 2}.ncard = 4 ∧ {x : ℝ | x ^ 4 = 2}.ncard = 2 ∧
      {x : ℚ⟮c⟯ | x ^ 3 = 2}.ncard = 1 ∧ ∀ x : ℝ, x ^ 2 + 1 ≠ 0) ∧
    (∃ r c : ℝ, 0 < r ∧ r ^ 4 = 2 ∧ c ^ 3 = 2) ∧
    (∀ (K : Type u) (E : Type v) (Ω : Type w) [Field K] [Field E] [Field Ω] [Algebra K E]
      [Algebra K Ω] (a : E), IsAlgebraic K a →
      Nat.card (K⟮a⟯ →ₐ[K] Ω) = {x : Ω | aeval x (minpoly K a) = 0}.ncard) := by
  refine ⟨fun r c h0 hr hc => ?_,
    ⟨FalseExtend.g, cbrt, Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)), FalseExtend.g_four,
      cbrt_cube⟩, fun K E Ω _ _ _ _ _ a ha => card_embeddings ha.isIntegral Ω⟩
  obtain ⟨ir, mr⟩ := minpoly_fourth hr
  obtain ⟨ac, mc, -⟩ := OneRoot.cubic hc
  obtain ⟨iI, mI⟩ := minpoly_I
  have n4 : {z : ℂ | z ^ 4 = 2}.ncard = 4 := by
    classical
    have hz := Complex.isPrimitiveRoot_exp 4 (by norm_num)
    have hs : {z : ℂ | z ^ 4 = 2} = ((nthRoots 4 (2 : ℂ)).toFinset : Set ℂ) := by
      ext z
      simp [mem_nthRoots]
    have hr' : (r : ℂ) ^ 4 = 2 := by exact_mod_cast hr
    rw [hs, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hz.nthRoots_nodup two_ne_zero),
      hz.card_nthRoots, ite_eq_left ⟨_, hr'⟩]
  have n2 : {x : ℝ | x ^ 4 = 2}.ncard = 2 := by
    have : {x : ℝ | x ^ 4 = 2} = {r, -r} := Set.ext fun x => real_fourth h0 hr x
    rw [this, Set.ncard_pair (by linarith)]
  have n1 : {x : ℚ⟮c⟯ | x ^ 3 = 2}.ncard = 1 := by
    refine Set.ncard_eq_one.2 ⟨⟨c, mem_adjoin_simple_self ℚ c⟩, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
    · exact Subtype.ext (EgCount.real_unique (congrArg Subtype.val hx) hc)
    · rintro rfl
      exact Subtype.ext hc
  have n0 (x : ℝ) : x ^ 2 + 1 ≠ 0 := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨mr, mc, mI⟩, n4, n2, n1, n0⟩
  · rw [card_embeddings ir, mr]
    refine Eq.trans ?_ n4
    simp [sub_eq_zero]
  · rw [card_embeddings ir, mr]
    refine Eq.trans ?_ n2
    simp [sub_eq_zero]
  · rw [card_embeddings ac.isIntegral, mc]
    refine Eq.trans ?_ n1
    simp [sub_eq_zero]
  · rw [card_embeddings iI, mI]
    simp [n0]

/-- `√2` as an element of `ℚ(√2)`. -/
abbrev root2 : ℚ⟮√(2 : ℝ)⟯ := ⟨√2, mem_adjoin_simple_self ℚ _⟩

theorem sq2 : √(2 : ℝ) ^ 2 = 2 := W7Extensions.FourNumbers.sq2

/-- `p + q√2` determines `p` and `q`. -/
theorem coords2 {p q p' q' : ℚ} (h : (p : ℝ) + q * √2 = p' + q' * √2) : p = p' ∧ q = q' :=
  FalseExtend.unique sq2 h

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/image-of-an-inverse`. There is
exactly one embedding `τ` with `τ(√2) = -√2`, and for it `τ(1/(√2 - 1)) = p + q√2` with rational
`p, q` exactly for `p = 1`, `q = -1`. Then both calculations of the explanation. -/
theorem image_of_an_inverse :
    (∃! τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ, τ root2 = -√2) ∧
    (∀ τ : ℚ⟮√(2 : ℝ)⟯ →+* ℝ, τ root2 = -√2 →
      (∀ p q : ℚ, τ (1 / (root2 - 1)) = p + q * √2 ↔ p = 1 ∧ q = -1) ∧
      τ (1 / (root2 - 1)) = 1 - √2 ∧ τ (1 / (root2 - 1)) = 1 / (-√2 - 1)) ∧
    (√2 - 1) * (√2 + 1) = (1 : ℝ) ∧ 1 / (√2 - 1) = 1 + √(2 : ℝ) ∧ 1 / (-√2 - 1) = 1 - √(2 : ℝ) := by
  have key : (√2 - 1) * (√2 + 1) = (1 : ℝ) := by linear_combination sq2
  have k1 : 1 / (√2 - 1) = 1 + √(2 : ℝ) := by
    rw [div_eq_iff (left_ne_zero_of_mul_eq_one key)]; linear_combination -key
  have k2 : 1 / (-√2 - 1) = 1 - √(2 : ℝ) := by
    have h : (1 - √2) * (-√2 - 1) = (1 : ℝ) := by linear_combination sq2
    rw [div_eq_iff (right_ne_zero_of_mul_eq_one h), h]
  refine ⟨?_, fun τ hτ => ?_, key, k1, k2⟩
  · obtain ⟨ha, hm, -⟩ := OneRoot.square FalseExtend.ns2 (s := √(2 : ℝ)) (by rw [sq2, map_ofNat])
    obtain ⟨τ, hτ⟩ := OneRoot.occurs (σ := algebraMap ℚ ℝ) (b := -√2) ha (by simp [hm])
    refine ⟨τ.1, hτ, fun ρ hρ => ?_⟩
    exact congrArg Subtype.val
      (OneRoot.determined ha (τ := ⟨ρ, fun c => by simp⟩) (τ' := τ) (hρ.trans hτ.symm))
  · have h2 : τ (1 / (root2 - 1)) = 1 / (-√2 - 1) := by
      rw [map_div₀, map_sub, map_one, hτ]
    refine ⟨fun p q => ?_, h2.trans k2, h2⟩
    rw [h2, k2]
    constructor
    · intro h
      obtain ⟨h1, h3⟩ := coords2 (p := 1) (q := -1) (p' := p) (q' := q) (by rw [← h]; push_cast; ring)
      exact ⟨h1.symm, h3.symm⟩
    · rintro ⟨rfl, rfl⟩
      push_cast; ring

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/roots-that-come-together`, for the
real number `c` with `c³ = 2`. Every polynomial over `ℚ` that vanishes at `c` vanishes at `ωc` and at
`ω²c`; this fails for `-c` and for `ω`. Then the explanation: the cubes, the minimal polynomial of
`c`, that it divides each such `f`, its three different roots, and that no number except these three
is a root of every such `f`. -/
theorem roots_that_come_together (c : ℝ) (hc : c ^ 3 = 2) :
    ((¬ ∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval (-c : ℂ) f = 0) ∧
      (∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval (ω * c) f = 0) ∧
      (¬ ∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval ω f = 0) ∧
      ∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval (ω ^ 2 * c) f = 0) ∧
    ω = Complex.exp (2 * Real.pi * I / 3) ∧ ω ^ 3 = 1 ∧ (-c : ℂ) ^ 3 = -2 ∧
    minpoly ℚ (c : ℂ) = X ^ 3 - C 2 ∧
    (∀ f : ℚ[X], aeval (c : ℂ) f = 0 → X ^ 3 - C 2 ∣ f) ∧
    (∀ z : ℂ, aeval z (X ^ 3 - C 2 : ℚ[X]) = 0 ↔ z = c ∨ z = ω * c ∨ z = ω ^ 2 * c) ∧
    ((c : ℂ) ≠ ω * c ∧ (c : ℂ) ≠ ω ^ 2 * c ∧ ω * c ≠ ω ^ 2 * c) ∧
    ∀ z : ℂ, (∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval z f = 0) ↔
      z = c ∨ z = ω * c ∨ z = ω ^ 2 * c := by
  have hω := W7Extensions.SamePolynomial.ω_primitive
  have w3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hc' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc
  have c0 : (c : ℂ) ≠ 0 := by
    intro h
    rw [h] at hc'
    norm_num at hc'
  have hm := (OneRoot.cubic hc').2.1
  have ev (z : ℂ) : aeval z (X ^ 3 - C 2 : ℚ[X]) = z ^ 3 - 2 := by simp
  have dvd (f : ℚ[X]) (hf : aeval (c : ℂ) f = 0) : X ^ 3 - C 2 ∣ f := hm ▸ minpoly.dvd ℚ _ hf
  have w1 : ω - 1 ≠ 0 := sub_ne_zero.2 (hω.ne_one (by norm_num))
  have quad : ω ^ 2 + ω + 1 = 0 := by
    apply mul_left_cancel₀ w1
    linear_combination w3
  have roots (z : ℂ) : aeval z (X ^ 3 - C 2 : ℚ[X]) = 0 ↔ z = c ∨ z = ω * c ∨ z = ω ^ 2 * c := by
    rw [ev]
    constructor
    · intro h
      have : (z - c) * ((z - ω * c) * (z - ω ^ 2 * c)) = 0 := by
        linear_combination h - hc' + (z * c ^ 2 - z ^ 2 * c) * quad + (z * c ^ 2 - c ^ 3) * w3
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (sub_eq_zero.1 h)
      · exact .inr ((mul_eq_zero.1 h).imp sub_eq_zero.1 sub_eq_zero.1)
    · rintro (rfl | rfl | rfl)
      · linear_combination hc'
      · linear_combination ω ^ 3 * hc' + 2 * w3
      · linear_combination ω ^ 6 * hc' + 2 * (ω ^ 3 + 1) * w3
  have all (z : ℂ) : (∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval z f = 0) ↔
      z = c ∨ z = ω * c ∨ z = ω ^ 2 * c := by
    rw [← roots]
    refine ⟨fun h => h _ ((roots _).2 (.inl rfl)), fun h f hf => ?_⟩
    obtain ⟨g, rfl⟩ := dvd f hf
    rw [map_mul, h, zero_mul]
  have test (z : ℂ) (h : ∀ f : ℚ[X], aeval (c : ℂ) f = 0 → aeval z f = 0) : z ^ 3 = 2 := by
    have := (roots z).2 ((all z).1 h)
    rw [ev] at this
    linear_combination this
  have m3 : (-c : ℂ) ^ 3 = -2 := by linear_combination -hc'
  refine ⟨⟨fun h => ?_, (all _).2 (.inr (.inl rfl)), fun h => ?_, (all _).2 (.inr (.inr rfl))⟩,
    rfl, w3, m3, hm, dvd, roots, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, all⟩
  · have := test _ h
    rw [m3] at this
    norm_num at this
  · have := test _ h
    rw [w3] at this
    norm_num at this
  · exact mul_ne_zero w1 c0 (by linear_combination -h)
  · refine mul_ne_zero (sub_ne_zero.2 (hω.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num :
      2 < 3))) c0 (by linear_combination -h)
  · exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one
      (show ω * ω ^ 2 = 1 by linear_combination w3)) w1) c0 (by linear_combination -h)

/-! ### Does the map extend? -/

/-- `√2`, `√3`, `∛2`, `∜2` and `√(1 + √2)` as complex numbers. -/
abbrev s2 : ℂ := ((√2 : ℝ) : ℂ)
@[inherit_doc s2] abbrev s3 : ℂ := ((√3 : ℝ) : ℂ)
@[inherit_doc s2] abbrev c2 : ℂ := (cbrt : ℂ)
@[inherit_doc s2] abbrev g2 : ℂ := (FalseExtend.g : ℂ)
@[inherit_doc s2] abbrev t2 : ℂ := ((√(1 + √2) : ℝ) : ℂ)

/-- `ℚ(√2)` inside `ℂ`. -/
abbrev M2 : IntermediateField ℚ ℂ := ℚ⟮s2⟯

/-- `√2` as an element of `ℚ(√2)`. -/
abbrev r2 : M2 := ⟨s2, mem_adjoin_simple_self ℚ _⟩

/-- `σ` is the restriction of the automorphism `ρ` of `L`: the field `L` contains `ℚ(√2)`, and `ρ`
and `σ` have the same values there. -/
def Restricts (σ : M2 ≃+* M2) (L : IntermediateField ℚ ℂ) (ρ : L ≃+* L) : Prop :=
  ∃ h : M2 ≤ L, ∀ x : M2, (ρ ⟨x, h x.2⟩ : ℂ) = σ x

theorem s2_sq : s2 ^ 2 = 2 := by exact_mod_cast sq2
theorem s3_sq : s3 ^ 2 = 3 := by exact_mod_cast W7Extensions.FourNumbers.sq3
theorem c2_cube : c2 ^ 3 = 2 := by exact_mod_cast cbrt_cube
theorem g2_sq : g2 ^ 2 = s2 := by exact_mod_cast FalseExtend.g_sq
theorem t2_sq : t2 ^ 2 = 1 + s2 := by
  have : √(1 + √2) ^ 2 = 1 + √(2 : ℝ) := Real.sq_sqrt (by positivity)
  rw [t2, ← Complex.ofReal_pow, this, Complex.ofReal_add, Complex.ofReal_one]

/-- If all generators of `L` are real, all elements are. -/
theorem real_of_mem {S : Set ℂ} (hS : ∀ s ∈ S, ∃ r : ℝ, (r : ℂ) = s) {x : ℂ}
    (hx : x ∈ adjoin ℚ S) : ∃ r : ℝ, (r : ℂ) = x := by
  let R : IntermediateField ℚ ℂ := (Complex.ofRealAm.restrictScalars ℚ).fieldRange
  have h : adjoin ℚ S ≤ R := adjoin_le_iff.2 hS
  exact h hx

/-- One more element: an embedding of `E` into `ℂ` extends to `E(b)` for each root of the carried
minimal polynomial. -/
theorem lift_one {E F : IntermediateField ℚ ℂ} (τ : E →+* ℂ) {b c : ℂ} (hb : IsAlgebraic E b)
    (hc : ((minpoly E b).map τ).eval c = 0) (hF : E⟮b⟯.restrictScalars ℚ = F) :
    ∃ τ' : F →+* ℂ, (∀ (x : E) (hx : (x : ℂ) ∈ F), τ' ⟨x, hx⟩ = τ x) ∧
      ∀ h : b ∈ F, τ' ⟨b, h⟩ = c := by
  subst hF
  obtain ⟨τ', h⟩ := OneRoot.occurs hb hc
  exact ⟨τ'.1, fun x _ => τ'.2 x, fun _ => h⟩

/-- An embedding of `L` into `ℂ` that sends the generators into `L` is an automorphism of `L`. -/
theorem automorphism {S : Set ℂ} (fin : FiniteDimensional ℚ (adjoin ℚ S))
    (τ : adjoin ℚ S →+* ℂ) (h : ∀ (x : adjoin ℚ S), (x : ℂ) ∈ S → τ x ∈ adjoin ℚ S) :
    ∃ ρ : adjoin ℚ S ≃+* adjoin ℚ S, ∀ x, (ρ x : ℂ) = τ x := by
  let τq : adjoin ℚ S →ₐ[ℚ] ℂ := RingHom.toRatAlgHom τ
  have top : (⊤ : IntermediateField ℚ (adjoin ℚ S)) ≤ (adjoin ℚ S).comap τq := by
    rintro x -
    have hx : (x : ℂ) ∈ IntermediateField.lift ((adjoin ℚ S).comap τq) := by
      refine adjoin_le_iff.2 (fun y hy => ?_) x.2
      exact (mem_lift (⟨y, subset_adjoin ℚ S hy⟩ : adjoin ℚ S)).2 (h _ hy)
    exact (mem_lift x).1 hx
  let φ : adjoin ℚ S →ₐ[ℚ] adjoin ℚ S :=
    τq.codRestrict (adjoin ℚ S).toSubalgebra fun x => top (mem_top (x := x))
  exact ⟨(AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)).toRingEquiv,
    fun _ => rfl⟩

/-- `ℚ(√2)(b)` is generated over `ℚ` by `√2` and `b`. -/
theorem pair (a b : ℂ) : ℚ⟮a⟯⟮b⟯.restrictScalars ℚ = adjoin ℚ {a, b} :=
  adjoin_simple_adjoin_simple ℚ _ _

theorem fin_of (S : Set ℂ) (hS : S.Finite) (h : ∀ x ∈ S, IsIntegral ℚ x) :
    FiniteDimensional ℚ (adjoin ℚ S) := by
  have := hS.to_subtype
  exact finiteDimensional_adjoin h

theorem root_int {x : ℂ} {n : ℕ} (hn : n ≠ 0) (q : ℚ) (h : x ^ n = q) : IsIntegral ℚ x :=
  ⟨X ^ n - C q, monic_X_pow_sub_C q hn, by simp [h]⟩

theorem deg2 : finrank ℚ M2 = 2 :=
  (OneRoot.square FalseExtend.ns2 (s := s2) (by rw [s2_sq, map_ofNat])).2.2

instance : FiniteDimensional ℚ M2 := FiniteDimensional.of_finrank_pos (by rw [deg2]; norm_num)

theorem mem_M2 {x : ℂ} : x ∈ M2 ↔ ∃ p q : ℚ, x = p + q * s2 := by
  rw [W7Extensions.Quadratic.mem_iff FalseExtend.ns2 (by rw [s2_sq, map_ofNat])]
  simp

/-- `√3` has over `ℚ(√2)` still the minimal polynomial `X² - 3`. -/
theorem min3 : IsAlgebraic M2 s3 ∧ minpoly M2 s3 = X ^ 2 - C 3 := by
  have ns : ¬ IsSquare (3 : M2) := by
    rintro ⟨z, hz⟩
    obtain ⟨p, q, h⟩ := mem_M2.1 z.2
    refine W7Extensions.FourNumbers.no_solution p q ?_
    have h1 : (3 : ℂ) = z * z := congrArg Subtype.val hz
    rw [h] at h1
    have h2 : ((p : ℝ) + q * √2) * (p + q * √2) = 3 := by
      apply Complex.ofReal_injective
      push_cast
      exact h1.symm
    rw [sq, h2]
  obtain ⟨h1, h2, -⟩ := OneRoot.square ns (s := s3) (by rw [s3_sq, map_ofNat])
  exact ⟨h1, h2⟩

/-- `∛2` has over `ℚ(√2)` still the minimal polynomial `X³ - 2`. -/
theorem min_cbrt : IsAlgebraic M2 c2 ∧ minpoly M2 c2 = X ^ 3 - C 2 := by
  have hm : (X ^ 3 - C 2 : M2[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hd : (X ^ 3 - C 2 : M2[X]).natDegree = 3 := natDegree_X_pow_sub_C _
  have irr : Irreducible (X ^ 3 - C 2 : M2[X]) := by
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx3 : x ^ 3 = 2 := by simpa [sub_eq_zero] using ((mem_roots hm.ne_zero).1 hx)
    have h3 := (OneRoot.cubic hx3).2.2
    have := finrank_mul_finrank ℚ ℚ⟮x⟯ M2
    rw [deg2, h3] at this
    omega
  have h0 : aeval c2 (X ^ 3 - C 2 : M2[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, c2_cube, sub_self]
  exact ⟨⟨_, hm.ne_zero, h0⟩, (minpoly.eq_of_irreducible_of_monic irr h0 hm).symm⟩

/-- `∜2` has over `ℚ(√2)` the minimal polynomial `X² - √2`. -/
theorem min_fourth : IsAlgebraic M2 g2 ∧ minpoly M2 g2 = X ^ 2 - C r2 := by
  obtain ⟨h1, h2, -⟩ := OneRoot.square (FalseExtend.not_square s2_sq) (s := g2) g2_sq
  exact ⟨h1, h2⟩

/-- `i` has over the real field `ℚ(√2, ∜2) = ℚ(∜2)` still the minimal polynomial `X² + 1`. -/
theorem min_I : IsAlgebraic (adjoin ℚ {s2, g2}) I ∧
    minpoly (adjoin ℚ {s2, g2}) I = X ^ 2 - C (-1) := by
  have ns : ¬ IsSquare (-1 : adjoin ℚ {s2, g2}) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, hr⟩ := real_of_mem (S := {s2, g2}) (by rintro s (rfl | rfl) <;> exact ⟨_, rfl⟩) z.2
    have h1 : (-1 : ℂ) = z * z := congrArg Subtype.val hz
    rw [← hr] at h1
    have h2 : -1 = r * r := by exact_mod_cast h1
    nlinarith [mul_self_nonneg r]
  obtain ⟨h1, h2, -⟩ := OneRoot.square ns (s := I) (by simp)
  exact ⟨h1, h2⟩

/-- `σ` as an embedding of `ℚ(√2)` into `ℂ`. -/
abbrev into (σ : M2 ≃+* M2) : M2 →+* ℂ := M2.val.toRingHom.comp σ.toRingHom

theorem M2_le {L : IntermediateField ℚ ℂ} (h : s2 ∈ L) : M2 ≤ L := adjoin_simple_le_iff.2 h

/-- From `ℚ(√2)` to `ℚ(√2, b)`, if the image `c` of `b` lies in this field. -/
theorem one_step (σ : M2 ≃+* M2) (hσ : (σ r2 : ℂ) = -s2) {b c : ℂ} (hb : IsAlgebraic M2 b)
    (hc : ((minpoly M2 b).map (into σ)).eval c = 0) (hcL : c ∈ adjoin ℚ {s2, b})
    (fin : FiniteDimensional ℚ (adjoin ℚ {s2, b})) :
    ∃ ρ : adjoin ℚ {s2, b} ≃+* adjoin ℚ {s2, b}, Restricts σ _ ρ ∧
      ∀ h : b ∈ adjoin ℚ {s2, b}, (ρ ⟨b, h⟩ : ℂ) = c := by
  obtain ⟨τ, h1, h2⟩ := lift_one (into σ) hb hc (pair s2 b)
  have m2 : s2 ∈ adjoin ℚ {s2, b} := subset_adjoin ℚ _ (by simp)
  obtain ⟨ρ, hρ⟩ := automorphism fin τ (by
    rintro ⟨x, hx⟩ (h | h)
    · obtain rfl : x = s2 := h
      rw [h1 r2 hx]
      change (σ r2 : ℂ) ∈ _
      rw [hσ]
      exact neg_mem m2
    · obtain rfl : x = b := h
      rw [h2 hx]
      exact hcL)
  exact ⟨ρ, ⟨M2_le m2, fun x => (hρ _).trans (h1 x _)⟩, fun h => (hρ _).trans (h2 h)⟩

theorem int_s2 : IsIntegral ℚ s2 := root_int two_ne_zero 2 (by rw [s2_sq]; simp)
theorem int_s3 : IsIntegral ℚ s3 := root_int two_ne_zero 3 (by rw [s3_sq]; simp)
theorem int_c2 : IsIntegral ℚ c2 := root_int three_ne_zero 2 (by rw [c2_cube]; simp)
theorem int_g2 : IsIntegral ℚ g2 := root_int four_ne_zero 2 (by
  rw [show g2 ^ 4 = (g2 ^ 2) ^ 2 by ring, g2_sq, s2_sq]; simp)
theorem int_I : IsIntegral ℚ I := root_int two_ne_zero (-1) (by simp)

/-- `ℚ(√2, ∜2)(i) = ℚ(∜2, i)`. -/
theorem last_field : (adjoin ℚ {s2, g2})⟮I⟯.restrictScalars ℚ = adjoin ℚ {g2, I} := by
  rw [adjoin_adjoin_left]
  apply le_antisymm <;> rw [adjoin_le_iff]
  · have hg : g2 ∈ adjoin ℚ {g2, I} := subset_adjoin ℚ _ (by simp)
    rintro x ((rfl | rfl) | rfl)
    · rw [← g2_sq]
      exact pow_mem hg 2
    · exact hg
    · exact subset_adjoin ℚ _ (by simp)
  · rintro x (rfl | rfl) <;> exact subset_adjoin ℚ _ (by simp)

/-- The automorphism of `ℚ(∜2, i)` with `∜2 ↦ i∜2` and `i ↦ i`. -/
theorem two_steps (σ : M2 ≃+* M2) (hσ : (σ r2 : ℂ) = -s2) :
    ∃ ρ : adjoin ℚ {g2, I} ≃+* adjoin ℚ {g2, I}, Restricts σ _ ρ ∧
      (∀ h : g2 ∈ adjoin ℚ {g2, I}, (ρ ⟨g2, h⟩ : ℂ) = I * g2) ∧
      ∀ h : I ∈ adjoin ℚ {g2, I}, (ρ ⟨I, h⟩ : ℂ) = I := by
  have hc : ((minpoly M2 g2).map (into σ)).eval (I * g2) = 0 := by
    have : into σ r2 = -s2 := hσ
    rw [min_fourth.2, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
      eval_X, eval_C, this, mul_pow, g2_sq, Complex.I_sq]
    ring
  obtain ⟨τ, h1, h2⟩ := lift_one (into σ) min_fourth.1 hc (pair s2 g2)
  obtain ⟨τ', h1', h2'⟩ := lift_one τ (c := I) min_I.1 (by simp [min_I.2]) last_field
  have mg : g2 ∈ adjoin ℚ {g2, I} := subset_adjoin ℚ _ (by simp)
  have mI : I ∈ adjoin ℚ {g2, I} := subset_adjoin ℚ _ (by simp)
  have mg' : g2 ∈ adjoin ℚ {s2, g2} := subset_adjoin ℚ _ (by simp)
  have ms' : s2 ∈ adjoin ℚ {s2, g2} := subset_adjoin ℚ _ (by simp)
  have ms : s2 ∈ adjoin ℚ {g2, I} := g2_sq ▸ pow_mem mg 2
  have eg : τ' ⟨g2, mg⟩ = I * g2 := (h1' ⟨g2, mg'⟩ mg).trans (h2 mg')
  obtain ⟨ρ, hρ⟩ := automorphism (fin_of {g2, I} (by simp) (by
    rintro x (rfl | rfl)
    exacts [int_g2, int_I])) τ' (by
    rintro ⟨x, hx⟩ (rfl | rfl)
    · rw [eg]
      exact mul_mem mI mg
    · rw [h2' hx]
      exact mI)
  exact ⟨ρ, ⟨M2_le ms, fun x => (hρ _).trans
    ((h1' ⟨x, M2_le ms' x.2⟩ _).trans (h1 x _))⟩, fun h => (hρ _).trans eg,
    fun h => (hρ _).trans (h2' h)⟩

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/extends-to-an-automorphism`. There
is exactly one automorphism `σ` of `ℚ(√2)` with `σ(√2) = -√2`. It is the restriction of an
automorphism of the first, the third and the fourth field, and not of the second, although this
contains `ℚ(√2)`. Then the explanation: one can keep `√3`, or `∛2`, or send `∜2` to `i∜2` and keep
`i`; the minimal polynomials over the fields placed before; and in the second field, whose elements
are all real, `√(1 + √2)` has the square `1 + √2`, and `1 - √2 < 0`. -/
theorem extends_to_an_automorphism :
    (∃! σ : M2 ≃+* M2, (σ r2 : ℂ) = -s2) ∧
    (∀ σ : M2 ≃+* M2, (σ r2 : ℂ) = -s2 →
      ((∃ ρ, Restricts σ (adjoin ℚ {s2, s3}) ρ) ∧ (¬ ∃ ρ, Restricts σ ℚ⟮t2⟯ ρ) ∧
        (∃ ρ, Restricts σ (adjoin ℚ {s2, c2}) ρ) ∧ ∃ ρ, Restricts σ (adjoin ℚ {g2, I}) ρ) ∧
      (∃ ρ, Restricts σ (adjoin ℚ {s2, s3}) ρ ∧ ∀ h, (ρ ⟨s3, h⟩ : ℂ) = s3) ∧
      (∃ ρ, Restricts σ (adjoin ℚ {s2, c2}) ρ ∧ ∀ h, (ρ ⟨c2, h⟩ : ℂ) = c2) ∧
      ∃ ρ, Restricts σ (adjoin ℚ {g2, I}) ρ ∧ (∀ h, (ρ ⟨g2, h⟩ : ℂ) = I * g2) ∧
        ∀ h, (ρ ⟨I, h⟩ : ℂ) = I) ∧
    (minpoly M2 s3 = X ^ 2 - C 3 ∧ minpoly M2 c2 = X ^ 3 - C 2 ∧ minpoly M2 g2 = X ^ 2 - C r2 ∧
      minpoly (adjoin ℚ {s2, g2}) I = X ^ 2 - C (-1) ∧ (I * g2) ^ 2 = -s2) ∧
    M2 ≤ ℚ⟮t2⟯ ∧ t2 ^ 2 = 1 + s2 ∧ (∀ x ∈ ℚ⟮t2⟯, ∃ r : ℝ, (r : ℂ) = x) ∧ 1 - √(2 : ℝ) < 0 := by
  have neg : 1 - √(2 : ℝ) < 0 := by
    have : 1 < √(2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have mt : t2 ∈ ℚ⟮t2⟯ := mem_adjoin_simple_self ℚ _
  have ms : s2 ∈ ℚ⟮t2⟯ := by
    have h : s2 = t2 ^ 2 - 1 := by rw [t2_sq]; ring
    rw [h]
    exact sub_mem (pow_mem mt 2) (one_mem _)
  have real (x : ℂ) (hx : x ∈ ℚ⟮t2⟯) : ∃ r : ℝ, (r : ℂ) = x :=
    real_of_mem (S := {t2}) (by rintro s rfl; exact ⟨_, rfl⟩) hx
  refine ⟨?_, fun σ hσ => ?_, ⟨min3.2, min_cbrt.2, min_fourth.2, min_I.2, ?_⟩, M2_le ms, t2_sq,
    real, neg⟩
  · obtain ⟨τ, hτ⟩ := FalseExtend.flip s2_sq
    refine ⟨τ.toRingEquiv, (hτ r2 0 1 (by simp)).trans (by simp), fun ρ hρ => ?_⟩
    ext x
    obtain ⟨p, q, h⟩ := mem_M2.1 x.2
    have hx : x = (p : M2) + (q : M2) * r2 := Subtype.ext (by rw [h]; simp)
    refine Eq.trans ?_ (hτ x p q (by rw [h]; simp)).symm
    conv_lhs => rw [hx, map_add, map_mul, map_ratCast, map_ratCast]
    simp [hρ, sub_eq_add_neg]
  · have e1 := one_step σ hσ (c := s3) min3.1 (by
      rw [min3.2, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub,
        eval_pow, eval_X, eval_C, map_ofNat, s3_sq, sub_self])
      (subset_adjoin ℚ _ (by simp)) (fin_of _ (by simp) (by
        rintro x (rfl | rfl)
        exacts [int_s2, int_s3]))
    have e3 := one_step σ hσ (c := c2) min_cbrt.1 (by
      rw [min_cbrt.2, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub,
        eval_pow, eval_X, eval_C, map_ofNat, c2_cube, sub_self])
      (subset_adjoin ℚ _ (by simp)) (fin_of _ (by simp) (by
        rintro x (rfl | rfl)
        exacts [int_s2, int_c2]))
    have e4 := two_steps σ hσ
    refine ⟨⟨e1.imp fun _ h => h.1, ?_, e3.imp fun _ h => h.1, e4.imp fun _ h => h.1⟩, e1, e3, e4⟩
    rintro ⟨ρ, h, hρ⟩
    obtain ⟨r, hr⟩ := real _ (ρ ⟨t2, mt⟩).2
    have e : (⟨t2, mt⟩ : ℚ⟮t2⟯) ^ 2 = 1 + ⟨s2, ms⟩ := Subtype.ext t2_sq
    have e2 := congrArg (fun z => (ρ z : ℂ)) e
    simp only [map_pow, map_add, map_one] at e2
    have e3 : (r : ℂ) ^ 2 = 1 - s2 := by
      rw [hr, sub_eq_add_neg, ← hσ, ← hρ r2]
      exact e2
    have e4 : r ^ 2 = 1 - √2 := by
      apply Complex.ofReal_injective
      push_cast
      exact e3
    nlinarith [sq_nonneg r]
  · rw [mul_pow, g2_sq, Complex.I_sq]
    ring

section Fault

variable {M : Type u} {E : Type v} [Field M] [Field E] [Algebra M E]

/-- An embedding of `L = M(a)` into itself that extends an automorphism of `M` is surjective: the
image is a field between `M` and `L` with the same degree over `M`. -/
theorem onto {a : E} (ha : IsAlgebraic M a) (σ : M ≃+* M) (τ : M⟮a⟯ →+* M⟮a⟯)
    (hτ : ∀ c, τ (algebraMap M M⟮a⟯ c) = algebraMap M M⟮a⟯ (σ c)) : Function.Surjective τ := by
  have := adjoin.finiteDimensional ha.isIntegral
  let F : IntermediateField M M⟮a⟯ := τ.fieldRange.toIntermediateField fun c =>
    ⟨algebraMap M M⟮a⟯ (σ.symm c), by rw [hτ, σ.apply_symm_apply]⟩
  let j : M⟮a⟯ ≃+* F := RingEquiv.ofBijective (τ.codRestrict F fun x => ⟨x, rfl⟩)
    ⟨fun x y h => τ.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have e : finrank M M⟮a⟯ = finrank M F :=
    Algebra.finrank_eq_of_equiv_equiv σ j (RingHom.ext fun c => Subtype.ext (hτ c).symm)
  have top : F = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [← e, finrank_top'])
  intro y
  have hy : y ∈ F := top ▸ mem_top
  exact hy

end Fault

/-- The field `ℚ(√2)` of real numbers and its two elements in the example. -/
abbrev R2 : IntermediateField ℚ ℝ := ℚ⟮√(2 : ℝ)⟯

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/where-the-extension-fails`, with
`L = M(a)` for a field `M` and an algebraic `a` in an extension. The lines 1 and 2 are true, and so
are 4 and 5 for each root `b` of the carried polynomial in `L`: it gives an embedding, which is
linear up to `σ`, injective and surjective, and the degree is finite. Line 3 is false for `M = ℚ(√2)`,
`a = ∜2` and the automorphism with `√2 ↦ -√2`: the carried polynomial is `X² + √2`, it is irreducible
and has no root in `L`, a field of real numbers, and no automorphism of `L` extends `σ`. -/
theorem where_the_extension_fails :
    (∀ (M : Type u) (E : Type v) [Field M] [Field E] [Algebra M E] (a : E) (σ : M ≃+* M),
      IsAlgebraic M a →
      Irreducible (minpoly M a) ∧ Irreducible ((minpoly M a).map (σ : M →+* M)) ∧
      (∀ b : M⟮a⟯, aeval b ((minpoly M a).map (σ : M →+* M)) = 0 → ∃ τ : M⟮a⟯ →+* M⟮a⟯,
        (∀ c, τ (algebraMap M M⟮a⟯ c) = algebraMap M M⟮a⟯ (σ c)) ∧
          τ ⟨a, mem_adjoin_simple_self M a⟩ = b) ∧
      FiniteDimensional M M⟮a⟯ ∧
      ∀ τ : M⟮a⟯ →+* M⟮a⟯, (∀ c, τ (algebraMap M M⟮a⟯ c) = algebraMap M M⟮a⟯ (σ c)) →
        (∀ (c : M) (x : M⟮a⟯), τ (c • x) = σ c • τ x) ∧ Function.Injective τ ∧
          Function.Surjective τ) ∧
    ∃ σ : R2 ≃+* R2, σ root2 = -root2 ∧ FalseExtend.g ^ 2 = √2 ∧ 0 < FalseExtend.g ∧
      IsAlgebraic R2 FalseExtend.g ∧ minpoly R2 FalseExtend.g = X ^ 2 - C root2 ∧
      (minpoly R2 FalseExtend.g).map (σ : R2 →+* R2) = X ^ 2 + C root2 ∧
      (¬ ∃ b : R2⟮FalseExtend.g⟯,
        aeval b ((minpoly R2 FalseExtend.g).map (σ : R2 →+* R2)) = 0) ∧
      ¬ ∃ ρ : R2⟮FalseExtend.g⟯ ≃+* R2⟮FalseExtend.g⟯,
        ∀ c, ρ (algebraMap R2 _ c) = algebraMap R2 _ (σ c) := by
  constructor
  · intro M E _ _ _ a σ ha
    have irr := minpoly.irreducible ha.isIntegral
    refine ⟨irr, ?_, fun b hb => ?_, adjoin.finiteDimensional ha.isIntegral, fun τ hτ =>
      ⟨fun c x => ?_, τ.injective, onto ha σ τ hτ⟩⟩
    · exact (MulEquiv.irreducible_iff (mapEquiv σ)).2 irr
    · obtain ⟨τ, h⟩ := OneRoot.occurs (σ := (algebraMap M M⟮a⟯).comp (σ : M →+* M)) ha (b := b)
        (by rwa [← Polynomial.map_map, eval_map_algebraMap])
      exact ⟨τ.1, τ.2, h⟩
    · rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ]
  · obtain ⟨τ, hτ⟩ := FalseExtend.flip sq2
    have h2 : τ root2 = -root2 := Subtype.ext ((hτ root2 0 1 (by simp)).trans (by simp))
    obtain ⟨ha, hm, -⟩ := OneRoot.square (FalseExtend.not_square sq2) (s := FalseExtend.g)
      FalseExtend.g_sq
    have pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have carried : (minpoly R2 FalseExtend.g).map (τ.toRingEquiv : R2 →+* R2) =
        X ^ 2 + C root2 := by
      rw [hm, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      change X ^ 2 - C (τ root2) = _
      rw [h2, C_neg, sub_neg_eq_add]
    have none : ¬ ∃ b : R2⟮FalseExtend.g⟯,
        aeval b ((minpoly R2 FalseExtend.g).map (τ.toRingEquiv : R2 →+* R2)) = 0 := by
      rintro ⟨b, hb⟩
      rw [carried, map_add, map_pow, aeval_X, aeval_C] at hb
      have : (b : ℝ) ^ 2 + √2 = 0 := congrArg Subtype.val hb
      nlinarith [sq_nonneg (b : ℝ)]
    refine ⟨τ.toRingEquiv, h2, FalseExtend.g_sq, Real.sqrt_pos.2 pos, ha, hm, carried, none, ?_⟩
    rintro ⟨ρ, hρ⟩
    refine none ⟨ρ ⟨FalseExtend.g, mem_adjoin_simple_self _ _⟩, ?_⟩
    have e : (⟨FalseExtend.g, mem_adjoin_simple_self _ _⟩ : R2⟮FalseExtend.g⟯) ^ 2 =
        algebraMap R2 _ root2 := Subtype.ext FalseExtend.g_sq
    rw [carried, map_add, map_pow, aeval_X, aeval_C, ← map_pow, e, hρ]
    change algebraMap R2 _ (τ root2) + _ = 0
    rw [h2, map_neg, neg_add_cancel]

/-! ### Splitting fields -/

/-- Inside `ℂ` the splitting field is the field generated by the roots, and no other. -/
theorem inside {f : ℚ[X]} (F : IntermediateField ℚ ℂ) :
    IsSplittingField ℚ F f ↔ adjoin ℚ (f.rootSet ℂ) = F := by
  rw [IntermediateField.isSplittingField_iff, eq_comm (a := F), and_iff_right_iff_imp]
  rintro rfl
  exact splits_of_splits (IsAlgClosed.splits _) fun x hx => subset_adjoin ℚ _ hx

theorem rootSet_eq {f : ℚ[X]} (hf : f ≠ 0) {S : Set ℂ} (h : ∀ z : ℂ, aeval z f = 0 ↔ z ∈ S) :
    f.rootSet ℂ = S := by
  ext z
  rw [mem_rootSet_of_ne hf, h]

theorem ne_zero_of {f : ℚ[X]} {n : ℕ} (h : f.natDegree = n + 1) : f ≠ 0 := by
  rintro rfl
  simp at h

theorem mem_QI {x : ℂ} : x ∈ ℚ⟮I⟯ ↔ ∃ p q : ℚ, x = p + q * I := by
  rw [W7Extensions.Quadratic.mem_iff ns_neg_one (by simp)]
  simp

theorem neg_two_not_square (z : ℂ) (hz : z ∈ ℚ⟮I⟯) : z ^ 2 ≠ -2 := by
  obtain ⟨p, q, rfl⟩ := mem_QI.1 hz
  intro h
  have h1 : ((p ^ 2 - q ^ 2 + 2 : ℚ) : ℂ) + ((2 * p * q : ℚ) : ℂ) * I = 0 := by
    push_cast
    linear_combination h - (q : ℂ) ^ 2 * Complex.I_sq
  have re := congrArg Complex.re h1
  have im := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at re im
  have re' : p ^ 2 - q ^ 2 + 2 = 0 := by
    have : ((p ^ 2 - q ^ 2 + 2 : ℚ) : ℝ) = 0 := by linarith
    exact_mod_cast this
  have im' : 2 * p * q = 0 := by
    have : ((2 * p * q : ℚ) : ℝ) = 0 := by linarith
    exact_mod_cast this
  rcases mul_eq_zero.1 im' with hp | hq
  · have hp : p = 0 := by linarith
    exact FalseExtend.ns2 ⟨q, by rw [hp] at re'; linarith⟩
  · rw [hq] at re'
    nlinarith [sq_nonneg p]

theorem s2_not_mem : s2 ∉ ℚ⟮I⟯ := fun h =>
  neg_two_not_square (I * s2) (mul_mem (mem_adjoin_simple_self ℚ I) h) (by
    rw [mul_pow, s2_sq, Complex.I_sq]; norm_num)

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/which-split-in-the-same-field`. The
field `ℚ(i)` is a splitting field of the first, the second and the fifth polynomial, and not of the
two others. Inside `ℂ` a field is a splitting field exactly if it is generated by the roots. Then
the roots of the five polynomials; `-2` is not a square in `ℚ(i)`, and `√2` is not in it; and `ℚ`
is a splitting field of `X² - 1`. -/
theorem which_split_in_the_same_field :
    (IsSplittingField ℚ ℚ⟮I⟯ (X ^ 2 + 4 : ℚ[X]) ∧ IsSplittingField ℚ ℚ⟮I⟯ (X ^ 4 - 1 : ℚ[X]) ∧
      ¬ IsSplittingField ℚ ℚ⟮I⟯ (X ^ 2 + 2 : ℚ[X]) ∧ ¬ IsSplittingField ℚ ℚ⟮I⟯ (X ^ 2 - 1 : ℚ[X]) ∧
      IsSplittingField ℚ ℚ⟮I⟯ (X ^ 2 - 2 * X + 2 : ℚ[X])) ∧
    (∀ (f : ℚ[X]) (F : IntermediateField ℚ ℂ),
      IsSplittingField ℚ F f ↔ adjoin ℚ (f.rootSet ℂ) = F) ∧
    ((X ^ 2 + 4 : ℚ[X]).rootSet ℂ = {2 * I, -(2 * I)} ∧
      (X ^ 4 - 1 : ℚ[X]).rootSet ℂ = {1, -1, I, -I} ∧
      (X ^ 2 + 2 : ℚ[X]).rootSet ℂ = {I * s2, -(I * s2)} ∧
      (X ^ 2 - 1 : ℚ[X]).rootSet ℂ = {1, -1} ∧
      (X ^ 2 - 2 * X + 2 : ℚ[X]).rootSet ℂ = {1 + I, 1 - I}) ∧
    (∀ z ∈ ℚ⟮I⟯, z ^ 2 ≠ -2) ∧ s2 ∉ ℚ⟮I⟯ ∧ IsSplittingField ℚ ℚ (X ^ 2 - 1 : ℚ[X]) := by
  have mI : I ∈ ℚ⟮I⟯ := mem_adjoin_simple_self ℚ I
  have hI := Complex.I_sq
  have pm {z w : ℂ} : z ^ 2 = w ^ 2 ↔ z ∈ ({w, -w} : Set ℂ) := sq_eq_sq_iff_eq_or_eq_neg
  have r1 : (X ^ 2 + 4 : ℚ[X]).rootSet ℂ = {2 * I, -(2 * I)} :=
    rootSet_eq (ne_zero_of (n := 1) (by compute_degree!)) fun z => by
      rw [← pm, mul_pow, hI, ← sub_eq_zero (a := z ^ 2)]
      simp only [map_add, map_pow, aeval_X, map_ofNat]
      ring_nf
  have r2 : (X ^ 4 - 1 : ℚ[X]).rootSet ℂ = {1, -1, I, -I} :=
    rootSet_eq (ne_zero_of (n := 3) (by compute_degree!)) fun z => by
      have : aeval z (X ^ 4 - 1 : ℚ[X]) = (z ^ 2 - 1 ^ 2) * (z ^ 2 - I ^ 2) := by
        rw [hI]; simp; ring
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero, pm, pm]
      simp [or_assoc]
  have r3 : (X ^ 2 + 2 : ℚ[X]).rootSet ℂ = {I * s2, -(I * s2)} :=
    rootSet_eq (ne_zero_of (n := 1) (by compute_degree!)) fun z => by
      rw [← pm, mul_pow, hI, s2_sq, ← sub_eq_zero (a := z ^ 2)]
      simp only [map_add, map_pow, aeval_X, map_ofNat]
      ring_nf
  have r4 : (X ^ 2 - 1 : ℚ[X]).rootSet ℂ = {1, -1} :=
    rootSet_eq (ne_zero_of (n := 1) (by compute_degree!)) fun z => by
      rw [← pm, ← sub_eq_zero (a := z ^ 2)]
      simp
  have r5 : (X ^ 2 - 2 * X + 2 : ℚ[X]).rootSet ℂ = {1 + I, 1 - I} :=
    rootSet_eq (ne_zero_of (n := 1) (by compute_degree!)) fun z => by
      have : aeval z (X ^ 2 - 2 * X + 2 : ℚ[X]) = (z - (1 + I)) * (z - (1 - I)) := by
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
        linear_combination hI
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      rfl
  have cst (q : ℚ) (F : IntermediateField ℚ ℂ) : (q : ℂ) ∈ F := by simp
  have gen {S : Set ℂ} (h1 : S ⊆ ℚ⟮I⟯) (h2 : I ∈ adjoin ℚ S) : adjoin ℚ S = ℚ⟮I⟯ :=
    le_antisymm (adjoin_le_iff.2 h1) (adjoin_simple_le_iff.2 h2)
  have two : (2 : ℂ) ∈ ℚ⟮I⟯ := by simp
  have bot : adjoin ℚ ({1, -1} : Set ℂ) = ⊥ := by
    rw [adjoin_eq_bot_iff]
    rintro x (rfl | rfl)
    · exact one_mem _
    · exact neg_mem (one_mem _)
  have e4 : IsSplittingField ℚ (⊥ : IntermediateField ℚ ℂ) (X ^ 2 - 1 : ℚ[X]) := by
    rw [inside, r4, bot]
  refine ⟨⟨(inside _).2 (r1 ▸ gen ?_ ?_), (inside _).2 (r2 ▸ gen ?_ ?_), fun h => ?_, fun h => ?_,
    (inside _).2 (r5 ▸ gen ?_ ?_)⟩, fun f F => inside F, ⟨r1, r2, r3, r4, r5⟩, neg_two_not_square,
    s2_not_mem, ?_⟩
  · rintro x (rfl | rfl)
    · exact mul_mem two mI
    · exact neg_mem (mul_mem two mI)
  · have h : 2 * I ∈ adjoin ℚ ({2 * I, -(2 * I)} : Set ℂ) := subset_adjoin ℚ _ (by simp)
    have := mul_mem (cst (1 / 2) _) h
    convert this using 1
    push_cast; ring
  · rintro x (rfl | rfl | rfl | rfl)
    exacts [one_mem _, neg_mem (one_mem _), mI, neg_mem mI]
  · exact subset_adjoin ℚ _ (by simp)
  · rw [inside, r3] at h
    have : I * s2 ∈ ℚ⟮I⟯ := h ▸ subset_adjoin ℚ _ (by simp)
    exact neg_two_not_square _ this (by rw [mul_pow, s2_sq, hI]; norm_num)
  · rw [inside, r4, bot] at h
    obtain ⟨q, hq⟩ := mem_bot.1 (h ▸ mI)
    have := congrArg Complex.im hq
    simp at this
  · rintro x (rfl | rfl)
    · exact add_mem (one_mem _) mI
    · exact sub_mem (one_mem _) mI
  · have h : 1 + I ∈ adjoin ℚ ({1 + I, 1 - I} : Set ℂ) := subset_adjoin ℚ _ (by simp)
    simpa using sub_mem h (one_mem _)
  · exact IsSplittingField.of_algEquiv _ _ (botEquiv ℚ ℂ)

/-- Two splitting fields of one polynomial have the same degree. -/
theorem same_degree {f : ℚ[X]} (E : Type v) [Field E] [Algebra ℚ E] (hE : IsSplittingField ℚ E f)
    (L : Type u) [Field L] [Algebra ℚ L] (hL : IsSplittingField ℚ L f) :
    finrank ℚ L = finrank ℚ E :=
  ((IsSplittingField.algEquiv L f).trans
    (IsSplittingField.algEquiv E f).symm).toLinearEquiv.finrank_eq

section Isomorphisms

variable {f : ℚ[X]} {L : Type u} {L' : Type v} [Field L] [Field L'] [Algebra ℚ L] [Algebra ℚ L']

/-- Between two splitting fields there are as many isomorphisms as automorphisms of the first. -/
theorem card_iso (hL : IsSplittingField ℚ L f) (hL' : IsSplittingField ℚ L' f) :
    Nat.card (L ≃ₐ[ℚ] L') = Nat.card (L ≃ₐ[ℚ] L) :=
  Nat.card_congr (AlgEquiv.equivCongr AlgEquiv.refl
    ((IsSplittingField.algEquiv L' f).trans (IsSplittingField.algEquiv L f).symm))

/-- And as many as the degree. -/
theorem card_iso_degree (hL : IsSplittingField ℚ L f) (hL' : IsSplittingField ℚ L' f) :
    Nat.card (L ≃ₐ[ℚ] L') = finrank ℚ L := by
  have := IsSplittingField.finiteDimensional L f
  have : Normal ℚ L := Normal.of_isSplittingField f
  have : IsGalois ℚ L := ⟨⟩
  rw [card_iso hL hL', IsGalois.card_aut_eq_finrank]

/-- The images of the roots determine an isomorphism. -/
theorem determined (hL : IsSplittingField ℚ L f) {τ τ' : L ≃ₐ[ℚ] L'}
    (h : ∀ x ∈ f.rootSet L, τ x = τ' x) : τ = τ' := by
  have h1 : τ.trans τ'.symm = 1 := W7Symmetry.Roots.step2 hL fun x hx => by
    rw [AlgEquiv.trans_apply, h x hx, AlgEquiv.symm_apply_apply]
  ext x
  have := congrArg τ' (DFunLike.congr_fun h1 x)
  simpa using this

/-- `t ≠ 0` and `-t` are the two square roots of `d = t²`. -/
theorem two_roots {F : Type v} [Field F] [CharZero F] {t d : F} (ht : t ^ 2 = d) (hd : d ≠ 0) :
    Nat.card {x : F // x ^ 2 = d} = 2 := by
  have h : {x : F | x ^ 2 = d} = {t, -t} := by
    ext x
    rw [Set.mem_ofPred_eq, ← ht, sq_eq_sq_iff_eq_or_eq_neg]
    rfl
  have h0 : t ≠ 0 := by
    rintro rfl
    exact hd (by rw [← ht]; simp)
  change ({x : F | x ^ 2 = d}).ncard = 2
  rw [h, Set.ncard_pair fun h => h0 (self_eq_neg.1 h)]

end Isomorphisms

/-- The degree of `ℚ(√2, √3)`. -/
theorem deg4 : finrank ℚ (adjoin ℚ {s2, s3}) = 4 := by
  have h : finrank M2 M2⟮s3⟯ = 2 := by
    rw [adjoin.finrank min3.1.isIntegral, min3.2, natDegree_X_pow_sub_C]
  have := finrank_mul_finrank ℚ M2 M2⟮s3⟯
  rw [deg2, h] at this
  rw [← pair s2 s3]
  exact this.symm

theorem split2 : IsSplittingField ℚ M2 (X ^ 2 - 2 : ℚ[X]) := by
  rw [inside, rootSet_eq (S := {s2, -s2}) (ne_zero_of (n := 1) (by compute_degree!)) fun z => by
    rw [show z ∈ ({s2, -s2} : Set ℂ) ↔ _ from sq_eq_sq_iff_eq_or_eq_neg.symm, s2_sq,
      ← sub_eq_zero (a := z ^ 2)]
    simp [map_ofNat]]
  have m := mem_adjoin_simple_self ℚ s2
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_simple_le_iff.2 (subset_adjoin ℚ _ (by simp)))
  rintro x (rfl | rfl)
  exacts [m, neg_mem m]

theorem split1 : IsSplittingField ℚ (⊥ : IntermediateField ℚ ℂ) (X ^ 2 - 4 : ℚ[X]) := by
  rw [inside, adjoin_eq_bot_iff]
  intro z hz
  have h := (mem_rootSet.1 hz).2
  have h : (z - 2) * (z + 2) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat] at h
    linear_combination h
  have two : (2 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by simp
  rcases mul_eq_zero.1 h with h | h
  · rwa [sub_eq_zero.1 h]
  · rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem two

theorem roots4 {F : Type v} [Field F] [Algebra ℚ F] (z : F) :
    z ∈ ((X ^ 2 - 2) * (X ^ 2 - 3) : ℚ[X]).rootSet F ↔ z ^ 2 = 2 ∨ z ^ 2 = 3 := by
  rw [mem_rootSet_of_ne (ne_zero_of (n := 3) (by compute_degree!)), map_mul, mul_eq_zero]
  simp [sub_eq_zero, map_ofNat]

theorem split4 : IsSplittingField ℚ (adjoin ℚ {s2, s3}) ((X ^ 2 - 2) * (X ^ 2 - 3) : ℚ[X]) := by
  rw [inside]
  have m2 : s2 ∈ adjoin ℚ {s2, s3} := subset_adjoin ℚ _ (by simp)
  have m3 : s3 ∈ adjoin ℚ {s2, s3} := subset_adjoin ℚ _ (by simp)
  refine le_antisymm (adjoin_le_iff.2 fun z hz => ?_) (adjoin_le_iff.2 ?_)
  · rcases (roots4 z).1 hz with h | h
    · rw [← s2_sq] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
      exacts [m2, neg_mem m2]
    · rw [← s3_sq] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
      exacts [m3, neg_mem m3]
  · rintro x (rfl | rfl)
    exacts [subset_adjoin ℚ _ ((roots4 _).2 (.inl s2_sq)),
      subset_adjoin ℚ _ ((roots4 _).2 (.inr s3_sq))]

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/how-many-isomorphisms`, for any two
splitting fields `L` and `L'` over `ℚ`: there are `2`, `1` and `4` isomorphisms over `ℚ`. Then the
explanation: they are as many as the automorphisms of `L`, for every polynomial; for `X² - 2` the
root `√2` may go to each root and this determines the isomorphism; for `X² - 4` the field `L` is
`ℚ`; for the last polynomial `√2` and `√3` may go to each pair of square roots of `2` and `3`, and
`√3` has the degree `2` over `ℚ(√2)`. -/
theorem how_many_isomorphisms :
    (∀ (L : Type u) (L' : Type v) [Field L] [Field L'] [Algebra ℚ L] [Algebra ℚ L'],
      (IsSplittingField ℚ L (X ^ 2 - 2 : ℚ[X]) → IsSplittingField ℚ L' (X ^ 2 - 2 : ℚ[X]) →
        Nat.card (L ≃ₐ[ℚ] L') = 2 ∧
        ∀ (s : L) (t : L'), s ^ 2 = 2 → t ^ 2 = 2 → ∃! τ : L ≃ₐ[ℚ] L', τ s = t) ∧
      (IsSplittingField ℚ L (X ^ 2 - 4 : ℚ[X]) → IsSplittingField ℚ L' (X ^ 2 - 4 : ℚ[X]) →
        Nat.card (L ≃ₐ[ℚ] L') = 1 ∧ Function.Bijective (algebraMap ℚ L) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ = 1) ∧
      (IsSplittingField ℚ L ((X ^ 2 - 2) * (X ^ 2 - 3) : ℚ[X]) →
        IsSplittingField ℚ L' ((X ^ 2 - 2) * (X ^ 2 - 3) : ℚ[X]) →
        Nat.card (L ≃ₐ[ℚ] L') = 4 ∧
        ∀ (s u : L) (t w : L'), s ^ 2 = 2 → u ^ 2 = 3 → t ^ 2 = 2 → w ^ 2 = 3 →
          ∃! τ : L ≃ₐ[ℚ] L', τ s = t ∧ τ u = w) ∧
      ∀ f : ℚ[X], IsSplittingField ℚ L f → IsSplittingField ℚ L' f →
        Nat.card (L ≃ₐ[ℚ] L') = Nat.card (L ≃ₐ[ℚ] L)) ∧
    finrank M2 M2⟮s3⟯ = 2 := by
  refine ⟨fun L L' _ _ _ _ => ⟨fun hL hL' => ?_, fun hL hL' => ?_, fun hL hL' => ?_,
    fun f hL hL' => card_iso hL hL'⟩, ?_⟩
  · have : CharZero L' := algebraRat.charZero L'
    have card : Nat.card (L ≃ₐ[ℚ] L') = 2 := by
      rw [card_iso_degree hL hL', same_degree M2 split2 L hL, deg2]
    refine ⟨card, fun s t hs ht => ?_⟩
    let Φ : (L ≃ₐ[ℚ] L') → {x : L' // x ^ 2 = 2} := fun τ =>
      ⟨τ s, by rw [← map_pow, hs, map_ofNat]⟩
    have inj : Function.Injective Φ := fun τ τ' h => determined hL fun x hx => by
      have hx : x ^ 2 = s ^ 2 := by
        rw [hs, ← sub_eq_zero]
        simpa [map_ofNat] using (mem_rootSet.1 hx).2
      have e : τ s = τ' s := congrArg Subtype.val h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with rfl | rfl
      · exact e
      · rw [map_neg, map_neg, e]
    have two := two_roots ht two_ne_zero
    have : Finite {x : L' // x ^ 2 = 2} := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨τ, hτ⟩ := (inj.bijective_of_nat_card_le (by rw [two, card])).2 ⟨t, ht⟩
    exact ⟨τ, congrArg Subtype.val hτ, fun τ' h' => inj ((Subtype.ext h').trans hτ.symm)⟩
  · have one : finrank ℚ L = 1 := by
      rw [same_degree _ split1 L hL, IntermediateField.finrank_bot]
    have bij : Function.Bijective (algebraMap ℚ L) := by
      refine ⟨(algebraMap ℚ L).injective, fun x => ?_⟩
      have : x ∈ (⊥ : IntermediateField ℚ L) :=
        (bot_eq_top_iff_finrank_eq_one.2 one) ▸ mem_top
      exact mem_bot.1 this
    refine ⟨by rw [card_iso_degree hL hL', one], bij, fun σ => AlgEquiv.ext fun x => ?_⟩
    obtain ⟨q, rfl⟩ := bij.2 x
    exact σ.commutes q
  · have : CharZero L' := algebraRat.charZero L'
    have card : Nat.card (L ≃ₐ[ℚ] L') = 4 := by
      rw [card_iso_degree hL hL', same_degree _ split4 L hL, deg4]
    refine ⟨card, fun s u t w hs hu ht hw => ?_⟩
    let Φ : (L ≃ₐ[ℚ] L') → {x : L' // x ^ 2 = 2} × {x : L' // x ^ 2 = 3} := fun τ =>
      (⟨τ s, by rw [← map_pow, hs, map_ofNat]⟩, ⟨τ u, by rw [← map_pow, hu, map_ofNat]⟩)
    have inj : Function.Injective Φ := fun τ τ' h => determined hL fun x hx => by
      have e : τ s = τ' s := congrArg (fun p => p.1.1) h
      have e' : τ u = τ' u := congrArg (fun p => p.2.1) h
      rcases (roots4 x).1 hx with hx | hx
      · rw [← hs] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with rfl | rfl
        · exact e
        · rw [map_neg, map_neg, e]
      · rw [← hu] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with rfl | rfl
        · exact e'
        · rw [map_neg, map_neg, e']
    have c2 := two_roots ht two_ne_zero
    have c3 := two_roots hw three_ne_zero
    have : Finite {x : L' // x ^ 2 = 2} := Nat.finite_of_card_ne_zero (by omega)
    have : Finite {x : L' // x ^ 2 = 3} := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨τ, hτ⟩ := (inj.bijective_of_nat_card_le (by rw [Nat.card_prod, c2, c3, card])).2
      (⟨t, ht⟩, ⟨w, hw⟩)
    refine ⟨τ, ⟨congrArg (fun p => p.1.1) hτ, congrArg (fun p => p.2.1) hτ⟩, fun τ' h' => ?_⟩
    exact inj ((Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)).trans hτ.symm)
  · rw [adjoin.finrank min3.1.isIntegral, min3.2, natDegree_X_pow_sub_C]

/-! ### Isomorphisms of groups -/

/-- Between two groups with two elements there is exactly one isomorphism. -/
theorem card_order_two {A : Type u} {B : Type v} [Group A] [Group B] (hA : Nat.card A = 2)
    (hB : Nat.card B = 2) : Nat.card (A ≃* B) = 1 := by
  have := Fact.mk Nat.prime_two
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun e e' => MulEquiv.ext fun x => ?_⟩,
    ⟨mulEquivOfPrimeCardEq hA hB⟩⟩
  rcases eq_or_ne x 1 with rfl | hx
  · rw [map_one, map_one]
  · exact ((Nat.card_eq_two_iff' (1 : B)).1 hB).unique (by simpa using hx) (by simpa using hx)

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/what-is-true-of-isomorphisms`. For
any two isomorphic groups the set of the isomorphisms `A → B` has as many elements as `Aut(A)` and
as `Aut(B)`, also if they are infinite. It need not have two elements: for any two groups of order
`2` it has one. It need not be closed under composition: if `A` and `B` are subgroups of a group,
and the composite of two isomorphisms `A → B` is again one, then `A = B`; and there are two
different subgroups of order `2` such that no element of `A` except `1` is sent into `A`, so there
is nothing to compose. Then the explanation: each isomorphism is `τσ` for exactly one `σ` in
`Aut(A)`, and `ρτ` for exactly one `ρ` in `Aut(B)`. -/
theorem what_is_true_of_isomorphisms :
    (∀ (A : Type u) (B : Type v) [Group A] [Group B], Nonempty (A ≃* B) →
      Nonempty ((A ≃* B) ≃ (A ≃* A)) ∧ Nonempty ((A ≃* B) ≃ (B ≃* B)) ∧
      ∀ τ τ' : A ≃* B, (∃! σ : A ≃* A, ∀ x, τ' x = τ (σ x)) ∧
        ∃! ρ : B ≃* B, ∀ x, τ' x = ρ (τ x)) ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B], Nat.card A = 2 → Nat.card B = 2 →
      Nonempty (A ≃* B) ∧ Nat.card (A ≃* B) = 1) ∧
    (∀ (G : Type u) [Group G] (A B : Subgroup G) (τ τ' ρ : A ≃* B),
      (∀ x : A, ∃ y : A, (y : G) = τ x ∧ (ρ x : G) = τ' y) → A = B) ∧
    ∃ A B : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      A ≠ B ∧ Nat.card A = 2 ∧ Nat.card B = 2 ∧
      ∀ (τ : A ≃* B) (x : A), x ≠ 1 → (τ x : _ × _) ∉ A := by
  refine ⟨fun A B _ _ ⟨τ₀⟩ => ?_, fun A B _ _ hA hB => ?_, fun G _ A B τ τ' ρ h => ?_, ?_⟩
  · have right (τ τ' : A ≃* B) : ∃! σ : A ≃* A, ∀ x, τ' x = τ (σ x) :=
      ⟨τ'.trans τ.symm, fun x => by simp, fun σ h => MulEquiv.ext fun x => by simp [h]⟩
    have left (τ τ' : A ≃* B) : ∃! ρ : B ≃* B, ∀ x, τ' x = ρ (τ x) :=
      ⟨τ.symm.trans τ', fun x => by simp, fun ρ h => MulEquiv.ext fun x => by simp [h]⟩
    exact ⟨⟨{ toFun := fun τ => τ.trans τ₀.symm
              invFun := fun σ => σ.trans τ₀
              left_inv := fun τ => MulEquiv.ext fun x => by simp
              right_inv := fun σ => MulEquiv.ext fun x => by simp }⟩,
      ⟨{ toFun := fun τ => τ₀.symm.trans τ
         invFun := fun ρ => τ₀.trans ρ
         left_inv := fun τ => MulEquiv.ext fun x => by simp
         right_inv := fun ρ => MulEquiv.ext fun x => by simp }⟩,
      fun τ τ' => ⟨right τ τ', left τ τ'⟩⟩
  · have one := card_order_two hA hB
    exact ⟨(Nat.card_eq_one_iff_unique.1 one).2, one⟩
  · apply le_antisymm
    · intro a ha
      obtain ⟨x, hx⟩ := ρ.surjective (τ' ⟨a, ha⟩)
      obtain ⟨y, hy, hy'⟩ := h x
      have e : y = ⟨a, ha⟩ := τ'.injective (Subtype.ext (by rw [← hy', hx]))
      have e' : (y : G) = a := congrArg Subtype.val e
      rw [← e', hy]
      exact (τ x).2
    · intro b hb
      obtain ⟨x, hx⟩ := τ.surjective ⟨b, hb⟩
      obtain ⟨y, hy, -⟩ := h x
      rw [hx] at hy
      have hy : (y : G) = b := hy
      exact hy ▸ y.2
  · let C := Multiplicative (ZMod 2)
    have cC : Nat.card C = 2 := by simp [C]
    let A : Subgroup (C × C) := Subgroup.prod ⊤ ⊥
    let B : Subgroup (C × C) := Subgroup.prod ⊥ ⊤
    have cA : Nat.card A = 2 := by
      rw [Nat.card_congr (Subgroup.prodEquiv ⊤ ⊥).toEquiv, Nat.card_prod,
        Subgroup.card_top, Subgroup.card_bot, cC]
    have cB : Nat.card B = 2 := by
      rw [Nat.card_congr (Subgroup.prodEquiv ⊥ ⊤).toEquiv, Nat.card_prod,
        Subgroup.card_top, Subgroup.card_bot, cC]
    have meet (x : C × C) (hA : x ∈ A) (hB : x ∈ B) : x = 1 :=
      Prod.ext (Subgroup.mem_prod.1 hB).1 (Subgroup.mem_prod.1 hA).2
    refine ⟨A, B, fun h => ?_, cA, cB, fun τ x hx h => hx ?_⟩
    · have : Subsingleton A := ⟨fun x y => Subtype.ext
        ((meet x x.2 (h ▸ x.2)).trans (meet y y.2 (h ▸ y.2)).symm)⟩
      have := Nat.card_unique (α := A)
      omega
    · exact τ.injective ((Subtype.ext (meet _ h (τ x).2)).trans (map_one τ).symm)

/-! ### Degrees -/

theorem degree_of_root {L : Type u} [Field L] [Algebra ℚ L] {f : ℚ[X]}
    (hL : IsSplittingField ℚ L f) {a : L} (h : ∀ x ∈ f.rootSet L, x ∈ ℚ⟮a⟯) :
    finrank ℚ L = finrank ℚ ℚ⟮a⟯ := by
  have top : ℚ⟮a⟯ = ⊤ := by
    rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.1 hL).2]
    exact adjoin_le_iff.2 h
  rw [top, finrank_top']

theorem irr3 : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  rw [← cyclotomic_three]
  exact cyclotomic.irreducible_rat (by norm_num)

theorem irr8 : Irreducible (X ^ 4 + 1 : ℚ[X]) := by
  have h : cyclotomic 8 ℚ = X ^ 4 + 1 := by
    rw [show 8 = 2 ^ (2 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  exact h ▸ cyclotomic.irreducible_rat (by norm_num)

/-- The roots of `X⁴ + 1` are `a, -a, 1/a, -1/a`. -/
theorem roots8 {L : Type u} [Field L] {a : L} (ha : a ^ 4 = -1) (x : L) :
    x ^ 4 = -1 ↔ x = a ∨ x = -a ∨ x = 1 / a ∨ x = -(1 / a) := by
  have a0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have b2 : (1 / a) ^ 2 = -a ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 a0)]
    linear_combination ha
  rw [← or_assoc, ← sq_eq_sq_iff_eq_or_eq_neg, ← sq_eq_sq_iff_eq_or_eq_neg, b2,
    ← sub_eq_zero (a := x ^ 2), ← sub_eq_zero (a := x ^ 2) (b := -a ^ 2), ← mul_eq_zero,
    ← sub_eq_zero]
  rw [show (x ^ 2 - a ^ 2) * (x ^ 2 - -a ^ 2) = x ^ 4 - -1 by linear_combination -ha]

theorem split_eq {L : Type u} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hL : IsSplittingField ℚ L f)
    (h : f.natDegree ≠ 0) : ∃ a : L, aeval a f = 0 := by
  obtain ⟨a, ha⟩ := hL.splits'.exists_eval_eq_zero (by
    rw [degree_map]
    exact fun h0 => h (natDegree_eq_of_degree_eq_some h0))
  exact ⟨a, by rwa [eval_map_algebraMap] at ha⟩

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/degrees-of-splitting-fields`, for
every splitting field `L` over `ℚ`: the degrees are `2`, `2`, `4`. Then the explanation. The
polynomial `X³ - 1` is `(X - 1)(X² + X + 1)`, and its only real root is `1`. If `w` is a root of
`X² + X + 1`, it has the degree `2` over `ℚ`, the two roots of this factor are `w` and `-1 - w`, with
the sum `-1`, and so `L = ℚ(w)`. The roots of `(X² - 2)(X² - 8)` are `±√2` and `±2√2`. If `a` is a root of
`X⁴ + 1`, the roots are `±a` and `±1/a`, so `L = ℚ(a)`, and `X⁴ + 1` is irreducible over `ℚ`. -/
theorem degrees_of_splitting_fields :
    (∀ (L : Type u) [Field L] [Algebra ℚ L],
      (IsSplittingField ℚ L (X ^ 3 - 1 : ℚ[X]) → finrank ℚ L = 2 ∧
        ∀ w : L, w ^ 2 + w + 1 = 0 → finrank ℚ ℚ⟮w⟯ = 2 ∧ ℚ⟮w⟯ = ⊤ ∧
          (∀ x : L, x ^ 2 + x + 1 = 0 ↔ x = w ∨ x = -1 - w) ∧
          ∀ x : L, x ^ 3 = 1 ↔ x = 1 ∨ x = w ∨ x = -1 - w) ∧
      (IsSplittingField ℚ L ((X ^ 2 - 2) * (X ^ 2 - 8) : ℚ[X]) → finrank ℚ L = 2) ∧
      (IsSplittingField ℚ L (X ^ 4 + 1 : ℚ[X]) → finrank ℚ L = 4 ∧
        ∀ a : L, a ^ 4 = -1 → ℚ⟮a⟯ = ⊤ ∧
          ∀ x : L, x ^ 4 = -1 ↔ x = a ∨ x = -a ∨ x = 1 / a ∨ x = -(1 / a))) ∧
    (X ^ 3 - 1 : ℚ[X]) = (X - 1) * (X ^ 2 + X + 1) ∧
    (∀ z : ℂ, z ^ 3 = 1 → ((∃ r : ℝ, (r : ℂ) = z) ↔ z = 1)) ∧
    ((X ^ 2 - 2) * (X ^ 2 - 8) : ℚ[X]).rootSet ℂ = {s2, -s2, 2 * s2, -(2 * s2)} ∧
    Irreducible (X ^ 4 + 1 : ℚ[X]) := by
  have r8 : ((X ^ 2 - 2) * (X ^ 2 - 8) : ℚ[X]).rootSet ℂ = {s2, -s2, 2 * s2, -(2 * s2)} := by
    refine rootSet_eq (ne_zero_of (n := 3) (by compute_degree!)) fun z => ?_
    have e : (2 * s2) ^ 2 = 8 := by rw [mul_pow, s2_sq]; norm_num
    change _ ↔ z = s2 ∨ z = -s2 ∨ z = 2 * s2 ∨ z = -(2 * s2)
    rw [← or_assoc, ← sq_eq_sq_iff_eq_or_eq_neg, ← sq_eq_sq_iff_eq_or_eq_neg, e, s2_sq, map_mul,
      mul_eq_zero]
    simp [sub_eq_zero, map_ofNat]
  refine ⟨fun L _ _ => ⟨fun hL => ?_, fun hL => ?_, fun hL => ?_⟩, by ring,
    fun z hz => ⟨?_, ?_⟩, r8, irr8⟩
  · have root (a : L) (h : a ^ 2 + a + 1 = 0) : aeval a (X ^ 2 + X + 1 : ℚ[X]) = 0 := by
      simpa using h
    have two (w : L) (hw : w ^ 2 + w + 1 = 0) (x : L) :
        x ^ 2 + x + 1 = 0 ↔ x = w ∨ x = -1 - w := by
      rw [← sub_eq_zero (a := x) (b := w), ← sub_eq_zero (a := x) (b := -1 - w), ← mul_eq_zero,
        show (x - w) * (x - (-1 - w)) = x ^ 2 + x + 1 by linear_combination -hw]
    have three (w : L) (hw : w ^ 2 + w + 1 = 0) (x : L) :
        x ^ 3 = 1 ↔ x = 1 ∨ x = w ∨ x = -1 - w := by
      rw [← two w hw x, ← sub_eq_zero, ← sub_eq_zero (a := x), ← mul_eq_zero,
        show (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 by ring]
    have deg (w : L) (hw : w ^ 2 + w + 1 = 0) : finrank ℚ ℚ⟮w⟯ = 2 := by
      have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
      have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [adjoin.finrank ⟨_, hm, root w hw⟩,
        ← minpoly.eq_of_irreducible_of_monic irr3 (root w hw) hm, hd]
    have mem (w : L) (hw : w ^ 2 + w + 1 = 0) (x : L) (hx : x ∈ (X ^ 3 - 1 : ℚ[X]).rootSet L) :
        x ∈ ℚ⟮w⟯ := by
      have m := mem_adjoin_simple_self ℚ w
      have hx : x ^ 3 = 1 := sub_eq_zero.1 (by simpa using (mem_rootSet.1 hx).2)
      rcases (three w hw x).1 hx with rfl | rfl | rfl
      exacts [one_mem _, m, sub_mem (neg_mem (one_mem _)) m]
    have sp : ((X ^ 2 + X + 1 : ℚ[X]).map (algebraMap ℚ L)).Splits :=
      hL.splits'.of_dvd (Polynomial.map_ne_zero (ne_zero_of (n := 2) (by compute_degree!)))
        (Polynomial.map_dvd _ ⟨X - 1, by ring⟩)
    obtain ⟨w, hw⟩ := sp.exists_eval_eq_zero (by
      rw [degree_map]
      exact fun h => irr3.not_isUnit (isUnit_iff_degree_eq_zero.2 h))
    have hw : w ^ 2 + w + 1 = 0 := by
      rw [eval_map_algebraMap] at hw
      simpa using hw
    refine ⟨by rw [degree_of_root hL (mem w hw), deg w hw], fun v hv =>
      ⟨deg v hv, ?_, two v hv, three v hv⟩⟩
    rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.1 hL).2]
    exact adjoin_le_iff.2 (mem v hv)
  · have h : IsSplittingField ℚ M2 ((X ^ 2 - 2) * (X ^ 2 - 8) : ℚ[X]) := by
      rw [inside, r8]
      have m := mem_adjoin_simple_self ℚ s2
      have m' : 2 * s2 ∈ M2 := mul_mem (by simp) m
      refine le_antisymm (adjoin_le_iff.2 ?_)
        (adjoin_simple_le_iff.2 (subset_adjoin ℚ _ (by simp)))
      rintro x (rfl | rfl | rfl | rfl)
      exacts [m, neg_mem m, m', neg_mem m']
    rw [same_degree M2 h L hL, deg2]
  · have hd : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!
    have hm : (X ^ 4 + 1 : ℚ[X]).Monic := by monicity!
    have mem (a : L) (ha : a ^ 4 = -1) (x : L) (hx : x ∈ (X ^ 4 + 1 : ℚ[X]).rootSet L) :
        x ∈ ℚ⟮a⟯ := by
      have m := mem_adjoin_simple_self ℚ a
      have hx : x ^ 4 = -1 := eq_neg_of_add_eq_zero_left (by simpa using (mem_rootSet.1 hx).2)
      rcases (roots8 ha x).1 hx with rfl | rfl | rfl | rfl
      exacts [m, neg_mem m, div_mem (one_mem _) m, neg_mem (div_mem (one_mem _) m)]
    obtain ⟨a, ha⟩ := split_eq hL (by omega)
    have ha' : a ^ 4 = -1 := eq_neg_of_add_eq_zero_left (by simpa using ha)
    refine ⟨?_, fun b hb => ⟨?_, roots8 hb⟩⟩
    · rw [degree_of_root hL (mem a ha'), adjoin.finrank ⟨_, hm, ha⟩,
        ← minpoly.eq_of_irreducible_of_monic irr8 ha hm, hd]
    · rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.1 hL).2]
      exact adjoin_le_iff.2 (mem b hb)
  · rintro ⟨r, rfl⟩
    have h : r ^ 3 = 1 ^ 3 := by rw [one_pow]; exact_mod_cast hz
    rw [(Odd.strictMono_pow (by decide : Odd 3)).injective h, Complex.ofReal_one]
  · rintro rfl
    exact ⟨1, Complex.ofReal_one⟩

/-- If `a` is a root of `X³ - 3X + 1`, the two others are `a² - 2` and `2 - a - a²`. -/
theorem roots_cubic {L : Type u} [Field L] {a x : L} (h : a ^ 3 - 3 * a + 1 = 0)
    (hx : x ^ 3 - 3 * x + 1 = 0) : x = a ∨ x = a ^ 2 - 2 ∨ x = 2 - a - a ^ 2 := by
  have : (x - a) * ((x - (a ^ 2 - 2)) * (x - (2 - a - a ^ 2))) = 0 := by
    linear_combination hx - ((a + 1) * x + 1 - a - a ^ 2) * h
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr ((mul_eq_zero.1 h).imp sub_eq_zero.1 sub_eq_zero.1)

/-- Every splitting field of `X(X³ - 3X + 1)` over `ℚ` has the degree `3`. -/
theorem degree_three (L : Type u) [Field L] [Algebra ℚ L]
    (hL : IsSplittingField ℚ L (X * (X ^ 3 - 3 * X + 1) : ℚ[X])) : finrank ℚ L = 3 := by
  have d3 : (X * (X ^ 3 - 3 * X + 1) : ℚ[X]).natDegree = 4 := by compute_degree!
  have : CharZero L := algebraRat.charZero L
  have ev (x : L) : aeval x (X ^ 3 - 3 * X + 1 : ℚ[X]) = x ^ 3 - 3 * x + 1 := by
    simp [map_ofNat]
  have dc : (X ^ 3 - 3 * X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  have sp : ((X ^ 3 - 3 * X + 1 : ℚ[X]).map (algebraMap ℚ L)).Splits :=
    hL.splits'.of_dvd (Polynomial.map_ne_zero (ne_zero_of d3))
      (Polynomial.map_dvd _ (dvd_mul_left _ _))
  obtain ⟨a, ha⟩ := sp.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree (ne_zero_of dc), dc]; norm_num)
  rw [eval_map_algebraMap, ev] at ha
  have root := (W7Symmetry.HowMany.val a).trans ha
  have mon : (Arche.Lessons.Galois.Cubics.poly (-3 : ℚ) 1).Monic := by
    unfold Arche.Lessons.Galois.Cubics.poly; monicity!
  have three : finrank ℚ ℚ⟮a⟯ = 3 := by
    rw [adjoin.finrank ⟨_, mon, root⟩, ← minpoly.eq_of_irreducible_of_monic
      Arche.Lessons.Galois.Cubics.firstIrr root mon, Arche.Lessons.Galois.Cubics.degree3]
  rw [degree_of_root hL (a := a) fun x hx => ?_, three]
  have m := mem_adjoin_simple_self ℚ a
  have two : (2 : L) ∈ ℚ⟮a⟯ := by simp
  have hx := (mem_rootSet.1 hx).2
  rw [map_mul, aeval_X, ev, mul_eq_zero] at hx
  rcases hx with rfl | hx
  · exact zero_mem _
  · rcases roots_cubic ha hx with rfl | rfl | rfl
    exacts [m, sub_mem (pow_mem m 2) two, sub_mem (sub_mem two m) (pow_mem m 2)]

/-- Every splitting field of `X⁴ - 2` over `ℚ` has the degree `8`. -/
theorem degree_eight (L : Type u) [Field L] [Algebra ℚ L]
    (hL : IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X])) : finrank ℚ L = 8 := by
  rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm] at hL
  have pos : 0 < FalseExtend.g := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  rw [same_degree _ (FourthRoot.splitting pos FalseExtend.g_four) L hL,
    FourthRoot.closure_degree FalseExtend.g_four]

/-- Drill `dev.fld.embeddings.splitting-unique.no-preferred-root/degrees-that-cannot-be`. For every
field `K` and every polynomial of degree `4` over it, the degree of a splitting field divides `4!`,
and it is not `5`, `9` or `16`. Over `ℚ` the degrees `3` and `8` occur: every splitting field of
`X(X³ - 3X + 1)` has the degree `3`, and every one of `X⁴ - 2` the degree `8`. -/
theorem degrees_that_cannot_be :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (f : K[X]), f.natDegree = 4 →
      IsSplittingField K L f → FiniteDimensional K L ∧ finrank K L ∣ Nat.factorial 4 ∧
        finrank K L ≠ 5 ∧ finrank K L ≠ 9 ∧ finrank K L ≠ 16) ∧
    (∃ (f : ℚ[X]) (L : Type) (_ : Field L) (_ : Algebra ℚ L), f.natDegree = 4 ∧
      IsSplittingField ℚ L f ∧ finrank ℚ L = 3) ∧
    (∃ (f : ℚ[X]) (L : Type) (_ : Field L) (_ : Algebra ℚ L), f.natDegree = 4 ∧
      IsSplittingField ℚ L f ∧ finrank ℚ L = 8) ∧
    (Nat.factorial 4 = 24 ∧ 3 ∣ 24 ∧ ¬ 5 ∣ 24 ∧ 8 ∣ 24 ∧ ¬ 9 ∣ 24 ∧ ¬ 16 ∣ 24) ∧
    (X * (X ^ 3 - 3 * X + 1) : ℚ[X]).natDegree = 4 ∧ (X ^ 4 - 2 : ℚ[X]).natDegree = 4 ∧
    ∀ (L : Type u) [Field L] [Algebra ℚ L],
      (IsSplittingField ℚ L (X * (X ^ 3 - 3 * X + 1) : ℚ[X]) → finrank ℚ L = 3) ∧
      (IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X]) → finrank ℚ L = 8) := by
  have d3 : (X * (X ^ 3 - 3 * X + 1) : ℚ[X]).natDegree = 4 := by compute_degree!
  have d8 : (X ^ 4 - 2 : ℚ[X]).natDegree = 4 := by compute_degree!
  have s3 := IsSplittingField.splittingField (X * (X ^ 3 - 3 * X + 1) : ℚ[X])
  have s8 := IsSplittingField.splittingField (X ^ 4 - 2 : ℚ[X])
  refine ⟨fun K L _ _ _ f hf hL => ?_, ⟨_, _, _, _, d3, s3, degree_three _ s3⟩,
    ⟨_, _, _, _, d8, s8, degree_eight _ s8⟩,
    by decide, d3, d8, fun L _ _ => ⟨degree_three L, degree_eight L⟩⟩
  obtain ⟨fin, dvd⟩ := Factorial.degree_dvd (by omega) (isSplittingField_iff_intermediateField.1 hL)
  rw [hf] at dvd
  refine ⟨fin, dvd, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at dvd <;> revert dvd <;> decide

end

end Arche.Drills.Items.NoPreferredRoot
