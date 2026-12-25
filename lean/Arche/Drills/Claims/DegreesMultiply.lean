import Arche.Lessons.First.W7Extensions.FourNumbers
import Arche.Lessons.First.W7Extensions.Problems
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.AlgebraTower

set_option autoImplicit false

/-!
Certificates for the claims of `library/pages/fld.extensions.product-basis.mathematics.yaml`.

`K⟮a⟯` is the smallest field that contains `K` and `a`. An `IntermediateField K L` is a field `M` with
`K ⊆ M ⊆ L`; the least one is `⊥`, which is `K`, and the greatest is `⊤`, which is `L`. The degree
`[L : K]` is `finrank K L`. Mathlib's `finrank` is `0` for an infinite dimension, so a degree that is
odd, prime or `12` is finite. The real cube root of `2` is the real number `s` with `s ^ 3 = 2`.
-/

namespace Arche.Drills.Claims.DegreesMultiply

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions

universe u v w x

noncomputable section

/-! ### Tools -/

/-- The degree of a field between divides the degree. -/
theorem part_dvd {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (M : IntermediateField K L) : finrank K M ∣ finrank K L :=
  Dvd.intro _ (finrank_mul_finrank K M L)

/-- A field over `ℚ` with a square root of `2` has an even degree, or an infinite one. -/
theorem two_dvd {F : Type u} [Field F] [Algebra ℚ F] {r : F} (hr : r ^ 2 = 2) :
    2 ∣ finrank ℚ F := by
  rw [← (FalseFinite.finrank_root Nat.prime_two two_ne_zero (x := r) (by simpa using hr)).2]
  exact part_dvd _

theorem not_mem_of_odd {F : Type u} [Field F] [Algebra ℚ F] (M : IntermediateField ℚ F)
    (h : Odd (finrank ℚ M)) {r : F} (hr : r ^ 2 = 2) : r ∉ M := fun hm =>
  Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 (by
    rw [← (FalseFinite.finrank_root Nat.prime_two two_ne_zero (x := r) (by simpa using hr)).2]
    exact finrank_dvd_of_le_right (adjoin_simple_le_iff.2 hm)))

theorem sq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem degree_two : IsIntegral ℚ √(2 : ℝ) ∧ finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 :=
  FalseFinite.finrank_root Nat.prime_two two_ne_zero (by simp)

theorem degree_three {F : Type u} [Field F] [Algebra ℚ F] {s : F} (hs : s ^ 3 = 2) :
    IsIntegral ℚ s ∧ finrank ℚ ℚ⟮s⟯ = 3 :=
  FalseFinite.finrank_root Nat.prime_two three_ne_zero (by simpa using hs)

/-- The powers of `a` below its degree are independent. -/
theorem independent_powers {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L}
    {n : ℕ} (ha : IsIntegral K a) (h : finrank K K⟮a⟯ = n) :
    LinearIndependent K fun i : Fin n => a ^ (i : ℕ) := by
  rw [adjoin.finrank ha] at h
  subst h
  exact linearIndependent_pow a

/-- If `a` has the degree `n`, the elements of `K(a)` are the sums `∑ cᵢ aⁱ` with `i < n`. -/
theorem mem_iff_powers {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L}
    {n : ℕ} (ha : IsIntegral K a) (h : finrank K K⟮a⟯ = n) (z : L) :
    z ∈ K⟮a⟯ ↔ ∃ c : Fin n → K, z = ∑ i, algebraMap K L (c i) * a ^ (i : ℕ) := by
  constructor
  · intro hz
    rw [adjoin.finrank ha] at h
    let b := (adjoin.powerBasis ha).basis.reindex (finCongr h)
    refine ⟨b.repr ⟨z, hz⟩, ?_⟩
    have := congrArg (algebraMap K⟮a⟯ L) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [b, Basis.reindex_apply, PowerBasis.coe_basis, Algebra.smul_def, map_mul, map_pow]
    rfl
  · rintro ⟨c, rfl⟩
    exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem (mem_adjoin_simple_self K a) _)

/-- `[ℚ(√2, ∛2) : ℚ] = 6`. -/
theorem degree_six {s : ℝ} (hs : s ^ 3 = 2) : finrank ℚ ℚ⟮√2, s⟯ = 6 := by
  rw [Problems.coprime_step1 degree_two.1 (degree_three hs).1
    (by rw [degree_two.2, (degree_three hs).2]; decide), degree_two.2, (degree_three hs).2]

/-! ### A question that one does not want to calculate -/

/-- Let `s = ∛2` and `t = ∛4` be the real roots. No rational `a`, `b`, `c` satisfy
`√2 = a + b∛2 + c∛4`. The numbers of this form are the elements of the field `ℚ(∛2)`, and its degree
is `3`. A field between `ℚ` and `ℝ`, or between `ℚ` and `ℂ`, whose degree over `ℚ` is odd does not
contain `√2`; for every odd `n` and every real `x` with `xⁿ = 2`, the field `ℚ(x)` is one of these. -/
theorem no_square_root :
    (∀ s t : ℝ, s ^ 3 = 2 → t ^ 3 = 4 →
      (¬∃ a b c : ℚ, √2 = a + b * s + c * t) ∧
      (∀ z : ℝ, z ∈ ℚ⟮s⟯ ↔ ∃ a b c : ℚ, z = a + b * s + c * t) ∧ finrank ℚ ℚ⟮s⟯ = 3) ∧
    (∃ s t : ℝ, s ^ 3 = 2 ∧ t ^ 3 = 4) ∧
    (∀ M : IntermediateField ℚ ℝ, Odd (finrank ℚ M) → √2 ∉ M) ∧
    (∀ M : IntermediateField ℚ ℂ, Odd (finrank ℚ M) → ((√2 : ℝ) : ℂ) ∉ M) ∧
    (∀ (n : ℕ) (x : ℝ), Odd n → x ^ n = 2 → finrank ℚ ℚ⟮x⟯ = n ∧ √2 ∉ ℚ⟮x⟯) := by
  refine ⟨fun s t hs ht => ?_, ?_, fun M h => not_mem_of_odd M h sq2,
    fun M h => not_mem_of_odd M h (by rw [← Complex.ofReal_pow, sq2]; norm_num), fun n x hn hx => ?_⟩
  · obtain ⟨is, d⟩ := degree_three hs
    have e : t = s ^ 2 := (show Odd 3 by decide).strictMono_pow.injective
      (by simp only [ht, ← pow_mul]; rw [mul_comm, pow_mul, hs]; norm_num)
    have mem (z : ℝ) : z ∈ ℚ⟮s⟯ ↔ ∃ a b c : ℚ, z = a + b * s + c * t := by
      rw [mem_iff_powers is d]
      constructor
      · rintro ⟨c, h⟩
        exact ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three, e] using h⟩
      · rintro ⟨a, b, c, h⟩
        exact ⟨![a, b, c], by simpa [Fin.sum_univ_three, e] using h⟩
    exact ⟨fun h => not_mem_of_odd ℚ⟮s⟯ (by rw [d]; decide) sq2 ((mem _).2 h), mem, d⟩
  · exact ⟨_, _, Real.rpow_inv_natCast_pow zero_le_two three_ne_zero,
      Real.rpow_inv_natCast_pow zero_le_four three_ne_zero⟩
  · have d := (FalseFinite.finrank_root Nat.prime_two hn.pos.ne' (x := x) (by simpa using hx)).2
    exact ⟨d, not_mem_of_odd _ (by rwa [d]) sq2⟩

/-! ### Prime degree -/

/-- If `[L : K]` is a prime number, the only fields between `K` and `L` are these two, and each `a` in
`L` that is not in `K` gives `K(a) = L`. -/
theorem prime (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (h : (finrank K L).Prime) :
    (∀ M : IntermediateField K L, M = ⊥ ∨ M = ⊤) ∧
    (∀ a : L, a ∉ Set.range (algebraMap K L) → K⟮a⟯ = ⊤) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos h.pos
  have key (M : IntermediateField K L) : M = ⊥ ∨ M = ⊤ := by
    rcases (Nat.dvd_prime h).1 (part_dvd M) with h1 | h1
    · exact Or.inl (IntermediateField.finrank_eq_one_iff.1 h1)
    · exact Or.inr (IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [h1, finrank_top']))
  refine ⟨key, fun a ha => (key _).resolve_left fun hb => ha ?_⟩
  exact mem_bot.1 (adjoin_simple_eq_bot_iff.1 hb)

/-! ### The table of degrees -/

/-- One step: the field `M` is `E(x)` for an `x` whose square lies in `E`. The step may be trivial. -/
def SquareStep {Ω : Type u} [Field Ω] [Algebra ℚ Ω] (E M : IntermediateField ℚ Ω) : Prop :=
  ∃ x : Ω, x ^ 2 ∈ E ∧ M = E ⊔ ℚ⟮x⟯

theorem square_step {Ω : Type u} [Field Ω] [Algebra ℚ Ω] {E M : IntermediateField ℚ Ω}
    (h : SquareStep E M) : finrank ℚ M = finrank ℚ E ∨ finrank ℚ M = finrank ℚ E * 2 := by
  obtain ⟨x, hx, rfl⟩ := h
  have e : finrank ℚ ↥(E ⊔ ℚ⟮x⟯) = finrank ℚ E * finrank E E⟮x⟯ := by
    rw [← restrictScalars_adjoin_eq_sup]
    exact (finrank_mul_finrank ℚ E E⟮x⟯).symm
  let c : E := ⟨x ^ 2, hx⟩
  have monic : (X ^ 2 - C c).Monic := monic_X_pow_sub_C c two_ne_zero
  have root : aeval x (X ^ 2 - C c) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have ix : IsIntegral E x := ⟨_, monic, root⟩
  have le := natDegree_le_of_dvd (minpoly.dvd _ x root) monic.ne_zero
  have pos := minpoly.natDegree_pos ix
  rw [natDegree_X_pow_sub_C] at le
  rw [e, adjoin.finrank ix]
  obtain h | h : (minpoly E x).natDegree = 1 ∨ (minpoly E x).natDegree = 2 := by omega
  · exact Or.inl (by rw [h, mul_one])
  · exact Or.inr (by rw [h])

/-- A field with `2 ^ k` elements contains `𝔽₂`, and has the degree `k` over it. -/
theorem degree_over_two (F : Type u) [Field F] (k : ℕ) (h : Nat.card F = 2 ^ k) :
    ∃ _ : Algebra (ZMod 2) F, finrank (ZMod 2) F = k := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  have := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, pp, hn⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card, h] at hn
  have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1
    (pp.dvd_of_dvd_pow (n := k) (by rw [hn]; exact dvd_pow_self p n.pos.ne'))
  subst p2
  let := ZMod.algebra F 2
  refine ⟨inferInstance, ?_⟩
  have c := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [h, Nat.card_zmod] at c
  exact (Nat.pow_right_injective le_rfl c).symm

/-- Four statements. A field between `ℝ` and `ℂ` is one of the two. If `[L : ℚ] = 12`, the minimal
polynomial of each element of `L` has one of the degrees `1, 2, 3, 4, 6, 12`. A field with `32`
elements has degree `5` over its prime field `𝔽₂` and has no subfield with `4` elements. Let
`ℚ = M₀, M₁, …, M_r` be fields inside any field `Ω` over `ℚ`, where each `M_{i+1}` arises from `M_i`
by adjoining an `x` with `x²` in `M_i`: then `[M_r : ℚ]` is a power of `2`, and no cube root of `2` lies
in `M_r`. -/
theorem table :
    (∀ M : IntermediateField ℝ ℂ, M = ⊥ ∨ M = ⊤) ∧
    (∀ (L : Type u) [Field L] [Algebra ℚ L], finrank ℚ L = 12 →
      ∀ a : L, (minpoly ℚ a).natDegree ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) ∧
    (∀ (F : Type v) [Field F], Nat.card F = 32 →
      (∃ _ : Algebra (ZMod 2) F, finrank (ZMod 2) F = 5) ∧ ¬∃ S : Subfield F, Nat.card S = 4) ∧
    (∀ (Ω : Type w) [Field Ω] [Algebra ℚ Ω] (r : ℕ) (M : ℕ → IntermediateField ℚ Ω),
      M 0 = ⊥ → (∀ i < r, SquareStep (M i) (M (i + 1))) →
      (∃ n, finrank ℚ (M r) = 2 ^ n) ∧ ∀ s : Ω, s ^ 3 = 2 → s ∉ M r) := by
  refine ⟨(prime ℝ ℂ (by rw [Complex.finrank_real_complex]; exact Nat.prime_two)).1, ?_, ?_, ?_⟩
  · intro L _ _ h a
    have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
    have d := part_dvd ℚ⟮a⟯
    rw [adjoin.finrank (IsIntegral.of_finite ℚ a), h] at d
    have := Nat.mem_divisors.2 ⟨d, by norm_num⟩
    rwa [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at this
  · intro F _ h
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    constructor
    · exact degree_over_two F 5 (by rw [h]; norm_num)
    · rintro ⟨S, hS⟩
      have c := Module.natCard_eq_pow_finrank (K := S) (V := F)
      rw [h, hS, show 4 = 2 ^ 2 by norm_num, ← pow_mul] at c
      have := Nat.pow_right_injective le_rfl (show 2 ^ 5 = 2 ^ _ from c)
      omega
  · intro Ω _ _ r M h0 hM
    have pow : ∃ n, finrank ℚ (M r) = 2 ^ n := by
      induction r with
      | zero => exact ⟨0, by rw [h0, IntermediateField.finrank_bot, pow_zero]⟩
      | succ r ih =>
        obtain ⟨n, hn⟩ := ih fun i hi => hM i (by omega)
        rcases square_step (hM r (by omega)) with h | h
        · exact ⟨n, h.trans hn⟩
        · exact ⟨n + 1, by rw [h, hn, pow_succ]⟩
    refine ⟨pow, fun s hs hm => ?_⟩
    obtain ⟨n, hn⟩ := pow
    have d := finrank_dvd_of_le_right (adjoin_simple_le_iff.2 hm : ℚ⟮s⟯ ≤ M r)
    rw [hn, (degree_three hs).2] at d
    exact absurd (Nat.prime_three.dvd_of_dvd_pow d) (by decide)

/-! ### Count the elements -/

/-- Let `K` have `q` elements, let `[M : K] = m` be finite and let `L` be a space of finite dimension
`n` over `M`. Then `M` has `q ^ m` elements and `L` has `q ^ (m * n)`. A vector space over `K` with
`q ^ d` elements has a finite basis, and its dimension is `d`. The spaces `ℚ`, `ℚ²` and `ℚ³` have
equally many elements, and the dimensions `1`, `2` and `3`. -/
theorem counting :
    (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Finite K] [Field M] [Algebra K M]
      [FiniteDimensional K M] [AddCommGroup L] [Module M L] [FiniteDimensional M L] (q m n : ℕ),
      Nat.card K = q → finrank K M = m → finrank M L = n →
      Nat.card M = q ^ m ∧ Nat.card L = q ^ (m * n)) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [Finite K] [AddCommGroup V] [Module K V] (d : ℕ),
      Nat.card V = Nat.card K ^ d → FiniteDimensional K V ∧ finrank K V = d) ∧
    (Nonempty (ℚ ≃ (Fin 2 → ℚ)) ∧ Nonempty (ℚ ≃ (Fin 3 → ℚ)) ∧
      finrank ℚ ℚ = 1 ∧ finrank ℚ (Fin 2 → ℚ) = 2 ∧ finrank ℚ (Fin 3 → ℚ) = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro K M L _ _ _ _ _ _ _ _ q m n rfl rfl rfl
    have : Finite M := Module.finite_of_finite K
    have c := Module.natCard_eq_pow_finrank (K := K) (V := M)
    exact ⟨c, by rw [pow_mul, ← c]; exact Module.natCard_eq_pow_finrank⟩
  · intro K V _ _ _ _ d h
    have one : 1 < Nat.card K := Finite.one_lt_card
    have : Finite V := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
    refine ⟨inferInstance, ?_⟩
    rw [Module.natCard_eq_pow_finrank (K := K)] at h
    exact Nat.pow_right_injective one h
  · have e (n : ℕ) (hn : 0 < n) : Nonempty (ℚ ≃ (Fin n → ℚ)) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact nonempty_equiv_of_countable
    exact ⟨e 2 (by norm_num), e 3 (by norm_num), finrank_self ℚ, by simp, by simp⟩

/-! ### For rings as well -/

/-- Let `B` be a subring of the ring `A` and `V` a left module over `A`. If `(xᵢ)` is a basis of `A` as
a left module over `B`, and `(yⱼ)` is a basis of `V` over `A`, then the `xᵢ yⱼ` are a basis of `V` over
`B`. The index sets are arbitrary, and no ring is assumed to be commutative. -/
theorem rings (A : Type u) [Ring A] (B : Subring A) (V : Type v) [AddCommGroup V] [Module A V]
    (I : Type w) (J : Type x) (x : Basis I B A) (y : Basis J A V) :
    ∃ b : Basis (I × J) B V, ∀ i j, b (i, j) = x i • y j :=
  ⟨x.smulTower y, fun i j => x.smulTower_apply y (i, j)⟩

/-! ### The six products -/

/-- The six products `√2ⁱ sʲ` are independent over `ℚ`. -/
theorem six_independent {s : ℝ} (hs : s ^ 3 = 2) :
    LinearIndependent ℚ fun p : Fin 2 × Fin 3 => √2 ^ (p.1 : ℕ) * s ^ (p.2 : ℕ) := by
  have d2 := degree_two
  have d3 := degree_three hs
  have t := Problems.tower (K := ℚ) √2 s
  rw [degree_six hs, d2.2] at t
  have h := linearIndependent_smul
    (independent_powers (AdjoinSimple.isIntegral_gen ℚ √(2 : ℝ) |>.2 d2.1)
      (n := 2) (by
        rw [adjoin.finrank (AdjoinSimple.isIntegral_gen ℚ √(2 : ℝ) |>.2 d2.1), minpoly_gen,
          ← adjoin.finrank d2.1, d2.2]))
    (independent_powers (K := ℚ⟮√(2 : ℝ)⟯) (a := s) (n := 3) d3.1.tower_top (by omega))
  convert h using 2 with p
  simp [Algebra.smul_def]

/-- With `r = √2` and `s = ∛2`, the products `rⁱ sʲ` for `i = 0, 1` and `j = 0, 1, 2` are a basis of
`ℚ(√2, ∛2)` over `ℚ`, and the degree is `6`. -/
theorem six_products (s : ℝ) (hs : s ^ 3 = 2) :
    (∃ b : Basis (Fin 2 × Fin 3) ℚ ℚ⟮√2, s⟯,
      ∀ i j, (b (i, j) : ℝ) = √2 ^ (i : ℕ) * s ^ (j : ℕ)) ∧
    finrank ℚ ℚ⟮√2, s⟯ = 6 := by
  have d := degree_six hs
  have h2 : √2 ∈ ℚ⟮√2, s⟯ := subset_adjoin ℚ _ (by simp)
  have h3 : s ∈ ℚ⟮√2, s⟯ := subset_adjoin ℚ _ (by simp)
  let f : Fin 2 × Fin 3 → ℚ⟮√2, s⟯ := fun p =>
    ⟨√2 ^ (p.1 : ℕ) * s ^ (p.2 : ℕ), mul_mem (pow_mem h2 _) (pow_mem h3 _)⟩
  have li : LinearIndependent ℚ f :=
    LinearIndependent.of_comp (ℚ⟮√2, s⟯.val.toLinearMap) (six_independent hs)
  refine ⟨⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [d]), fun i j => ?_⟩, d⟩
  simp [f]

/-! ### Odd degree -/

/-- If `[K(a) : K]` is finite and odd, then `K(a²) = K(a)`. And `∛2 = ½ (∛4)²` for the real roots. -/
theorem odd_square :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L),
      Odd (finrank K K⟮a⟯) → K⟮a ^ 2⟯ = K⟮a⟯) ∧
    (∀ s t : ℝ, s ^ 3 = 2 → t ^ 3 = 4 → s = 1 / 2 * t ^ 2) := by
  refine ⟨fun K L _ _ _ a h => Problems.square_step2 h, fun s t hs ht => ?_⟩
  refine (show Odd 3 by decide).strictMono_pow.injective ?_
  linear_combination hs - (t ^ 3 + 4) / 8 * ht

/-! ### Its neighbours -/

/-- `ℚ(√2)` and `ℚ(√3)` have the degree `2`, and neither contains the other. `[ℚ(√2, √8) : ℚ] = 2`,
while `[ℚ(√2) : ℚ] · [ℚ(√8) : ℚ] = 4`. If `M` and `N` lie between `K` and `L` and `[L : K]` is finite,
the least common multiple of `[M : K]` and `[N : K]` divides `[L : K]`. -/
theorem neighbours :
    (finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧ finrank ℚ ℚ⟮√(3 : ℝ)⟯ = 2 ∧
      ¬ℚ⟮√(2 : ℝ)⟯ ≤ ℚ⟮√(3 : ℝ)⟯ ∧ ¬ℚ⟮√(3 : ℝ)⟯ ≤ ℚ⟮√(2 : ℝ)⟯) ∧
    (finrank ℚ ℚ⟮√2, √(8 : ℝ)⟯ = 2 ∧ finrank ℚ ℚ⟮√(2 : ℝ)⟯ * finrank ℚ ℚ⟮√(8 : ℝ)⟯ = 4) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      (M N : IntermediateField K L), Nat.lcm (finrank K M) (finrank K N) ∣ finrank K L) := by
  have d3 : IsIntegral ℚ √(3 : ℝ) ∧ finrank ℚ ℚ⟮√(3 : ℝ)⟯ = 2 :=
    FalseFinite.finrank_root Nat.prime_three two_ne_zero (by simp)
  have no : ¬ℚ⟮√(3 : ℝ)⟯ ≤ ℚ⟮√(2 : ℝ)⟯ := fun h =>
    FourNumbers.not_mem (h (mem_adjoin_simple_self ℚ _))
  have e8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have m2 : √(2 : ℝ) ∈ ℚ⟮√(2 : ℝ)⟯ := mem_adjoin_simple_self ℚ _
  have m8 : √(8 : ℝ) ∈ ℚ⟮√(2 : ℝ)⟯ := by rw [e8]; exact mul_mem (ofNat_mem _ 2) m2
  have pair : ℚ⟮√2, √(8 : ℝ)⟯ = ℚ⟮√(2 : ℝ)⟯ := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
    rintro x (rfl | rfl)
    exacts [m2, m8]
  have one : ℚ⟮√(8 : ℝ)⟯ = ℚ⟮√(2 : ℝ)⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 m8) (adjoin_simple_le_iff.2 ?_)
    have := div_mem (mem_adjoin_simple_self ℚ √(8 : ℝ)) (ofNat_mem _ 2)
    rwa [e8, mul_div_cancel_left₀ _ (by norm_num), ← e8] at this
  refine ⟨⟨degree_two.2, d3.2, fun h => no ?_, no⟩,
    ⟨by rw [pair, degree_two.2], by rw [one, degree_two.2]⟩,
    fun K L _ _ _ _ M N => Nat.lcm_dvd (part_dvd M) (part_dvd N)⟩
  have := adjoin.finiteDimensional d3.1
  exact (IntermediateField.eq_of_le_of_finrank_eq h (by rw [degree_two.2, d3.2])).ge

end

end Arche.Drills.Claims.DegreesMultiply
