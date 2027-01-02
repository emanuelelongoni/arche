import Arche.Drills.Claims.DegreesMultiply
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/fld.extensions.product-basis.yaml`.

`K⟮a⟯` is the smallest field that contains `K` and `a`, and `K⟮a, b⟯` the smallest that contains `K`,
`a` and `b`. The degree `[L : K]` is `finrank K L`, and so is every other dimension. Mathlib's
`finrank` is `0` for an infinite dimension. The real cube roots of `2` and `4` are the real numbers
`s` and `t` with `s ^ 3 = 2` and `t ^ 3 = 4`.
-/

namespace Arche.Drills.Items.DegreesMultiply

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Drills.Claims.DegreesMultiply

universe u v w

noncomputable section

/-- `[ℚ(√2, √3) : ℚ] = 4`. -/
theorem degree_four : finrank ℚ ℚ⟮√2, √(3 : ℝ)⟯ = 4 := by
  obtain ⟨b, -⟩ := FourNumbers.basis
  exact (finrank_eq_card_basis b).trans (Fintype.card_fin 4)

/-! ### Which degrees fit? -/

/-- Drill `fld.extensions.product-basis/which-degrees`. If a field `L` over `ℚ` contains a square root
of `2`, then `2` divides `[L : ℚ]`, so this is not `3` and not `9`. Among the fields between `ℚ` and `ℝ`
that contain `√2` there is one of degree `4`, which is `ℚ(√2, √3)`, and one of degree `6`, which is
`ℚ(√2, ∛2)`. -/
theorem which_degrees :
    (∀ (L : Type u) [Field L] [Algebra ℚ L] (r : L), r ^ 2 = 2 →
      2 ∣ finrank ℚ L ∧ finrank ℚ L ≠ 3 ∧ finrank ℚ L ≠ 9) ∧
    finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧
    (√2 ∈ ℚ⟮√2, √(3 : ℝ)⟯ ∧ finrank ℚ ℚ⟮√2, √(3 : ℝ)⟯ = 4) ∧
    (∃ s : ℝ, s ^ 3 = 2 ∧ √2 ∈ ℚ⟮√2, s⟯ ∧ finrank ℚ ℚ⟮√2, s⟯ = 6) := by
  refine ⟨fun L _ _ r hr => ?_, degree_two.2, ⟨subset_adjoin ℚ _ (by simp), degree_four⟩, ?_⟩
  · have := two_dvd hr
    exact ⟨this, by omega, by omega⟩
  · obtain ⟨s, -, hs, -⟩ := no_square_root.2.1
    exact ⟨s, hs, subset_adjoin ℚ _ (by simp), degree_six hs⟩

/-- Drill `fld.extensions.product-basis/degrees`. The four degrees are `4`, `6`, `2` and `3`. The
reasons hold too: `√3` is not in `ℚ(√2)`; `2` and `3` divide the second degree, which is at most `6`;
`√8 = 2√2`; and `∛4` is the square of `∛2`. -/
theorem degrees (s t : ℝ) (hs : s ^ 3 = 2) (ht : t ^ 3 = 4) :
    (finrank ℚ ℚ⟮√2, √(3 : ℝ)⟯ = 4 ∧ finrank ℚ ℚ⟮√2, s⟯ = 6 ∧ finrank ℚ ℚ⟮√2, √(8 : ℝ)⟯ = 2 ∧
      finrank ℚ ℚ⟮s, t⟯ = 3) ∧
    √(3 : ℝ) ∉ ℚ⟮√(2 : ℝ)⟯ ∧
    (finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧ finrank ℚ ℚ⟮s⟯ = 3 ∧ 2 ∣ finrank ℚ ℚ⟮√2, s⟯ ∧
      3 ∣ finrank ℚ ℚ⟮√2, s⟯ ∧ finrank ℚ ℚ⟮√2, s⟯ ≤ 2 * 3) ∧
    √(8 : ℝ) = 2 * √2 ∧ t = s ^ 2 := by
  have e : t = s ^ 2 := (show Odd 3 by decide).strictMono_pow.injective
    (by simp only [ht, ← pow_mul]; rw [mul_comm, pow_mul, hs]; norm_num)
  have m : s ∈ ℚ⟮s⟯ := mem_adjoin_simple_self ℚ s
  have pair : ℚ⟮s, t⟯ = ℚ⟮s⟯ := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
    rintro x (rfl | rfl)
    exacts [m, e ▸ pow_mem m 2]
  have d3 := (degree_three hs).2
  have d6 := degree_six hs
  refine ⟨⟨degree_four, d6, neighbours.{0, 0}.2.1.1, by rw [pair, d3]⟩, FourNumbers.not_mem,
    ⟨degree_two.2, d3, by omega, by omega, by omega⟩, ?_, e⟩
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Drill `fld.extensions.product-basis/sixteen-in-sixty-four`. A field with `64` elements has no
subfield with `16` elements, and no field with `16` elements maps into it. A space of dimension `d` over
a field with `16` elements has `16 ^ d` elements, and `64` is no power of `16`, though `16` divides `64`.
Over `𝔽₂` the degrees are `4` and `6`, and `4` does not divide `6`. -/
theorem sixteen_in_sixty_four :
    (∀ (F : Type u) [Field F], Nat.card F = 64 → (¬∃ S : Subfield F, Nat.card S = 16) ∧
      ∀ (E : Type v) [Field E], Nat.card E = 16 → IsEmpty (E →+* F)) ∧
    (∀ (E : Type v) (V : Type w) [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V],
      Nat.card E = 16 → Nat.card V = 16 ^ finrank E V) ∧
    (∀ d : ℕ, 16 ^ d ≠ 64) ∧ 16 ∣ 64 ∧
    (∀ (E : Type v) [Field E], Nat.card E = 16 → ∃ _ : Algebra (ZMod 2) E, finrank (ZMod 2) E = 4) ∧
    (∀ (F : Type u) [Field F], Nat.card F = 64 →
      ∃ _ : Algebra (ZMod 2) F, finrank (ZMod 2) F = 6) ∧ ¬4 ∣ 6 := by
  have power (d : ℕ) : 16 ^ d ≠ 64 := fun hd => by
    rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul] at hd
    have := Nat.pow_right_injective le_rfl (show 2 ^ (4 * d) = 2 ^ 6 from hd)
    omega
  have sub (F : Type u) [Field F] (h : Nat.card F = 64) : ¬∃ S : Subfield F, Nat.card S = 16 := by
    rintro ⟨S, hS⟩
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
    have e := Module.natCard_eq_pow_finrank (K := S) (V := F)
    rw [h, hS] at e
    exact power _ e.symm
  refine ⟨fun F _ h => ⟨sub F h, fun E _ hE => ⟨fun f => sub F h ⟨f.fieldRange, ?_⟩⟩⟩,
    fun E V _ _ _ _ hE => hE ▸ Module.natCard_eq_pow_finrank, power, by decide,
    fun E _ h => degree_over_two E 4 (by rw [h]; norm_num),
    fun F _ h => degree_over_two F 6 (by rw [h]; norm_num), by decide⟩
  rw [← hE]
  exact (Nat.card_congr (Equiv.ofInjective f f.injective)).symm

/-! ### Work with the list -/

/-- Drill `fld.extensions.product-basis/coordinates`. Let `r = √2` and `s = ∛2`. If
`(1 + rs)² = ∑ cᵢⱼ rⁱ sʲ` with rational `cᵢⱼ`, for `i = 0, 1` and `j = 0, 1, 2`, then the coefficients of
`1, s, s²` are `1, 0, 2` and those of `r, rs, rs²` are `0, 2, 0`; and with these numbers it is true. -/
theorem coordinates (s : ℝ) (hs : s ^ 3 = 2) (c : Fin 2 → Fin 3 → ℚ) :
    (1 + √2 * s) ^ 2 = ∑ i, ∑ j, (c i j : ℝ) * (√2 ^ (i : ℕ) * s ^ (j : ℕ)) ↔
      c = ![![1, 0, 2], ![0, 2, 0]] := by
  have value : (1 + √2 * s) ^ 2 = 1 + 2 * (√2 * s) + 2 * s ^ 2 := by
    linear_combination s ^ 2 * sq2
  constructor
  · intro h
    have li := Fintype.linearIndependent_iff.1 (six_independent hs)
      (fun p => c p.1 p.2 - (![![1, 0, 2], ![0, 2, 0]] : Fin 2 → Fin 3 → ℚ) p.1 p.2) (by
        rw [value] at h
        simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Algebra.smul_def]
        simp at h ⊢
        linear_combination -h)
    funext i j
    exact sub_eq_zero.1 (li (i, j))
  · rintro rfl
    rw [value]
    simp [Fin.sum_univ_two, Fin.sum_univ_three]
    ring

/-- If `1, x` is a basis, then `a + bx = 0` only for `a = b = 0`. -/
theorem both_zero {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (X : Basis (Fin 2) K L) (h : X 0 = 1) (a b : K)
    (e : algebraMap K L a + algebraMap K L b * X 1 = 0) : a = 0 ∧ b = 0 := by
  have := Fintype.linearIndependent_iff.1 X.linearIndependent ![a, b]
    (by simpa [Fin.sum_univ_two, h, Algebra.smul_def] using e)
  exact ⟨this 0, this 1⟩

/-- If `1, x` is a basis, every element is `a + bx`. -/
theorem exists_sum {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (X : Basis (Fin 2) K L) (h : X 0 = 1) (z : L) :
    ∃ a b : K, z = algebraMap K L a + algebraMap K L b * X 1 :=
  ⟨X.repr z 0, X.repr z 1, by
    simpa [Fin.sum_univ_two, h, Algebra.smul_def] using (X.sum_repr z).symm⟩

/-- Drill `fld.extensions.product-basis/sum-in-place-of-product`. Let `1, x` be a basis of `M` over `K`
and `1, y` a basis of `L` over `M`. Every element of `L` is `a + by` with `a`, `b` in `M`, which is the
first line. Every `a` in `M` is `c + dx` with `c`, `d` in `K`, but `x` itself is not in `K`, and `xy` is
not `c + dx + by` with `c`, `d`, `b` in `K`: so the second line is false for all such fields. The
elements `1, x, y` do not span `L` over `K`, but they are independent, as the last line says. For
`b = c + dx` one has `by = cy + d·xy`, and the degree is `4`. Such fields exist: `ℚ`, `ℚ(√2)` and
`ℚ(√2)(√3)`. -/
theorem sum_in_place_of_product :
    (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L] [Algebra K M]
      [Algebra M L] [Algebra K L] [IsScalarTower K M L] (X : Basis (Fin 2) K M)
      (Y : Basis (Fin 2) M L) (x : M) (y : L), X 0 = 1 → X 1 = x → Y 0 = 1 → Y 1 = y →
      (∀ z : L, ∃ a b : M, z = algebraMap M L a + algebraMap M L b * y) ∧
      (∀ a : M, ∃ c d : K, a = algebraMap K M c + algebraMap K M d * x) ∧
      x ∉ Set.range (algebraMap K M) ∧
      (¬∃ c d b : K, algebraMap M L x * y =
        algebraMap K L c + algebraMap K L d * algebraMap M L x + algebraMap K L b * y) ∧
      Submodule.span K {1, algebraMap M L x, y} ≠ ⊤ ∧
      (∀ c d b : K,
        algebraMap K L c + algebraMap K L d * algebraMap M L x + algebraMap K L b * y = 0 →
        b = 0 ∧ algebraMap K M c + algebraMap K M d * x = 0 ∧ c = 0 ∧ d = 0) ∧
      (∀ c d : K, algebraMap M L (algebraMap K M c + algebraMap K M d * x) * y =
        algebraMap K L c * y + algebraMap K L d * (algebraMap M L x * y)) ∧
      finrank K L = 4) ∧
    (∃ (X : Basis (Fin 2) ℚ ℚ⟮√(2 : ℝ)⟯)
      (Y : Basis (Fin 2) ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(2 : ℝ)⟯⟮√(3 : ℝ)⟯), X 0 = 1 ∧ Y 0 = 1) := by
  constructor
  · rintro K M L _ _ _ _ _ _ _ X Y _ _ hX rfl hY rfl
    have t (c : K) : algebraMap K L c = algebraMap M L (algebraMap K M c) :=
      IsScalarTower.algebraMap_apply K M L c
    have hx : X 1 ∉ Set.range (algebraMap K M) := by
      rintro ⟨c, hc⟩
      exact one_ne_zero (both_zero X hX (-c) 1 (by rw [← hc]; simp)).2
    have no : ¬∃ c d b : K, algebraMap M L (X 1) * Y 1 =
        algebraMap K L c + algebraMap K L d * algebraMap M L (X 1) + algebraMap K L b * Y 1 := by
      rintro ⟨c, d, b, h⟩
      have := (both_zero Y hY (algebraMap K M c + algebraMap K M d * X 1)
        (algebraMap K M b - X 1) (by
          simp only [map_add, map_sub, map_mul, ← t]
          linear_combination -h)).2
      exact hx ⟨b, sub_eq_zero.1 this⟩
    refine ⟨exists_sum Y hY, exists_sum X hX, hx, no, fun h => no ?_, fun c d b h => ?_,
      fun c d => by simp only [map_add, map_mul, ← t]; ring, ?_⟩
    · have m : algebraMap M L (X 1) * Y 1 ∈ Submodule.span K {1, algebraMap M L (X 1), Y 1} :=
        h ▸ Submodule.mem_top
      obtain ⟨c, d, b, e⟩ := Submodule.mem_span_triple.1 m
      exact ⟨c, d, b, by rw [← e]; simp [Algebra.smul_def]⟩
    · obtain ⟨h1, h2⟩ := both_zero Y hY (algebraMap K M c + algebraMap K M d * X 1)
        (algebraMap K M b) (by simp only [map_add, map_mul, ← t]; exact h)
      exact ⟨(map_eq_zero _).1 h2, h1, both_zero X hX c d h1⟩
    · rw [finrank_eq_card_basis (X.smulTower Y)]
      rfl
  · obtain ⟨X, hX, -⟩ := FourNumbers.lower
    obtain ⟨Y, hY, -⟩ := FourNumbers.upper
    exact ⟨X, Y, Subtype.ext hX, Subtype.ext hY⟩

/-! ### Change the scalars -/

/-- The `3 × 3` matrices with entries in `ℚ(√2)` have the dimension `18` over `ℚ`. -/
theorem matrices : finrank ℚ (Matrix (Fin 3) (Fin 3) ℚ⟮√(2 : ℝ)⟯) = 18 := by
  have h := finrank_matrix ℚ ℚ⟮√(2 : ℝ)⟯ (Fin 3) (Fin 3)
  rw [degree_two.2, Fintype.card_fin] at h
  exact h

/-- The elements of `ℚ(√2)` are the numbers `a + b√2`. -/
theorem mem_two (z : ℝ) : z ∈ ℚ⟮√(2 : ℝ)⟯ ↔ ∃ a b : ℚ, z = a + b * √2 := by
  rw [mem_iff_powers degree_two.1 degree_two.2]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨![a, b], by simpa [Fin.sum_univ_two] using h⟩

/-- Drill `fld.extensions.product-basis/fewer-scalars`. `ℂ³` has the dimension `6` over `ℝ`. If
`[M : K] = 3` and `V` has the dimension `4` over `M`, then `V` has the dimension `12` over `K`. The
numbers `a + b√2` with rational `a`, `b` are the field `ℚ(√2)`, and the `3 × 3` matrices with entries
in it have the dimension `18` over `ℚ`. -/
theorem fewer_scalars :
    finrank ℝ (Fin 3 → ℂ) = 6 ∧
    (∀ (K : Type u) (M : Type v) (V : Type w) [Field K] [Field M] [Algebra K M] [AddCommGroup V]
      [Module M V] [Module K V] [IsScalarTower K M V],
      finrank K M = 3 → finrank M V = 4 → finrank K V = 12) ∧
    (∀ z : ℝ, z ∈ ℚ⟮√(2 : ℝ)⟯ ↔ ∃ a b : ℚ, z = a + b * √2) ∧
    finrank ℚ (Matrix (Fin 3) (Fin 3) ℚ⟮√(2 : ℝ)⟯) = 18 := by
  refine ⟨?_, fun K M V _ _ _ _ _ _ _ h1 h2 => ?_, mem_two, matrices⟩
  · have h := finrank_mul_finrank ℝ ℂ (Fin 3 → ℂ)
    rw [Complex.finrank_real_complex, finrank_fin_fun] at h
    exact h.symm
  · rw [← finrank_mul_finrank K M V, h1, h2]

/-- If the powers of `a` are independent, equal sums of them have equal coefficients. -/
theorem same_coefficients {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L} {n : ℕ}
    (li : LinearIndependent K fun i : Fin n => a ^ (i : ℕ)) (c c' : Fin n → K)
    (e : ∑ i, algebraMap K L (c i) * a ^ (i : ℕ) = ∑ i, algebraMap K L (c' i) * a ^ (i : ℕ)) :
    c = c' := by
  have zero : ∑ i, (c i - c' i) • a ^ (i : ℕ) = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 e
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun i => c i - c' i) zero i)

/-- If `a` has the degree `n`, each element of `K(a)` is `∑ cᵢ aⁱ` with `i < n` in exactly one way. -/
theorem unique_sum {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {a : L} {n : ℕ}
    (ia : IsIntegral K a) (d : finrank K K⟮a⟯ = n) {z : L} (hz : z ∈ K⟮a⟯) :
    ∃! c : Fin n → K, z = ∑ i, algebraMap K L (c i) * a ^ (i : ℕ) :=
  existsUnique_of_exists_of_unique ((mem_iff_powers ia d z).1 hz) fun c c' h h' =>
    same_coefficients (independent_powers ia d) c c' (h.symm.trans h')

/-- Drill `fld.extensions.product-basis/prime-degree`. Let `[L : K] = 7` and let `a` in `L` not be in
`K`. The degree of `K(a)` divides `7` and is not `1`, so it is `7`, and `K(a) = L`. Every element of `L`
is `c₀ + c₁a + ⋯ + c₆a⁶` with `cᵢ` in `K`, in exactly one way: the powers `1, a, …, a⁶` are a basis. -/
theorem prime_degree (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (h : finrank K L = 7) (a : L) (ha : a ∉ Set.range (algebraMap K L)) :
    (finrank K K⟮a⟯ ∣ 7 ∧ finrank K K⟮a⟯ ≠ 1 ∧ finrank K K⟮a⟯ = 7 ∧ K⟮a⟯ = ⊤) ∧
    (∀ z : L, ∃! c : Fin 7 → K, z = ∑ i, algebraMap K L (c i) * a ^ (i : ℕ)) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [h]; decide)
  have top := (prime K L (by rw [h]; norm_num)).2 a ha
  have d : finrank K K⟮a⟯ = 7 := by rw [top, finrank_top', h]
  have ia : IsIntegral K a := IsIntegral.of_finite K a
  have ne : finrank K K⟮a⟯ ≠ 1 := fun e => absurd (d.symm.trans e) (by decide)
  exact ⟨⟨dvd_of_eq d, ne, d, top⟩, fun z => unique_sum ia d (by rw [top]; exact mem_top)⟩

/-- Drill `fld.extensions.product-basis/two-generators`. Let `a` and `b` be algebraic over `K`. The
first two lines are true: `[K(a, b) : K] = [K(a, b) : K(a)] · [K(a) : K]`, where `K(a, b)` is `K(a)(b)`,
and `[K(a)(b) : K(a)]` is the degree of the minimal polynomial of `b` over `K(a)`. The third line fails
for `K = ℚ` and `a = b = √2`, where the two degrees are `1` and `2`, and so does the claim, with `2` on
the left and `4` on the right. The last line follows from the ones before it. In general the left side
of the claim is at most the right side. -/
theorem two_generators :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b : L),
      IsAlgebraic K a → IsAlgebraic K b →
      (K⟮a⟯⟮b⟯.restrictScalars K = K⟮a, b⟯ ∧
        finrank K K⟮a, b⟯ = finrank K⟮a⟯ K⟮a⟯⟮b⟯ * finrank K K⟮a⟯) ∧
      finrank K⟮a⟯ K⟮a⟯⟮b⟯ = (minpoly K⟮a⟯ b).natDegree ∧
      (finrank K⟮a⟯ K⟮a⟯⟮b⟯ = finrank K K⟮b⟯ →
        finrank K K⟮a, b⟯ = finrank K K⟮b⟯ * finrank K K⟮a⟯) ∧
      finrank K K⟮a, b⟯ ≤ finrank K K⟮a⟯ * finrank K K⟮b⟯) ∧
    ((minpoly ℚ⟮√(2 : ℝ)⟯ √(2 : ℝ)).natDegree = 1 ∧ finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧
      finrank ℚ ℚ⟮√2, √(2 : ℝ)⟯ = 2 ∧
      finrank ℚ ℚ⟮√(2 : ℝ)⟯ * finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 4) := by
  constructor
  · intro K L _ _ _ a b ha hb
    have t := (Problems.tower (K := K) a b).trans (mul_comm _ _)
    exact ⟨⟨adjoin_simple_adjoin_simple K a b, t⟩, adjoin.finrank hb.isIntegral.tower_top,
      fun h => by rw [t, h], (AlgebraicElements.pair_finite ha.isIntegral hb.isIntegral).2.1⟩
  · refine ⟨minpoly.natDegree_eq_one_iff.2 ⟨AdjoinSimple.gen ℚ _, AdjoinSimple.algebraMap_gen ℚ _⟩,
      degree_two.2, ?_, by rw [degree_two.2]⟩
    rw [Set.pair_eq_singleton, degree_two.2]

end

end Arche.Drills.Items.DegreesMultiply
