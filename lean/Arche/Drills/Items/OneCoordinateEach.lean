import Arche.Drills.Items.WhatIsLeft
import Arche.Lessons.First.W7Symmetry.FalseTensor
import Arche.Lessons.First.W7Symmetry.HowMany
import Arche.Lessons.First.W7Symmetry.Tensor
import Arche.Lessons.First.W7Symmetry.ThreeProducts
import Mathlib.RingTheory.Spectrum.Prime.RingHom

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.symmetry.tensor.one-coordinate-each.yaml`.

`E ⊗[K] L` is the tensor product with its multiplication, `K⟮a⟯` is the field that `K` and `a` generate,
and `finrank K L` is `[L : K]`. `F` is the field `ℚ(√2)` inside `ℝ`, and `s` is the number `√2` in it.
`FallsInto A n` says that the ring `A` is a product of `n` fields, and of no other number of fields.
`Φ K L` is the map `L ⊗ L → ∏_G L` with `a ⊗ b ↦ (a g(b))_g`, where `G` is the group of the
automorphisms of `L` over `K`.
-/

namespace Arche.Drills.Items.OneCoordinateEach

open Module IntermediateField Polynomial TensorProduct
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.NormalLattice (ω ω_eq)
open Arche.Lessons.First.W7Symmetry
open Arche.Lessons.First.W7Symmetry.BaseChange (IsProductOfFields up value)
open Arche.Lessons.First.W7Symmetry.FalseTensor (F s s_sq s_coe four four_apply left_sq right_sq)
open Arche.Lessons.First.W7Symmetry.Tensor (Φ Φ_tmul)
open Arche.Drills.Items.NoPreferredRoot (s2 s3 s2_sq s3_sq)
open Arche.Drills.Items.AllOrNone (IsReal)
open Complex (I)

universe u v w

noncomputable section

/-! ### Who may change sides? -/

/-- Only the elements of the base may change sides. -/
theorem only_the_base (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b x : L)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (x * a) ⊗ₜ[K] b = a ⊗ₜ[K] (x * b) ↔ x ∈ Set.range (algebraMap K L) := by
  constructor
  · intro h
    by_contra hx
    have hn : x * a ∉ Submodule.span K {a} := fun hm => by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hm
      exact hx ⟨k, mul_right_cancel₀ ha (by rw [← hk, Algebra.smul_def])⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have f0 : f a = 0 := by
      have : f a ∈ (Submodule.span K {a}).map f :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self a)
      rwa [f2, Submodule.mem_bot] at this
    have e := congrArg (fun z => TensorProduct.lid K L (f.rTensor L z)) h
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, f0, zero_smul] at e
    exact (smul_ne_zero f1 hb) e
  · rintro ⟨k, rfl⟩
    rw [← Algebra.smul_def, ← Algebra.smul_def, smul_tmul]

theorem pull_left (q : ℚ) (x y : F) : ((q : F) * x) ⊗ₜ[ℚ] y = q • (x ⊗ₜ[ℚ] y) := by
  rw [← Rat.smul_def, smul_tmul']

theorem pull_right (q : ℚ) (x y : F) : x ⊗ₜ[ℚ] ((q : F) * y) = q • (x ⊗ₜ[ℚ] y) := by
  rw [← Rat.smul_def, tmul_smul]

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/which-are-equal`. The first, the second and the
fifth element are equal to `6 ⊗ √2`, the third and the fourth are not. Then the explanation: `√8` lies in
`ℚ(√2)` and is `2√2`; the four products are a basis over `ℚ`; the third and the fourth element are
`6 (√2 ⊗ 1)`, and the given one is `6 (1 ⊗ √2)`. Last the note of the pile: for `a`, `b` not `0` in an
extension `L` of `K` one has `xa ⊗ b = a ⊗ xb` only for the `x` in `K`. -/
theorem which_are_equal :
    ((2 : F) ⊗ₜ[ℚ] (3 * s) = 6 ⊗ₜ s ∧ (1 : F) ⊗ₜ[ℚ] (6 * s) = 6 ⊗ₜ s ∧
      s ⊗ₜ[ℚ] (6 : F) ≠ 6 ⊗ₜ s ∧ (3 * s) ⊗ₜ[ℚ] (2 : F) ≠ 6 ⊗ₜ s ∧
      ∃ r : F, (r : ℝ) = √8 ∧ r = 2 * s ∧ (3 : F) ⊗ₜ[ℚ] r = 6 ⊗ₜ s) ∧
    (s : ℝ) = √2 ∧
    (∃ B : Basis (Fin 2 × Fin 2) ℚ (F ⊗[ℚ] F), B (0, 0) = 1 ⊗ₜ 1 ∧ B (1, 0) = s ⊗ₜ 1 ∧
      B (0, 1) = 1 ⊗ₜ s ∧ B (1, 1) = s ⊗ₜ s) ∧
    (s ⊗ₜ[ℚ] (6 : F) = (6 : ℚ) • (s ⊗ₜ 1) ∧ (3 * s) ⊗ₜ[ℚ] (2 : F) = (6 : ℚ) • (s ⊗ₜ 1) ∧
      (6 : F) ⊗ₜ[ℚ] s = (6 : ℚ) • (1 ⊗ₜ s)) ∧
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a b x : L), a ≠ 0 → b ≠ 0 →
      ((x * a) ⊗ₜ[K] b = a ⊗ₜ[K] (x * b) ↔ x ∈ Set.range (algebraMap K L)) := by
  have l (q : ℚ) (y : F) : (q : F) ⊗ₜ[ℚ] y = q • (1 ⊗ₜ[ℚ] y) := by
    simpa using pull_left q 1 y
  have r (q : ℚ) (x : F) : x ⊗ₜ[ℚ] (q : F) = q • (x ⊗ₜ[ℚ] 1) := by
    simpa using pull_right q x 1
  have l2 := l 2
  have l3 := l 3
  have l6 := l 6 s
  have p2 := pull_right 2 1 s
  have p3 := pull_right 3 1 s
  have p6 := pull_right 6 1 s
  have r6 := r 6 s
  have r2 := r 2
  have q3 := pull_left 3 s 1
  push_cast at l2 l3 l6 p2 p3 p6 r6 r2 q3
  have e4 : (3 * s) ⊗ₜ[ℚ] (2 : F) = (6 : ℚ) • (s ⊗ₜ 1) := by
    rw [r2, q3, smul_smul]; norm_num
  have ne : (6 : ℚ) • (s ⊗ₜ[ℚ] (1 : F)) ≠ (6 : ℚ) • ((1 : F) ⊗ₜ[ℚ] s) := fun h =>
    FalseTensor.u_ne (sub_eq_zero.2 (smul_right_injective _ (by norm_num : (6 : ℚ) ≠ 0) h))
  have h8 : ((2 * s : F) : ℝ) = √8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, 2 * s, h8, rfl, ?_⟩, s_coe, FalseTensor.witness.{0}.1.2, ⟨r6, e4, l6⟩,
    fun K L _ _ _ a b x => only_the_base K L a b x⟩
  · rw [l2, p3, l6, smul_smul]; norm_num
  · rw [p6, l6]
  · rw [r6, l6]; exact ne
  · rw [e4, l6]; exact ne
  · rw [l3, p2, l6, smul_smul]; norm_num

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/calculate-without-deciding`, with `S = √2 ⊗ 1` and
`T = 1 ⊗ √2`. The only rational numbers with `(S + T)⁴ = x + y ST` are `32` and `16`. The question and the
explanation: the rule of the product, `S² = T² = 2`, the two squares, and `1, S, T, ST` are a basis
over `ℚ`. -/
theorem calculate_without_deciding :
    ∀ S T : F ⊗[ℚ] F, S = s ⊗ₜ 1 → T = 1 ⊗ₜ s →
      (∀ x y : ℚ, (S + T) ^ 4 = x • 1 + y • (S * T) ↔ x = 32 ∧ y = 16) ∧
      (∀ x y x' y' : F, (x ⊗ₜ[ℚ] y) * (x' ⊗ₜ[ℚ] y') = (x * x') ⊗ₜ[ℚ] (y * y')) ∧
      (S ^ 2 = 2 ∧ T ^ 2 = 2 ∧ (S + T) ^ 2 = 4 + 2 * (S * T) ∧
        (4 + 2 * (S * T)) ^ 2 = 16 + 16 * (S * T) + 4 * S ^ 2 * T ^ 2 ∧
        16 + 16 * (S * T) + 4 * S ^ 2 * T ^ 2 = 32 + 16 * (S * T)) ∧
      ∃ B : Basis (Fin 2 × Fin 2) ℚ (F ⊗[ℚ] F), B (0, 0) = 1 ∧ B (1, 0) = S ∧ B (0, 1) = T ∧
        B (1, 1) = S * T := by
  rintro S T hS hT
  have hs : S ^ 2 = 2 := hS ▸ left_sq
  have ht : T ^ 2 = 2 := hT ▸ right_sq
  have b0 : four (0, 0) = 1 := by simp [four_apply, Algebra.TensorProduct.one_def]
  have b1 : four (1, 0) = S := by simp [four_apply, hS]
  have b2 : four (0, 1) = T := by simp [four_apply, hT]
  have b3 : four (1, 1) = S * T := by simp [four_apply, hS, hT]
  have key : (S + T) ^ 4 = 32 + 16 * (S * T) := by
    linear_combination (S ^ 2 + 4 * S * T + 6 * T ^ 2 + 2) * hs + (T ^ 2 + 4 * S * T + 14) * ht
  have k32 : (S + T) ^ 4 = (32 : ℚ) • 1 + (16 : ℚ) • (S * T) := by
    have nat (n : ℕ) (z : F ⊗[ℚ] F) : (n : ℚ) • z = n * z :=
      (Nat.cast_smul_eq_nsmul ℚ n z).trans (nsmul_eq_mul n z)
    have h1 := nat 32 1
    have h2 := nat 16 (S * T)
    push_cast at h1 h2
    rw [key, h1, h2, mul_one]
  have sub (a b : ℚ) (z : F ⊗[ℚ] F) : (a - b) • z = a • z - b • z := sub_smul a b z
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun x y x' y' => Algebra.TensorProduct.tmul_mul_tmul ..,
    ⟨hs, ht, ?_, by ring, ?_⟩, four, b0, b1, b2, b3⟩
  · have h1 : (32 - x) • four (0, 0) + (16 - y) • four (1, 1) = 0 := by
      rw [b0, b3, sub, sub, sub_add_sub_comm, ← h, ← k32, sub_self]
    have c0 := congrArg (fun z => four.repr z (0, 0)) h1
    have c1 := congrArg (fun z => four.repr z (1, 1)) h1
    simp at c0 c1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact k32
  · linear_combination hs + ht
  · linear_combination 4 * T ^ 2 * hs + 8 * ht

/-! ### Into what does it fall apart? -/

section Tools
variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- For a minimal polynomial of degree 2 or 3 the product is a field exactly if the other field
contains no root. -/
theorem field_test (E : Type w) [Field E] [Algebra K E] {b : Ω} (hb : IsIntegral K b)
    (h2 : 2 ≤ (minpoly K b).natDegree) (h3 : (minpoly K b).natDegree ≤ 3) :
    IsField (E ⊗[K] K⟮b⟯) ↔ ∀ x : E, aeval x (minpoly K b) ≠ 0 := by
  have hg : IsAlgebraic K (AdjoinSimple.gen K b) := ((AdjoinSimple.isIntegral_gen K b).2 hb).isAlgebraic
  have hm := BaseChange.up_monic (E := E) hg
  rw [BaseChange.field_iff hg (BaseChange.gen_top K b),
    hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rwa [natDegree_map, minpoly_gen])
      (by rwa [natDegree_map, minpoly_gen]), Multiset.eq_zero_iff_forall_notMem]
  refine forall_congr' fun x => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap, minpoly_gen]

end Tools

/-- The number `√8`, regarded as a complex number. -/
abbrev s8 : ℂ := ((√8 : ℝ) : ℂ)

theorem s8_eq : s8 = 2 * s2 := by
  have : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [s8, this, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem ns8 : ¬ IsSquare (8 : ℚ) := by
  rintro ⟨q, h⟩
  exact FalseExtend.ns2 ⟨q / 2, by linear_combination h / 4⟩

theorem ns3 : ¬ IsSquare (3 : ℚ) := by
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff]
  exact Nat.prime_three.prime.not_isSquare

theorem no_three (x : ℚ⟮s2⟯) : x ^ 2 ≠ 3 := by
  intro h
  obtain ⟨ha, hm⟩ := NoPreferredRoot.min3
  have h' : (x : ℂ) ^ 2 = s3 ^ 2 := by rw [s3_sq]; exact congrArg Subtype.val h
  have mem : s3 ∈ ℚ⟮s2⟯ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with e | e
    · exact e ▸ x.2
    · rw [← neg_neg s3, ← e]; exact neg_mem x.2
  have d : (minpoly NoPreferredRoot.M2 s3).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.2 ⟨⟨s3, mem⟩, rfl⟩
  rw [hm, natDegree_X_pow_sub_C] at d
  omega

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/which-are-fields`, inside `ℂ`, with `∛2` as the real
number `c` with `c³ = 2`; there is one. The first and the third ring are fields, the second and the fourth
are not. Then the explanation: `X² - 3`, `X² - 8`, `X² + 1` and `X³ - 2` are the minimal polynomials of
`√3`, `√8`, `i` and `ω∛2`; `X² - 3` has no root in `ℚ(√2)`; `ℚ(∛2)` consists of real numbers, and `X² + 1`
has no root in it; `√8 = 2√2` is a root of `X² - 8` in `ℚ(√2)`; and `ℚ(∛2)` contains the root `∛2` of
`X³ - 2`. -/
theorem which_are_fields :
    (∀ c : ℝ, c ^ 3 = 2 →
      (IsField (ℚ⟮s2⟯ ⊗[ℚ] ℚ⟮s3⟯) ∧ ¬ IsField (ℚ⟮s2⟯ ⊗[ℚ] ℚ⟮s8⟯) ∧
        IsField (ℚ⟮(c : ℂ)⟯ ⊗[ℚ] ℚ⟮I⟯) ∧ ¬ IsField (ℚ⟮(c : ℂ)⟯ ⊗[ℚ] ℚ⟮ω * c⟯)) ∧
      ω = Complex.exp (2 * Real.pi * I / 3) ∧
      (minpoly ℚ s3 = X ^ 2 - C 3 ∧ minpoly ℚ s8 = X ^ 2 - C 8 ∧ minpoly ℚ I = X ^ 2 + 1 ∧
        minpoly ℚ (ω * c) = X ^ 3 - C 2) ∧
      (∀ x : ℚ⟮s2⟯, x ^ 2 ≠ 3) ∧
      ((∀ x ∈ ℚ⟮(c : ℂ)⟯, IsReal x) ∧ ∀ x : ℚ⟮(c : ℂ)⟯, x ^ 2 ≠ -1) ∧
      (s8 = 2 * s2 ∧ ∃ x : ℚ⟮s2⟯, (x : ℂ) = s8 ∧ x ^ 2 = 8) ∧
      ∃ x : ℚ⟮(c : ℂ)⟯, (x : ℂ) = c ∧ x ^ 3 = 2) ∧
    ∃ c : ℝ, c ^ 3 = 2 := by
  refine ⟨fun c hc => ?_, RoomToDivide.cbrt, RoomToDivide.cbrt_cube⟩
  have hc' := WhatIsLeft.cube_coe hc
  obtain ⟨a3, m3, -⟩ := OneRoot.square ns3 (s := s3) (by rw [s3_sq, map_ofNat])
  obtain ⟨a8, m8, -⟩ := OneRoot.square ns8 (s := s8) (by
    rw [s8_eq, mul_pow, s2_sq, map_ofNat]; norm_num)
  obtain ⟨aI, mI⟩ := NoPreferredRoot.minpoly_I
  have ω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_eq
  obtain ⟨aw, mw⟩ := AllOrNone.minpoly_cube Nat.prime_two (x := ω * c) (by
    rw [mul_pow, ω3, hc']; norm_num)
  rw [Nat.cast_ofNat] at mw
  have real := AllOrNone.real_field (z := c) ⟨c, rfl⟩
  have noI (x : ℚ⟮(c : ℂ)⟯) : x ^ 2 ≠ -1 := fun h => by
    obtain ⟨r, hr⟩ := real x x.2
    have h' : (x : ℂ) ^ 2 = -1 := congrArg Subtype.val h
    rw [← hr] at h'
    have : r ^ 2 = -1 := by exact_mod_cast h'
    nlinarith [sq_nonneg r]
  let x8 : ℚ⟮s2⟯ := 2 * AdjoinSimple.gen ℚ s2
  have x8v : (x8 : ℂ) = s8 := s8_eq.symm
  have x8s : x8 ^ 2 = 8 := Subtype.ext (by
    change (x8 : ℂ) ^ 2 = 8
    rw [x8v, s8_eq, mul_pow, s2_sq]; norm_num)
  let g : ℚ⟮(c : ℂ)⟯ := AdjoinSimple.gen ℚ (c : ℂ)
  have gc : g ^ 3 = 2 := Subtype.ext hc'
  have d1 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ⟨m3, m8, mI, mw⟩, no_three, ⟨real, noI⟩, ⟨s8_eq, x8, x8v, x8s⟩,
    g, rfl, gc⟩
  · rw [field_test _ a3.isIntegral (by rw [m3, natDegree_X_pow_sub_C])
      (by rw [m3, natDegree_X_pow_sub_C]; norm_num), m3]
    intro x h
    exact no_three x (sub_eq_zero.1 (by simpa using h))
  · rw [field_test _ a8.isIntegral (by rw [m8, natDegree_X_pow_sub_C])
      (by rw [m8, natDegree_X_pow_sub_C]; norm_num), m8]
    exact fun h => h x8 (by simp [x8s])
  · rw [field_test _ aI (by rw [mI, d1]) (by rw [mI, d1]; norm_num), mI]
    intro x h
    exact noI x (eq_neg_of_add_eq_zero_left (by simpa using h))
  · rw [field_test _ aw (by rw [mw, natDegree_X_pow_sub_C]; norm_num)
      (by rw [mw, natDegree_X_pow_sub_C]), mw]
    exact fun h => h g (by simp [gc])

/-- The ring `A` is a product of `n` fields; and if it is any product of fields, there are `n` of them. -/
def FallsInto (A : Type) [CommRing A] (n : ℕ) : Prop :=
  (∃ (F : Fin n → Type) (_ : ∀ i, Field (F i)), Nonempty (A ≃+* ∀ i, F i)) ∧
    ∀ (κ : Type) (F : κ → Type) (_ : ∀ i, Field (F i)), Nonempty (A ≃+* ∀ i, F i) →
      Finite κ ∧ Nat.card κ = n

/-- The number of the fields is the number of the prime ideals. -/
theorem falls_into {A : Type} [CommRing A] {n : ℕ} (F : Fin n → Type) [∀ i, Field (F i)]
    (e : A ≃+* ∀ i, F i) : FallsInto A n := by
  refine ⟨⟨F, inferInstance, ⟨e⟩⟩, fun κ F' _ ⟨e'⟩ => ?_⟩
  have pick {ι : Type} (G : ι → Type) [∀ i, Field (G i)] :
      (Σ i, PrimeSpectrum (G i)) ≃ ι := Equiv.sigmaUnique ι fun i => PrimeSpectrum (G i)
  let c : PrimeSpectrum (∀ i, F' i) ≃ PrimeSpectrum (∀ i, F i) :=
    (PrimeSpectrum.comapEquiv (e'.symm.trans e)).toEquiv
  let p : PrimeSpectrum (∀ i, F i) ≃ Fin n :=
    (Equiv.ofBijective _ (PrimeSpectrum.sigmaToPi_bijective F)).symm.trans (pick F)
  have fin : Finite (Σ i, PrimeSpectrum (F' i)) :=
    Finite.of_injective _ ((c.trans p).injective.comp (PrimeSpectrum.sigmaToPi_injective F'))
  have fκ : Finite κ := Finite.of_equiv _ (pick F')
  refine ⟨fκ, ?_⟩
  rw [Nat.card_congr ((pick F').symm.trans ((Equiv.ofBijective _
    (PrimeSpectrum.sigmaToPi_bijective F')).trans (c.trans p))), Nat.card_fin]

/-- `n` different irreducible factors with leading coefficient `1` give `n` fields. -/
theorem count_factors {K L E : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] {a : L}
    (ha : IsAlgebraic K a) (htop : K⟮a⟯ = ⊤) {n : ℕ} (q : Fin n → E[X]) (hm : ∀ i, (q i).Monic)
    (hi : ∀ i, Irreducible (q i)) (hq : Function.Injective q) (h : up K E a = ∏ i, q i) :
    FallsInto (E ⊗[K] L) n := by
  obtain ⟨φ, -⟩ := BaseChange.second (e := fun _ => 1) hm hi hq (f := up K E a) (by simpa using h)
  let inst (i) : Field (E[X] ⧸ Ideal.span {q i ^ 1}) :=
    (BaseChange.quotient_field (by rw [pow_one]; exact hi i)).toField
  exact falls_into (fun i => E[X] ⧸ Ideal.span {q i ^ 1})
    ((BaseChange.first E ha htop).symm.trans φ).toRingEquiv

section Fourth
variable {c : ℝ}

theorem gen_c (hc : c ^ 4 = 2) : IsAlgebraic ℚ (AdjoinSimple.gen ℚ c) ∧
    minpoly ℚ (AdjoinSimple.gen ℚ c) = X ^ 4 - C 2 := by
  obtain ⟨h1, h2⟩ := NoPreferredRoot.minpoly_fourth hc
  exact ⟨((AdjoinSimple.isIntegral_gen ℚ c).2 h1).isAlgebraic, (minpoly_gen ℚ c).trans h2⟩

theorem up_c (hc : c ^ 4 = 2) (E : Type) [Field E] [Algebra ℚ E] :
    up ℚ E (AdjoinSimple.gen ℚ c) = X ^ 4 - C 2 := by
  rw [up, (gen_c hc).2]; simp

/-- `X² + d` is irreducible if no square is `-d`. -/
theorem irred_sq {E : Type} [Field E] {d : E} (h : ∀ x : E, x ^ 2 ≠ -d) :
    Irreducible (X ^ 2 + C d : E[X]) := by
  have hd : (X ^ 2 + C d : E[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [(monic_X_pow_add_C d two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; norm_num), Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  exact h r (eq_neg_of_add_eq_zero_left (by simpa using isRoot_of_mem_roots hr))

/-- Polynomials `X² + C d` and `X - C b` are different. -/
theorem lin_ne_sq {E : Type} [Field E] (b d : E) : X - C b ≠ (X ^ 2 + C d : E[X]) := fun h => by
  have := congrArg natDegree h
  rw [natDegree_X_sub_C, natDegree_X_pow_add_C] at this
  omega

theorem lin_inj {E : Type} [Field E] {b d : E} (h : b ≠ d) : X - C b ≠ (X - C d : E[X]) := fun e =>
  h (C_injective (sub_right_injective e))

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/how-it-falls-apart`, for the positive real `c` with
`c⁴ = 2`; there is one. The ring is a product of `2`, `3` and `4` fields, and of no other number. Then the
explanation: `X⁴ - 2` is the minimal polynomial of `c`; over `ℚ(√2)` it is `(X² - √2)(X² + √2)`, and
neither factor has a root there; over `ℝ` the first factor is `(X - c)(X + c)`, and the second has no root;
over `ℂ` there are the four different roots `±c`, `±ic`. -/
theorem how_it_falls_apart :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      (FallsInto (F ⊗[ℚ] ℚ⟮c⟯) 2 ∧ FallsInto (ℝ ⊗[ℚ] ℚ⟮c⟯) 3 ∧ FallsInto (ℂ ⊗[ℚ] ℚ⟮c⟯) 4) ∧
      minpoly ℚ c = X ^ 4 - C 2 ∧ (s : ℝ) = √2 ∧
      ((X ^ 4 - C 2 : F[X]) = (X ^ 2 - C s) * (X ^ 2 + C s) ∧
        ∀ x : F, x ^ 2 ≠ s ∧ x ^ 2 ≠ -s) ∧
      ((X ^ 2 - C √2 : ℝ[X]) = (X - C c) * (X + C c) ∧ ∀ x : ℝ, x ^ 2 ≠ -√2) ∧
      (X ^ 4 - C 2 : ℂ[X]) = (X - C (c : ℂ)) * (X + C (c : ℂ)) * (X - C (I * c)) * (X + C (I * c)) ∧
        [(c : ℂ), -c, I * c, -(I * c)].Nodup) ∧
    ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 := by
  refine ⟨fun c hpos hc => ?_, WhichPermutations.exists_c⟩
  obtain ⟨ha, -⟩ := gen_c hc
  have top := BaseChange.gen_top ℚ c
  have c2 : c ^ 2 = √2 := by
    rw [← hc, show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have pos2 : 0 < √(2 : ℝ) := by positivity
  have noneg (x : ℝ) : x ^ 2 ≠ -√2 := fun h => by nlinarith [sq_nonneg x]
  have ss : (C s : F[X]) ^ 2 = C 2 := by rw [← C_pow, s_sq]
  have hF : (X ^ 4 - C 2 : F[X]) = (X ^ 2 - C s) * (X ^ 2 + C s) := by linear_combination ss
  have noF (x : F) : x ^ 2 ≠ s ∧ x ^ 2 ≠ -s := by
    refine ⟨fun h => ?_, fun h => noneg x (congrArg Subtype.val h)⟩
    have h1 : (x : ℝ) ^ 2 = √2 := congrArg Subtype.val h
    have mem : c ∈ F := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (c2.trans h1.symm) with e | e
      · exact e ▸ x.2
      · exact e ▸ neg_mem x.2
    have dF : finrank ℚ F = 2 :=
      AllOrNone.square_degree FalseExtend.ns2 (by rw [NoPreferredRoot.sq2, map_ofNat])
    have : FiniteDimensional ℚ F := .of_finrank_pos (by omega)
    have d : finrank ℚ ℚ⟮c⟯ ∣ finrank ℚ F := finrank_dvd_of_le_right (adjoin_simple_le_iff.2 mem)
    rw [(HowMany.step3 hc).1, dF] at d
    omega
  have hR : (X ^ 2 - C √2 : ℝ[X]) = (X - C c) * (X + C c) := by
    rw [← c2, C_pow]; ring
  have c4 : (C (c : ℂ) : ℂ[X]) ^ 4 = C 2 := by
    rw [← C_pow]; congr 1; exact_mod_cast hc
  have i2 : (C I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq]; simp
  have hC : (X ^ 4 - C 2 : ℂ[X]) =
      (X - C (c : ℂ)) * (X + C (c : ℂ)) * (X - C (I * c)) * (X + C (I * c)) := by
    rw [C_mul]
    linear_combination c4 + (X ^ 2 - C (c : ℂ) ^ 2) * C (c : ℂ) ^ 2 * i2
  have nd : [(c : ℂ), -c, I * c, -(I * c)].Nodup := by
    have r := hpos.ne'
    have h1 : c ≠ -c := by linarith
    simp [Complex.ext_iff, r, r.symm, h1]
  refine ⟨⟨?_, ?_, ?_⟩, (NoPreferredRoot.minpoly_fourth hc).2, s_coe, ⟨hF, noF⟩, ⟨hR, noneg⟩, hC, nd⟩
  · have e : (X ^ 2 - C s : F[X]) = X ^ 2 + C (-s) := by rw [C_neg]; ring
    refine count_factors ha top ![X ^ 2 + C (-s), X ^ 2 + C s] ?_ ?_ ?_ ?_
    · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨monic_X_pow_add_C _ two_ne_zero, monic_X_pow_add_C _ two_ne_zero⟩
    · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨irred_sq fun x => by rw [neg_neg]; exact (noF x).1, irred_sq fun x => (noF x).2⟩
    · have h : (X ^ 2 + C (-s) : F[X]) ≠ X ^ 2 + C s := fun h =>
        FalseTensor.s_ne (neg_eq_self.1 (C_injective (add_left_cancel h)))
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h | exact absurd hij.symm h
    · rw [up_c hc, Fin.prod_univ_two, hF, e]; rfl
  · refine count_factors ha top ![X - C c, X - C (-c), X ^ 2 + C √2] ?_ ?_ ?_ ?_
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      exact ⟨monic_X_sub_C _, monic_X_sub_C _, monic_X_pow_add_C _ two_ne_zero⟩
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      exact ⟨irreducible_X_sub_C _, irreducible_X_sub_C _, irred_sq noneg⟩
    · have h1 := lin_inj (b := c) (d := -c) (by linarith)
      have h2 := lin_ne_sq c √2
      have h3 := lin_ne_sq (-c) √2
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h1 | exact absurd hij.symm h1 | exact absurd hij h2 |
          exact absurd hij.symm h2 | exact absurd hij h3 | exact absurd hij.symm h3
    · have r2 : (C √2 : ℝ[X]) ^ 2 = C 2 := by rw [← C_pow, NoPreferredRoot.sq2]
      rw [up_c hc, Fin.prod_univ_three]
      change _ = (X - C c) * (X - C (-c)) * (X ^ 2 + C √2)
      rw [C_neg, sub_neg_eq_add, ← hR]
      linear_combination r2
  · let r : Fin 4 → ℂ := ![(c : ℂ), -c, I * c, -(I * c)]
    have rinj : Function.Injective r := List.nodup_ofFn.1 nd
    refine count_factors ha top (fun i => X - C (r i)) (fun i => monic_X_sub_C _)
      (fun i => irreducible_X_sub_C _)
      (fun i j h => rinj (C_injective (sub_right_injective h))) ?_
    rw [up_c hc, Fin.prod_univ_four, hC]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, C_neg, sub_neg_eq_add]

end Fourth

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/no-square-zero`, for all fields `K` of characteristic
`0`, all extensions `E` and all algebraic `a`. Only `z = 0` has the square `0`. Then the explanation: in
every extension of `K` the minimal polynomial has no root twice; over `E` it is a product of different
irreducible factors with leading coefficient `1`; the ring is a product of fields; and in any product of
fields `z² = 0` holds only if each coordinate is `0`. -/
theorem no_square_zero :
    (∀ (K : Type u) (Ω : Type v) (E : Type w) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Field E]
      [Algebra K E] (a : Ω), IsAlgebraic K a →
      (¬ ∃ z : E ⊗[K] K⟮a⟯, z ≠ 0 ∧ z ^ 2 = 0) ∧
      (∀ (N : Type w) [Field N] [Algebra K N] (x : N),
        ((minpoly K a).map (algebraMap K N)).rootMultiplicity x ≤ 1) ∧
      (∃ (r : ℕ) (q : Fin r → E[X]), (∀ i, (q i).Monic) ∧ (∀ i, Irreducible (q i)) ∧
        Function.Injective q ∧ (minpoly K a).map (algebraMap K E) = ∏ i, q i) ∧
      IsProductOfFields.{_, w} (E ⊗[K] K⟮a⟯)) ∧
    ∀ (κ : Type u) (N : κ → Type v) [∀ i, Field (N i)] (z : ∀ i, N i), z ^ 2 = 0 ↔ ∀ i, z i = 0 := by
  refine ⟨fun K Ω E _ _ _ _ _ _ a ha => ?_, fun κ N _ z => ?_⟩
  · have hg : IsAlgebraic K (AdjoinSimple.gen K a) :=
      ((AdjoinSimple.isIntegral_gen K a).2 ha.isIntegral).isAlgebraic
    have top := BaseChange.gen_top K a
    have sep : (minpoly K a).Separable := (minpoly.irreducible ha.isIntegral).separable
    have sepg : IsSeparable K (AdjoinSimple.gen K a) := by rw [IsSeparable, minpoly_gen]; exact sep
    obtain ⟨r, q, e, hm, hi, hq, he, hf⟩ := BaseChange.exists_factors (BaseChange.up_monic (E := E) hg)
    have e1 := BaseChange.simple_of_separable hi he hf sepg
    have prod := BaseChange.product_of_simple hg top hm hi hq hf e1
    refine ⟨fun ⟨z, h0, hz⟩ => h0 (BaseChange.reduced prod hz),
      fun N _ _ x => rootMultiplicity_le_one_of_separable sep.map x, ⟨r, q, hm, hi, hq, ?_⟩, prod⟩
    rw [← minpoly_gen K a]
    simpa [e1] using hf
  · rw [funext_iff]
    exact forall_congr' fun i => by simp

/-! ### Read the coordinates -/

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/find-the-element`. There is exactly one additive map
`e` with `e(a ⊗ b) = (ab, ab̄)`, and it is an isomorphism of rings from `ℂ ⊗ ℂ` to `ℂ × ℂ`; the element
`x (1 ⊗ 1) + y (i ⊗ i)` has the coordinates `(3, 5)` exactly for `x = 4`, `y = 1`. The explanation: the
coordinates of `1 ⊗ 1` and `i ⊗ i`, and the two equations. -/
theorem find_the_element :
    ∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ,
      ((∀ a b : ℂ, e (a ⊗ₜ b) = (a * b, a * (starRingEnd ℂ) b)) ∧
        ∀ f : ℂ ⊗[ℝ] ℂ →+ ℂ × ℂ, (∀ a b : ℂ, f (a ⊗ₜ b) = (a * b, a * (starRingEnd ℂ) b)) →
          ∀ z, f z = e z) ∧
      (∀ x y : ℝ, e (x • (1 ⊗ₜ 1) + y • (I ⊗ₜ I)) = (3, 5) ↔ x = 4 ∧ y = 1) ∧
      (e (1 ⊗ₜ 1) = (1, 1) ∧ e (I ⊗ₜ I) = (I * I, I * -I) ∧ ((I * I, I * -I) : ℂ × ℂ) = (-1, 1)) ∧
      ∀ x y : ℝ, e (x • (1 ⊗ₜ 1) + y • (I ⊗ₜ I)) = (3, 5) ↔ x - y = 3 ∧ x + y = 5 := by
  obtain ⟨e, he⟩ := Tensor.complex
  have e1 : e (1 ⊗ₜ 1) = (1, 1) := by rw [he]; simp
  have e2 : e (I ⊗ₜ I) = (I * I, I * -I) := by rw [he, Complex.conj_I]
  have e3 : ((I * I, I * -I) : ℂ × ℂ) = (-1, 1) := by simp
  have key (x y : ℝ) : e (x • (1 ⊗ₜ 1) + y • (I ⊗ₜ I)) = (3, 5) ↔ x - y = 3 ∧ x + y = 5 := by
    have r (t : ℝ) (z : ℂ ⊗[ℝ] ℂ) : e (t • z) = t • e z := (e.toLinearMap.restrictScalars ℝ).map_smul t z
    rw [map_add, r, r, e1, e2, e3, Prod.ext_iff]
    refine and_congr ?_ ?_
    · rw [← Complex.ofReal_inj]; simp [sub_eq_add_neg]
    · rw [← Complex.ofReal_inj]; simp
  refine ⟨e, ⟨he, fun f hf z => ?_⟩, fun x y => (key x y).trans ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, ⟨e1, e2, e3⟩, key⟩
  · induction z using TensorProduct.inductionOn with
    | add z z' h h' => rw [map_add, map_add, h, h']
    | tmul a b => rw [hf, he]
  · exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

section Again
variable {K : Type u} {E : Type v} {L : Type w} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

/-- Two homomorphisms over `E` that agree on `1 ⊗ a` are equal. -/
theorem hom_eq {a : L} (ha : IsAlgebraic K a) (htop : K⟮a⟯ = ⊤) {A : Type*} [CommRing A] [Algebra E A]
    (f g : E ⊗[K] L →ₐ[E] A) (h : f (1 ⊗ₜ a) = g (1 ⊗ₜ a)) (z : E ⊗[K] L) : f z = g z := by
  obtain ⟨p, rfl⟩ := BaseChange.value_surjective ha htop z
  rw [value, ← aeval_algHom_apply, ← aeval_algHom_apply, h]

/-- Three different irreducible factors, two of them of degree `1`. -/
theorem three_factors {a : L} (ha : IsAlgebraic K a) (htop : K⟮a⟯ = ⊤) (b c : E) (g : E[X])
    (hg : g.Monic) (hi : Irreducible g) (h1 : X - C b ≠ X - C c) (h2 : X - C b ≠ g) (h3 : X - C c ≠ g)
    (h : up K E a = (X - C b) * (X - C c) * g) :
    ∃ ψ : E ⊗[K] L ≃ₐ[E] E × E × (E[X] ⧸ Ideal.span {g}),
      ψ (1 ⊗ₜ a) = (b, c, Ideal.Quotient.mk _ X) := by
  obtain ⟨φ, hφ⟩ := BaseChange.second (q := ![X - C b, X - C c, g]) (e := fun _ => 1)
    (by simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
        exact ⟨monic_X_sub_C _, monic_X_sub_C _, hg⟩)
    (by simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
        exact ⟨irreducible_X_sub_C _, irreducible_X_sub_C _, hi⟩)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h1 | exact absurd hij.symm h1 | exact absurd hij h2 |
          exact absurd hij.symm h2 | exact absurd hij h3 | exact absurd hij.symm h3)
    (f := up K E a) (by simp [h, Fin.prod_univ_three])
  let Q := fun i : Fin 3 => E[X] ⧸ Ideal.span {(![X - C b, X - C c, g] i) ^ 1}
  let split : (∀ i, Q i) →ₐ[E] Q 0 × Q 1 × Q 2 :=
    (Pi.evalAlgHom E Q 0).prod ((Pi.evalAlgHom E Q 1).prod (Pi.evalAlgHom E Q 2))
  have bij : Function.Bijective split := by
    refine ⟨fun x y e => funext fun i => ?_, fun z => ⟨fun i => match i with
      | 0 => z.1
      | 1 => z.2.1
      | 2 => z.2.2, rfl⟩⟩
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg (fun t => t.2.1) e
    · exact congrArg (fun t => t.2.2) e
  let c0 : Q 0 ≃ₐ[E] E := (Ideal.quotientEquivAlgOfEq E
    (show _ = Ideal.span {X - C b} by simp)).trans (quotientSpanXSubCAlgEquiv b)
  let c1 : Q 1 ≃ₐ[E] E := (Ideal.quotientEquivAlgOfEq E
    (show _ = Ideal.span {X - C c} by simp)).trans (quotientSpanXSubCAlgEquiv c)
  let c2 : Q 2 ≃ₐ[E] E[X] ⧸ Ideal.span {g} :=
    Ideal.quotientEquivAlgOfEq E (show _ = Ideal.span {g} by simp)
  refine ⟨((BaseChange.first E ha htop).symm.trans φ).trans ((AlgEquiv.ofBijective split bij).trans
    (AlgEquiv.prodCongr c0 (AlgEquiv.prodCongr c1 c2))), ?_⟩
  have e1 : (BaseChange.first E ha htop).symm (1 ⊗ₜ a) = Ideal.Quotient.mk _ X := by
    rw [AlgEquiv.symm_apply_eq, BaseChange.first_mk, value, aeval_X]
  have e2 : φ ((BaseChange.first E ha htop).symm (1 ⊗ₜ a)) = fun i => Ideal.Quotient.mk _ X := by
    rw [e1]
    exact funext (hφ X)
  change (c0 (φ ((BaseChange.first E ha htop).symm (1 ⊗ₜ a)) 0),
    c1 (φ ((BaseChange.first E ha htop).symm (1 ⊗ₜ a)) 1),
    c2 (φ ((BaseChange.first E ha htop).symm (1 ⊗ₜ a)) 2)) = _
  rw [e2]
  exact Prod.ext (eval_X (x := b)) (Prod.ext (eval_X (x := c)) rfl)

end Again

/-- The ring `L ⊗ L` is `L × L × L[X]/(X² + g²)`, with `1 ⊗ g` corresponding to `(g, -g, X)`; and the
first two components of `z` are its coordinates `Φ(z)` at the identity and at each automorphism that sends
`g` to `-g`. -/
def TwoCopies (K L : Type) [Field K] [Field L] [Algebra K L] (g : L) : Prop :=
  ∃ ψ : L ⊗[K] L ≃ₐ[L] L × L × (L[X] ⧸ Ideal.span {(X ^ 2 + C (g ^ 2) : L[X])}),
    ψ (1 ⊗ₜ g) = (g, -g, Ideal.Quotient.mk _ X) ∧ (∀ z, (ψ z).1 = Φ K L z 1) ∧
      ∀ σ : L ≃ₐ[K] L, σ g = -g → ∀ z, (ψ z).2.1 = Φ K L z σ

theorem two_copies {K L : Type} [Field K] [Field L] [Algebra K L] {g : L} (ha : IsAlgebraic K g)
    (htop : K⟮g⟯ = ⊤) (hi : Irreducible (X ^ 2 + C (g ^ 2) : L[X])) (ne : g ≠ -g)
    (h : up K L g = (X - C g) * (X - C (-g)) * (X ^ 2 + C (g ^ 2))) : TwoCopies K L g := by
  obtain ⟨ψ, hψ⟩ := three_factors ha htop g (-g) _ (monic_X_pow_add_C _ two_ne_zero) hi (lin_inj ne)
    (lin_ne_sq _ _) (lin_ne_sq _ _) h
  refine ⟨ψ, hψ, fun z => ?_, fun τ hτ z => ?_⟩
  · refine hom_eq ha htop ((AlgHom.fst L _ _).comp ψ.toAlgHom)
      ((Pi.evalAlgHom L (fun _ => L) 1).comp (Φ K L)) ?_ z
    change (ψ (1 ⊗ₜ g)).1 = Φ K L (1 ⊗ₜ g) 1
    rw [hψ, Φ_tmul, one_mul]
    rfl
  · refine hom_eq ha htop (((AlgHom.fst L _ _).comp (AlgHom.snd L _ _)).comp ψ.toAlgHom)
      ((Pi.evalAlgHom L (fun _ => L) τ).comp (Φ K L)) ?_ z
    change (ψ (1 ⊗ₜ g)).2.1 = Φ K L (1 ⊗ₜ g) τ
    rw [hψ, Φ_tmul, one_mul, hτ]

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/not-galois-counts`, for the positive real `c` with
`c⁴ = 2`; there is one, and `g` is `c` as an element of `L = ℚ(c)`. The three numbers are `16`, `2` and `3`.
The question and the explanation: `[L : ℚ] = 4` and the factors of `X⁴ - 2` over `L`; every automorphism
sends `c` to `c` or `-c`, and each happens for exactly one; `X² + c²` has no real root and is irreducible
over `L`; and `L ⊗ L` is `L × L × L[X]/(X² + c²)`, where the coordinates `z(1)` and `z(σ)` at the two
automorphisms are the first two components, so that the map `Φ` to `∏_G L` is not injective. -/
theorem not_galois_counts :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 → ∀ g : ℚ⟮c⟯, (g : ℝ) = c →
      (finrank ℚ (ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯) = 16 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 ∧
        FallsInto (ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯) 3) ∧
      finrank ℚ ℚ⟮c⟯ = 4 ∧
      (X ^ 4 - C 2 : ℚ⟮c⟯[X]) = (X - C g) * (X + C g) * (X ^ 2 + C (g ^ 2)) ∧
      ((∀ x : ℚ⟮c⟯, x ^ 4 = 2 ↔ x = g ∨ x = -g) ∧ (∀ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = g ∨ σ g = -g) ∧
        (∃! σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = g) ∧ ∃! σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ g = -g) ∧
      ((∀ x : ℝ, x ^ 2 + c ^ 2 ≠ 0) ∧ Irreducible (X ^ 2 + C (g ^ 2) : ℚ⟮c⟯[X])) ∧
      TwoCopies ℚ ℚ⟮c⟯ g ∧
      ¬ Function.Injective (Φ ℚ ℚ⟮c⟯)) ∧
    ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 := by
  refine ⟨fun c hpos hc g hgc => ?_, WhichPermutations.exists_c⟩
  obtain rfl : g = AdjoinSimple.gen ℚ c := Subtype.ext hgc
  set g := AdjoinSimple.gen ℚ c with hg
  obtain ⟨ha, hm⟩ := gen_c hc
  have top := BaseChange.gen_top ℚ c
  obtain ⟨d4, two⟩ := HowMany.step3 hc
  have fd : FiniteDimensional ℚ ℚ⟮c⟯ := .of_finrank_pos (by omega)
  have g4 : g ^ 4 = 2 := Subtype.ext hc
  have noroot (x : ℝ) : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  have noL (x : ℚ⟮c⟯) : x ^ 2 ≠ -g ^ 2 := fun h => noroot x (by
    have h' : (x : ℝ) ^ 2 = -c ^ 2 := congrArg Subtype.val h
    rw [h', neg_add_cancel])
  have irr : Irreducible (X ^ 2 + C (g ^ 2) : ℚ⟮c⟯[X]) := irred_sq noL
  have roots (x : ℚ⟮c⟯) : x ^ 4 = 2 ↔ x = g ∨ x = -g := by
    have h := NoPreferredRoot.real_fourth hpos hc x
    constructor
    · intro hx
      exact (h.1 (congrArg Subtype.val hx)).imp (fun e => Subtype.ext e) fun e => Subtype.ext e
    · rintro (rfl | rfl)
      · exact g4
      · rw [← g4]; ring
  have img (σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) : σ g = g ∨ σ g = -g :=
    (roots _).1 (by rw [← map_pow, g4, map_ofNat])
  have det {σ τ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯} (h : σ g = τ g) : σ = τ := by
    have : (σ : ℚ⟮c⟯ →ₐ[ℚ] ℚ⟮c⟯) = τ := adjoin_algHom_ext ℚ fun x hx => by
      obtain rfl : x = c := hx
      exact h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
  have : Nontrivial (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) := by
    have : Finite (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯)
  have σg : σ g = -g := (img σ).resolve_left fun h => hσ (det (τ := 1) h)
  have ne : g ≠ -g := fun h => by
    have h' : c = -c := congrArg Subtype.val h
    linarith
  have fac : (X ^ 4 - C 2 : ℚ⟮c⟯[X]) = (X - C g) * (X + C g) * (X ^ 2 + C (g ^ 2)) := by
    have : (C g : ℚ⟮c⟯[X]) ^ 4 = C 2 := by rw [← C_pow, g4]
    rw [C_pow]
    linear_combination this
  have fac' : up ℚ ℚ⟮c⟯ g = (X - C g) * (X - C (-g)) * (X ^ 2 + C (g ^ 2)) := by
    rw [up_c hc, fac, C_neg, sub_neg_eq_add]
  have mon : (X ^ 2 + C (g ^ 2) : ℚ⟮c⟯[X]).Monic := monic_X_pow_add_C _ two_ne_zero
  have h1 := lin_inj ne
  have h2 := lin_ne_sq g (g ^ 2)
  have h3 := lin_ne_sq (-g) (g ^ 2)
  refine ⟨⟨by rw [finrank_tensorProduct, d4], two, ?_⟩, d4, fac, ⟨roots, img,
    ⟨1, rfl, fun τ h => det h⟩, ⟨σ, σg, fun τ h => det (h.trans σg.symm)⟩⟩, ⟨noroot, irr⟩,
    two_copies ha top irr ne fac', fun inj => ?_⟩
  · refine count_factors ha top ![X - C g, X - C (-g), X ^ 2 + C (g ^ 2)] ?_ ?_ ?_ ?_
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      exact ⟨monic_X_sub_C _, monic_X_sub_C _, mon⟩
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      exact ⟨irreducible_X_sub_C _, irreducible_X_sub_C _, irr⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h1 | exact absurd hij.symm h1 | exact absurd hij h2 |
          exact absurd hij.symm h2 | exact absurd hij h3 | exact absurd hij.symm h3
    · rw [fac', Fin.prod_univ_three]; rfl
  · have := (Tensor.bijective_iff_card ℚ ℚ⟮c⟯).1 ⟨inj, Tensor.surjective ℚ ℚ⟮c⟯⟩
    omega

/-- Drill `dev.fld.symmetry.tensor.one-coordinate-each/bijective-fault`. For every finite extension `L/K` the
lines 1, 2 and 3 are true: `a g(b)` is linear over `K` in `a` and in `b`, and there is exactly one additive
map `Φ` with the given values; different automorphisms are linearly independent over `L`, and `Φ` is
surjective; and the dimensions over `L` are `[L : K]` and `|G|`. Line 5 is true for all vector spaces. In
line 4 it is true that an automorphism is known from its values on a basis, and that `|G| ≤ [L : K]`, but
the two need not be equal; and `Φ` is bijective exactly if they are. For `L = ℚ(∛2)`, with the real root, the identity is the only
automorphism, the dimensions are `3` and `1`, and the map is surjective but not injective. So the fourth
line and the claim are false. -/
theorem bijective_fault :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      ((∀ g : L ≃ₐ[K] L, (∀ a a' b : L, (a + a') * g b = a * g b + a' * g b) ∧
          (∀ a b b' : L, a * g (b + b') = a * g b + a * g b') ∧
          ∀ (k : K) (a b : L), (k • a) * g b = k • (a * g b) ∧ a * g (k • b) = k • (a * g b)) ∧
        ∃! f : L ⊗[K] L →+ ((L ≃ₐ[K] L) → L), ∀ a b : L, f (a ⊗ₜ b) = fun g => a * g b) ∧
      (LinearIndependent L (fun (g : L ≃ₐ[K] L) (x : L) => g x) ∧ Function.Surjective (Φ K L)) ∧
      (finrank L (L ⊗[K] L) = finrank K L ∧ finrank L ((L ≃ₐ[K] L) → L) = Nat.card (L ≃ₐ[K] L)) ∧
      ((∀ (ι : Type v) (B : Basis ι K L) (g h : L ≃ₐ[K] L), (∀ i, g (B i) = h (B i)) → g = h) ∧
        Nat.card (L ≃ₐ[K] L) ≤ finrank K L) ∧
      (Function.Bijective (Φ K L) ↔ Nat.card (L ≃ₐ[K] L) = finrank K L)) ∧
    (∀ (k : Type u) (V W : Type v) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W] (f : V →ₗ[k] W), finrank k V = finrank k W →
      Function.Surjective f → Function.Bijective f) ∧
    (∀ c : ℝ, c ^ 3 = 2 → (∀ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ = 1) ∧ finrank ℚ ℚ⟮c⟯ = 3 ∧
      Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 1 ∧ finrank ℚ⟮c⟯ (ℚ⟮c⟯ ⊗[ℚ] ℚ⟮c⟯) = 3 ∧
      finrank ℚ⟮c⟯ ((ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) → ℚ⟮c⟯) = 1 ∧
      Function.Surjective (Φ ℚ ℚ⟮c⟯) ∧ ¬ Function.Injective (Φ ℚ ℚ⟮c⟯)) ∧
    (∃ c : ℝ, c ^ 3 = 2) ∧
    ¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      Function.Bijective (Φ K L) := by
  have ex (c : ℝ) (hc : c ^ 3 = 2) : FiniteDimensional ℚ ℚ⟮c⟯ ∧
      (∀ σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯, σ = 1) ∧ finrank ℚ ℚ⟮c⟯ = 3 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 1 := by
    have d : finrank ℚ ℚ⟮c⟯ = 3 := AllOrNone.cube_degree Nat.prime_two (by exact_mod_cast hc)
    have one (σ : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) : σ = 1 := by
      have h3 : (AdjoinSimple.gen ℚ c) ^ 3 = 2 := Subtype.ext hc
      have h : ((σ (AdjoinSimple.gen ℚ c) : ℚ⟮c⟯) : ℝ) ^ 3 = c ^ 3 := by
        have : (σ (AdjoinSimple.gen ℚ c)) ^ 3 = 2 := by rw [← map_pow, h3, map_ofNat]
        exact (congrArg Subtype.val this).trans hc.symm
      have h' := (Odd.strictMono_pow (by decide : Odd 3)).injective h
      have : (σ : ℚ⟮c⟯ →ₐ[ℚ] ℚ⟮c⟯) = AlgHom.id ℚ _ := adjoin_algHom_ext ℚ fun x hx => by
        obtain rfl : x = c := hx
        exact Subtype.ext h'
      exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
    exact ⟨.of_finrank_pos (by omega), one, d,
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => (one a).trans (one b).symm⟩, ⟨1⟩⟩⟩
  have notinj (c : ℝ) (hc : c ^ 3 = 2) : ¬ Function.Injective (Φ ℚ ℚ⟮c⟯) := fun inj => by
    obtain ⟨fd, -, d, n⟩ := ex c hc
    have := (Tensor.bijective_iff_card ℚ ℚ⟮c⟯).1 ⟨inj, Tensor.surjective ℚ ℚ⟮c⟯⟩
    omega
  refine ⟨fun K L _ _ _ _ => ⟨⟨fun g => ⟨fun a a' b => add_mul .., fun a b b' => by rw [map_add, mul_add],
      fun k a b => ⟨smul_mul_assoc .., by rw [map_smul, mul_smul_comm]⟩⟩,
      (Φ K L : L ⊗[K] L →+ _), fun a b => rfl, fun f hf => ?_⟩, ⟨?_, Tensor.surjective K L⟩,
      ⟨Tensor.dimension K L, Tensor.dimension_target K L⟩,
      ⟨fun ι B g h e => ?_, (Torsor.card_aut_le K L).2⟩, Tensor.bijective_iff_card K L⟩,
    fun k V W _ _ _ _ _ _ _ f d hf =>
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).2 hf, hf⟩,
    fun c hc => ?_, ⟨RoomToDivide.cbrt, RoomToDivide.cbrt_cube⟩, fun h => ?_⟩
  · refine AddMonoidHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b => exact hf a b
  · exact (linearIndependent_monoidHom L L).comp (fun g : L ≃ₐ[K] L => (g : L →* L))
      fun _ _ e => AlgEquiv.ext fun x => DFunLike.congr_fun e x
  · have : g.toLinearMap = h.toLinearMap := B.ext e
    exact AlgEquiv.ext fun x => LinearMap.congr_fun this x
  · obtain ⟨fd, one, d, n⟩ := ex c hc
    exact ⟨one, d, n, (Tensor.dimension ℚ ℚ⟮c⟯).trans d, (Tensor.dimension_target ℚ ℚ⟮c⟯).trans n,
      Tensor.surjective ℚ ℚ⟮c⟯, notinj c hc⟩
  · obtain ⟨fd, -⟩ := ex _ RoomToDivide.cbrt_cube
    exact notinj _ RoomToDivide.cbrt_cube (h ℚ ℚ⟮RoomToDivide.cbrt⟯).1

end

end Arche.Drills.Items.OneCoordinateEach
