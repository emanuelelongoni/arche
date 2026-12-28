import Arche.Drills.Claims.ShortestEquation
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree

set_option autoImplicit false

/-!
Certificates for the claims of `library/pages/fld.embeddings.one-root.mathematics.yaml`.

`K⟮a⟯` is the smallest field that contains `K` and `a`, and `AdjoinSimple.gen K a` is `a` as an element of
it. That a field `Ω` contains `K` is written `Algebra K Ω`. `K⟮a⟯ →ₐ[K] Ω` is the type of the
homomorphisms that leave `K` in its place, and `E →+* Ω` that of all homomorphisms of rings, which send `1`
to `1`. The value `f(b)` is `aeval b f`, and `minpoly K a` is the minimal polynomial. `Nat.card` counts; it
is `0` also for an infinite type, so where it says `0` the type is said to be empty.
-/

namespace Arche.Drills.Claims.ChooseARoot

open Module IntermediateField Polynomial
open Arche.Lessons.First.W7Extensions
open Arche.Drills.Claims.ShortestEquation

universe u v w

noncomputable section

/-! ### Tools -/

/-- The bijection from the homomorphisms over `K` to the roots. -/
theorem choose {K : Type u} {L : Type v} {Ω : Type w} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] {a : L} (ha : IsIntegral K a) :
    ∃ e : (K⟮a⟯ →ₐ[K] Ω) ≃ {b : Ω // aeval b (minpoly K a) = 0},
      ∀ τ, (e τ : Ω) = τ (AdjoinSimple.gen K a) := by
  refine ⟨Equiv.ofBijective (fun τ => ⟨τ (AdjoinSimple.gen K a), ?_⟩) ⟨?_, ?_⟩, fun τ => rfl⟩
  · rw [← minpoly_gen K a, aeval_algHom_apply, minpoly.aeval, map_zero]
  · intro τ τ' h
    refine adjoin_algHom_ext K ?_
    rintro _ rfl
    exact congrArg Subtype.val h
  · rintro ⟨b, hb⟩
    exact ⟨(algHomAdjoinIntegralEquiv K ha).symm
      ⟨b, (mem_aroots.2 ⟨minpoly.ne_zero ha, hb⟩)⟩,
      Subtype.ext (algHomAdjoinIntegralEquiv_symm_apply_gen K ha _)⟩

/-- Every homomorphism of rings between fields over `ℚ` leaves `ℚ` in its place. -/
def overRat (E : Type v) (Ω : Type w) [Field E] [Field Ω] {_ : Algebra ℚ E} {_ : Algebra ℚ Ω} :
    (E →+* Ω) ≃ (E →ₐ[ℚ] Ω) where
  toFun f := { f with
    commutes' := RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ E)) (algebraMap ℚ Ω)) }
  invFun f := f.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection over `ℚ`, for all homomorphisms of rings. -/
theorem choose_rat {L : Type v} {Ω : Type w} [Field L] [Field Ω] [Algebra ℚ L] [Algebra ℚ Ω] {a : L}
    {p : ℚ[X]} (ha : IsIntegral ℚ a) (hp : minpoly ℚ a = p) :
    ∃ e : (ℚ⟮a⟯ →+* Ω) ≃ {b : Ω // aeval b p = 0}, ∀ τ, (e τ : Ω) = τ (AdjoinSimple.gen ℚ a) := by
  subst hp
  obtain ⟨e, he⟩ := choose (Ω := Ω) ha
  exact ⟨(overRat _ _).trans e, fun τ => he _⟩

/-- For `aⁿ = p` with a prime `p` and `n ≠ 0`, the homomorphisms correspond to the `b` with `bⁿ = p`. -/
theorem choose_root {L : Type v} {Ω : Type w} [Field L] [Field Ω] [Algebra ℚ L] [Algebra ℚ Ω] {a : L}
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (ha : a ^ n = p) :
    ∃ e : (ℚ⟮a⟯ →+* Ω) ≃ {b : Ω // b ^ n = p}, ∀ τ, (e τ : Ω) = τ (AdjoinSimple.gen ℚ a) := by
  obtain ⟨e, he⟩ := choose_rat (Ω := Ω) (FalseFinite.finrank_root hp hn ha).1 (root_minpoly hp hn ha)
  exact ⟨e.trans (Equiv.subtypeEquivRight fun b => by simp [sub_eq_zero]), fun τ => he τ⟩

theorem card_pair {F : Type u} {P : F → Prop} {x y : F} (h : x ≠ y) (hP : ∀ b, P b ↔ b = x ∨ b = y) :
    Nat.card {b // P b} = 2 := by
  have : {b | P b} = {x, y} := Set.ext hP
  change Nat.card ({b | P b} : Set F) = 2
  rw [Nat.card_coe_set_eq, this, Set.ncard_pair h]

theorem card_one {F : Type u} {P : F → Prop} {x : F} (hP : ∀ b, P b ↔ b = x) :
    Nat.card {b // P b} = 1 := by
  have : {b | P b} = {x} := Set.ext hP
  change Nat.card ({b | P b} : Set F) = 1
  rw [Nat.card_coe_set_eq, this, Set.ncard_singleton]

/-- If `d² = c`, the numbers with the square `c` are `d` and `-d`. -/
theorem square_iff {F : Type u} [Field F] {c d : F} (h : d ^ 2 = c) (b : F) :
    b ^ 2 = c ↔ b = d ∨ b = -d := by
  rw [← h, sq_eq_sq_iff_eq_or_eq_neg]

theorem card_square {F : Type u} [Field F] [CharZero F] {c d : F} (h : d ^ 2 = c) (d0 : d ≠ 0) :
    Nat.card {b : F // b ^ 2 = c} = 2 :=
  card_pair (fun e => d0 (self_eq_neg.1 e)) (square_iff h)

/-- There are `n` complex numbers with the `n`-th power `p`. -/
theorem card_complex {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : Nat.card {b : ℂ // b ^ n = p} = n := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (Nat.pos_of_ne_zero hn)
  obtain ⟨i, d⟩ := FalseFinite.finrank_root hp hn hx
  obtain ⟨e, -⟩ := choose_root (Ω := ℂ) hp hn hx
  have := adjoin.finiteDimensional i
  rw [← Nat.card_congr e, Nat.card_congr (overRat ℚ⟮x⟯ ℂ), Nat.card_eq_fintype_card,
    AlgHom.card, d]

/-- The real solution of `xⁿ = p` for an odd `n` is the only one. -/
theorem odd_root {n : ℕ} (hn : Odd n) {s c : ℝ} (hs : s ^ n = c) (b : ℝ) : b ^ n = c ↔ b = s :=
  ⟨fun h => hn.strictMono_pow.injective (h.trans hs.symm), fun h => h ▸ hs⟩

/-- `ω = e^(2πi/3)`. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem ω_eq : ω ^ 2 + ω + 1 = 0 := by
  have h := minpoly.aeval ℚ ω
  rw [show minpoly ℚ ω = X ^ 2 + X + 1 from ShortestEquation.table.{0}.2.2.2.2.2.2.1.1] at h
  simpa only [map_add, map_pow, aeval_X, map_one] using h

/-- The complex numbers with the cube `s³` are `s`, `ωs` and `ω²s`. -/
theorem cube_iff (s b : ℂ) : b ^ 3 = s ^ 3 ↔ b = s ∨ b = ω * s ∨ b = ω ^ 2 * s := by
  rw [← sub_eq_zero (a := b) (b := s), ← sub_eq_zero (a := b) (b := ω * s),
    ← sub_eq_zero (a := b) (b := ω ^ 2 * s), ← mul_eq_zero, ← mul_eq_zero, ← sub_eq_zero]
  have e : b ^ 3 - s ^ 3 = (b - s) * ((b - ω * s) * (b - ω ^ 2 * s)) := by
    linear_combination (b ^ 2 * s - b * s ^ 2 * ω + s ^ 3 * (ω - 1)) * ω_eq
  rw [e]

/-! ### A calculator with a wrong sign -/

/-- The rule of the calculator: `(p, q) · (r, s) = (pr + 2qs, ps + qr)`. -/
def rule (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- What the display shows for `(p, q)` if it has the number `c` for `(0, 1)`: the number `p + qc`. -/
def display (c : ℝ) (x : ℚ × ℚ) : ℝ := x.1 + x.2 * c

/-- For each real `c` with `c² = 2` the map `(p, q) ↦ p + qc` respects sums, products and `1`, and shows
different pairs as different numbers. The product of `(0, 1)` with itself is `(2, 0)`. The real numbers `c`
with `c² = 2` are `√2` and `-√2`, which are two; conversely, `c² = 2` is necessary for products to be
respected. One real number has the cube `2`, and three complex numbers have it. -/
theorem calculator :
    (∀ c : ℝ, c ^ 2 = 2 →
      (∀ x y, display c (x + y) = display c x + display c y) ∧
      (∀ x y, display c (rule x y) = display c x * display c y) ∧
      display c (1, 0) = 1 ∧ Function.Injective (display c)) ∧
    rule (0, 1) (0, 1) = (2, 0) ∧
    (∀ c : ℝ, (∀ x y, display c (rule x y) = display c x * display c y) → c ^ 2 = 2) ∧
    ((∀ c : ℝ, c ^ 2 = 2 ↔ c = √2 ∨ c = -√2) ∧ Nat.card {c : ℝ // c ^ 2 = 2} = 2) ∧
    Nat.card {b : ℝ // b ^ 3 = 2} = 1 ∧ Nat.card {b : ℂ // b ^ 3 = 2} = 3 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := FourNumbers.sq2
  refine ⟨fun c hc => ⟨fun x y => ?_, fun x y => ?_, by simp [display], fun x y h => ?_⟩,
    by norm_num [rule], fun c h => ?_, ⟨square_iff h2, card_square h2 (by positivity)⟩, ?_, ?_⟩
  · simp only [display, Prod.fst_add, Prod.snd_add, Rat.cast_add]
    ring
  · simp only [display, rule]
    push_cast
    linear_combination -(x.2 * y.2 : ℝ) * hc
  · simp only [display] at h
    have q : x.2 = y.2 := by
      by_contra n
      have n' : (x.2 : ℝ) - y.2 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast n
      refine FourNumbers.ns2 ⟨(y.1 - x.1) / (x.2 - y.2), ?_⟩
      have e : c = (y.1 - x.1) / (x.2 - y.2) := by
        rw [eq_div_iff n']
        linear_combination h
      rw [e, pow_two] at hc
      exact_mod_cast hc.symm
    rw [q] at h
    exact Prod.ext (by exact_mod_cast add_right_cancel h) q
  · have := h (0, 1) (0, 1)
    norm_num [display, rule] at this
    rw [pow_two, ← this]
  · exact card_one (odd_root (by decide) (Real.rpow_inv_natCast_pow zero_le_two three_ne_zero))
  · simpa using card_complex Nat.prime_two three_ne_zero

/-! ### The table of homomorphisms -/

/-- In a field with four elements `X² + X + 1` has two roots. -/
theorem four_roots (F : Type u) [Field F] (h : Nat.card F = 4) :
    Nat.card {b : F // b ^ 2 + b + 1 = 0} = 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have h' : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card, h]
  have four : (4 : F) = 0 := by
    have := Nat.cast_card_eq_zero F
    rw [h'] at this
    exact_mod_cast this
  have e : {b : F | b ^ 2 + b + 1 = 0} = {0, 1}ᶜ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun hb => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
    · rintro rfl
      simp at hb
    · rintro rfl
      exact one_ne_zero (α := F) (by linear_combination four - hb)
    · have := FiniteField.pow_card_sub_one_eq_one b h0
      rw [h'] at this
      refine (mul_eq_zero.1 (?_ : (b - 1) * (b ^ 2 + b + 1) = 0)).resolve_left (sub_ne_zero.2 h1)
      linear_combination this
  change Nat.card ({b : F | b ^ 2 + b + 1 = 0} : Set F) = 2
  have c := Set.ncard_add_ncard_compl ({0, 1} : Set F)
  rw [Set.ncard_pair zero_ne_one, h] at c
  rw [Nat.card_coe_set_eq, e]
  omega

theorem four_homs (F : Type u) [Field F] (h : Nat.card F = 4) : Nat.card (F →+* F) = 2 := by
  obtain ⟨_, d⟩ := DegreesMultiply.degree_over_two F 2 (by rw [h]; norm_num)
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have g : IsGalois (ZMod 2) F := inferInstance
  have c := IsGalois.card_aut_eq_finrank (ZMod 2) F
  rw [d, Nat.card_congr (algEquivEquivAlgHom (ZMod 2) F).toEquiv] at c
  rw [← c]
  exact Nat.card_congr
    { toFun := fun f => { f with
        commutes' := RingHom.congr_fun
          (Subsingleton.elim (f.comp (algebraMap (ZMod 2) F)) (algebraMap (ZMod 2) F)) }
      invFun := fun f => f.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The six rows. The homomorphisms are those of rings: they leave `ℚ`, and the two elements of `𝔽₂`, in
their place by themselves; in the fifth row they are those that leave `ℝ` in its place. Here `s` is the real
cube root of `2`. The roots to choose from are those of the table. -/
theorem table :
    (Nat.card (ℚ⟮√(2 : ℝ)⟯ →+* ℝ) = 2 ∧ ∀ b : ℝ, b ^ 2 = 2 ↔ b = √2 ∨ b = -√2) ∧
    (∀ s : ℝ, s ^ 3 = 2 →
      (Nat.card (ℚ⟮s⟯ →+* ℝ) = 1 ∧ ∀ b : ℝ, b ^ 3 = 2 ↔ b = s) ∧
      (Nat.card (ℚ⟮s⟯ →+* ℂ) = 3 ∧ ∀ b : ℂ, b ^ 3 = 2 ↔ b = s ∨ b = ω * s ∨ b = ω ^ 2 * s)) ∧
    (IsEmpty (ℚ⟮√(2 : ℝ)⟯ →+* ℚ⟮√(3 : ℝ)⟯) ∧ ¬∃ b : ℚ⟮√(3 : ℝ)⟯, b ^ 2 = 2) ∧
    (Nat.card (ℂ →ₐ[ℝ] ℂ) = 2 ∧ ℝ⟮Complex.I⟯ = ⊤ ∧
      ∀ b : ℂ, b ^ 2 + 1 = 0 ↔ b = Complex.I ∨ b = -Complex.I) ∧
    (∀ (F : Type u) [Field F], Nat.card F = 4 →
      Nat.card (F →+* F) = 2 ∧ Nat.card {b : F // b ^ 2 + b + 1 = 0} = 2) := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := FourNumbers.sq2
  have no : ¬∃ b : ℚ⟮√(3 : ℝ)⟯, b ^ 2 = 2 := by
    rintro ⟨b, hb⟩
    refine DegreesMultiply.neighbours.{0, 0}.1.2.2.1 (adjoin_simple_le_iff.2 ?_)
    have e : (b : ℝ) ^ 2 = 2 := congrArg Subtype.val hb
    rcases (square_iff h2 (b : ℝ)).1 e with h | h
    · exact h ▸ b.2
    · exact neg_mem_iff.1 (h ▸ b.2)
  refine ⟨⟨?_, square_iff h2⟩, fun s hs => ⟨⟨?_, odd_root (by decide) hs⟩, ?_, fun b => ?_⟩, ⟨⟨fun τ => ?_⟩, no⟩,
    ⟨?_, ?_, fun b => ?_⟩, fun F _ h => ⟨four_homs F h, four_roots F h⟩⟩
  · obtain ⟨e, -⟩ := choose_root (Ω := ℝ) Nat.prime_two two_ne_zero (a := √(2 : ℝ)) (by simp)
    rw [Nat.card_congr e]
    exact card_square (by simp) (d := √2) (by positivity)
  · obtain ⟨e, -⟩ := choose_root (Ω := ℝ) Nat.prime_two three_ne_zero (a := s) (by simpa using hs)
    rw [Nat.card_congr e]
    exact card_one (odd_root (by decide) (by simpa using hs))
  · obtain ⟨e, -⟩ := choose_root (Ω := ℂ) Nat.prime_two three_ne_zero (a := s) (by simpa using hs)
    rw [Nat.card_congr e, card_complex Nat.prime_two three_ne_zero]
  · rw [← cube_iff, ← Complex.ofReal_pow, hs, Complex.ofReal_ofNat]
  · obtain ⟨e, -⟩ := choose_root (Ω := ℚ⟮√(3 : ℝ)⟯) Nat.prime_two two_ne_zero (a := √(2 : ℝ)) (by simp)
    exact no ⟨e τ, by simpa using (e τ).2⟩
  · rw [Nat.card_eq_fintype_card, AlgHom.card, Complex.finrank_real_complex]
  · refine (DegreesMultiply.prime ℝ ℂ (by
      rw [Complex.finrank_real_complex]; exact Nat.prime_two)).2 _ ?_
    rintro ⟨r, hr⟩
    simpa using congrArg Complex.im hr
  · rw [← square_iff (Complex.I_sq) b, eq_neg_iff_add_eq_zero]

/-! ### The value at the generator decides everything -/

/-- Let `a` be algebraic over `K`, and let `Ω` contain `K`. Then `τ ↦ τ(a)` is a bijection from the
homomorphisms `K(a) → Ω` that leave `K` in its place to the roots in `Ω` of the minimal polynomial, and there
are finitely many of them, at most `[K(a) : K]`. For such a `τ` and any polynomial `f` over `K`,
`τ(f(a)) = f(τ(a))`, and every element of `K(a)` is an `f(a)`. If `b` is a root of the minimal polynomial,
`f(a) = g(a)` implies `f(b) = g(b)`. The number `ω` is a root of `X³ - 1`, and so is `1`, but no homomorphism
`ℚ(ω) → ℂ` sends `ω` to `1`; `ω² + ω + 1 = 0`. -/
theorem one_root :
    (∀ (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L]
      [Algebra K Ω] (a : L), IsIntegral K a →
      (∃ e : (K⟮a⟯ →ₐ[K] Ω) ≃ {b : Ω // aeval b (minpoly K a) = 0},
        ∀ τ, (e τ : Ω) = τ (AdjoinSimple.gen K a)) ∧
      Finite (K⟮a⟯ →ₐ[K] Ω) ∧ Nat.card (K⟮a⟯ →ₐ[K] Ω) ≤ finrank K K⟮a⟯ ∧
      (∀ (τ : K⟮a⟯ →ₐ[K] Ω) (f : K[X]),
        τ (aeval (AdjoinSimple.gen K a) f) = aeval (τ (AdjoinSimple.gen K a)) f) ∧
      (∀ z : K⟮a⟯, ∃ f : K[X], z = aeval (AdjoinSimple.gen K a) f) ∧
      (∀ b : Ω, aeval b (minpoly K a) = 0 → ∀ f g : K[X], aeval a f = aeval a g →
        aeval b f = aeval b g)) ∧
    (ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 ∧
      ¬∃ τ : ℚ⟮ω⟯ →+* ℂ, τ (AdjoinSimple.gen ℚ ω) = 1) := by
  refine ⟨fun K L Ω _ _ _ _ _ a ha => ?_, ?_, ω_eq, ?_⟩
  · obtain ⟨e, he⟩ := choose (Ω := Ω) ha
    have fin := (minpoly K a).rootSet_finite Ω
    have set : {b : Ω | aeval b (minpoly K a) = 0} = (minpoly K a).rootSet Ω := by
      ext b
      exact (mem_rootSet_of_ne (minpoly.ne_zero ha)).symm
    have : Finite {b : Ω // aeval b (minpoly K a) = 0} := by
      change Finite ({b : Ω | aeval b (minpoly K a) = 0} : Set Ω)
      rw [set]
      exact fin
    refine ⟨⟨e, he⟩, Finite.of_equiv _ e.symm, ?_, fun τ f => (aeval_algHom_apply τ _ f).symm,
      fun z => ?_, fun b hb f g h => ?_⟩
    · rw [Nat.card_congr e, adjoin.finrank ha]
      change Nat.card ({b : Ω | aeval b (minpoly K a) = 0} : Set Ω) ≤ _
      rw [set, Nat.card_coe_set_eq]
      exact ncard_rootSet_le _ _
    · obtain ⟨f, -, hf⟩ := (adjoin.powerBasis ha).exists_eq_aeval z
      exact ⟨f, hf⟩
    · rw [← sub_eq_zero, ← map_sub] at h ⊢
      obtain ⟨q, hq⟩ := minpoly.dvd K a h
      rw [hq, map_mul, hb, zero_mul]
  · linear_combination (ω - 1) * ω_eq
  · rintro ⟨τ, h⟩
    have e : AdjoinSimple.gen ℚ ω ^ 2 + AdjoinSimple.gen ℚ ω + 1 = 0 := Subtype.ext ω_eq
    have := congrArg τ e
    rw [map_add, map_add, map_pow, h, map_one, map_zero] at this
    norm_num at this

/-! ### The pause -/

/-- For the real cube root `s` of `2`, the field `ℚ(s)` has degree `3` over `ℚ`, and the only homomorphism of
rings from it to itself is the identity. -/
theorem itself (s : ℝ) (hs : s ^ 3 = 2) :
    finrank ℚ ℚ⟮s⟯ = 3 ∧ ∀ τ : ℚ⟮s⟯ →+* ℚ⟮s⟯, τ = RingHom.id _ := by
  refine ⟨(DegreesMultiply.degree_three hs).2, fun τ => ?_⟩
  obtain ⟨e, he⟩ := choose_root (Ω := ℚ⟮s⟯) Nat.prime_two three_ne_zero (a := s) (by simpa using hs)
  have key (σ : ℚ⟮s⟯ →+* ℚ⟮s⟯) : ((e σ : ℚ⟮s⟯) : ℝ) = s :=
    (odd_root (by decide) hs _).1 (congrArg Subtype.val (e σ).2)
  exact e.injective (Subtype.ext (Subtype.ext ((key τ).trans (key _).symm)))

/-! ### Powers that are nearly whole numbers -/

/-- `(1 + √2)ⁿ = p + q√2` and `(1 - √2)ⁿ = p - q√2` with the same integers. -/
theorem powers (n : ℕ) : ∃ p q : ℤ, (1 + √(2 : ℝ)) ^ n = p + q * √2 ∧
    (1 - √(2 : ℝ)) ^ n = p - q * √2 := by
  have h2 := FourNumbers.sq2
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p, q, h, h'⟩ := ih
    refine ⟨p + 2 * q, p + q, ?_, ?_⟩
    · rw [pow_succ, h]
      push_cast
      linear_combination (q : ℝ) * h2
    · rw [pow_succ, h']
      push_cast
      linear_combination (q : ℝ) * h2

/-- For every `n` there are integers `p`, `q` with `(1 + √2)ⁿ = p + q√2` and `(1 - √2)ⁿ = p - q√2`, and the
sum of the two powers is the integer `2p`. For `n ≥ 1` it differs from `(1 + √2)ⁿ` by less than `1/2`, and
every other integer is farther away. For `n = 10` the sum is `6726`, and
`6725.99985 < (1 + √2)¹⁰ < 6725.99986`. If `p` and `q` are rational and `(1 + √2)¹⁰ = p + q√2`, then
`(1 - √2)¹⁰ = p - q√2`. -/
theorem nearly_whole :
    (∀ n : ℕ, ∃ p q : ℤ, (1 + √(2 : ℝ)) ^ n = p + q * √2 ∧ (1 - √(2 : ℝ)) ^ n = p - q * √2 ∧
      (1 + √(2 : ℝ)) ^ n + (1 - √(2 : ℝ)) ^ n = (2 * p : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℤ, (1 + √(2 : ℝ)) ^ n + (1 - √(2 : ℝ)) ^ n = z →
      |(1 + √(2 : ℝ)) ^ n - z| < 1 / 2 ∧
      ∀ w : ℤ, w ≠ z → |(1 + √(2 : ℝ)) ^ n - z| < |(1 + √(2 : ℝ)) ^ n - w|) ∧
    (1 + √(2 : ℝ)) ^ 10 + (1 - √(2 : ℝ)) ^ 10 = 6726 ∧
    (6725.99985 < (1 + √(2 : ℝ)) ^ 10 ∧ (1 + √(2 : ℝ)) ^ 10 < 6725.99986) ∧
    (∀ p q : ℚ, (1 + √(2 : ℝ)) ^ 10 = p + q * √2 → (1 - √(2 : ℝ)) ^ 10 = p - q * √2) := by
  have h2 := FourNumbers.sq2
  have pos : 0 < √(2 : ℝ) := by positivity
  have e4 : (1 + √(2 : ℝ)) ^ 4 = 17 + 12 * √2 := by
    linear_combination (√2 ^ 2 + 4 * √2 + 8) * h2
  have e4' : (1 - √(2 : ℝ)) ^ 4 = 17 - 12 * √2 := by
    linear_combination (√2 ^ 2 - 4 * √2 + 8) * h2
  have e : (1 + √(2 : ℝ)) ^ 10 = 3363 + 2378 * √2 := by
    rw [show 10 = 4 * 2 + 2 by norm_num, pow_add, pow_mul, e4]
    linear_combination (144 * √2 ^ 2 + 696 * √2 + 1537) * h2
  have e' : (1 - √(2 : ℝ)) ^ 10 = 3363 - 2378 * √2 := by
    rw [show 10 = 4 * 2 + 2 by norm_num, pow_add, pow_mul, e4']
    linear_combination (144 * √2 ^ 2 - 696 * √2 + 1537) * h2
  refine ⟨fun n => ?_, fun n hn z hz => ?_, by rw [e, e']; ring, ?_, fun p q h => ?_⟩
  · obtain ⟨p, q, h, h'⟩ := powers n
    exact ⟨p, q, h, h', by rw [h, h']; push_cast; ring⟩
  · have small : |1 - √(2 : ℝ)| < 1 / 2 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have lt : |(1 + √(2 : ℝ)) ^ n - z| < 1 / 2 := by
      rw [← hz, show (1 + √(2 : ℝ)) ^ n - ((1 + √2) ^ n + (1 - √2) ^ n) = -(1 - √2) ^ n by ring,
        abs_neg, abs_pow]
      exact (pow_le_of_le_one (abs_nonneg _) (by linarith) (by omega)).trans_lt small
    refine ⟨lt, fun w hw => ?_⟩
    have one : (1 : ℝ) ≤ |(z : ℝ) - w| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm hw))
    have tri := abs_sub_le (z : ℝ) ((1 + √(2 : ℝ)) ^ n) w
    rw [abs_sub_comm (z : ℝ) ((1 + √(2 : ℝ)) ^ n)] at tri
    linarith
  · rw [e]
    constructor <;> nlinarith
  · have q0 : q = 2378 := by
      by_contra n
      have n' : (q : ℝ) - 2378 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast n
      refine FourNumbers.ns2 ⟨(3363 - p) / (q - 2378), ?_⟩
      have s : √(2 : ℝ) = (3363 - p) / (q - 2378) := by
        rw [eq_div_iff n']
        linear_combination e - h
      have := h2
      rw [s, pow_two] at this
      exact_mod_cast this.symm
    subst q0
    rw [e']
    push_cast at h ⊢
    linear_combination h - e

/-! ### When the lower field moves too -/

/-- Let `σ : K → Ω` be a homomorphism of fields and `a` algebraic over `K`. Then `τ ↦ τ(a)` is a bijection
from the homomorphisms `K(a) → Ω` that agree with `σ` on `K` to the roots in `Ω` of the polynomial that arises
from the minimal polynomial by applying `σ` to each coefficient. -/
theorem carried (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L]
    (σ : K →+* Ω) (a : L) (ha : IsIntegral K a) :
    ∃ e : {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c} ≃
        {b : Ω // eval b ((minpoly K a).map σ) = 0},
      ∀ τ, (e τ : Ω) = τ.1 (AdjoinSimple.gen K a) := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := choose (Ω := Ω) ha
  let f : {τ : K⟮a⟯ →+* Ω // ∀ c : K, τ (algebraMap K K⟮a⟯ c) = σ c} ≃ (K⟮a⟯ →ₐ[K] Ω) :=
    { toFun := fun τ => { τ.1 with commutes' := τ.2 }
      invFun := fun τ => ⟨τ.toRingHom, τ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(f.trans e).trans (Equiv.subtypeEquivRight fun b => ?_), fun τ => he _⟩
  rw [eval_map, aeval_def]
  rfl

/-! ### The table of changes and the example before it -/

/-- In `𝔽ₚ(t)` the element `t` is not a `p`-th power. -/
theorem not_power (p : ℕ) [Fact p.Prime] (b : RatFunc (ZMod p)) : b ^ p ≠ RatFunc.X := by
  intro h
  have pp := Fact.out (p := p.Prime)
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow pp.ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have deg (n : ℕ) : (b ^ n).intDegree = n * b.intDegree := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ b0) b0, ih]
      push_cast
      ring
  have := deg p
  rw [h, RatFunc.intDegree_X] at this
  exact pp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) ⟨_, this⟩)

/-- Four statements. Every `τ(a)` is a root of each polynomial over `K` that vanishes at `a`. If `a` is not
algebraic over `K`, there is a homomorphism `K(a) → Ω` over `K` with `a ↦ b` exactly when `b` is not algebraic
over `K`. Let `K = 𝔽ₚ(t)` and let `b` in a field over `K` satisfy `bᵖ = t`; there is such a `b`. Then
`Xᵖ - t` is the minimal polynomial, `[K(b) : K] = p`, and every field over `K` contains at most one root of it
and receives at most one homomorphism from `K(b)`. And for the positive real `r` with `r⁴ = 2`, `X² - √2` is
the minimal polynomial of `r` over `ℚ(√2)`; it has the two real roots `r` and `-r`, and `X² + √2` has no real
root, but two complex ones. -/
theorem changes :
    (∀ (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
      (a : L) (f : K[X]), aeval a f = 0 → ∀ τ : K⟮a⟯ →ₐ[K] Ω, aeval (τ (AdjoinSimple.gen K a)) f = 0) ∧
    (∀ (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
      (a : L), ¬IsAlgebraic K a →
      ∀ b : Ω, (∃ τ : K⟮a⟯ →ₐ[K] Ω, τ (AdjoinSimple.gen K a) = b) ↔ ¬IsAlgebraic K b) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (∃ b : AlgebraicClosure (RatFunc (ZMod p)), b ^ p = algebraMap (RatFunc (ZMod p)) _ RatFunc.X) ∧
      ∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod p)) L] (b : L),
        b ^ p = algebraMap (RatFunc (ZMod p)) L RatFunc.X →
        minpoly (RatFunc (ZMod p)) b = X ^ p - C RatFunc.X ∧
        finrank (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮b⟯ = p ∧
        ∀ (Ω : Type w) [Field Ω] [Algebra (RatFunc (ZMod p)) Ω],
          (∀ x y : Ω, aeval x (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]) = 0 →
            aeval y (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]) = 0 → x = y) ∧
          Subsingleton ((RatFunc (ZMod p))⟮b⟯ →ₐ[RatFunc (ZMod p)] Ω)) ∧
    (∀ r : ℝ, 0 < r → r ^ 4 = 2 →
      minpoly ℚ⟮√(2 : ℝ)⟯ r = X ^ 2 - C (AdjoinSimple.gen ℚ √(2 : ℝ)) ∧
      r ≠ -r ∧ (∀ x : ℝ, x ^ 2 - √2 = 0 ↔ x = r ∨ x = -r) ∧ (∀ x : ℝ, x ^ 2 + √2 ≠ 0) ∧
      Nat.card {x : ℂ // x ^ 2 + (√2 : ℝ) = 0} = 2) := by
  refine ⟨fun K L Ω _ _ _ _ _ a f h τ => ?_, fun K L Ω _ _ _ _ _ a ha b => ⟨?_, fun hb => ?_⟩,
    fun p hp => ⟨?_, fun L _ _ b hb => ?_⟩, fun r r0 hr => ?_⟩
  · have e : aeval (AdjoinSimple.gen K a) f = 0 := by
      refine (algebraMap K⟮a⟯ L).injective ?_
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, h, map_zero]
    rw [aeval_algHom_apply, e, map_zero]
  · rintro ⟨τ, rfl⟩ h
    refine ha ?_
    rw [isAlgebraic_algHom_iff τ τ.toRingHom.injective] at h
    simpa using h.algebraMap (A := L)
  · let e := RatFunc.algEquivOfTranscendental (K := K) a ha
    let e' := RatFunc.algEquivOfTranscendental (K := K) b hb
    refine ⟨(K⟮b⟯.val.comp e'.toAlgHom).comp e.symm.toAlgHom, ?_⟩
    change ((e' (e.symm (AdjoinSimple.gen K a)) : K⟮b⟯) : Ω) = b
    rw [show e.symm (AdjoinSimple.gen K a) = RatFunc.X from
        RatFunc.algEquivOfTranscendental_symm_gen a ha]
    exact RatFunc.algEquivOfTranscendental_X b hb
  · exact IsAlgClosed.exists_pow_nat_eq _ hp.out.pos
  · have monic := monic_X_pow_sub_C (RatFunc.X : RatFunc (ZMod p)) hp.out.ne_zero
    have root : aeval b (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]) = 0 := by simp [hb]
    have m := by_irreducible monic (irreducible_X_pow_sub_C_of_prime hp.out (not_power p)) root
    have ib : IsIntegral (RatFunc (ZMod p)) b := ⟨_, monic, root⟩
    refine ⟨m, by rw [adjoin.finrank ib, m, natDegree_X_pow_sub_C], fun Ω _ _ => ?_⟩
    have one (x y : Ω) (hx : aeval x (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]) = 0)
        (hy : aeval y (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]) = 0) : x = y := by
      have : CharP (RatFunc (ZMod p)) p := charP_of_injective_algebraMap
        (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
      have : CharP Ω p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) Ω).injective p
      simp only [map_sub, map_pow, aeval_X, aeval_C] at hx hy
      exact frobenius_inj Ω p (by
        simp only [frobenius_def]
        exact (sub_eq_zero.1 hx).trans (sub_eq_zero.1 hy).symm)
    obtain ⟨e, -⟩ := choose (Ω := Ω) ib
    refine ⟨one, ⟨fun τ τ' => e.injective (Subtype.ext (one _ _ ?_ ?_))⟩⟩
    · rw [← m]; exact (e τ).2
    · rw [← m]; exact (e τ').2
  · have pos : 0 < √(2 : ℝ) := by positivity
    have sq : r ^ 2 = √2 := ((Real.sqrt_eq_iff_eq_sq (by norm_num) (sq_nonneg r)).2 (by
      rw [← hr]; ring)).symm
    refine ⟨?_, fun h => by linarith, fun x => by rw [sub_eq_zero, square_iff sq],
      fun x => by positivity, ?_⟩
    · have i4 := FalseFinite.finrank_root Nat.prime_two (n := 4) (by norm_num) (x := r) (by simpa using hr)
      have root : aeval r (X ^ 2 - C (AdjoinSimple.gen ℚ √(2 : ℝ))) = 0 := by
        simp [sq]
      refine by_degree (monic_X_pow_sub_C _ two_ne_zero) root ?_
      have t := Problems.tower (K := ℚ) √2 r
      have e : ℚ⟮√2, r⟯ = ℚ⟮r⟯ := by
        refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono ℚ _ _ (by simp))
        rintro x (rfl | rfl)
        · exact sq ▸ pow_mem (mem_adjoin_simple_self ℚ r) 2
        · exact mem_adjoin_simple_self ℚ _
      rw [e, i4.2, DegreesMultiply.degree_two.2] at t
      rw [natDegree_X_pow_sub_C]
      omega
    · have : (Complex.I * r) ^ 2 = -((√2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq]
        ring
      simpa only [eq_neg_iff_add_eq_zero] using
        card_square this (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 r0.ne'))

/-! ### The problem -/

/-- `ℚ(√2)` and `ℚ(√3)` both have the dimension `2` over `ℚ`, so they are isomorphic as vector spaces, and
there is no isomorphism of rings between them. -/
theorem not_isomorphic :
    finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 ∧ finrank ℚ ℚ⟮√(3 : ℝ)⟯ = 2 ∧
    Nonempty (ℚ⟮√(2 : ℝ)⟯ ≃ₗ[ℚ] ℚ⟮√(3 : ℝ)⟯) ∧ IsEmpty (ℚ⟮√(2 : ℝ)⟯ ≃+* ℚ⟮√(3 : ℝ)⟯) := by
  obtain ⟨d2, d3, -⟩ := DegreesMultiply.neighbours.{0, 0}.1
  have := FiniteDimensional.of_finrank_pos (by rw [d2]; exact two_pos : 0 < finrank ℚ ℚ⟮√(2 : ℝ)⟯)
  have := FiniteDimensional.of_finrank_pos (by rw [d3]; exact two_pos : 0 < finrank ℚ ℚ⟮√(3 : ℝ)⟯)
  exact ⟨d2, d3, FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (d2.trans d3.symm),
    ⟨fun e => table.{0}.2.2.1.1.false e.toRingHom⟩⟩

end

end Arche.Drills.Claims.ChooseARoot
