import Arche.Drills.Items.AllOrNone
import Arche.Lessons.First.W7Symmetry.Square
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.symmetry.relations.which-permutations.yaml`.

`Spl f` is the splitting field of `f` in `ℂ`, the field that the complex roots of `f` generate over `ℚ`,
and `f.rootSet (Spl f)` is the set of the roots of `f`. `E ≃ₐ[ℚ] E` is the group of the automorphisms of
`E` over `ℚ`. For the positive real number `c` with `c⁴ = 2` the field `L c` is `ℚ(c, i)` in `ℂ`, and
`cL c`, `iL c` are the numbers `c` and `i` in it.
-/

namespace Arche.Drills.Items.WhichPermutations

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.NormalLattice (ω ω_eq)
open Arche.Lessons.First.W7Symmetry
open Arche.Lessons.First.W7Symmetry.Square (L cL iL iL_sq corner)
open Arche.Drills.Items.NoPreferredRoot (s2 s3 s2_sq s3_sq inside rootSet_eq)
open Complex (I)

noncomputable section

/-! ### Tools -/

/-- The splitting field of `f` in `ℂ`. -/
abbrev Spl (f : ℚ[X]) : IntermediateField ℚ ℂ := adjoin ℚ (f.rootSet ℂ)

theorem spl (f : ℚ[X]) : IsSplittingField ℚ (Spl f) f := (inside _).2 rfl

theorem coe_root {F : IntermediateField ℚ ℂ} (z : F) (g : ℚ[X]) :
    aeval z g = 0 ↔ aeval (z : ℂ) g = 0 := (aeval_algebraMap_eq_zero_iff ℂ z g).symm

/-- A root of an irreducible polynomial can be sent to each other root of it. -/
theorem move {f m : ℚ[X]} (hm : Irreducible m) {a b : Spl f} (ha : aeval a m = 0)
    (hb : aeval b m = 0) : ∃ σ : Spl f ≃ₐ[ℚ] Spl f, σ a = b :=
  (Roots.step3 (spl f) a b).2
    ((minpoly.eq_of_irreducible hm ha).symm.trans (minpoly.eq_of_irreducible hm hb))

/-- The number `√5` as a complex number. -/
def s5 : ℂ := (√5 : ℝ)

theorem s5_sq : s5 ^ 2 = 5 := by
  have : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [s5]
  exact_mod_cast this

/-- If `c` has a square root in `K(s)`, where `s² = d` is in `K`, then `c` or `cd` has one in `K`. -/
theorem descend {S : Set ℂ} {s c d : ℂ} (hs : s ^ 2 = d) (hd : d ∈ adjoin ℚ S) (hc : c ∈ adjoin ℚ S)
    (h : ∃ z ∈ adjoin ℚ (insert s S), z ^ 2 = c) :
    (∃ z ∈ adjoin ℚ S, z ^ 2 = c) ∨ ∃ z ∈ adjoin ℚ S, z ^ 2 = c * d := by
  obtain ⟨z, hz, e⟩ := h
  by_cases mem : s ∈ adjoin ℚ S
  · refine .inl ⟨z, ?_, e⟩
    exact adjoin_le_iff.2 (Set.insert_subset mem (subset_adjoin ℚ S)) hz
  have ns : ¬ IsSquare (⟨d, hd⟩ : adjoin ℚ S) := by
    rintro ⟨y, hy⟩
    have hy : d = y * y := congrArg Subtype.val hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans (hy.trans (sq (y : ℂ)).symm)) with h | h
    · exact mem (h ▸ y.2)
    · exact mem (h ▸ neg_mem y.2)
  have hz' : z ∈ (adjoin ℚ S)⟮s⟯ := by
    have : (adjoin ℚ S)⟮s⟯.restrictScalars ℚ = adjoin ℚ (insert s S) := by
      rw [adjoin_adjoin_left, Set.union_singleton]
    rw [← this] at hz
    exact hz
  obtain ⟨x, y, hxy⟩ := (W7Extensions.Quadratic.mem_iff ns hs z).1 hz'
  have hxy : z = x + y * s := hxy
  have h0 : (2 * x * y : ℂ) = 0 := by
    by_contra h0
    refine mem ?_
    have : s = (c - x ^ 2 - y ^ 2 * d) / (2 * x * y) := by
      rw [eq_div_iff h0, ← e, hxy]
      linear_combination -(y : ℂ) ^ 2 * hs
    rw [this]
    exact div_mem (sub_mem (sub_mem hc (pow_mem x.2 2)) (mul_mem (pow_mem y.2 2) hd))
      (mul_mem (mul_mem (ofNat_mem _ 2) x.2) y.2)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · refine .inr ⟨y * d, mul_mem y.2 hd, ?_⟩
    have x0 : (x : ℂ) = 0 := by simpa using h0
    rw [← e, hxy, x0]
    linear_combination -(y : ℂ) ^ 2 * d * hs
  · exact .inl ⟨x, x.2, by rw [← e, hxy, h0]; ring⟩

/-- An integer that is not a square is not the square of a rational number. -/
theorem no_rational {n : ℤ} (hn : ¬ IsSquare n) : ¬ ∃ z ∈ adjoin ℚ (∅ : Set ℂ), z ^ 2 = n := by
  rintro ⟨z, hz, e⟩
  rw [adjoin_empty] at hz
  obtain ⟨q, rfl⟩ := mem_bot.1 hz
  refine hn (Rat.isSquare_intCast_iff.1 ⟨q, ?_⟩)
  have : ((q ^ 2 : ℚ) : ℂ) = ((n : ℚ) : ℂ) := by simpa using e
  rw [← sq]
  exact (Rat.cast_injective this).symm

/-- The automorphisms of the splitting field are as many as its degree. -/
theorem card_aut (f : ℚ[X]) : Finite (Spl f ≃ₐ[ℚ] Spl f) ∧
    Nat.card (Spl f ≃ₐ[ℚ] Spl f) = finrank ℚ (Spl f) := by
  have := spl f
  have : FiniteDimensional ℚ (Spl f) := IsSplittingField.finiteDimensional _ f
  have : Normal ℚ (Spl f) := Normal.of_isSplittingField f
  have : IsGalois ℚ (Spl f) := ⟨⟩
  exact ⟨inferInstance, IsGalois.card_aut_eq_finrank ℚ (Spl f)⟩

/-! ### Does anybody notice? -/

/-- The permutation `π` of the numbers `r₀, …, rₙ₋₁` makes a true equation between them with rational
coefficients false. -/
def Noticed {n : ℕ} (r : Fin n → ℂ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℚ, MvPolynomial.aeval r P = 0 ∧
    MvPolynomial.aeval (fun i => r (π i)) P ≠ 0

/-- A map that respects sums and products makes no equation false. -/
theorem harmless {A : Type*} [Field A] (ι τ : A →+* ℂ) {n : ℕ} {r : Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (h : ∀ i, ∃ a, ι a = r i ∧ τ a = r (π i)) : ¬ Noticed r π := by
  rintro ⟨P, h0, h1⟩
  have key : ∃ a, ι a = MvPolynomial.aeval r P ∧
      τ a = MvPolynomial.aeval (fun i => r (π i)) P := by
    clear h0 h1
    induction P using MvPolynomial.induction_on with
    | C q => exact ⟨q, by simp, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨a, h1, h2⟩ := hP
      obtain ⟨b, h3, h4⟩ := hQ
      exact ⟨a + b, by simp [h1, h3], by simp [h2, h4]⟩
    | mul_X P i hP =>
      obtain ⟨a, h1, h2⟩ := hP
      obtain ⟨b, h3, h4⟩ := h i
      exact ⟨a * b, by simp [h1, h3], by simp [h2, h4]⟩
  obtain ⟨a, h2, h3⟩ := key
  rw [h0, map_eq_zero] at h2
  rw [← h3, h2, map_zero] at h1
  exact h1 rfl

/-- The numbers `√3`, `√5` and `i` can be kept while `√2` goes to `-√2`. -/
theorem change_sign : ∃ (F : IntermediateField ℚ ℂ) (τ : F →+* ℂ) (a b c d : F),
    ((a : ℂ) = s2 ∧ (b : ℂ) = s3 ∧ (c : ℂ) = s5 ∧ (d : ℂ) = I) ∧
      τ a = -s2 ∧ τ b = s3 ∧ τ c = s5 ∧ τ d = I := by
  let E : IntermediateField ℚ ℂ := adjoin ℚ (insert I (insert s5 (insert s3 ∅)))
  have m3 : s3 ∈ E := subset_adjoin ℚ _ (by simp)
  have m5 : s5 ∈ E := subset_adjoin ℚ _ (by simp)
  have mI : I ∈ E := subset_adjoin ℚ _ (by simp)
  have no (n : ℤ) (h1 : ¬ IsSquare n) (h2 : ¬ IsSquare (n * 3)) :
      ¬ ∃ z ∈ adjoin ℚ (insert s3 ∅), z ^ 2 = (n : ℂ) := fun h => by
    rcases descend s3_sq (ofNat_mem _ 3) (intCast_mem _ n) h with h | h
    · exact no_rational h1 h
    · exact no_rational h2 (by simpa using h)
  have no' (n : ℤ) (h1 : ¬ IsSquare n) (h2 : ¬ IsSquare (n * 3)) (h3 : ¬ IsSquare (n * 5))
      (h4 : ¬ IsSquare (n * 5 * 3)) :
      ¬ ∃ z ∈ adjoin ℚ (insert s5 (insert s3 ∅)), z ^ 2 = (n : ℂ) := fun h => by
    rcases descend s5_sq (ofNat_mem _ 5) (intCast_mem _ n) h with h | h
    · exact no n h1 h2 h
    · exact no (n * 5) h3 h4 (by simpa using h)
  have ns : ¬ IsSquare (2 : E) := by
    rintro ⟨z, hz⟩
    have hz : (z : ℂ) ^ 2 = 2 := (sq (z : ℂ)).trans (congrArg Subtype.val hz).symm
    rcases descend Complex.I_sq (neg_mem (one_mem _)) (ofNat_mem _ 2) ⟨z, z.2, hz⟩ with h | h
    · exact no' 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simpa using h)
    · exact no' (-2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simpa using h)
  obtain ⟨h1, h2, -⟩ := OneRoot.square ns (s := s2) s2_sq
  obtain ⟨τ, h3, h4⟩ := NoPreferredRoot.lift_one (E := E) E.val.toRingHom (c := -s2) h1
    (by
      have : E.val.toRingHom 2 = 2 := map_ofNat _ 2
      rw [h2, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, this]
      simp [s2_sq]) rfl
  have up {x : ℂ} (hx : x ∈ E) : x ∈ E⟮s2⟯.restrictScalars ℚ :=
    (E⟮s2⟯).algebraMap_mem ⟨x, hx⟩
  exact ⟨_, τ, ⟨s2, mem_adjoin_simple_self E s2⟩, ⟨s3, up m3⟩, ⟨s5, up m5⟩, ⟨I, up mI⟩,
    ⟨rfl, rfl, rfl, rfl⟩, h4 _, h3 ⟨s3, m3⟩ _, h3 ⟨s5, m5⟩ _, h3 ⟨I, mI⟩ _⟩

/-- All numbers that occur in the four options. -/
def list : Fin 7 → ℂ := ![s2, -s2, s3, s5, 1 + s5, 1 + I, 1 - I]

/-- Drill `dev.fld.symmetry.relations.which-permutations/which-exchange-is-noticed`. The second and the
third exchange make a true equation with rational coefficients false, the first and the fourth do not.
This is so for the equations between the two numbers alone, and also for the equations between all seven
numbers of the options, where the five others stay. Then the explanation: `(√2)² = 2` and `(√3)² ≠ 2`;
`(1 + √5) - √5 = 1`, and after the exchange the left side is `-1`; there is an automorphism of `ℚ(√2)`
with `a + b√2 ↦ a - b√2` for all rational `a`, `b`, and complex conjugation exchanges `1 + i` and
`1 - i`. -/
theorem which_exchange_is_noticed :
    (¬ Noticed ![s2, -s2] (Equiv.swap 0 1) ∧ Noticed ![s2, s3] (Equiv.swap 0 1) ∧
      Noticed ![s5, 1 + s5] (Equiv.swap 0 1) ∧ ¬ Noticed ![1 + I, 1 - I] (Equiv.swap 0 1)) ∧
    (¬ Noticed list (Equiv.swap 0 1) ∧ Noticed list (Equiv.swap 0 2) ∧
      Noticed list (Equiv.swap 3 4) ∧ ¬ Noticed list (Equiv.swap 5 6)) ∧
    (s2 ^ 2 = 2 ∧ s3 ^ 2 ≠ 2) ∧ ((1 + s5) - s5 = 1 ∧ s5 - (1 + s5) = -1 ∧ (-1 : ℂ) ≠ 1) ∧
    (∃ σ : ℚ⟮s2⟯ ≃ₐ[ℚ] ℚ⟮s2⟯, ∀ (a b : ℚ) (x : ℚ⟮s2⟯), (x : ℂ) = a + b * s2 →
      (σ x : ℂ) = a - b * s2) ∧
    (starRingEnd ℂ) (1 + I) = 1 - I ∧ (starRingEnd ℂ) (1 - I) = 1 + I := by
  have n3 : s3 ^ 2 ≠ 2 := by rw [s3_sq]; norm_num
  have c1 : (starRingEnd ℂ) (1 + I) = 1 - I := by simp [sub_eq_add_neg]
  have c2 : (starRingEnd ℂ) (1 - I) = 1 + I := by simp
  have conj_real (r : ℝ) : (starRingEnd ℂ) (r : ℂ) = r := Complex.conj_ofReal r
  obtain ⟨F, τ, a, b, c, d, ⟨ha, hb, hc, hd⟩, ta, tb, tc, td⟩ := change_sign
  refine ⟨⟨harmless F.val.toRingHom τ fun i => ?_, ⟨MvPolynomial.X 0 ^ 2 - 2, ?_, ?_⟩,
      ⟨MvPolynomial.X 1 - MvPolynomial.X 0 - 1, ?_, ?_⟩,
      harmless (RingHom.id ℂ) (starRingEnd ℂ) fun i => ⟨_, rfl, ?_⟩⟩,
    ⟨harmless F.val.toRingHom τ fun i => ?_, ⟨MvPolynomial.X 0 ^ 2 - 2, ?_, ?_⟩,
      ⟨MvPolynomial.X 4 - MvPolynomial.X 3 - 1, ?_, ?_⟩,
      harmless (RingHom.id ℂ) (starRingEnd ℂ) fun i => ⟨_, rfl, ?_⟩⟩,
    ⟨s2_sq, n3⟩, ⟨by ring, by ring, by norm_num⟩, ?_, c1, c2⟩
  · fin_cases i
    exacts [⟨a, ha, by simp [ta]⟩, ⟨-a, by simp [ha], by simp [ta]⟩]
  · simp [s2_sq]
  · simpa [sub_eq_zero] using n3
  · simp
  · simp only [map_sub, MvPolynomial.aeval_X, map_one]
    simp
    norm_num
  · fin_cases i
    exacts [c1, c2]
  · fin_cases i
    exacts [⟨a, ha, by simpa [list] using ta⟩, ⟨-a, by simp [ha, list], by simp [ta, list]⟩,
      ⟨b, hb, by simpa [list, Equiv.swap_apply_of_ne_of_ne] using tb⟩, ⟨c, hc, tc⟩,
      ⟨1 + c, by simp [hc, list], (by simp [tc] : τ (1 + c) = 1 + s5)⟩,
      ⟨1 + d, by simp [hd, list], (by simp [td] : τ (1 + d) = 1 + I)⟩,
      ⟨1 - d, by simp [hd, list], (by simp [td] : τ (1 - d) = 1 - I)⟩]
  · simp [list, s2_sq]
  · have : list (Equiv.swap 0 2 0) = s3 := rfl
    simp only [map_sub, map_pow, MvPolynomial.aeval_X, this, map_ofNat]
    exact sub_ne_zero.2 n3
  · simp [list]
  · have h3 : list (Equiv.swap 3 4 3) = 1 + s5 := rfl
    have h4 : list (Equiv.swap 3 4 4) = s5 := rfl
    simp only [map_sub, MvPolynomial.aeval_X, map_one, h3, h4]
    ring_nf
    norm_num
  · fin_cases i
    exacts [conj_real _, (by simp [s2] : (starRingEnd ℂ) (-s2) = -s2), conj_real _,
      conj_real _, (by simp [s5] : (starRingEnd ℂ) (1 + s5) = 1 + s5), c1, c2]
  · obtain ⟨σ, hσ, -⟩ := (NoPreferredRoot.extends_to_an_automorphism).1
    refine ⟨AlgEquiv.ofCommutes σ fun q => by rw [eq_ratCast, map_ratCast],
      fun p q x hx => ?_⟩
    have : x = (p : ℚ⟮s2⟯) + q * NoPreferredRoot.r2 := Subtype.ext (by simpa using hx)
    have h : (σ x : ℂ) = p + q * (σ NoPreferredRoot.r2 : ℂ) := by
      rw [this, map_add, map_mul, map_ratCast, map_ratCast]
      rfl
    exact h.trans (by rw [show (σ NoPreferredRoot.r2 : ℂ) = -s2 from hσ]; ring)

/-- The number `e^{πi/3}`, written with `√3`. -/
def ζ : ℂ := 1 / 2 + √3 / 2 * I

theorem root3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := s3_sq

theorem ζ_sq : ζ ^ 2 = ζ - 1 := by
  rw [ζ]
  linear_combination ((√3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq - root3 / 4

/-- The corners of the hexagon, in their order. -/
def hex (c : ℝ) : Fin 6 → ℂ := ![c, c * ζ, c * (ζ - 1), -c, -(c * ζ), c * (1 - ζ)]

theorem hex_next (c : ℝ) (i : Fin 6) : hex c (i + 1) = ζ * hex c i := by
  have h := ζ_sq
  fin_cases i <;> simp [hex]
  · ring
  · linear_combination -(c : ℂ) * h
  · linear_combination -(c : ℂ) * h
  · ring
  · linear_combination (c : ℂ) * h
  · linear_combination (c : ℂ) * h

theorem hex_opposite (c : ℝ) (i : Fin 6) : hex c (i + 3) = -hex c i := by
  fin_cases i <;> simp [hex] <;> ring

/-- The square of the distance of two corners, divided by the square of the radius. -/
def gap (i j : Fin 6) : ℕ := ![0, 1, 3, 4, 3, 1] (j - i)

theorem hex_gap (c : ℝ) (i j : Fin 6) : ‖hex c i - hex c j‖ ^ 2 = gap i j * c ^ 2 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have re : ζ.re = 1 / 2 := by simp [ζ]
  have im : ζ.im = √3 / 2 := by simp [ζ]
  have g : gap i j = ![0, 1, 3, 4, 3, 1] (j - i) := rfl
  rw [Complex.sq_norm, Complex.normSq_apply, g]
  fin_cases i <;> fin_cases j <;> simp [hex, re, im] <;> grind

theorem hex_injective {c : ℝ} (hc : 0 < c) : Function.Injective (hex c) := by
  intro i j h
  have h1 := hex_gap c i j
  rw [h, sub_self, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero,
    or_iff_left (pow_ne_zero 2 hc.ne'), Nat.cast_eq_zero] at h1
  have key : ∀ i j, gap i j = 0 → i = j := by decide
  exact key i j h1

theorem hex_range {c : ℝ} (h6 : c ^ 6 = 2) : Set.range (hex c) = {z : ℂ | z ^ 6 = 2} := by
  have h6 : (c : ℂ) ^ 6 = 2 := by exact_mod_cast h6
  have h := ζ_sq
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * h
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have next (i : Fin 6) (hi : hex c i ^ 6 = 2) : hex c (i + 1) ^ 6 = 2 := by
      rw [hex_next, mul_pow, hi]
      linear_combination 2 * (ζ ^ 3 - 1) * h3
    have h0 : hex c 0 ^ 6 = 2 := h6
    have h1 := next _ h0
    have h2 := next _ h1
    have h3 := next _ h2
    have h4 := next _ h3
    have h5 := next _ h4
    change hex c i ^ 6 = 2
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  · intro hz
    have hz : z ^ 6 = 2 := hz
    have e : (z - c) * ((z - c * ζ) * ((z - c * (ζ - 1)) * ((z + c) * ((z + c * ζ) *
        (z - c * (1 - ζ)))))) = 0 := by
      have e1 : (z - c * ζ) * (z - c * (1 - ζ)) = z ^ 2 - c * z + c ^ 2 := by
        linear_combination -(c : ℂ) ^ 2 * h
      have e2 : (z - c * (ζ - 1)) * (z + c * ζ) = z ^ 2 + c * z + c ^ 2 := by
        linear_combination -(c : ℂ) ^ 2 * h
      linear_combination (z - c) * (z + c) * (z - c * (ζ - 1)) * (z + c * ζ) * e1 +
        (z - c) * (z + c) * (z ^ 2 - c * z + c ^ 2) * e2 + hz - h6
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨0, (sub_eq_zero.1 e).symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨1, (sub_eq_zero.1 e).symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨2, (sub_eq_zero.1 e).symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨3, (eq_neg_of_add_eq_zero_left e).symm⟩
    rcases mul_eq_zero.1 e with e | e
    · exact ⟨4, (eq_neg_of_add_eq_zero_left e).symm⟩
    · exact ⟨5, (sub_eq_zero.1 e).symm⟩

/-- The complex solutions of `X⁶ = 2`. -/
abbrev Six : Type := {z : ℂ | z ^ 6 = 2}

/-- Two solutions with the sum `0` go to two solutions with the sum `0`. -/
def KeepsPairs (π : Equiv.Perm Six) : Prop := ∀ a b : Six, (a : ℂ) + b = 0 → (π a : ℂ) + π b = 0

/-- All distances are kept: `π` is a symmetry of the hexagon. -/
def KeepsDistances (π : Equiv.Perm Six) : Prop :=
  ∀ a b : Six, ‖(π a : ℂ) - π b‖ = ‖(a : ℂ) - b‖

/-- A permutation of the corners `0, …, 5` that keeps opposite corners opposite. -/
def Pairs (π : Equiv.Perm (Fin 6)) : Prop := ∀ i, π (i + 3) = π i + 3

/-- A permutation of the corners `0, …, 5` that keeps all distances. -/
def Rigid (π : Equiv.Perm (Fin 6)) : Prop := ∀ i j, gap (π i) (π j) = gap i j

instance : DecidablePred Pairs := fun _ => inferInstanceAs (Decidable (∀ _, _))
instance : DecidablePred Rigid := fun _ => inferInstanceAs (Decidable (∀ _ _, _))

/-- The rotation (`s = 1`) or reflection (`s = -1`) of the six corners that sends `i` to `k`. -/
def turn (s i k : Fin 6) (hs : s * s = 1) : Equiv.Perm (Fin 6) where
  toFun m := k + s * (m - i)
  invFun m := i + s * (m - k)
  left_inv m := by revert s i k m; decide +kernel
  right_inv m := by revert s i k m; decide +kernel

theorem turn_rigid (s i k : Fin 6) (hs : s * s = 1) : Rigid (turn s i k hs) := by
  have : ∀ s i k a b : Fin 6, s * s = 1 → gap (k + s * (a - i)) (k + s * (b - i)) = gap a b := by
    decide +kernel
  exact fun a b => this s i k a b hs

/-- Drill `dev.fld.symmetry.relations.which-permutations/six-roots-in-pairs`. Of the permutations of the
six complex solutions of `X⁶ = 2`, `48` send numbers with the sum `0` to numbers with the sum `0`, and
`12` keep all distances, that is, are symmetries of the hexagon. First the description in the question:
there are six solutions, they can be numbered in such a way that each is `e^{πi/3}` times the one before,
they have the same distance from `0`, and each has exactly one partner with which it has the sum `0`.
Then the explanation: `48 = 6 · 8 = (3 · 2 · 1) · 2³`; two neighbours can go to any two neighbours, in
exactly one way, and there are `6 · 2 = 12` ordered pairs of neighbours; and each symmetry keeps the pairs
together, but not conversely. -/
theorem six_roots_in_pairs :
    (Nat.card {π : Equiv.Perm Six // KeepsPairs π} = 48 ∧
      Nat.card {π : Equiv.Perm Six // KeepsDistances π} = 12) ∧
    (∃ e : Fin 6 ≃ Six,
      (∀ i, (e (i + 1) : ℂ) = Complex.exp (Real.pi / 3 * I) * e i) ∧
      (∀ i j, ‖(e i : ℂ)‖ = ‖(e j : ℂ)‖) ∧
      (∀ i j k l : Fin 6, (j = i + 1 ∨ i = j + 1) → (l = k + 1 ∨ k = l + 1) →
        ∃! π : Equiv.Perm Six, KeepsDistances π ∧ π (e i) = e k ∧ π (e j) = e l)) ∧
    (∀ a : ℂ, a ^ 6 = 2 → (-a) ^ 6 = 2 ∧ -a ≠ a ∧ ∀ b, a + b = 0 ↔ b = -a) ∧
    (48 = 6 * 8 ∧ 6 = 3 * 2 * 1 ∧ 8 = 2 ^ 3) ∧
    Fintype.card {p : Fin 6 × Fin 6 // p.2 = p.1 + 1 ∨ p.1 = p.2 + 1} = 6 * 2 ∧
    (∀ π : Equiv.Perm Six, KeepsDistances π → KeepsPairs π) ∧
    ∃ π : Equiv.Perm Six, KeepsPairs π ∧ ¬ KeepsDistances π := by
  obtain ⟨c, hc, h6⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 6 = 2 :=
    ⟨2 ^ ((6 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have exp : Complex.exp (Real.pi / 3 * I) = ζ := by
    have : (Real.pi / 3 * I : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three, ζ]
    push_cast
    ring
  let e : Fin 6 ≃ Six :=
    (Equiv.ofInjective _ (hex_injective hc)).trans 
      (Equiv.subtypeEquivRight fun x => Set.ext_iff.1 (hex_range h6) x)
  have he (i : Fin 6) : (e i : ℂ) = hex c i := rfl
  have conj (π : Equiv.Perm (Fin 6)) (i : Fin 6) : e.permCongr π (e i) = e (π i) := by simp
  have opp (i j : Fin 6) : (e i : ℂ) + e j = 0 ↔ j = i + 3 := by
    rw [he, he, ← (hex_injective hc).eq_iff, hex_opposite, add_comm, add_eq_zero_iff_eq_neg]
  have pairs (π : Equiv.Perm (Fin 6)) : Pairs π ↔
      KeepsPairs (e.permCongr π) := by
    refine ⟨fun h a b => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      rw [conj, conj, opp, opp]
      rintro rfl
      exact h i
    · have := h (e i) (e (i + 3)) ((opp _ _).2 rfl)
      rwa [conj, conj, opp] at this
  have dist (i j k l : Fin 6) : ‖(e i : ℂ) - e j‖ = ‖(e k : ℂ) - e l‖ ↔ gap i j = gap k l := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), he, he, he, he, hex_gap, hex_gap,
      mul_left_inj' (pow_ne_zero 2 hc.ne'), Nat.cast_inj]
  have rigid (π : Equiv.Perm (Fin 6)) : Rigid π ↔
      KeepsDistances (e.permCongr π) := by
    refine ⟨fun h a b => ?_, fun h i j => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      rw [conj, conj, dist]
      exact h i j
    · have := h (e i) (e j)
      rwa [conj, conj, dist] at this
  refine ⟨⟨?_, ?_⟩, ⟨e, fun i => ?_, fun i j => ?_, fun i j k l h1 h2 => ?_⟩, fun a ha =>
    ⟨by rw [← ha]; ring, fun h => ?_, fun b => ?_⟩, by norm_num, by decide, fun π h => ?_, ?_⟩
  · rw [← Nat.card_congr (e.permCongr.subtypeEquiv pairs), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [← Nat.card_congr (e.permCongr.subtypeEquiv rigid), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [he, he, hex_next, exp]
  · have n (i : Fin 6) : ‖ζ‖ * ‖(e i : ℂ)‖ = ‖(e i : ℂ)‖ := by
      have : ‖ζ‖ = 1 := by rw [← exp]; exact_mod_cast Complex.norm_exp_ofReal_mul_I (Real.pi / 3)
      rw [this, one_mul]
    have all (i : Fin 6) : ‖(e i : ℂ)‖ = ‖(e 0 : ℂ)‖ := by
      have s (i : Fin 6) : ‖(e (i + 1) : ℂ)‖ = ‖(e i : ℂ)‖ := by
        rw [he, hex_next, norm_mul, ← he, n]
      have h1 := s 0
      have h2 := (s 1).trans h1
      have h3 := (s 2).trans h2
      have h4 := (s 3).trans h3
      have h5 := (s 4).trans h4
      fin_cases i
      exacts [rfl, h1, h2, h3, h4, h5]
    rw [all i, all j]
  · have key : ∀ i j k l : Fin 6, (j = i + 1 ∨ i = j + 1) → (l = k + 1 ∨ k = l + 1) →
        ∃ π : Equiv.Perm (Fin 6), Rigid π ∧ π i = k ∧ π j = l := by
      intro i j k l h1 h2
      have hs : ((l - k) * (j - i)) * ((l - k) * (j - i)) = 1 := by
        revert i j k l
        decide +kernel
      refine ⟨turn _ i k hs, turn_rigid _ i k hs, by simp [turn], ?_⟩
      change k + (l - k) * (j - i) * (j - i) = l
      revert i j k l
      decide +kernel
    have uniq : ∀ i j a b : Fin 6, (j = i + 1 ∨ i = j + 1) → gap a i = gap b i →
        gap a j = gap b j → a = b := by decide +kernel
    obtain ⟨π, hπ, rfl, rfl⟩ := key i j k l h1 h2
    refine ⟨e.permCongr π, ⟨(rigid π).1 hπ, conj _ _, conj _ _⟩, fun ρ hρ => ?_⟩
    obtain ⟨π', rfl⟩ := e.permCongr.surjective ρ
    obtain ⟨h, h3, h4⟩ := hρ
    have h := (rigid π').2 h
    rw [conj, e.apply_eq_iff_eq] at h3 h4
    congr 1
    refine Equiv.ext fun m => uniq _ _ _ _ h2 ?_ ?_
    · rw [hπ, ← h3, h]
    · rw [hπ, ← h4, h]
  · have a0 : a = 0 := by linear_combination -h / 2
    rw [a0] at ha
    norm_num at ha
  · rw [add_comm, add_eq_zero_iff_eq_neg]
  · obtain ⟨π, rfl⟩ := e.permCongr.surjective π
    have : ∀ i j : Fin 6, gap i j = 4 → j = i + 3 := by decide
    refine (pairs π).1 fun i => this _ _ ?_
    rw [(rigid π).2 h]
    revert i
    decide
  · have : ∃ π, Pairs π ∧ ¬ Rigid π := ⟨Equiv.swap 0 3, by decide, by decide⟩
    obtain ⟨π, h1, h2⟩ := this
    exact ⟨e.permCongr π, (pairs π).1 h1, fun h => h2 ((rigid π).2 h)⟩

/-! ### Which roots can be exchanged? -/

/-- The orbits of the group of the splitting field of `f` on the roots of `f`. -/
def Orbits (f : ℚ[X]) : Set (Set (Spl f)) :=
  {S | ∃ a ∈ f.rootSet (Spl f), S = {b | ∃ σ : Spl f ≃ₐ[ℚ] Spl f, σ a = b}}

/-- If `f` is the product of `n` different monic irreducible polynomials, there are `n` orbits: the
sets of the roots of the factors. -/
theorem card_orbits {n : ℕ} {f : ℚ[X]} (p : Fin n → ℚ[X]) (hf : f = ∏ i, p i)
    (irr : ∀ i, Irreducible (p i)) (mon : ∀ i, (p i).Monic) (inj : Function.Injective p) :
    Orbits f = Set.range (fun i => (p i).rootSet (Spl f)) ∧ (Orbits f).ncard = n := by
  have f0 : f ≠ 0 := hf ▸ Finset.prod_ne_zero_iff.2 fun i _ => (irr i).ne_zero
  have e : Orbits f = Set.range (fun i => (p i).rootSet (Spl f)) := by
    have h := Roots.orbits f0 (spl f)
    have h' : Orbits f = Set.range fun a : f.rootSet (Spl f) =>
        Set.range fun σ : Spl f ≃ₐ[ℚ] Spl f => σ a := by
      ext S
      exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h.symm⟩, fun ⟨a, h⟩ => ⟨a, a.2, h.symm⟩⟩
    rw [h', h]
    ext S
    constructor
    · rintro ⟨m, hm, hd, rfl⟩
      rw [hf] at hd
      obtain ⟨i, -, hi⟩ := hm.prime.exists_mem_finset_dvd hd
      refine ⟨i, ?_⟩
      have as := hm.associated_of_dvd (irr i) hi
      ext x
      change x ∈ (p i).rootSet _ ↔ _
      rw [mem_rootSet_of_ne (irr i).ne_zero, mem_rootSet_of_ne hm.ne_zero]
      exact ⟨fun h => aeval_eq_zero_of_dvd_aeval_eq_zero as.symm.dvd h,
        fun h => aeval_eq_zero_of_dvd_aeval_eq_zero as.dvd h⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, irr i, hf ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i), rfl⟩
  refine ⟨e, ?_⟩
  have inj' : Function.Injective (fun i => (p i).rootSet (Spl f)) := by
    intro i j h
    have h : (p i).rootSet (Spl f) = (p j).rootSet (Spl f) := h
    obtain ⟨a, -, ha⟩ := Roots.factor_root f0 (spl f) (irr i)
      (hf ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i))
    have hb : aeval a (p j) = 0 :=
      (mem_rootSet.1 (h ▸ mem_rootSet.2 ⟨(irr i).ne_zero, ha⟩)).2
    exact inj ((minpoly.eq_of_irreducible_of_monic (irr i) ha (mon i)).trans
      (minpoly.eq_of_irreducible_of_monic (irr j) hb (mon j)).symm)
  rw [e]
  exact (Nat.card_range_of_injective inj').trans (by simp)

theorem irr_square {d : ℚ} (hd : ¬ IsSquare d) : Irreducible (X ^ 2 - C d : ℚ[X]) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => hd ⟨b, by rw [← hb, sq]⟩

theorem not_square {n : ℤ} (h : ¬ IsSquare n) : ¬ IsSquare (n : ℚ) :=
  fun h' => h (Rat.isSquare_intCast_iff.1 h')

/-- Drill `dev.fld.symmetry.relations.which-permutations/number-of-orbits`. The numbers of orbits are
`3`, `2` and `1`. Then the explanation: the factorisations, the irreducible factors, that `2` and `-2` are
not squares of rational numbers, that `X³ - 5` has no rational root and the degree `3`, and that the orbits
are the sets of the roots of the irreducible factors. -/
theorem number_of_orbits :
    ((Orbits (X ^ 4 - 1)).ncard = 3 ∧ (Orbits (X ^ 4 - 4)).ncard = 2 ∧
      (Orbits (X ^ 3 - 5)).ncard = 1) ∧
    ((X ^ 4 - 1 : ℚ[X]) = (X - 1) * (X + 1) * (X ^ 2 + 1) ∧ Irreducible (X - 1 : ℚ[X]) ∧
      Irreducible (X + 1 : ℚ[X]) ∧ Irreducible (X ^ 2 + 1 : ℚ[X])) ∧
    ((X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) ∧ Irreducible (X ^ 2 - 2 : ℚ[X]) ∧
      Irreducible (X ^ 2 + 2 : ℚ[X]) ∧ ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-2 : ℚ)) ∧
    (Irreducible (X ^ 3 - 5 : ℚ[X]) ∧ (∀ q : ℚ, q ^ 3 - 5 ≠ 0) ∧
      (X ^ 3 - 5 : ℚ[X]).natDegree = 3) ∧
    Orbits (X ^ 4 - 1) = {(X - 1 : ℚ[X]).rootSet _, (X + 1 : ℚ[X]).rootSet _,
      (X ^ 2 + 1 : ℚ[X]).rootSet _} ∧
    Orbits (X ^ 4 - 4) = {(X ^ 2 - 2 : ℚ[X]).rootSet _, (X ^ 2 + 2 : ℚ[X]).rootSet _} ∧
    Orbits (X ^ 3 - 5) = {(X ^ 3 - 5 : ℚ[X]).rootSet _} := by
  have n2 : ¬ IsSquare (2 : ℚ) := by exact_mod_cast not_square (n := 2) (by decide +kernel)
  have m2 : ¬ IsSquare (-2 : ℚ) := by exact_mod_cast not_square (n := -2) (by decide +kernel)
  have i1 : Irreducible (X - 1 : ℚ[X]) := by simpa using irreducible_X_sub_C (1 : ℚ)
  have i2 : Irreducible (X + 1 : ℚ[X]) := by simpa using irreducible_X_sub_C (-1 : ℚ)
  have i3 : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    simpa using irr_square NoPreferredRoot.ns_neg_one
  have i4 : Irreducible (X ^ 2 - 2 : ℚ[X]) := irr_square n2
  have i5 : Irreducible (X ^ 2 + 2 : ℚ[X]) := by
    have := irr_square m2
    rwa [C_neg, sub_neg_eq_add] at this
  have i6 : Irreducible (X ^ 3 - 5 : ℚ[X]) := by
    exact W7Extensions.FalseFinite.irreducible_X_pow_sub (p := 5) (n := 3) (by norm_num)
      (by norm_num)
  have e1 : (X ^ 4 - 1 : ℚ[X]) = (X - 1) * (X + 1) * (X ^ 2 + 1) := by ring
  have e2 : (X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) := by ring
  have d6 : (X ^ 3 - 5 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C (a := (5 : ℚ))
  have o1 := card_orbits (f := X ^ 4 - 1) ![X - 1, X + 1, X ^ 2 + 1]
    (by simp [Fin.prod_univ_three, e1])
    (by intro i; fin_cases i; exacts [i1, i2, i3])
    (by intro i; fin_cases i; exacts [monic_X_sub_C 1, monic_X_add_C 1, by simp; monicity!])
    (by
      intro i j h
      have h := congrArg (eval 2) h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at h))
  have o2 := card_orbits (f := X ^ 4 - 4) ![X ^ 2 - 2, X ^ 2 + 2]
    (by simp [Fin.prod_univ_two, e2])
    (by intro i; fin_cases i; exacts [i4, i5])
    (by intro i; fin_cases i; exacts [monic_X_pow_sub_C (2 : ℚ) two_ne_zero,
          monic_X_pow_add_C (2 : ℚ) two_ne_zero])
    (by
      intro i j h
      have h := congrArg (eval 0) h
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at h))
  have o3 := card_orbits (f := X ^ 3 - 5) ![X ^ 3 - 5] (by simp)
    (by intro i; fin_cases i; exact i6)
    (by intro i; fin_cases i; exact monic_X_pow_sub_C (5 : ℚ) three_ne_zero)
    (Function.injective_of_subsingleton _)
  refine ⟨⟨o1.2, o2.2, o3.2⟩, ⟨e1, i1, i2, i3⟩, ⟨e2, i4, i5, n2, m2⟩, ⟨i6, fun q hq => ?_, d6⟩, ?_, ?_, ?_⟩
  · have := degree_eq_one_of_irreducible_of_root i6 (x := q) (by simpa using hq)
    rw [degree_eq_natDegree i6.ne_zero, d6] at this
    norm_num at this
  · rw [o1.1]
    ext S
    simp [Fin.exists_fin_succ, eq_comm]
  · rw [o2.1]
    ext S
    simp [Fin.exists_fin_succ, eq_comm]
  · rw [o3.1]
    ext S
    simp

/-- There is a positive number `c` with `c⁴ = 2`. -/
theorem exists_c : ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 :=
  ⟨2 ^ ((4 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩

/-- The four complex roots of `X⁴ - 2` generate the field `ℚ(c, i)`. -/
theorem generated {c : ℝ} (hpos : 0 < c) (hc : c ^ 4 = 2) : adjoin ℚ {z : ℂ | z ^ 4 = 2} = L c := by
  rw [← (inside (f := FourthRoot.quartic) (L c)).1 (FourthRoot.splitting hpos hc)]
  congr 1
  ext z
  exact FourthRoot.mem_roots.symm

/-- An automorphism that fixes `s` fixes all elements of `ℚ(s)`. -/
theorem fixes {F : IntermediateField ℚ ℂ} (σ : F ≃ₐ[ℚ] F) {s : F} (hs : σ s = s) {x : F}
    (hx : (x : ℂ) ∈ ℚ⟮(s : ℂ)⟯) : σ x = x := by
  have h : ℚ⟮(s : ℂ)⟯ ≤ IntermediateField.lift (Roots.fixed σ) :=
    adjoin_simple_le_iff.2 ((mem_lift s).2 hs)
  exact (mem_lift x).1 (h hx)

/-- There is an automorphism of `ℚ(c, i)` over `K` that sends `c` to `-c`. -/
def Turns (c : ℝ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ σ : L c ≃ₐ[ℚ] L c, (∀ x : L c, (x : ℂ) ∈ K → σ x = x) ∧ σ (cL c) = -cL c

/-- Drill `dev.fld.symmetry.relations.which-permutations/where-can-the-root-go`, for the positive `c` with
`c⁴ = 2`; there is one. The four roots of `X⁴ - 2` generate `ℚ(c, i)`, and all four fields `K` lie in it.
Over the first three fields there is an automorphism with `c ↦ -c`, over the last one there is none. Then
the explanation: `X⁴ - 2` is irreducible over `ℚ` and over `ℚ(i)`, and `ℚ(c, i)` is `ℚ(i)(c)` and has the
degree `4` over `ℚ(i)`; over `ℚ(√2)` it is `(X² - √2)(X² + √2)`, the first factor is
irreducible, and its roots are `±c`; and an automorphism over `ℚ(c)` fixes `c`. -/
theorem where_can_the_root_go :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      (Turns c ⊥ ∧ Turns c ℚ⟮I⟯ ∧ Turns c ℚ⟮s2⟯ ∧ ¬ Turns c ℚ⟮(c : ℂ)⟯) ∧
      (adjoin ℚ {z : ℂ | z ^ 4 = 2} = L c ∧ ℚ⟮I⟯ ≤ L c ∧ ℚ⟮s2⟯ ≤ L c ∧ ℚ⟮(c : ℂ)⟯ ≤ L c) ∧
      (ℚ⟮I⟯⟮(c : ℂ)⟯.restrictScalars ℚ = L c ∧ finrank ℚ⟮I⟯ ℚ⟮I⟯⟮(c : ℂ)⟯ = 4) ∧
      (∀ z : ℂ, z ^ 2 - s2 = 0 ↔ z = c ∨ z = -c) ∧
      ∀ σ : L c ≃ₐ[ℚ] L c, (∀ x : L c, (x : ℂ) ∈ ℚ⟮(c : ℂ)⟯ → σ x = x) → σ (cL c) = cL c) ∧
    (∃ c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧
    Irreducible (X ^ 4 - 2 : ℚ[X]) ∧ Irreducible (X ^ 4 - 2 : ℚ⟮I⟯[X]) ∧
    (X ^ 4 - 2 : ℚ⟮s2⟯[X]) =
      (X ^ 2 - C NoPreferredRoot.r2) * (X ^ 2 + C NoPreferredRoot.r2) ∧
    Irreducible (X ^ 2 - C NoPreferredRoot.r2 : ℚ⟮s2⟯[X]) := by
  have deg {c : ℝ} (hc : c ^ 4 = 2) : ℚ⟮I⟯⟮(c : ℂ)⟯.restrictScalars ℚ = L c ∧
      finrank ℚ⟮I⟯ ℚ⟮I⟯⟮(c : ℂ)⟯ = 4 := by
    have e : ℚ⟮I⟯⟮(c : ℂ)⟯.restrictScalars ℚ = L c := by
      rw [NoPreferredRoot.pair, Set.pair_comm]
    refine ⟨e, ?_⟩
    have h2 : finrank ℚ ℚ⟮I⟯ = 2 :=
      (OneRoot.square NoPreferredRoot.ns_neg_one (s := I) (by simp)).2.2
    have h8 : finrank ℚ ℚ⟮I⟯⟮(c : ℂ)⟯ = 8 := by
      have h : finrank ℚ (L c) = 8 := FourthRoot.closure_degree hc
      rw [← e] at h
      exact h
    have h := finrank_mul_finrank ℚ ℚ⟮I⟯ ℚ⟮I⟯⟮(c : ℂ)⟯
    rw [h2, h8] at h
    omega
  refine ⟨fun c hpos hc => ?_, exists_c, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ρ, ⟨⟨h1, h2⟩, -⟩, -⟩ := Square.quarter_turn hpos hc
    have mc : (c : ℂ) ∈ L c := (cL c).2
    have mI : I ∈ L c := (iL c).2
    have es : s2 = (c : ℂ) ^ 2 := FourthRoot.s_eq hpos hc
    have a1 : (ρ * ρ) (cL c) = -cL c := by
      change ρ (ρ (cL c)) = _
      rw [h1, map_mul, h2, h1]
      linear_combination cL c * iL_sq c
    have a2 : (ρ * ρ) (iL c) = iL c := by
      change ρ (ρ (iL c)) = _
      rw [h2, h2]
    have a3 : (ρ * ρ) (cL c ^ 2) = cL c ^ 2 := by rw [map_pow, a1, neg_sq]
    have fixc (σ : L c ≃ₐ[ℚ] L c) (h : ∀ x : L c, (x : ℂ) ∈ ℚ⟮(c : ℂ)⟯ → σ x = x) :
        σ (cL c) = cL c := h _ (mem_adjoin_simple_self ℚ (c : ℂ))
    refine ⟨⟨⟨ρ * ρ, fun x hx => fixes _ a2 ((bot_le : _ ≤ ℚ⟮I⟯) hx), a1⟩,
      ⟨ρ * ρ, fun x hx => fixes _ a2 hx, a1⟩,
      ⟨ρ * ρ, fun x hx => fixes _ a3 (by rw [es] at hx; exact hx), a1⟩, ?_⟩,
      ⟨generated hpos hc, adjoin_simple_le_iff.2 mI, adjoin_simple_le_iff.2 (es ▸ pow_mem mc 2),
        adjoin_simple_le_iff.2 mc⟩, deg hc, fun z => ?_, fixc⟩
    · rintro ⟨σ, h, h'⟩
      have h0 : cL c = -cL c := (fixc σ h).symm.trans h'
      exact Square.cL_ne hpos (by linear_combination h0 / 2)
    · rw [sub_eq_zero, es, sq_eq_sq_iff_eq_or_eq_neg]
  · exact FourthRoot.quartic_irreducible
  · obtain ⟨c, hpos, hc⟩ := exists_c
    have hm : (X ^ 4 - 2 : ℚ⟮I⟯[X]).Monic := monic_X_pow_sub_C (2 : ℚ⟮I⟯) four_ne_zero
    have h0 : aeval (c : ℂ) (X ^ 4 - 2 : ℚ⟮I⟯[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, map_ofNat, FourthRoot.c_root hc, sub_self]
    have int : IsIntegral ℚ⟮I⟯ (c : ℂ) := ⟨_, hm, h0⟩
    have d : (minpoly ℚ⟮I⟯ (c : ℂ)).natDegree = 4 := by rw [← adjoin.finrank int, (deg hc).2]
    have d' : (X ^ 4 - 2 : ℚ⟮I⟯[X]).natDegree = 4 := natDegree_X_pow_sub_C (a := (2 : ℚ⟮I⟯))
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) hm (minpoly.dvd _ _ h0)
      (by rw [d, d'])]
    exact minpoly.irreducible int
  · have h : (NoPreferredRoot.r2) ^ 2 = 2 := Subtype.ext s2_sq
    have h' : (C NoPreferredRoot.r2 : ℚ⟮s2⟯[X]) ^ 2 = 2 := by rw [← C_pow, h]; rfl
    linear_combination h'
  · rw [← NoPreferredRoot.min_fourth.2]
    exact minpoly.irreducible NoPreferredRoot.min_fourth.1.isIntegral

/-! ### The turning square -/

/-- The roots of `X⁴ - 2` in `ℚ(c, i)`. -/
theorem roots_L {c : ℝ} (hc : c ^ 4 = 2) (r : L c) :
    r ^ 4 = 2 ↔ r = cL c ∨ r = iL c * cL c ∨ r = -cL c ∨ r = -(iL c * cL c) := by
  have h : r ∈ Set.range (corner c) ↔ r ^ 4 = 2 := by
    rw [Square.corner_range hc, mem_rootSet, and_iff_right FourthRoot.quartic_irreducible.ne_zero]
    simp [FourthRoot.quartic, sub_eq_zero]
  rw [← h]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [corner]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- Drill `dev.fld.symmetry.relations.which-permutations/turn-the-numbers`. For the positive `c` with
`c⁴ = 2`, and there is one, exactly one automorphism `σ` of `ℚ(c, i)` has `σ(c) = ic` and `σ(i) = i`. It
sends `c³ + c² + i` to `-ic³ - c² + i`, and this is none of the two other numbers. Then the steps of the
explanation. -/
theorem turn_the_numbers :
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      (∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c ∧ σ (iL c) = iL c) ∧
      ∀ σ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c → σ (iL c) = iL c →
        (σ (cL c ^ 3 + cL c ^ 2 + iL c) ≠ iL c * cL c ^ 3 + iL c * cL c ^ 2 - 1 ∧
          σ (cL c ^ 3 + cL c ^ 2 + iL c) = -(iL c * cL c ^ 3) - cL c ^ 2 + iL c ∧
          σ (cL c ^ 3 + cL c ^ 2 + iL c) ≠ -(iL c * cL c ^ 3) - cL c ^ 2 - iL c) ∧
        (σ (cL c ^ 3) = (iL c * cL c) ^ 3 ∧ (iL c * cL c) ^ 3 = -(iL c * cL c ^ 3)) ∧
        σ (cL c ^ 2) = (iL c * cL c) ^ 2 ∧ (iL c * cL c) ^ 2 = -cL c ^ 2) ∧
    ∃ c : ℝ, 0 < c ∧ c ^ 4 = 2 := by
  refine ⟨fun c hpos hc => ⟨?_, fun σ h1 h2 => ?_⟩, exists_c⟩
  · obtain ⟨ρ, ⟨h, -⟩, -⟩ := Square.quarter_turn hpos hc
    exact ⟨ρ, h, fun τ hτ => Square.determined (hτ.1.trans h.1.symm) (hτ.2.trans h.2.symm)⟩
  · have hi := iL_sq c
    have e3 : (iL c * cL c) ^ 3 = -(iL c * cL c ^ 3) := by
      linear_combination iL c * cL c ^ 3 * hi
    have e2 : (iL c * cL c) ^ 2 = -cL c ^ 2 := by linear_combination cL c ^ 2 * hi
    have e : σ (cL c ^ 3 + cL c ^ 2 + iL c) = -(iL c * cL c ^ 3) - cL c ^ 2 + iL c := by
      rw [map_add, map_add, map_pow, map_pow, h1, h2, e3, e2]
      ring
    refine ⟨⟨fun h => ?_, e, fun h => ?_⟩, ⟨by rw [map_pow, h1], e3⟩, by rw [map_pow, h1], e2⟩
    · -- the real parts are `-c²` and `-1`
      rw [e] at h
      have h : -(I * (c : ℂ) ^ 3) - (c : ℂ) ^ 2 + I = I * (c : ℂ) ^ 3 + I * (c : ℂ) ^ 2 - 1 :=
        congrArg Subtype.val h
      have h := congrArg Complex.re h
      simp [← Complex.ofReal_pow] at h
      rcases h with rfl | rfl <;> norm_num at hc
    · rw [e] at h
      have i0 : iL c = 0 := by linear_combination h / 2
      rw [i0] at hi
      norm_num at hi

/-- Drill `dev.fld.symmetry.relations.which-permutations/turn-the-plane-fault`, for the positive `c` with
`c⁴ = 2` and the automorphism `σ` of `ℚ(c, i)` with `σ(c) = ic` and `σ(i) = i`. The first line is true: the
roots of `X⁴ - 2` are the four numbers, and `σ(r) = ir` for each of them. The second line is true: the
roots generate `ℚ(c, i)`. The third line does not follow, for the claim is false. Then the explanation: for
two roots `r`, `r'` one has `σ(r + r') = i(r + r')` and `σ(rr') = i²rr' = -rr'`, which is never `irr'`; the
rule holds for all sums of roots with rational coefficients; and `σ(1) = 1 ≠ i`. -/
theorem turn_the_plane_fault (c : ℝ) (hpos : 0 < c) (hc : c ^ 4 = 2) (σ : L c ≃ₐ[ℚ] L c)
    (h1 : σ (cL c) = iL c * cL c) (h2 : σ (iL c) = iL c) :
    ((∀ r : L c, r ^ 4 = 2 ↔ r = cL c ∨ r = iL c * cL c ∨ r = -cL c ∨ r = -(iL c * cL c)) ∧
      ∀ r : L c, r ^ 4 = 2 → σ r = iL c * r) ∧
    (adjoin ℚ {z : ℂ | z ^ 4 = 2} = L c ∧ adjoin ℚ {r : L c | r ^ 4 = 2} = ⊤) ∧
    (¬ ∀ z : L c, σ z = iL c * z) ∧
    (∀ r r' : L c, r ^ 4 = 2 → r' ^ 4 = 2 → σ (r + r') = iL c * (r + r') ∧
      σ (r * r') = iL c ^ 2 * (r * r') ∧ iL c ^ 2 * (r * r') = -(r * r') ∧
      σ (r * r') ≠ iL c * (r * r')) ∧
    (∀ z ∈ Submodule.span ℚ {r : L c | r ^ 4 = 2}, σ z = iL c * z) ∧ σ 1 = 1 ∧ iL c * 1 ≠ 1 := by
  have hi := iL_sq c
  have turn (r : L c) (hr : r ^ 4 = 2) : σ r = iL c * r := by
    rcases (roots_L hc r).1 hr with rfl | rfl | rfl | rfl <;> simp only [map_neg, map_mul, h1, h2]
    all_goals ring
  have i1 : iL c ≠ 1 := fun h => by
    rw [h] at hi
    norm_num at hi
  have im1 : iL c ≠ -1 := fun h => by
    rw [h] at hi
    norm_num at hi
  have ne0 (r : L c) (hr : r ^ 4 = 2) : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  have one : iL c * 1 ≠ 1 := by rwa [mul_one]
  refine ⟨⟨roots_L hc, turn⟩, ⟨generated hpos hc, ?_⟩, fun h => one ((h 1).symm.trans (map_one σ)),
    fun r r' hr hr' => ?_, fun z hz => ?_, map_one σ, one⟩
  · have := (isSplittingField_iff_intermediateField.1 (FourthRoot.splitting hpos hc)).2
    rw [← this]
    congr 1
    ext r
    rw [mem_rootSet, and_iff_right FourthRoot.quartic_irreducible.ne_zero]
    simp [FourthRoot.quartic, sub_eq_zero]
  · have e : σ (r * r') = iL c ^ 2 * (r * r') := by
      rw [map_mul, turn r hr, turn r' hr']
      ring
    refine ⟨by rw [map_add, turn r hr, turn r' hr']; ring, e, by rw [hi]; ring, fun h => ?_⟩
    rw [e, hi] at h
    exact im1 (mul_right_cancel₀ (mul_ne_zero (ne0 r hr) (ne0 r' hr')) h).symm
  · induction hz using Submodule.span_induction with
    | mem r hr => exact turn r hr
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, mul_add]
    | smul q x _ hx => rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hx]; ring

/-- Drill `dev.fld.symmetry.relations.which-permutations/turn-and-reflect`. For the positive `c` with
`c⁴ = 2` there are exactly one `σ` and one `τ` as described. `στ`, first `τ`, sends `c` to `ic`, and `τσ`,
first `σ`, sends it to `-ic`; these numbers are different, so the two other options are wrong. Then the
explanation: the steps, that the two products are different, and that among the symmetries of a square
(the permutations of the corners `0, 1, 2, 3` that keep opposite corners opposite) there are also two that
do not commute. -/
theorem turn_and_reflect (c : ℝ) (hpos : 0 < c) (hc : c ^ 4 = 2) :
    ((∃! σ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c ∧ σ (iL c) = iL c) ∧
      ∃! τ : L c ≃ₐ[ℚ] L c, τ (cL c) = cL c ∧ τ (iL c) = -iL c) ∧
    (∀ σ τ : L c ≃ₐ[ℚ] L c, σ (cL c) = iL c * cL c → σ (iL c) = iL c → τ (cL c) = cL c →
      τ (iL c) = -iL c →
      (σ (τ (cL c)) = iL c * cL c ∧ τ (σ (cL c)) = -(iL c * cL c)) ∧
      (σ (τ (cL c)) = σ (cL c) ∧ τ (σ (cL c)) = τ (iL c * cL c)) ∧ σ * τ ≠ τ * σ) ∧
    iL c * cL c ≠ -(iL c * cL c) ∧
    ∃ π ρ : Equiv.Perm (Fin 4), Square.IsSymmetry π ∧ Square.IsSymmetry ρ ∧ π * ρ ≠ ρ * π := by
  obtain ⟨ρ, ⟨h, -⟩, -⟩ := Square.quarter_turn hpos hc
  obtain ⟨s, ⟨h', -⟩, -⟩ := Square.reflection hpos hc
  refine ⟨⟨⟨ρ, h, fun τ hτ => Square.determined (hτ.1.trans h.1.symm) (hτ.2.trans h.2.symm)⟩,
    ⟨s, h', fun τ hτ => Square.determined (hτ.1.trans h'.1.symm) (hτ.2.trans h'.2.symm)⟩⟩,
    fun σ τ h1 _ h3 h4 => ?_, fun h0 => ?_, Equiv.addRight 1, Equiv.neg _, by decide, by decide,
    by decide⟩
  · obtain ⟨a, b, e⟩ := Square.two_orders hpos h1 h3 h4
    exact ⟨⟨a, b⟩, ⟨by rw [h3], by rw [h1]⟩, e⟩
  · have hi : iL c ≠ 0 := fun h => by simpa [h] using iL_sq c
    exact mul_ne_zero hi (Square.cL_ne hpos) (by linear_combination h0 / 2)

/-! ### How many are allowed? -/

/-- The permutations of the roots of `f` that come from automorphisms of the splitting field. -/
def Realised (f : ℚ[X]) : Set (Equiv.Perm (f.rootSet (Spl f))) :=
  {π | ∃ σ : Spl f ≃ₐ[ℚ] Spl f, ∀ a : f.rootSet (Spl f), σ a = π a}

/-- They are as many as the automorphisms, and as many as the degree of the splitting field. -/
theorem card_realised (f : ℚ[X]) : (Realised f).ncard = finrank ℚ (Spl f) := by
  have e : Realised f = Set.range (Roots.action (L := Spl f) f) := by
    ext π
    exact ⟨fun ⟨σ, h⟩ => ⟨σ, Equiv.ext fun a => Subtype.ext (h a)⟩, by
      rintro ⟨σ, rfl⟩
      exact ⟨σ, fun a => rfl⟩⟩
  rw [e, ← (card_aut f).2]
  exact Nat.card_range_of_injective (Roots.faithful (spl f))

theorem unity_monic : (X ^ 4 + 1 : ℚ[X]).Monic := monic_X_pow_add_C (1 : ℚ) four_ne_zero

theorem unity_degree : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := natDegree_X_pow_add_C (r := (1 : ℚ))

/-- `X⁴ + 1` is the eighth cyclotomic polynomial. -/
theorem unity_irreducible : Irreducible (X ^ 4 + 1 : ℚ[X]) := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 2) (n := 2) Nat.prime_two
  have e : cyclotomic (2 ^ (2 + 1)) ℚ = X ^ 4 + 1 := by
    rw [h, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  exact e ▸ cyclotomic.irreducible_rat (by norm_num)

/-- With one root `z` the others are `z³`, `z⁵`, `z⁷`. -/
theorem unity_roots {E : Type*} [Field E] {z : E} (hz : z ^ 4 + 1 = 0) (w : E) :
    w ^ 4 + 1 = 0 ↔ w = z ∨ w = z ^ 3 ∨ w = z ^ 5 ∨ w = z ^ 7 := by
  constructor
  · intro hw
    have e : (w - z) * ((w - z ^ 3) * ((w - z ^ 5) * (w - z ^ 7))) = 0 := by
      have e1 : (w - z) * (w - z ^ 5) = w ^ 2 - z ^ 2 := by linear_combination (z ^ 2 - w * z) * hz
      have e2 : (w - z ^ 3) * (w - z ^ 7) = w ^ 2 + z ^ 2 := by
        linear_combination (z ^ 6 - w * z ^ 3 - z ^ 2) * hz
      linear_combination (w - z ^ 3) * (w - z ^ 7) * e1 + (w ^ 2 - z ^ 2) * e2 + hw - hz
    rcases mul_eq_zero.1 e with e | e
    · exact .inl (sub_eq_zero.1 e)
    rcases mul_eq_zero.1 e with e | e
    · exact .inr (.inl (sub_eq_zero.1 e))
    rcases mul_eq_zero.1 e with e | e
    · exact .inr (.inr (.inl (sub_eq_zero.1 e)))
    · exact .inr (.inr (.inr (sub_eq_zero.1 e)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hz
    · linear_combination (z ^ 8 - z ^ 4 + 1) * hz
    · linear_combination (z ^ 16 - z ^ 12 + z ^ 8 - z ^ 4 + 1) * hz
    · linear_combination (z ^ 24 - z ^ 20 + z ^ 16 - z ^ 12 + z ^ 8 - z ^ 4 + 1) * hz

theorem unity_mem {E : Type*} [Field E] [Algebra ℚ E] {z : E} :
    z ∈ (X ^ 4 + 1 : ℚ[X]).rootSet E ↔ z ^ 4 + 1 = 0 := by
  rw [mem_rootSet_of_ne unity_irreducible.ne_zero]
  simp

/-- The splitting field of `X⁴ + 1` is generated by one root, so it has the degree `4`. -/
theorem unity_finrank : finrank ℚ (Spl (X ^ 4 + 1)) = 4 := by
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits ((X ^ 4 + 1 : ℚ[X]).map (algebraMap ℚ ℂ))).exists_eval_eq_zero
    (by rw [degree_map, degree_eq_natDegree unity_irreducible.ne_zero, unity_degree]; norm_num)
  rw [eval_map_algebraMap] at hz
  have hz' : z ^ 4 + 1 = 0 := by simpa using hz
  have e : Spl (X ^ 4 + 1) = ℚ⟮z⟯ := by
    refine le_antisymm (adjoin_le_iff.2 fun w hw => ?_) (adjoin_simple_le_iff.2
      (subset_adjoin ℚ _ (unity_mem.2 hz')))
    have mz := mem_adjoin_simple_self ℚ z
    rcases (unity_roots hz' w).1 (unity_mem.1 hw) with rfl | rfl | rfl | rfl
    exacts [mz, pow_mem mz 3, pow_mem mz 5, pow_mem mz 7]
  rw [e, adjoin.finrank ⟨_, unity_monic, hz⟩,
    ← minpoly.eq_of_irreducible_of_monic unity_irreducible hz unity_monic, unity_degree]

/-- An automorphism is determined by the image of one root of `X⁴ + 1`. -/
theorem unity_determined {z : Spl (X ^ 4 + 1)} (hz : z ^ 4 + 1 = 0)
    {σ τ : Spl (X ^ 4 + 1) ≃ₐ[ℚ] Spl (X ^ 4 + 1)} (h : σ z = τ z) : σ = τ := by
  refine Roots.faithful (spl (X ^ 4 + 1)) (Equiv.ext fun a => Subtype.ext ?_)
  change σ a = τ a
  rcases (unity_roots hz a).1 (unity_mem.1 a.2) with e | e | e | e <;> rw [e] <;>
    simp only [map_pow, h]

/-- The splitting field of `(X² - 2)(X² - 5)` has the degree `4`. -/
theorem two_squares_finrank : Spl ((X ^ 2 - 2) * (X ^ 2 - 5)) = adjoin ℚ {s2, s5} ∧
    finrank ℚ (adjoin ℚ {s2, s5}) = 4 := by
  constructor
  · exact (inside _).1 (AllOrNone.squares_split (x := s2) (y := s5) (a := 2) (b := 5)
      (by simpa using s2_sq) (by simpa using s5_sq))
  · have ns : ¬ IsSquare (5 : ℚ⟮s2⟯) := by
      rintro ⟨z, hz⟩
      have hz : (z : ℂ) ^ 2 = 5 := (sq (z : ℂ)).trans (congrArg Subtype.val hz).symm
      have m : (z : ℂ) ∈ adjoin ℚ (insert s2 ∅) := by simp
      rcases descend s2_sq (ofNat_mem _ 2) (ofNat_mem _ 5) ⟨z, m, hz⟩ with h | h
      · exact no_rational (n := 5) (by decide +kernel) (by exact_mod_cast h)
      · obtain ⟨y, hy, e⟩ := h
        exact no_rational (n := 10) (by decide +kernel) ⟨y, hy, by rw [e]; norm_num⟩
    have h2 : finrank ℚ⟮s2⟯ ℚ⟮s2⟯⟮s5⟯ = 2 := (OneRoot.square ns (s := s5) s5_sq).2.2
    have h := finrank_mul_finrank ℚ ℚ⟮s2⟯ ℚ⟮s2⟯⟮s5⟯
    rw [NoPreferredRoot.deg2, h2] at h
    rw [← NoPreferredRoot.pair]
    exact h.symm

theorem omega_roots {E : Type*} [Field E] {w : E} (hw : w ^ 2 + w + 1 = 0) (z : E) :
    z ^ 3 - 1 = 0 ↔ z = 1 ∨ z = w ∨ z = w ^ 2 := by
  have e : z ^ 3 - 1 = (z - 1) * ((z - w) * (z - w ^ 2)) := by
    linear_combination -(z - 1) * (w - 1 - z) * hw
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

theorem cube_mem {E : Type*} [Field E] [Algebra ℚ E] {z : E} :
    z ∈ (X ^ 3 - 1 : ℚ[X]).rootSet E ↔ z ^ 3 - 1 = 0 := by
  have h : (X ^ 3 - 1 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero three_pos (1 : ℚ)
  rw [mem_rootSet_of_ne h]
  simp

theorem cube_finrank : Spl (X ^ 3 - 1) = ℚ⟮ω⟯ ∧ finrank ℚ ℚ⟮ω⟯ = 2 := by
  refine ⟨le_antisymm (adjoin_le_iff.2 fun w hw => ?_) (adjoin_simple_le_iff.2
      (subset_adjoin ℚ _ (cube_mem.2 ((omega_roots ω_eq ω).2 (by simp))))),
    (AllOrNone.omega_degree ω_eq).2.2⟩
  have m := mem_adjoin_simple_self ℚ ω
  rcases (omega_roots ω_eq w).1 (cube_mem.1 hw) with rfl | rfl | rfl
  exacts [one_mem _, m, pow_mem m 2]

/-- Drill `dev.fld.symmetry.relations.which-permutations/how-many-permutations`. The numbers of
permutations are `2`, `4` and `4`, and `X⁴ + 1` is irreducible. Then the explanation: the roots of `X³ - 1`
are `1`, `ω`, `ω²`, each automorphism fixes `1`, and one exchanges `ω` and `ω²`; for `(X² - 2)(X² - 5)`
each choice of images among the roots of the same factor belongs to exactly one automorphism; and the
roots of `X⁴ + 1` are `z, z³, z⁵, z⁷` for each root `z`, the image of `z` determines the automorphism, and
`z` can go to each root. -/
theorem how_many_permutations :
    ((Realised (X ^ 3 - 1)).ncard = 2 ∧ (Realised ((X ^ 2 - 2) * (X ^ 2 - 5))).ncard = 4 ∧
      (Realised (X ^ 4 + 1)).ncard = 4 ∧ Irreducible (X ^ 4 + 1 : ℚ[X])) ∧
    ((∀ z : ℂ, z ^ 3 - 1 = 0 ↔ z = 1 ∨ z = ω ∨ z = ω ^ 2) ∧
      (∀ σ : Spl (X ^ 3 - 1) ≃ₐ[ℚ] Spl (X ^ 3 - 1), σ 1 = 1) ∧
      ∃ (σ : Spl (X ^ 3 - 1) ≃ₐ[ℚ] Spl (X ^ 3 - 1)) (w : Spl (X ^ 3 - 1)),
        (w : ℂ) = ω ∧ σ w = w ^ 2 ∧ σ (w ^ 2) = w) ∧
    (∀ a b a' b' : Spl ((X ^ 2 - 2) * (X ^ 2 - 5)), a ^ 2 = 2 → b ^ 2 = 5 → a' ^ 2 = 2 →
      b' ^ 2 = 5 → ∃! σ : Spl ((X ^ 2 - 2) * (X ^ 2 - 5)) ≃ₐ[ℚ] Spl ((X ^ 2 - 2) * (X ^ 2 - 5)),
        σ a = a' ∧ σ b = b') ∧
    ∀ z : Spl (X ^ 4 + 1), z ^ 4 + 1 = 0 →
      (∀ w : Spl (X ^ 4 + 1), w ^ 4 + 1 = 0 ↔ w = z ∨ w = z ^ 3 ∨ w = z ^ 5 ∨ w = z ^ 7) ∧
      (∀ σ τ : Spl (X ^ 4 + 1) ≃ₐ[ℚ] Spl (X ^ 4 + 1), σ z = τ z → σ = τ) ∧
      ∀ w : Spl (X ^ 4 + 1), w ^ 4 + 1 = 0 → ∃ σ : Spl (X ^ 4 + 1) ≃ₐ[ℚ] Spl (X ^ 4 + 1),
        σ z = w := by
  refine ⟨⟨?_, ?_, ?_, unity_irreducible⟩, ⟨omega_roots ω_eq, fun σ => map_one σ, ?_⟩,
    fun a b a' b' ha hb ha' hb' => ?_, fun z hz => ⟨unity_roots hz, fun σ τ => unity_determined hz,
      fun w hw => move unity_irreducible (by simpa using hz) (by simpa using hw)⟩⟩
  · rw [card_realised, cube_finrank.1, cube_finrank.2]
  · rw [card_realised, two_squares_finrank.1, two_squares_finrank.2]
  · rw [card_realised, unity_finrank]
  · let w : Spl (X ^ 3 - 1) := ⟨ω, cube_finrank.1 ▸ mem_adjoin_simple_self ℚ ω⟩
    have hw : w ^ 2 + w + 1 = 0 := Subtype.ext ω_eq
    have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
    obtain ⟨σ, hσ⟩ := move (f := X ^ 3 - 1) NoPreferredRoot.irr3 (a := w) (b := w ^ 2)
      (by simpa using hw) (by
        simp only [map_add, map_pow, aeval_X, map_one]
        linear_combination hw + w * h3)
    exact ⟨σ, w, rfl, hσ, by rw [map_pow, hσ]; linear_combination w * h3⟩
  · let E := Spl ((X ^ 2 - 2) * (X ^ 2 - 5))
    have card : Nat.card (E ≃ₐ[ℚ] E) = 4 := by
      rw [(card_aut _).2, two_squares_finrank.1, two_squares_finrank.2]
    have : Finite (E ≃ₐ[ℚ] E) := (card_aut _).1
    have pm {x y : E} {n : E} (hx : x ^ 2 = n) (hy : y ^ 2 = n) : y = x ∨ y = -x :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans hx.symm)
    -- the images of `a` and `b` determine the automorphism
    have det (σ τ : E ≃ₐ[ℚ] E) (h1 : σ a = τ a) (h2 : σ b = τ b) : σ = τ := by
      refine Roots.faithful (spl _) (Equiv.ext fun x => Subtype.ext ?_)
      change σ x = τ x
      have hx := (mem_rootSet.1 x.2).2
      rw [map_mul, mul_eq_zero] at hx
      simp only [map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at hx
      rcases hx with hx | hx
      · rcases pm ha hx with e | e <;> rw [e] <;> simp only [map_neg, h1]
      · rcases pm hb hx with e | e <;> rw [e] <;> simp only [map_neg, h2]
    have im {x n : E} (hx : x ^ 2 = n) (hn : ∀ σ : E ≃ₐ[ℚ] E, σ n = n) (σ : E ≃ₐ[ℚ] E) :
        σ x = x ∨ σ x = -x := pm hx (by rw [← map_pow, hx, hn])
    have two (n : E) : ({x : E | x ^ 2 = n} : Set E).ncard ≤ 2 ∧ {x : E | x ^ 2 = n}.Finite := by
      by_cases h : ∃ x : E, x ^ 2 = n
      · obtain ⟨x, hx⟩ := h
        have sub : {x : E | x ^ 2 = n} ⊆ {x, -x} := fun y hy => pm hx hy
        exact ⟨(Set.ncard_le_ncard sub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp)),
          (Set.toFinite _).subset sub⟩
      · have : {x : E | x ^ 2 = n} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
        simp [this]
    have := (two 2).2.to_subtype
    have := (two 5).2.to_subtype
    let F : (E ≃ₐ[ℚ] E) → {x : E | x ^ 2 = 2} × {x : E | x ^ 2 = 5} := fun σ =>
      (⟨σ a, show σ a ^ 2 = 2 by rw [← map_pow, ha, map_ofNat]⟩,
        ⟨σ b, show σ b ^ 2 = 5 by rw [← map_pow, hb, map_ofNat]⟩)
    have inj : Function.Injective F := fun σ τ h =>
      det σ τ (congrArg (fun p => (p.1 : E)) h) (congrArg (fun p => (p.2 : E)) h)
    obtain ⟨σ, hσ⟩ := (inj.bijective_of_nat_card_le (by
      rw [card, Nat.card_prod]
      exact Nat.mul_le_mul (two 2).1 (two 5).1)).2 (⟨a', ha'⟩, ⟨b', hb'⟩)
    have h1 : σ a = a' := congrArg (fun p => (p.1 : E)) hσ
    have h2 : σ b = b' := congrArg (fun p => (p.2 : E)) hσ
    exact ⟨σ, ⟨h1, h2⟩, fun τ hτ => det τ σ (hτ.1.trans h1.symm) (hτ.2.trans h2.symm)⟩

/-- Drill `dev.fld.symmetry.relations.which-permutations/conclusions-from-irreducible`. For every
irreducible polynomial `f` over `ℚ` of degree `n ≥ 2`, some automorphism of the splitting field sends any
given root to any other, and there are at least `n` automorphisms, and finitely many. The second and the
third option fail for `X⁴ + 1`: not every permutation of its roots comes from an automorphism, and an
automorphism that fixes one root, whichever it is, fixes all. Then the explanation: `f` has `n` different
roots, they form one orbit, and automorphisms that send `r₁` to the different roots are different; and the
field generated by one root of `X⁴ + 1` contains all roots, which are powers of this one. -/
theorem conclusions_from_irreducible :
    (∀ f : ℚ[X], Irreducible f → 2 ≤ f.natDegree →
      (∀ a ∈ f.rootSet (Spl f), ∀ b ∈ f.rootSet (Spl f), ∃ σ : Spl f ≃ₐ[ℚ] Spl f, σ a = b) ∧
      (f.natDegree ≤ Nat.card (Spl f ≃ₐ[ℚ] Spl f) ∧ Finite (Spl f ≃ₐ[ℚ] Spl f)) ∧
      (f.rootSet (Spl f)).ncard = f.natDegree ∧ (Orbits f).ncard = 1 ∧
      ∀ a ∈ f.rootSet (Spl f), ∃ g : f.rootSet (Spl f) → (Spl f ≃ₐ[ℚ] Spl f),
        Function.Injective g ∧ ∀ b, g b a = b) ∧
    (Irreducible (X ^ 4 + 1 : ℚ[X]) ∧ (X ^ 4 + 1 : ℚ[X]).natDegree = 4) ∧
    (¬ ∀ π : Equiv.Perm ((X ^ 4 + 1 : ℚ[X]).rootSet (Spl (X ^ 4 + 1))),
      ∃ σ : Spl (X ^ 4 + 1) ≃ₐ[ℚ] Spl (X ^ 4 + 1),
        ∀ a : (X ^ 4 + 1 : ℚ[X]).rootSet (Spl (X ^ 4 + 1)), σ a = π a) ∧
    (∀ σ : Spl (X ^ 4 + 1) ≃ₐ[ℚ] Spl (X ^ 4 + 1), ∀ a ∈ (X ^ 4 + 1 : ℚ[X]).rootSet (Spl (X ^ 4 + 1)),
      σ a = a → ∀ b ∈ (X ^ 4 + 1 : ℚ[X]).rootSet (Spl (X ^ 4 + 1)), σ b = b) ∧
    ∀ z ∈ (X ^ 4 + 1 : ℚ[X]).rootSet ℂ, Spl (X ^ 4 + 1) = ℚ⟮z⟯ ∧
      ∀ w ∈ (X ^ 4 + 1 : ℚ[X]).rootSet ℂ, ∃ k : ℕ, w = z ^ k := by
  have count (f : ℚ[X]) (hf : Irreducible f) : (f.rootSet (Spl f)).ncard = f.natDegree := by
    have := card_rootSet_eq_natDegree (K := Spl f) hf.separable (spl f).splits
    rw [← this, ← Nat.card_eq_fintype_card]
    rfl
  refine ⟨fun f hf _ => ?_, ⟨unity_irreducible, unity_degree⟩, fun h => ?_, fun σ a ha h b _ => ?_,
    fun z hz => ?_⟩
  · have tr (a) (ha : a ∈ f.rootSet (Spl f)) (b) (hb : b ∈ f.rootSet (Spl f)) :
        ∃ σ : Spl f ≃ₐ[ℚ] Spl f, σ a = b :=
      move hf (mem_rootSet.1 ha).2 (mem_rootSet.1 hb).2
    have choice (a) (ha : a ∈ f.rootSet (Spl f)) :
        ∃ g : f.rootSet (Spl f) → (Spl f ≃ₐ[ℚ] Spl f), Function.Injective g ∧ ∀ b, g b a = b := by
      choose g hg using fun b : f.rootSet (Spl f) => tr a ha b b.2
      exact ⟨g, fun b b' h => Subtype.ext (by rw [← hg, ← hg, h]), hg⟩
    have fin := (card_aut f).1
    obtain ⟨a, ha, -⟩ := Roots.factor_root hf.ne_zero (spl f) hf dvd_rfl
    refine ⟨tr, ⟨?_, fin⟩, count f hf, Set.ncard_eq_one.2 ⟨f.rootSet (Spl f), ?_⟩, choice⟩
    · obtain ⟨g, hg, -⟩ := choice a ha
      rw [← count f hf]
      exact Nat.card_le_card_of_injective g hg
    · have orb (x) (hx : x ∈ f.rootSet (Spl f)) :
          {b | ∃ σ : Spl f ≃ₐ[ℚ] Spl f, σ x = b} = f.rootSet (Spl f) := by
        ext b
        exact ⟨by rintro ⟨σ, rfl⟩; exact Roots.maps σ hx, tr x hx b⟩
      ext S
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact orb x hx
      · rintro rfl
        exact ⟨a, ha, (orb a ha).symm⟩
  · have e : Realised (X ^ 4 + 1) = Set.univ := Set.eq_univ_of_forall h
    have h4 := card_realised (X ^ 4 + 1)
    have h5 : Nat.card ((X ^ 4 + 1 : ℚ[X]).rootSet (Spl (X ^ 4 + 1))) = 4 :=
      (count _ unity_irreducible).trans unity_degree
    rw [e, Set.ncard_univ, Nat.card_perm, h5, unity_finrank] at h4
    exact absurd h4 (by decide)
  · rw [unity_determined (unity_mem.1 ha) (σ := σ) (τ := 1) h]
    rfl
  · have hz' := unity_mem.1 hz
    have pow (w) (hw : w ∈ (X ^ 4 + 1 : ℚ[X]).rootSet ℂ) : ∃ k : ℕ, w = z ^ k := by
      rcases (unity_roots hz' w).1 (unity_mem.1 hw) with h | h | h | h
      exacts [⟨1, by rw [h, pow_one]⟩, ⟨3, h⟩, ⟨5, h⟩, ⟨7, h⟩]
    refine ⟨le_antisymm (adjoin_le_iff.2 fun w hw => ?_)
      (adjoin_simple_le_iff.2 (subset_adjoin ℚ _ hz)), pow⟩
    obtain ⟨k, rfl⟩ := pow w hw
    exact pow_mem (mem_adjoin_simple_self ℚ z) k

end

end Arche.Drills.Items.WhichPermutations
