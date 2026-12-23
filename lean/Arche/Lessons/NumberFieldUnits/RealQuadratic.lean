import Arche.Lessons.NumberFieldUnits.Dirichlet
import Arche.Lessons.NumberFieldUnits.PellFraction
import Arche.Lessons.QuadraticIdeals.Integers

/-!
Units of real quadratic fields. `K = ℚ(√d)` is the subfield `ℚ⟮√d⟯` of `ℝ`, and `val u` is the
unit `u` as a real number.
-/

open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField

namespace Arche.Lessons.NumberFieldUnits.RealQuadratic

/-! ### Step 1. One generator -/

section generator

variable {K : Type*} [Field K] (ψ : K →+* ℝ)

/-- A unit of a subfield of `ℝ` as a real number. -/
def value (u : (𝓞 K)ˣ) : ℝ := ψ ((u : 𝓞 K) : K)

lemma value_injective : Function.Injective (value ψ) :=
  ψ.injective.comp (RingOfIntegers.coe_injective.comp Units.val_injective)

lemma value_mul (u v : (𝓞 K)ˣ) : value ψ (u*v) = value ψ u*value ψ v := by simp [value]
lemma value_one : value ψ 1 = 1 := by simp [value]
lemma value_neg (u : (𝓞 K)ˣ) : value ψ (-u) = -value ψ u := by simp [value]
lemma value_ne (u : (𝓞 K)ˣ) : value ψ u ≠ 0 := by simp [value]

lemma value_inv (u : (𝓞 K)ˣ) : value ψ u⁻¹ = (value ψ u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← value_mul, inv_mul_cancel, value_one])

lemma value_zpow (u : (𝓞 K)ˣ) (k : ℤ) : value ψ (u^k) = value ψ u^k := by
  let f : (𝓞 K)ˣ →* ℝ := ⟨⟨value ψ, value_one ψ⟩, value_mul ψ⟩
  have := map_zpow₀ (MonoidWithZeroHom.id ℝ) (value ψ u) k
  let g : (𝓞 K)ˣ →* ℝˣ := f.toHomUnits
  exact (congrArg Units.val (map_zpow g u k)).trans (Units.val_zpow_eq_zpow_val _ _)

/-- `ε` generates the units up to sign. -/
def Generates (ε : (𝓞 K)ˣ) : Prop := ∀ u : (𝓞 K)ˣ, ∃ k : ℤ, u = ε^k ∨ u = -ε^k

variable [NumberField K]

include ψ in
/-- If `r₁ + r₂ = 2` and `K ⊂ ℝ`, then `μ = {1, -1}`, and Dirichlet's theorem gives one generator of
infinite order. -/
theorem oneGenerator (h : nrRealPlaces K + nrComplexPlaces K = 2) :
    ∃ ε : (𝓞 K)ˣ, Generates ε ∧ ∀ k : ℤ, ε^k = 1 → k = 0 := by
  obtain ⟨-, μ, hμ, -, -, ε, hε⟩ := Dirichlet.certificate K
  have one : nrRealPlaces K + nrComplexPlaces K - 1 = 1 := by omega
  generalize nrRealPlaces K + nrComplexPlaces K - 1 = r at *
  subst one
  have signs (u : (𝓞 K)ˣ) (hu : u ∈ μ) : u = 1 ∨ u = -1 := by
    obtain ⟨k, k0, hk⟩ := (hμ ((u : 𝓞 K) : K)).mpr ⟨u, hu, rfl⟩
    have A : |value ψ u| = 1 := (abs_pow_eq_one _ k0.ne').mp (by
      rw [value, ← map_pow, hk, map_one, abs_one])
    rcases (abs_eq zero_le_one).mp A with h | h
    · exact Or.inl (value_injective ψ (by rw [h, value_one]))
    · exact Or.inr (value_injective ψ (by rw [h, value_neg, value_one]))
  refine ⟨ε 0, fun u => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨⟨ζ, hζ⟩, k⟩, e, -⟩ := hε u
    simp only [Fin.prod_univ_one] at e
    refine ⟨k 0, ?_⟩
    rcases signs ζ hζ with rfl | rfl
    · left; rw [e, one_mul]
    · right; rw [e, neg_one_mul]
  · have := (hε 1).unique (y₁ := (1, fun _ => k)) (y₂ := (1, 0)) (by simp [hk]) (by simp)
    exact congrFun (congrArg Prod.snd this) 0

omit [NumberField K] in
/-- The units greater than `1` are `ε, ε², …`, so `ε` is the least one. -/
lemma least {ε : (𝓞 K)ˣ} (h1 : 1 < value ψ ε) (hε : Generates ε) {u : (𝓞 K)ˣ}
    (hu : 1 < value ψ u) : ∃ k : ℤ, 1 ≤ k ∧ u = ε^k ∧ value ψ ε ≤ value ψ u := by
  have p : 0 < value ψ ε := by linarith
  obtain ⟨k, h | h⟩ := hε u
  · have E : value ψ u = value ψ ε^k := by rw [h, value_zpow]
    have k1 : 1 ≤ k := by
      by_contra! H
      have : value ψ ε^k ≤ value ψ ε^(0:ℤ) := zpow_le_zpow_right₀ h1.le (by omega)
      rw [zpow_zero, ← E] at this
      linarith
    refine ⟨k, k1, h, ?_⟩
    have := zpow_le_zpow_right₀ h1.le k1
    rwa [zpow_one, ← E] at this
  · have : value ψ u = -value ψ ε^k := by rw [h, value_neg, value_zpow]
    have := zpow_pos p k
    linarith

/-- Step 1. Among `ε, -ε, ε⁻¹, -ε⁻¹` one is greater than `1`, and it is the only generator greater
than `1`. -/
theorem fundamental (h : nrRealPlaces K + nrComplexPlaces K = 2) :
    ∃! ε : (𝓞 K)ˣ, 1 < value ψ ε ∧ Generates ε := by
  obtain ⟨ε, gen, ord⟩ := oneGenerator ψ h
  have neg {δ : (𝓞 K)ˣ} (g : Generates δ) : Generates (-δ) := fun u => by
    obtain ⟨k, hk⟩ := g u
    refine ⟨k, ?_⟩
    rcases Int.even_or_odd k with e | o
    · rwa [e.neg_zpow]
    · rw [o.neg_zpow, neg_neg]; exact hk.symm
  have inv {δ : (𝓞 K)ˣ} (g : Generates δ) : Generates δ⁻¹ := fun u => by
    obtain ⟨k, hk⟩ := g u
    exact ⟨-k, by simpa using hk⟩
  -- a generator of positive value
  obtain ⟨δ, gδ, pδ, nδ⟩ : ∃ δ : (𝓞 K)ˣ, Generates δ ∧ 0 < value ψ δ ∧ value ψ δ ≠ 1 := by
    have ne (s : (𝓞 K)ˣ) (hs : s = ε ∨ s = -ε) : value ψ s ≠ 1 := fun H => by
      have s1 : s = 1 := value_injective ψ (by rw [H, value_one])
      have : ε^(2:ℤ) = 1 := by
        rcases hs with rfl | rfl
        · rw [s1, one_zpow]
        · rw [← neg_neg ε, s1]; simp
      exact absurd (ord 2 this) (by norm_num)
    rcases lt_or_gt_of_ne (value_ne ψ ε) with l | l
    · exact ⟨-ε, neg gen, by rw [value_neg]; linarith, ne _ (Or.inr rfl)⟩
    · exact ⟨ε, gen, l, ne _ (Or.inl rfl)⟩
  obtain ⟨η, gη, hη⟩ : ∃ η : (𝓞 K)ˣ, Generates η ∧ 1 < value ψ η := by
    rcases lt_or_gt_of_ne nδ with l | l
    · exact ⟨δ⁻¹, inv gδ, by rw [value_inv]; exact (one_lt_inv₀ pδ).mpr l⟩
    · exact ⟨δ, gδ, l⟩
  refine ⟨η, ⟨hη, gη⟩, ?_⟩
  rintro η' ⟨h1, g1⟩
  obtain ⟨-, -, -, A⟩ := least ψ hη gη h1
  obtain ⟨-, -, -, B⟩ := least ψ h1 g1 hη
  exact value_injective ψ (le_antisymm B A)

end generator

/-! ### The field `ℚ(√d)` -/

variable {d : ℕ}
local notation "R" => Real.sqrt (d:ℝ)

variable (d) in
/-- `K = ℚ(√d)`, a subfield of `ℝ`. -/
noncomputable abbrev F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt (d:ℝ)⟯

lemma rootIntegral : IsIntegral ℚ R := by
  refine IsIntegral.of_pow two_pos ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  simpa using isIntegral_algebraMap (A := ℝ) (x := (d:ℚ))

instance : NumberField (F d) where
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional rootIntegral

/-- The elements of `K` are the numbers `x + y√d`. -/
lemma elements {z : ℝ} (hz : z ∈ F d) : ∃ x y : ℚ, z = x + y*R := by
  have S := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff] at hz; exact ⟨0, 1, by simp [hz]⟩
  | algebraMap q => exact ⟨q, 0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, b, rfl⟩ := hu; obtain ⟨a', b', rfl⟩ := hv
    exact ⟨a+a', b+b', by push_cast; ring⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a, b, rfl⟩ := hu; obtain ⟨a', b', rfl⟩ := hv
    exact ⟨a*a'+b*b'*d, a*b'+b*a', by push_cast; linear_combination (b:ℝ)*b'*S⟩
  | inv u _ hu =>
    obtain ⟨a, b, rfl⟩ := hu
    by_cases h : (a:ℝ) + b*R = 0
    · exact ⟨0, 0, by simp [h]⟩
    by_cases h' : (a:ℝ) - b*R = 0
    · refine ⟨1/(2*a), 0, ?_⟩
      rw [show (a:ℝ) + b*R = 2*a by linarith]; simp
    · refine ⟨a/(a^2-d*b^2), -b/(a^2-d*b^2), ?_⟩
      have D : (a:ℝ)^2-d*b^2 ≠ 0 := by
        rw [show (a:ℝ)^2-d*b^2 = (a+b*R)*(a-b*R) by linear_combination (b:ℝ)^2*S]
        exact mul_ne_zero h h'
      push_cast
      refine inv_eq_of_mul_eq_one_right ?_
      rw [show ((a:ℝ) + b*R)*(a/(a^2-d*b^2) + -b/(a^2-d*b^2)*R) =
        (a^2-R^2*b^2)/(a^2-d*b^2) by ring, S, div_self D]

lemma notSquare (h2 : 2 ≤ d) (sf : Squarefree d) : ¬IsSquare d := by
  rintro ⟨k, rfl⟩
  have := Nat.isUnit_iff.mp (sf k dvd_rfl)
  subst this; omega

/-- `K` has the degree `2` and only real homomorphisms, so `r₁ = 2` and `r₂ = 0`. -/
lemma signature (hd : ¬IsSquare d) : nrRealPlaces (F d) + nrComplexPlaces (F d) = 2 := by
  have deg : finrank ℚ (F d) = 2 := by
    rw [IntermediateField.adjoin.finrank rootIntegral]
    have irr : Irreducible (Polynomial.X^2 - Polynomial.C (d:ℚ)) :=
      irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => by
        have hb' : (b:ℝ)^2 = d := by exact_mod_cast hb
        apply (PellFraction.irrRoot hd).ne_rat |b|
        rw [← hb', Real.sqrt_sq_eq_abs, Rat.cast_abs]
    rw [← minpoly.eq_of_irreducible_of_monic irr (by
      simp [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]) (Polynomial.monic_X_pow_sub_C _ two_ne_zero),
      Polynomial.natDegree_X_pow_sub_C]
  have real (w : InfinitePlace (F d)) : w.IsReal := by
    rw [isReal_iff, ComplexEmbedding.isReal_iff]
    let s : F d := ⟨R, IntermediateField.mem_adjoin_simple_self ℚ _⟩
    set φ := w.embedding
    -- a number whose square is positive is real
    have hs : (φ s)^2 = (d:ℂ) := by
      rw [← map_pow, show s^2 = (d : F d) from Subtype.ext (by
        change R^2 = _; rw [Real.sq_sqrt (Nat.cast_nonneg d)]; simp), map_natCast]
    have im : (φ s).im = 0 := by
      have a := congrArg Complex.im hs
      have b := congrArg Complex.re hs
      rw [sq, Complex.mul_im, Complex.natCast_im] at a
      rw [sq, Complex.mul_re, Complex.natCast_re] at b
      by_contra h
      have r0 : (φ s).re = 0 := by
        have : (φ s).re*(φ s).im = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right h
      rw [r0] at b
      have := mul_self_pos.mpr h
      have := Nat.cast_nonneg (α := ℝ) d
      linarith
    ext z
    obtain ⟨x, y, e⟩ := elements z.2
    have : z = (x : F d) + (y : F d)*s := Subtype.ext (by rw [e]; push_cast; rfl)
    rw [this, ComplexEmbedding.conjugate_coe_eq, map_add, map_mul, map_ratCast, map_ratCast,
      map_add, map_mul, Complex.conj_eq_iff_im.mpr im]
    simp
  have c0 : nrComplexPlaces (F d) = 0 := by
    classical
    rw [nrComplexPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun w => not_isReal_iff_isComplex.mpr w.2 (real w.1)⟩
  have := card_add_two_mul_card_eq_rank (F d)
  omega

/-! ### Step 2. The smaller ring -/

variable (d) in
/-- The number `z` lies in `ℤ[√d]`. -/
def Small (z : ℝ) : Prop := ∃ a b : ℤ, z = a + b*R

/-- The integers of `K`, by the certified theorem on quadratic fields. -/
lemma integerForm (h2 : 2 ≤ d) (sf : Squarefree d) (z : 𝓞 (F d)) :
    ∃ x y : ℚ, ((z : F d) : ℝ) = x + y*R ∧ QuadraticIdeals.Integers.basis (d:ℤ) x y := by
  have hd := notSquare h2 sf
  obtain ⟨x, y, e⟩ := elements (z : F d).2
  refine ⟨x, y, e, ?_⟩
  let g : QuadraticIdeals.Integers.K (d:ℤ) →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨R, by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]; simp [Rat.smul_def]⟩
  have hg (u v : ℚ) : g ⟨u, v⟩ = u + v*R := by
    simp [g, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]
  have inj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun w hw => by
    rw [show w = ⟨w.re, w.im⟩ from rfl, hg] at hw
    obtain ⟨a, b⟩ := PellFraction.compare hd hw
    exact QuadraticAlgebra.ext a b
  have int : IsIntegral ℤ (g ⟨x, y⟩) := by
    rw [hg, ← e]
    exact (RingOfIntegers.isIntegral_coe z).map ((algebraMap (F d) ℝ).toIntAlgHom)
  have int' := (isIntegral_algHom_iff (g.restrictScalars ℤ) inj).mp int
  obtain ⟨A, B, -⟩ := QuadraticIdeals.Integers.integers (d:ℤ) (by omega)
    (Int.squarefree_natCast.mpr sf) x y
  exact B.mp (A.mp int')

/-- If `d ≢ 1 (mod 4)`, then `𝓞 = ℤ[√d]`. -/
lemma smallAll (h2 : 2 ≤ d) (sf : Squarefree d) (h : d % 4 ≠ 1) (z : 𝓞 (F d)) :
    Small d ((z : F d) : ℝ) := by
  obtain ⟨x, y, e, B⟩ := integerForm h2 sf z
  rw [QuadraticIdeals.Integers.basis, ite_eq_right (by omega)] at B
  obtain ⟨a, b, rfl, rfl⟩ := B
  exact ⟨a, b, by rw [e]; push_cast; ring⟩

/-- The ring `ℤ[ω]` with `ω² = ω + q`. For `d = 4q + 1` it is `𝓞`. -/
abbrev O (q : ℤ) := QuadraticAlgebra ℤ q 1

/-- The map `a + bω ↦ a + b (1+√d)/2`. -/
noncomputable def real {q : ℤ} (hq : (d:ℤ) = 4*q+1) : O q →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨(1+R)/2, by
    have : (d:ℝ) = 4*q+1 := by exact_mod_cast hq
    have S := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
    simp only [zsmul_eq_mul, mul_one, Int.cast_one, one_mul]
    linear_combination S/4 + this/4⟩

lemma real_apply {q : ℤ} (hq : (d:ℤ) = 4*q+1) (z : O q) :
    real hq z = z.re + z.im*((1+R)/2) := by
  simp [real, QuadraticAlgebra.lift_apply_apply]

lemma real_injective (hd : ¬IsSquare d) {q : ℤ} (hq : (d:ℤ) = 4*q+1) :
    Function.Injective (real hq) := (injective_iff_map_eq_zero (real hq)).mpr fun z hz => by
  rw [real_apply] at hz
  obtain ⟨a, b⟩ := PellFraction.compare hd (u := z.re + z.im/2) (v := z.im/2) (by
    push_cast; linear_combination hz)
  have i : (z.im:ℚ) = 0 := by linarith
  have r : (z.re:ℚ) = 0 := by linarith
  exact QuadraticAlgebra.ext (by exact_mod_cast r) (by exact_mod_cast i)

/-- `ℤ[√d] = ℤ + 2𝓞`: the number `a + bω` lies in `ℤ[√d]` exactly if `b` is even. -/
lemma small_iff (hd : ¬IsSquare d) {q : ℤ} (hq : (d:ℤ) = 4*q+1) (z : O q) :
    Small d (real hq z) ↔ 2 ∣ z.im := by
  rw [real_apply]
  constructor
  · rintro ⟨a, b, e⟩
    obtain ⟨-, h⟩ := PellFraction.compare hd (u := z.re + z.im/2 - a) (v := z.im/2 - b) (by
      push_cast; linear_combination e)
    exact ⟨b, by have : (z.im:ℚ) = 2*b := by linarith
                 exact_mod_cast this⟩
  · rintro ⟨b, hb⟩
    exact ⟨z.re + b, b, by rw [hb]; push_cast; ring⟩

/-- Every unit of `𝓞` comes from a unit of `ℤ[ω]`. -/
lemma unitForm (h2 : 2 ≤ d) (sf : Squarefree d) {q : ℤ} (hq : (d:ℤ) = 4*q+1) (u : (𝓞 (F d))ˣ) :
    ∃ U : (O q)ˣ, real hq U = value (algebraMap (F d) ℝ) u := by
  have hd := notSquare h2 sf
  have form (z : 𝓞 (F d)) : ∃ w : O q, real hq w = ((z : F d) : ℝ) := by
    obtain ⟨x, y, e, B⟩ := integerForm h2 sf z
    rw [QuadraticIdeals.Integers.basis, ite_eq_left (by omega)] at B
    obtain ⟨a, b, rfl, rfl⟩ := B
    exact ⟨⟨a, b⟩, by rw [real_apply, e]; push_cast; ring⟩
  obtain ⟨α, hα⟩ := form u
  obtain ⟨β, hβ⟩ := form (u⁻¹ : (𝓞 (F d))ˣ)
  have E : α*β = 1 := real_injective hd hq (by
    rw [map_mul, hα, hβ, map_one]
    have := value_mul (algebraMap (F d) ℝ) u u⁻¹
    rw [mul_inv_cancel, value_one] at this
    exact this.symm)
  exact ⟨⟨α, β, E, by rw [mul_comm, E]⟩, hα⟩

/-! The ring `𝓞/2𝓞`: the classes `a + bω` with `a, b` modulo `2`. -/

/-- The four classes with `ω² = ω + c`, `c` modulo `2`. -/
abbrev Q (c : ZMod 2) := QuadraticAlgebra (ZMod 2) c 1

/-- The class of `a + bω` modulo `2𝓞`. -/
noncomputable def cl (q : ℤ) : O q →ₐ[ℤ] Q (q : ZMod 2) :=
  QuadraticAlgebra.lift ⟨⟨0, 1⟩, by ext <;> simp⟩

lemma cl_apply (q : ℤ) (z : O q) : cl q z = ⟨z.re, z.im⟩ := by
  ext <;> simp [cl, QuadraticAlgebra.lift_apply_apply]

lemma even_iff (q : ℤ) (z : O q) : 2 ∣ z.im ↔ (cl q z).im = 0 := by
  rw [cl_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z.im 2).symm

/-- For `ω² = ω` the class of `1` is the only invertible class. -/
lemma oneClass (u v : Q 0) (h : u*v = 1) : u = 1 := by
  obtain ⟨a, b⟩ := u; obtain ⟨a', b'⟩ := v
  rw [QuadraticAlgebra.ext_iff] at h ⊢
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one] at h ⊢
  revert a b a' b'; decide

/-- For `ω² = ω + 1` the three classes `1, ω, ω + 1` are different from `0`, and their cubes are `1`;
only the class of `1` has the coordinate `b = 0`. -/
lemma threeClasses (u : Q 1) (h : u ≠ 0) : u^3 = 1 ∧ (u.im = 0 ↔ u = 1) := by
  obtain ⟨a, b⟩ := u
  rw [pow_succ, pow_two]
  rw [Ne, QuadraticAlgebra.ext_iff] at h
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at h ⊢
  revert a b; decide

/-- Step 2 for `d ≡ 1 (mod 8)`: all units lie in `ℤ[√d]`. -/
theorem residueOne (h2 : 2 ≤ d) (sf : Squarefree d) (h : d % 8 = 1) (u : (𝓞 (F d))ˣ) :
    Small d (value (algebraMap (F d) ℝ) u) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (d:ℤ) = 4*q+1 := ⟨(d:ℤ)/4, by omega⟩
  obtain ⟨U, hU⟩ := unitForm h2 sf hq u
  rw [← hU, small_iff (notSquare h2 sf), even_iff]
  have q0 : (q : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mpr (by omega)
  have E : cl q U*cl q (U⁻¹ : (O q)ˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  revert E
  generalize cl q U = A
  generalize cl q (U⁻¹ : (O q)ˣ) = B
  revert A B
  rw [q0]
  intro A B E
  rw [oneClass A B E]; rfl

/-- Step 2 for `d ≡ 5 (mod 8)`: all units lie in `ℤ[√d]`, or exactly the numbers `±ε^{3k}`. -/
theorem residueFive (h2 : 2 ≤ d) (sf : Squarefree d) (h : d % 8 = 5) {ε : (𝓞 (F d))ˣ}
    (gen : Generates ε) :
    (∀ u : (𝓞 (F d))ˣ, Small d (value (algebraMap (F d) ℝ) u)) ∨
    (¬Small d (value (algebraMap (F d) ℝ) ε) ∧
      ∀ u : (𝓞 (F d))ˣ, Small d (value (algebraMap (F d) ℝ) u) ↔
        ∃ k : ℤ, u = ε^(3*k) ∨ u = -ε^(3*k)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (d:ℤ) = 4*q+1 := ⟨(d:ℤ)/4, by omega⟩
  have hd := notSquare h2 sf
  obtain ⟨E, hE⟩ := unitForm h2 sf hq ε
  have q1 : (q : ZMod 2) = 1 := by
    have : ((q-1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at this
    exact sub_eq_zero.mp this
  -- the class of a unit, as an invertible class
  let C : (O q)ˣ →* (Q (q : ZMod 2))ˣ := Units.map (cl q : O q →* Q (q : ZMod 2))
  have three (c : (Q (q : ZMod 2))ˣ) : c^3 = 1 ∧ ((c : Q (q : ZMod 2)).im = 0 ↔ c = 1) := by
    have key : ∀ c : Q (q : ZMod 2), c ≠ 0 → c^3 = 1 ∧ (c.im = 0 ↔ c = 1) := by
      rw [q1]; exact threeClasses
    have nt : Nontrivial (Q (q : ZMod 2)) :=
      ⟨0, 1, fun h => zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
    obtain ⟨a, b⟩ := key c c.ne_zero
    exact ⟨Units.ext (by rw [Units.val_pow_eq_pow_val, a, Units.val_one]),
      b.trans Units.val_eq_one⟩
  -- `±ε^k` lies in the smaller ring exactly if the `k`-th power of the class is `1`
  have power (k : ℤ) : Small d (value (algebraMap (F d) ℝ) (ε^k)) ↔ (C E)^k = 1 := by
    have V : value (algebraMap (F d) ℝ) (ε^k) = real hq (E^k : (O q)ˣ) := by
      rw [value_zpow, ← hE]
      have := map_zpow (Units.map (real hq : O q →* ℝ)) E k
      exact ((congrArg Units.val this).trans (Units.val_zpow_eq_zpow_val _ _)).symm
    rw [V, small_iff hd, even_iff, ← map_zpow]
    exact (three (C (E^k))).2
  have negSmall (z : ℝ) : Small d (-z) ↔ Small d z := by
    constructor <;> rintro ⟨a, b, e⟩ <;> exact ⟨-a, -b, by push_cast; linarith⟩
  have negPower (k : ℤ) : Small d (value (algebraMap (F d) ℝ) (-ε^k)) ↔ (C E)^k = 1 := by
    rw [value_neg, negSmall, power]
  by_cases one : C E = 1
  · left
    intro u
    obtain ⟨k, rfl | rfl⟩ := gen u
    · rw [power, one, one_zpow]
    · rw [negPower, one, one_zpow]
  · right
    have cube : (C E)^3 = 1 := (three (C E)).1
    have ord (k : ℤ) : (C E)^k = 1 ↔ 3 ∣ k := by
      have o : orderOf (C E) = 3 := orderOf_eq_prime cube one
      rw [← orderOf_dvd_iff_zpow_eq_one, o]; rfl
    refine ⟨fun H => one ?_, fun u => ⟨fun H => ?_, ?_⟩⟩
    · have := (power 1).mp (by rwa [zpow_one])
      rwa [zpow_one] at this
    · obtain ⟨k, rfl | rfl⟩ := gen u
      · obtain ⟨j, rfl⟩ := (ord k).mp ((power k).mp H)
        exact ⟨j, Or.inl rfl⟩
      · obtain ⟨j, rfl⟩ := (ord k).mp ((negPower k).mp H)
        exact ⟨j, Or.inr rfl⟩
    · rintro ⟨k, rfl | rfl⟩
      · exact (power _).mpr ((ord _).mpr ⟨k, rfl⟩)
      · exact (negPower _).mpr ((ord _).mpr ⟨k, rfl⟩)

/-- nt.units.real-quadratic.proof. (a) There is exactly one unit `ε > 1` of `K = ℚ(√d) ⊂ ℝ` such that
all units are `±ε^k`, and it is the least unit greater than `1`. (b) If `d ≡ 5 (mod 8)`, the units in
`ℤ[√d]` are all units or exactly the numbers `±ε^{3k}`; otherwise all units lie in `ℤ[√d]`. -/
theorem certificate (h2 : 2 ≤ d) (sf : Squarefree d) :
    let val : (𝓞 ℚ⟮√(d:ℝ)⟯)ˣ → ℝ := fun u => (((u : 𝓞 ℚ⟮√(d:ℝ)⟯) : ℚ⟮√(d:ℝ)⟯) : ℝ)
    let Fundamental : (𝓞 ℚ⟮√(d:ℝ)⟯)ˣ → Prop := fun ε =>
      1 < val ε ∧ ∀ u, ∃ k : ℤ, u = ε^k ∨ u = -ε^k
    let Small : ℝ → Prop := fun z => ∃ a b : ℤ, z = a + b*√(d:ℝ)
    (∃! ε, Fundamental ε) ∧
    ∀ ε, Fundamental ε →
      (∀ u, 1 < val u → val ε ≤ val u) ∧
      (d % 8 = 5 → (∀ u, Small (val u)) ∨
        ∀ u, Small (val u) ↔ ∃ k : ℤ, u = ε^(3*k) ∨ u = -ε^(3*k)) ∧
      (d % 8 ≠ 5 → ∀ u, Small (val u)) := by
  have hd := notSquare h2 sf
  refine ⟨fundamental (algebraMap (F d) ℝ) (signature hd), fun ε hε => ⟨fun u hu => ?_, ?_, ?_⟩⟩
  · obtain ⟨-, -, -, h⟩ := least (algebraMap (F d) ℝ) hε.1 hε.2 hu
    exact h
  · intro h
    exact (residueFive h2 sf h hε.2).imp_right And.right
  · intro h u
    by_cases h4 : d % 4 = 1
    · exact residueOne h2 sf (by omega) u
    · exact smallAll h2 sf h4 u

end Arche.Lessons.NumberFieldUnits.RealQuadratic
