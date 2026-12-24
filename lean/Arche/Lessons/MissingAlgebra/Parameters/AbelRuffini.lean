import Arche.Lessons.MissingAlgebra.Parameters.NoFormula
import Arche.Lessons.MissingAlgebra.Parameters.PrimeSteps
import Mathlib.RingTheory.Localization.FractionRing

/-! # The general equation is not solvable by radicals (`fld.parameter.abel-ruffini`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.AbelRuffini

open Polynomial Set Topology NoFormula PrimeSteps

universe v

/-! ### Step 3. A formula with roots -/

section
variable {n : ℕ}

/-- The field `ℂ(a₁, …, aₙ)`. -/
abbrev Rat (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℂ)

/-- Finitely many rational functions have a common denominator `P`. The fractions with powers of
`P` as denominators have values at the points with `P(a) ≠ 0`, and these depend continuously
on `a`. -/
theorem denominator (s : Finset (Rat n)) : ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
    ∃ (O : Type) (_ : CommRing O) (ι : O →+* Rat n) (ev : Base P → O →+* ℂ),
      Function.Injective ι ∧ (∀ z ∈ s, z ∈ ι.range) ∧ (∀ z, Continuous fun a => ev a z) ∧
      ∀ p, ∃ z, ι z = algebraMap _ (Rat n) p ∧ ∀ a, ev a z = MvPolynomial.eval a.1 p := by
  obtain ⟨⟨P, hP⟩, hs⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) s
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  have hu : IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Rat n) P) :=
    IsUnit.mk0 _ (by simpa using hP0)
  let O := Localization.Away P
  have hv (a : Base P) : IsUnit (MvPolynomial.eval a.1 P) := IsUnit.mk0 _ a.2.1
  let ι : O →+* Rat n := IsLocalization.Away.lift P hu
  let ev (a : Base P) : O →+* ℂ := IsLocalization.Away.lift P (hv a)
  have hι (p) : ι (algebraMap _ O p) = algebraMap _ (Rat n) p := IsLocalization.Away.lift_eq P hu p
  have hev (a p) : ev a (algebraMap _ O p) = MvPolynomial.eval a.1 p :=
    IsLocalization.Away.lift_eq P (hv a) p
  refine ⟨P, hP0, O, inferInstance, ι, ev, ?_, fun z hz => ?_, fun z => ?_,
    fun p => ⟨algebraMap _ O p, hι p, fun a => hev a p⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj P z
    have : algebraMap _ (Rat n) p = 0 := by rw [← hι, ← hp, map_mul, hz, zero_mul]
    have hp0 : p = 0 := by simpa using this
    rw [hp0, map_zero] at hp
    exact ((IsLocalization.Away.algebraMap_isUnit P).pow k).mul_left_eq_zero.1 hp
  · obtain ⟨p, hp⟩ := hs z hz
    refine ⟨algebraMap _ O p * IsLocalization.Away.invSelf P, ?_⟩
    have h1 : ι (IsLocalization.Away.invSelf P) * algebraMap _ (Rat n) P = 1 := by
      rw [← hι, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, hι, hp, Algebra.smul_def, mul_comm (algebraMap _ _ _) z, mul_assoc,
      mul_comm (algebraMap _ _ _), h1, mul_one]
  · obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj P z
    have : (fun a : Base P => ev a z) =
        fun a => MvPolynomial.eval a.1 p / MvPolynomial.eval a.1 P ^ k := by
      funext a
      rw [eq_div_iff (pow_ne_zero _ a.2.1), ← hev, ← hev, ← map_pow, ← map_mul, hp]
    rw [this]
    exact ((MvPolynomial.continuous_eval _).comp continuous_subtypeVal).div
      (((MvPolynomial.continuous_eval _).comp continuous_subtypeVal).pow k)
      fun a => pow_ne_zero _ a.2.1

/-- The values of polynomials with such coefficients depend continuously on the point. -/
theorem value_continuous {O B Y : Type} [CommRing O] [TopologicalSpace B] [TopologicalSpace Y]
    {ev : B → O →+* ℂ} (hev : ∀ z, Continuous fun a => ev a z) {p : Y → B} (hp : Continuous p)
    (ρ : ℕ → C(Y, ℂ)) (F : MvPolynomial ℕ O) :
    Continuous fun y => MvPolynomial.eval₂ (ev (p y)) (fun k => ρ k y) F := by
  simp only [MvPolynomial.eval₂_eq]
  refine continuous_finsetSum _ fun d _ => ((hev _).comp hp).mul ?_
  exact continuous_finsetProd _ fun i _ => (ρ i).continuous.pow _

/-- The spaces `Y_i` of the points `(a, ρ₀, …, ρ_{i-1})` with `ρ_j^{q_j} = C_j(a, ρ₀, …)`. -/
theorem spaces {O B : Type} [CommRing O] [TopologicalSpace B]
    {ev : B → O →+* ℂ} (hev : ∀ z, Continuous fun a => ev a z) (m : ℕ) (q : ℕ → ℕ)
    (hq : ∀ i < m, 1 ≤ q i) (c : ℕ → MvPolynomial ℕ O)
    (hc : ∀ i < m, ((c i).vars : Set ℕ) ⊆ Iio i) :
    ∃ (Y : Type) (t : TopologicalSpace Y) (p : Y → B) (_ : Tower B m Y t p) (ρ : ℕ → C(Y, ℂ)),
      Continuous p ∧ ∀ y, ∀ j < m,
        ρ j y ^ q j = MvPolynomial.eval₂ (ev (p y)) (fun k => ρ k y) (c j) := by
  induction m with
  | zero => exact ⟨B, _, _, .base, 0, continuous_id, by simp⟩
  | succ m ih =>
    obtain ⟨Y, t, p, T, ρ, hp, hρ⟩ := ih (fun i hi => hq i (by omega)) fun i hi => hc i (by omega)
    let g : C(Y, ℂ) := ⟨_, value_continuous hev hp ρ (c m)⟩
    let Y' := {w : Y × ℂ // w.2 ^ q m = g w.1}
    let ρ' : ℕ → C(Y', ℂ) := fun j =>
      if j = m then ⟨fun w => w.1.2, by fun_prop⟩ else ⟨fun w => ρ j w.1.1, by fun_prop⟩
    refine ⟨Y', _, _, .step T (q m) (hq m (by omega)) g, ρ', by fun_prop, fun w j hj => ?_⟩
    have e : MvPolynomial.eval₂ (ev (p w.1.1)) (fun k => ρ' k w) (c j) =
        MvPolynomial.eval₂ (ev (p w.1.1)) (fun k => ρ k w.1.1) (c j) :=
      MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => by
        have h1 : i < j := hc j hj hi
        simp [ρ', show i ≠ m by omega]) rfl
    rw [e]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
    · rw [← hρ w.1.1 j hj]; simp [ρ', hj.ne]
    · have : ρ' j w = w.1.2 := by simp [ρ']
      rw [this]; exact w.2

/-- `fld.parameter.abel-ruffini.proof`. For `n ≥ 5` no root of `xⁿ + a₁xⁿ⁻¹ + ⋯ + aₙ` over
`K = ℂ(a₁, …, aₙ)` lies in a field that is obtained from `K` by adjoining roots of elements in
finitely many steps. -/
theorem abelRuffini (hn : 5 ≤ n) {E : Type v} [Field E] [Algebra (Rat n) E]
    {M : IntermediateField (Rat n) E} (hM : Radical (Rat n) M) {y : E}
    (hy : Polynomial.aeval y
      (gen fun i : Fin n => algebraMap (MvPolynomial (Fin n) ℂ) (Rat n) (MvPolynomial.X i)) = 0) :
    y ∉ M := by
  intro hyM
  classical
  obtain ⟨m, q, b, c, hq, hc, -, hsurj, -, hker⟩ := presentation (prime_of_radical hM)
  obtain ⟨H, hH, rfl⟩ := hsurj y hyM
  -- the identity `f(H) = ∑ Sᵢ (Rᵢ^{qᵢ} - Cᵢ)`
  set f := gen fun i : Fin n => algebraMap (MvPolynomial (Fin n) ℂ) (Rat n) (MvPolynomial.X i)
  have hfH : Polynomial.aeval H f ∈ MvPolynomial.supported (Rat n) (Iio m) := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem hH k) _
  obtain ⟨S, hS⟩ := hker (Polynomial.aeval H f) hfH (by
    rw [← Polynomial.aeval_algHom_apply]; exact hy)
  -- a common denominator of all coefficients
  obtain ⟨P, hP, O, _, ι, ev, hι, hs, hev, hpol⟩ := denominator
    (H.coeffs ∪ (Finset.range m).biUnion fun i => (c i).coeffs ∪ (S i).coeffs)
  have lift (F : MvPolynomial ℕ (Rat n)) (h : ∀ z ∈ F.coeffs, z ∈ ι.range) :
      ∃ F' : MvPolynomial ℕ O, MvPolynomial.map ι F' = F :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z hz => h z hz
  obtain ⟨H', rfl⟩ := lift H fun z hz => hs z (Finset.mem_union_left _ hz)
  have hcS (i : ℕ) : ∃ c' S' : MvPolynomial ℕ O, i < m →
      MvPolynomial.map ι c' = c i ∧ MvPolynomial.map ι S' = S i := by
    by_cases hi : i < m
    · have hsub (z) (hz : z ∈ (c i).coeffs ∪ (S i).coeffs) := hs z (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hz⟩))
      obtain ⟨c', hc'⟩ := lift (c i) fun z hz => hsub z (Finset.mem_union_left _ hz)
      obtain ⟨S', hS'⟩ := lift (S i) fun z hz => hsub z (Finset.mem_union_right _ hz)
      exact ⟨c', S', fun _ => ⟨hc', hS'⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose c' S' hc' using hcS
  choose x hx hxev using fun i : Fin n => hpol (MvPolynomial.X i)
  -- the identity holds for the fractions with this denominator
  have hid : Polynomial.aeval H' (gen x) =
      ∑ i ∈ Finset.range m, S' i * (MvPolynomial.X i ^ q i - c' i) := by
    apply MvPolynomial.map_injective ι hι
    rw [Polynomial.map_aeval_eq_aeval_map (φ := ι) (by ext1 z; simp), gen_map,
      show (ι ∘ x) = fun i => algebraMap _ (Rat n) (MvPolynomial.X i) from funext hx, hS, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hc' i (Finset.mem_range.1 hi)
    simp [h1, h2]
  -- the formula with roots
  obtain ⟨Y, t, p, T, ρ, hp, hρ⟩ := spaces hev m q hq c' fun i hi => by
    rw [← MvPolynomial.vars_map_of_injective _ hι, (hc' i hi).1]
    exact MvPolynomial.mem_supported.1 (hc i hi)
  refine noFormula hn P hP ⟨m, Y, t, p, T, ⟨_, value_continuous hev hp ρ H'⟩, fun y => ?_⟩
  have h := congrArg (MvPolynomial.eval₂Hom (ev (p y)) fun k => ρ k y) hid
  rw [Polynomial.map_aeval_eq_aeval_map (φ := ev (p y)) (by ext1 z; simp), gen_map,
    show (ev (p y) ∘ x) = (p y).1 from funext fun i => by simp [hxev], map_sum,
    Finset.sum_eq_zero fun i hi => by
      rw [map_mul, map_sub, map_pow, MvPolynomial.eval₂Hom_X', hρ y i (Finset.mem_range.1 hi)]
      simp] at h
  simpa [Polynomial.aeval_def] using h

end

end Arche.Lessons.MissingAlgebra.Parameters.AbelRuffini
