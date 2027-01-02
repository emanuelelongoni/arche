import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Three models of the circle, and homomorphisms out of a cyclic group

`Circle` is Mathlib's group of complex numbers of modulus one; the first clause of `circle_models`
says that its elements are the `z` with `z z̄ = 1`. The quotient `ℝ / ℤ` is additive, so it is
wrapped in `Multiplicative` in order to speak of an isomorphism onto a multiplicative group.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.CircleModelsAndCyclicSources

open Complex Matrix
open scoped Real ComplexConjugate

/-! ## The circle -/

/-- The integers as a subgroup of the additive group of the reals. -/
abbrev Zr : AddSubgroup ℝ := (Int.castAddHom ℝ).range

/-- `e^{iα} = 1` exactly for the integer multiples of `2π`. -/
theorem exp_eq_one_iff_int (t : ℝ) : Circle.exp (2 * π * t) = 1 ↔ t ∈ Zr := by
  rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_one, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h : ((t : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ h2
      push_cast at hn ⊢
      linear_combination hn
    exact (Complex.ofReal_injective h).symm
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [Int.coe_castAddHom]
    push_cast
    ring

theorem exp_shift (s t : ℝ) :
    Circle.exp (2 * π * (s + t)) = Circle.exp (2 * π * s) * Circle.exp (2 * π * t) := by
  rw [mul_add, Circle.exp_add]

/-- `Φ(t + ℤ) = e^{2πit}`; the second argument of `Quotient.lift` is the check that the value does
not depend on the representative. -/
noncomputable def phiFun : ℝ ⧸ Zr → Circle :=
  Quotient.lift (fun t : ℝ => Circle.exp (2 * π * t)) (by
    intro t t' h
    have hm : -t + t' ∈ Zr := QuotientAddGroup.leftRel_apply.mp h
    have ht : t' = t + (-t + t') := by ring
    change Circle.exp (2 * π * t) = Circle.exp (2 * π * t')
    rw [ht, exp_shift, (exp_eq_one_iff_int _).mpr hm, mul_one])

/-- Every element of `ℝ / ℤ` is a coset `t + ℤ`. -/
theorem exists_real (q : Multiplicative (ℝ ⧸ Zr)) :
    ∃ t : ℝ, Multiplicative.ofAdd (t : ℝ ⧸ Zr) = q :=
  QuotientAddGroup.mk_surjective q.toAdd

/-- `Φ` as a homomorphism. -/
noncomputable def phiHom : Multiplicative (ℝ ⧸ Zr) →* Circle :=
  MonoidHom.mk' (fun q => phiFun q.toAdd) (by
    intro p q
    obtain ⟨s, rfl⟩ := exists_real p
    obtain ⟨t, rfl⟩ := exists_real q
    exact exp_shift s t)

theorem phiHom_bijective : Function.Bijective phiHom := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro q
    obtain ⟨t, rfl⟩ := exists_real q
    intro h
    exact (QuotientAddGroup.eq_zero_iff t).mpr ((exp_eq_one_iff_int t).mp h)
  · intro z
    refine ⟨Multiplicative.ofAdd ((arg z / (2 * π) : ℝ) : ℝ ⧸ Zr), ?_⟩
    change Circle.exp (2 * π * (arg z / (2 * π))) = z
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- `M(x, y)`. -/
def M (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x, -y; y, x]

theorem M_mul (x y u v : ℝ) : M x y * M u v = M (x * u - y * v) (x * v + y * u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mem_SO2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ∈ specialOrthogonalGroup (Fin 2) ℝ ↔ Aᵀ * A = 1 ∧ A.det = 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']

theorem mem_circle (z : ℂ) : (∃ w : Circle, (w : ℂ) = z) ↔ z * conj z = 1 := by
  rw [Complex.mul_conj]
  constructor
  · rintro ⟨w, rfl⟩
    simp
  · intro h
    have h' : normSq z = 1 := by exact_mod_cast h
    exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_def, h', Real.sqrt_one])⟩, rfl⟩

theorem sq_add_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : normSq (z : ℂ) = 1 := by simp
  rw [normSq_apply] at h
  linarith

theorem M_mem {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : M x y ∈ specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_SO2]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · rw [M, det_fin_two_of]
    linarith

/-- `Ψ` as a homomorphism. -/
noncomputable def psiHom : Circle →* specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨M (z : ℂ).re (z : ℂ).im, M_mem (sq_add_sq z)⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  map_mul' z w := by
    apply Subtype.ext
    change M _ _ = M _ _ * M _ _
    rw [M_mul, Circle.coe_mul, mul_re, mul_im]

theorem psiHom_bijective : Function.Bijective psiHom := by
  constructor
  · intro z w h
    have h' : M (z : ℂ).re (z : ℂ).im = M (w : ℂ).re (w : ℂ).im := congrArg Subtype.val h
    apply Circle.ext
    apply Complex.ext
    · simpa [M] using congrFun (congrFun h' 0) 0
    · simpa [M] using congrFun (congrFun h' 1) 0
  · rintro ⟨A, hA⟩
    obtain ⟨ho, hd⟩ := (mem_SO2 A).mp hA
    have e00 := congrFun (congrFun ho 0) 0
    have e01 := congrFun (congrFun ho 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
    rw [det_fin_two] at hd
    -- the second column is perpendicular to the first, and the determinant fixes its sign
    have h11 : A 1 1 = A 0 0 := by
      linear_combination (-A 1 1) * e00 + A 1 0 * e01 + A 0 0 * hd
    have h01 : A 0 1 = -A 1 0 := by
      linear_combination (-A 0 1) * e00 + A 0 0 * e01 - A 1 0 * hd
    have hz : (⟨A 0 0, A 1 0⟩ : ℂ) * conj (⟨A 0 0, A 1 0⟩ : ℂ) = 1 := by
      rw [Complex.mul_conj, normSq_mk, e00, ofReal_one]
    obtain ⟨w, hw⟩ := (mem_circle _).mpr hz
    refine ⟨w, Subtype.ext ?_⟩
    change M (w : ℂ).re (w : ℂ).im = A
    rw [hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, h11, h01]

/-- `Ψ(e^{iθ})` is the matrix of the rotation by `θ`. -/
theorem psi_exp (θ : ℝ) :
    (psiHom (Circle.exp θ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  change M (Circle.exp θ : ℂ).re (Circle.exp θ : ℂ).im = _
  rw [Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rfl

/-- `grp.homs.circle-models.proof-explicit-maps`. The first two clauses describe `𝕋` and `SO₂(ℝ)`;
then `Φ` with its inverse, `Ψ` with its values on `e^{iθ}`, the fact that the matrix of angle `θ`
acts on the plane as multiplication by `e^{iθ}`, and the composite. -/
theorem circle_models :
    (∀ z : ℂ, (∃ w : Circle, (w : ℂ) = z) ↔ z * conj z = 1) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ∈ specialOrthogonalGroup (Fin 2) ℝ ↔ Aᵀ * A = 1 ∧ A.det = 1) ∧
    ∃ (Φ : Multiplicative (ℝ ⧸ Zr) ≃* Circle) (Ψ : Circle ≃* specialOrthogonalGroup (Fin 2) ℝ),
      (∀ t : ℝ, (Φ (Multiplicative.ofAdd (t : ℝ ⧸ Zr)) : ℂ) = Complex.exp (2 * π * I * t)) ∧
      (∀ (t : ℝ) (z : Circle), (z : ℂ) = Complex.exp (2 * π * I * t) →
        Φ.symm z = Multiplicative.ofAdd (t : ℝ ⧸ Zr)) ∧
      (∀ z : Circle, (Ψ z : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]) ∧
      (∀ (θ : ℝ) (z : Circle), (z : ℂ) = Complex.exp (I * θ) →
        (Ψ z : Matrix (Fin 2) (Fin 2) ℝ) =
          !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) ∧
      (∀ (θ : ℝ) (v : ℂ),
        !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *ᵥ ![v.re, v.im] =
          ![(Complex.exp (I * θ) * v).re, (Complex.exp (I * θ) * v).im]) ∧
      ∀ t : ℝ, ((Φ.trans Ψ) (Multiplicative.ofAdd (t : ℝ ⧸ Zr)) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (2 * π * t), -Real.sin (2 * π * t);
           Real.sin (2 * π * t), Real.cos (2 * π * t)] := by
  let Φ := MulEquiv.ofBijective phiHom phiHom_bijective
  let Ψ := MulEquiv.ofBijective psiHom psiHom_bijective
  have hΦ : ∀ t : ℝ, Φ (Multiplicative.ofAdd (t : ℝ ⧸ Zr)) = Circle.exp (2 * π * t) :=
    fun _ => rfl
  have hΦ' : ∀ t : ℝ, (Φ (Multiplicative.ofAdd (t : ℝ ⧸ Zr)) : ℂ) =
      Complex.exp (2 * π * I * t) := by
    intro t
    rw [hΦ, Circle.coe_exp]
    congr 1
    push_cast
    ring
  refine ⟨mem_circle, mem_SO2, Φ, Ψ, hΦ', fun t z hz => ?_, fun _ => rfl, fun θ z hz => ?_,
    fun θ v => ?_, fun t => ?_⟩
  · rw [MulEquiv.symm_apply_eq]
    exact Circle.ext (hz.trans (hΦ' t).symm)
  · obtain rfl : z = Circle.exp θ := Circle.ext (by rw [hz, Circle.coe_exp, mul_comm])
    exact psi_exp θ
  · rw [mul_comm I, mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · exact psi_exp (2 * π * t)

/-! ## Counting homomorphisms out of a cyclic group -/

/-- `grp.homs.counting-homs-from-cyclic.proof-read-off`. Existence and uniqueness of a homomorphism
with a given value at the generator give the bijections; injectivity is read off by comparing the
`n` elements of the source with the `|h|` elements of the image `⟨h⟩`. -/
theorem counting_homs {H : Type*} [Group H] :
    Function.Bijective (fun φ : Multiplicative ℤ →* H => φ (Multiplicative.ofAdd 1)) ∧
    ∀ {C : Type*} [Group C] (a : C) (n : ℕ), 0 < n → Subgroup.zpowers a = ⊤ → orderOf a = n →
      Set.BijOn (fun φ : C →* H => φ a) Set.univ {x | x ^ n = 1} ∧
      (∀ x : H, x ^ n = 1 ↔ orderOf x ∣ n) ∧
      (∀ φ : C →* H, Function.Injective φ ↔ orderOf (φ a) = n) ∧
      Set.BijOn (fun φ : C →* H => φ a) {φ | Function.Injective φ} {x | orderOf x = n} ∧
      (Finite H → Nat.card (C →* H) = Nat.card {x : H // x ^ n = 1} ∧
        Nat.card {φ : C →* H // Function.Injective φ} = Nat.card {x : H // orderOf x = n}) := by
  refine ⟨⟨fun φ ψ h => MonoidHom.ext_mint h, fun h => ⟨zpowersHom H h, by simp⟩⟩, ?_⟩
  intro C _ a n hn gen ha
  have mem : ∀ x, x ∈ Subgroup.zpowers a := fun x => gen ▸ Subgroup.mem_top x
  have cardC : Nat.card C = n := by rw [← ha, ← Nat.card_zpowers, gen, Subgroup.card_top]
  have finC : Finite C := Nat.finite_of_card_ne_zero (by omega)
  -- a homomorphism is determined by its value at `a`
  have uniq : ∀ φ ψ : C →* H, φ a = ψ a → φ = ψ := by
    intro φ ψ h
    ext x
    obtain ⟨k, rfl⟩ := mem x
    simp only [map_zpow, h]
  -- the values are the solutions of `x ^ n = 1`
  have onto : ∀ h : H, h ^ n = 1 → ∃ φ : C →* H, φ a = h := fun h hh =>
    ⟨monoidHomOfForallMemZpowers mem (ha ▸ orderOf_dvd_of_pow_eq_one hh),
      monoidHomOfForallMemZpowers_apply_gen mem _⟩
  have inj : ∀ φ : C →* H, Function.Injective φ ↔ orderOf (φ a) = n := by
    intro φ
    have img : φ.range = Subgroup.zpowers (φ a) := by
      rw [MonoidHom.range_eq_map, ← gen, MonoidHom.map_zpowers]
    have cardImg : Nat.card (Set.range φ) = orderOf (φ a) := by
      rw [← Nat.card_zpowers, ← img]
      rfl
    rw [← cardImg, ← cardC]
    constructor
    · exact fun h => Nat.card_range_of_injective h
    · intro h
      have surj : Function.Surjective (Set.rangeFactorization φ) :=
        Set.rangeFactorization_surjective
      have bij := (Nat.bijective_iff_surjective_and_card _).mpr ⟨surj, h.symm⟩
      exact fun x y hxy => bij.1 (Subtype.ext hxy)
  have first : Set.BijOn (fun φ : C →* H => φ a) Set.univ {x | x ^ n = 1} := by
    refine ⟨fun φ _ => ?_, fun φ _ ψ _ h => uniq φ ψ h, fun h hh => ?_⟩
    · change φ a ^ n = 1
      rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
    · obtain ⟨φ, hφ⟩ := onto h hh
      exact ⟨φ, trivial, hφ⟩
  have second : Set.BijOn (fun φ : C →* H => φ a) {φ | Function.Injective φ}
      {x | orderOf x = n} := by
    refine ⟨fun φ hφ => (inj φ).mp hφ, fun φ _ ψ _ h => uniq φ ψ h, fun h hh => ?_⟩
    have hh' : orderOf h = n := hh
    obtain ⟨φ, hφ⟩ := onto h (hh' ▸ pow_orderOf_eq_one h)
    exact ⟨φ, (inj φ).mpr (hφ.symm ▸ hh'), hφ⟩
  refine ⟨first, fun x => orderOf_dvd_iff_pow_eq_one.symm, inj, second, fun _ => ⟨?_, ?_⟩⟩
  · exact (Nat.card_congr (Equiv.Set.univ (C →* H))).symm.trans (Nat.card_congr (first.equiv _))
  · exact Nat.card_congr (second.equiv _)

end Arche.Lessons.GroupProofs.Homomorphisms.CircleModelsAndCyclicSources
