import Arche.Lessons.ModularRepresentations.PGroups
import Arche.Lessons.ModularRepresentations.Simple

namespace Arche.Lessons.ModularRepresentations.SlTwo

open Module Shared Matrix
open scoped MonoidAlgebra
noncomputable section
universe u

/-- `SL₂(F_p)`. -/
abbrev SL (p : ℕ) := SpecialLinearGroup (Fin 2) (ZMod p)

/-! ### Forms in two variables -/
section Forms
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]

/-- The inclusion `F_p → K`. -/
abbrev inc : ZMod p →+* K := ZMod.castHom dvd_rfl K

/-- `f(X, Y) ↦ f(aX + cY, bX + dY)`. -/
def shift (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (inc p K (g 0 0)) * X 0 + C (inc p K (g 1 0)) * X 1,
    C (inc p K (g 0 1)) * X 0 + C (inc p K (g 1 1)) * X 1]

variable {p K}
theorem shift_X0 (g) : shift p K g (X 0) =
    C (inc p K (g 0 0)) * X 0 + C (inc p K (g 1 0)) * X 1 := by simp [shift]
theorem shift_X1 (g) : shift p K g (X 1) =
    C (inc p K (g 0 1)) * X 0 + C (inc p K (g 1 1)) * X 1 := by simp [shift]

theorem shift_mul (g h) : shift p K (g * h) = (shift p K g).comp (shift p K h) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hC (g) (c : K) : shift p K g (C c) = C c := (shift p K g).commutes c
  fin_cases i
  · change shift p K _ (X 0) = shift p K g (shift p K h (X 0))
    rw [shift_X0, shift_X0, map_add, map_mul, map_mul, hC, hC, shift_X0, shift_X1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  · change shift p K _ (X 1) = shift p K g (shift p K h (X 1))
    rw [shift_X1, shift_X1, map_add, map_mul, map_mul, hC, hC, shift_X0, shift_X1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring

theorem shift_one : shift p K 1 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change shift p K 1 (X 0) = X 0
    rw [shift_X0]; simp
  · change shift p K 1 (X 1) = X 1
    rw [shift_X1]; simp

theorem shift_homogeneous (g) {r : ℕ} {f : MvPolynomial (Fin 2) K} (hf : f ∈ homogeneousSubmodule _ K r) :
    shift p K g f ∈ homogeneousSubmodule (Fin 2) K r := by
  have l (c : K) (i : Fin 2) : (C c * X i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X K i)
  have hx (i : Fin 2) : (shift p K g (X i)).IsHomogeneous 1 := by
    fin_cases i
    · change (shift p K g (X 0)).IsHomogeneous 1
      rw [shift_X0]; exact (l _ 0).add (l _ 1)
    · change (shift p K g (X 1)).IsHomogeneous 1
      rw [shift_X1]; exact (l _ 0).add (l _ 1)
  have e : shift p K g = aeval fun i => shift p K g (X i) := aeval_unique _
  have h := ((mem_homogeneousSubmodule r f).mp hf).aeval (fun i => shift p K g (X i)) hx
  rw [← e, one_mul] at h
  exact (mem_homogeneousSubmodule r _).mpr h

variable (p K)
/-- The action of `SL₂(F_p)` on the forms of degree `r`. -/
def rep (r : ℕ) : Representation K (SL p) (homogeneousSubmodule (Fin 2) K r) where
  toFun g := (shift p K g.val).toLinearMap.restrict fun _ hf => shift_homogeneous g.val hf
  map_one' := by
    ext1 f
    exact Subtype.ext (by change shift p K 1 f.1 = f.1; rw [shift_one]; rfl)
  map_mul' g h := by
    ext1 f
    exact Subtype.ext (by
      change shift p K (g.val * h.val) f.1 = shift p K g.val (shift p K h.val f.1)
      rw [shift_mul]; rfl)

/-- The module `V_r`. -/
abbrev V (r : ℕ) := (rep p K r).asModule

variable {p}
/-- The monomial `X^(r-j) Y^j`. -/
def mon (r j : ℕ) : MvPolynomial (Fin 2) K := X 0 ^ (r - j) * X 1 ^ j

theorem mon_mem {r j : ℕ} (h : j ≤ r) : mon K r j ∈ homogeneousSubmodule (Fin 2) K r := by
  have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) (r - j)).mul (isHomogeneous_X_pow (1 : Fin 2) j)
  rwa [Nat.sub_add_cancel h] at this

/-- The exponents of `X^(r-j) Y^j`. -/
def ex (r j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (r - j) + Finsupp.single 1 j

theorem mon_eq (r j : ℕ) : mon K r j = monomial (ex r j) 1 := by
  rw [mon, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, ex]

theorem ex_one (r j : ℕ) : ex r j 1 = j := by simp [ex]
theorem ex_zero (r j : ℕ) : ex r j 0 = r - j := by simp [ex]

/-- A form is the sum of its monomials `c_j X^(r-j) Y^j`. -/
theorem expand {r : ℕ} {f : MvPolynomial (Fin 2) K} (hf : f ∈ homogeneousSubmodule _ K r) :
    f = ∑ j : Fin (r + 1), f.coeff (ex r j) • mon K r j := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, mon_eq, coeff_monomial, smul_eq_mul]
  by_cases hd : d 0 + d 1 = r
  · have e : ex r (d 1) = d := by
      ext i; fin_cases i
      · change ex r (d 1) 0 = d 0
        rw [ex_zero]; omega
      · exact ex_one r _
    rw [Finset.sum_eq_single ⟨d 1, by omega⟩]
    · simp [e]
    · intro j _ hj
      have : ex r j ≠ d := fun h => hj (Fin.ext ((ex_one r j).symm.trans (DFunLike.congr_fun h 1)))
      simp [this.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have z : f.coeff d = 0 := by
      refine ((mem_homogeneousSubmodule r f).mp hf).coeff_eq_zero ?_
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    rw [z]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ex r j ≠ d := fun h => hd (by rw [← h, ex_one, ex_zero]; omega)
    simp [this.symm]

/-- `V_r` has dimension `r + 1`. -/
theorem finrank_forms (r : ℕ) : finrank K (homogeneousSubmodule (Fin 2) K r) = r + 1 := by
  classical
  let T : (Fin (r + 1) → K) →ₗ[K] homogeneousSubmodule (Fin 2) K r :=
    Fintype.linearCombination K fun j => ⟨mon K r j, mon_mem K (Nat.lt_succ_iff.mp j.2)⟩
  have hT (c) : (T c).1 = ∑ j, c j • mon K r j := by
    simp [T, Fintype.linearCombination_apply]
  have co (c) (i : Fin (r + 1)) : (T c).1.coeff (ex r i) = c i := by
    rw [hT, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp [mon_eq]
    · intro j _ hj
      have : ex r j ≠ ex r i := fun h => hj (Fin.ext (by rw [← ex_one r j, h, ex_one]))
      simp [mon_eq, coeff_monomial, this.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have b : Function.Bijective T := by
    constructor
    · intro c d h
      funext i
      rw [← co c, ← co d, h]
    · intro f
      exact ⟨fun j => f.1.coeff (ex r j), Subtype.ext ((hT _).trans (expand K f.2).symm)⟩
  rw [← (LinearEquiv.ofBijective T b).finrank_eq, finrank_fin_fun]

/-! ### Step 1: `V_r` is simple for `r < p` -/

/-- The matrices with `a = d = 1`, `c = 0`. -/
def upper (p : ℕ) : Multiplicative (ZMod p) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun b := !![1, b.toAdd; 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' b c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- A subspace of the forms of degree `r < p` that is not 0 and is mapped to itself by the matrices
of determinant 1 is everything. -/
theorem forms_simple {r : ℕ} (hr : r < p) (U : Submodule K (MvPolynomial (Fin 2) K))
    (hU : U ≤ homogeneousSubmodule (Fin 2) K r) (h0 : U ≠ ⊥)
    (st : ∀ g : Matrix (Fin 2) (Fin 2) (ZMod p), g.det = 1 → ∀ f ∈ U, shift p K g f ∈ U) :
    U = homogeneousSubmodule (Fin 2) K r := by
  have hp := (Fact.out : p.Prime)
  have incinj : Function.Injective (inc p K) := (inc p K).injective
  -- a form in `U` that is fixed by the matrices of `upper`
  obtain ⟨f, fU, f0, fix⟩ : ∃ f ∈ U, f ≠ 0 ∧ ∀ b, shift p K (upper p b) f = f := by
    let ρ : Representation K (Multiplicative (ZMod p)) U :=
      { toFun := fun b => (shift p K (upper p b)).toLinearMap.restrict fun f hf =>
          st _ (by simp [upper, Matrix.det_fin_two]) f hf
        map_one' := by
          ext1 f
          exact Subtype.ext (by
            change shift p K (upper p 1) f.1 = f.1
            rw [map_one, shift_one]; rfl)
        map_mul' := fun b c => by
          ext1 f
          exact Subtype.ext (by
            change shift p K (upper p (b * c)) f.1 = shift p K (upper p b) (shift p K (upper p c) f.1)
            rw [map_mul, shift_mul]; rfl) }
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h0
    have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
    have pg : IsPGroup p (Multiplicative (ZMod p)) :=
      IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    obtain ⟨v, hv, hf⟩ := PGroups.fixedVector p K pg ρ.asModule
    refine ⟨(ρ.asModuleEquiv v).1, (ρ.asModuleEquiv v).2, fun h => hv ?_, fun b => ?_⟩
    · exact ρ.asModuleEquiv.injective ((Subtype.ext h).trans (map_zero _).symm)
    · have h := ρ.asModuleEquiv_map_smul (MonoidAlgebra.single b 1) v
      rw [Representation.asAlgebraHom_single_one, hf b] at h
      exact (congrArg Subtype.val h).symm
  have fh := hU fU
  -- `f(1, Y) - f(1, 0)` has degree less than `p` and is 0 on `F_p`
  let c (j : ℕ) : K := f.coeff (ex r j)
  let φ : Polynomial K := ∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have ev (y : K) : eval ![1, y] f = φ.eval y := by
    conv_lhs => rw [expand K fh]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mon, c, smul_eval]
  have same (b : ZMod p) : φ.eval (inc p K b) = φ.eval 0 := by
    rw [← ev, ← ev]
    conv_rhs => rw [← fix (Multiplicative.ofAdd b)]
    have : (aeval ![(1 : K), 0]).comp (shift p K (upper p (Multiplicative.ofAdd b))) =
        (aeval ![(1 : K), inc p K b] : MvPolynomial (Fin 2) K →ₐ[K] K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change aeval ![(1 : K), 0] (shift p K _ (X 0)) = aeval _ (X 0)
        rw [shift_X0]; simp [upper]
      · change aeval ![(1 : K), 0] (shift p K _ (X 1)) = aeval _ (X 1)
        rw [shift_X1]; simp [upper]
    exact (AlgHom.congr_fun this f).symm
  have deg : (φ - Polynomial.C (φ.eval 0)).natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le_of_le (m := r) (n := 0) ?_ (Polynomial.natDegree_C _).le)
      (by rw [max_eq_left (Nat.zero_le r)]; exact hr)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
  have zero : φ - Polynomial.C (φ.eval 0) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ incinj (fun b => ?_)
      (by rwa [ZMod.card])
    rw [Polynomial.eval_sub, Polynomial.eval_C, same, sub_self]
  have cz (j : Fin (r + 1)) (hj : j ≠ 0) : c j = 0 := by
    have h := congrArg (fun q : Polynomial K => q.coeff (j : ℕ)) zero
    have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp only [φ, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, hj', ite_false, sub_zero, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro i _ hi
      have : (j : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- so `f` is a multiple of `X^r`
  have fX : f = c 0 • X 0 ^ r := by
    conv_lhs => rw [expand K fh]
    rw [Finset.sum_eq_single 0]
    · simp [mon, c]
    · intro j _ hj
      change c j • _ = 0
      rw [cz j hj, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have c0 : c 0 ≠ 0 := fun h => f0 (by rw [fX, h, zero_smul])
  have XU : (X 0 ^ r : MvPolynomial (Fin 2) K) ∈ U := by
    have := U.smul_mem (c 0)⁻¹ fU
    rwa [fX, smul_smul, inv_mul_cancel₀ c0, one_smul] at this
  -- the images `(X + c Y)^r`
  let w (j : Fin (r + 1)) : MvPolynomial (Fin 2) K := (r.choose j : K) • mon K r j
  let y (i : Fin (r + 1)) : K := inc p K (i : ℕ)
  have im (i : Fin (r + 1)) : ∑ j : Fin (r + 1), y i ^ (j : ℕ) • w j ∈ U := by
    have h := st !![1, 0; ((i : ℕ) : ZMod p), 1] (by simp [Matrix.det_fin_two]) _ XU
    rw [map_pow, shift_X0] at h
    convert h using 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, one_mul, Matrix.cons_val_fin_one]
    rw [add_comm (X 0), add_pow, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, y, mon, MvPolynomial.smul_eq_C_mul, mul_pow, map_pow, map_natCast]
    ring
  -- Vandermonde
  have yinj : Function.Injective y := fun i j h => by
    have h := incinj h
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  have det : IsUnit (Matrix.vandermonde y).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr yinj)
  have wU (j : Fin (r + 1)) : w j ∈ U := by
    have e : w j = ∑ i, (Matrix.vandermonde y)⁻¹ j i • ∑ l : Fin (r + 1), y i ^ (l : ℕ) • w l := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have h (l : Fin (r + 1)) : ∑ i, (Matrix.vandermonde y)⁻¹ j i * y i ^ (l : ℕ) = (1 : Matrix _ _ K) j l := by
        rw [← Matrix.nonsing_inv_mul _ det, Matrix.mul_apply]
        rfl
      simp [h, Matrix.one_apply]
    rw [e]
    exact U.sum_mem fun i _ => U.smul_mem _ (im i)
  have monU (j : Fin (r + 1)) : mon K r j ∈ U := by
    have b0 : (r.choose j : K) ≠ 0 := fun h => by
      have d := (CharP.cast_eq_zero_iff K p _).mp h
      have : p ∣ r.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp j.2), mul_assoc]
        exact d.mul_right _
      exact absurd (hp.dvd_factorial.mp this) (by omega)
    have := U.smul_mem (r.choose j : K)⁻¹ (wU j)
    rwa [smul_smul, inv_mul_cancel₀ b0, one_smul] at this
  refine le_antisymm hU fun q hq => ?_
  rw [expand K hq]
  exact U.sum_mem fun j _ => U.smul_mem _ (monU j)

variable (p)
/-- The action on `V_r`. -/
theorem act (r : ℕ) (g : SL p) (x : V p K r) :
    ((rep p K r).asModuleEquiv ((MonoidAlgebra.single g 1 : K[SL p]) • x)).1 =
      shift p K g.val ((rep p K r).asModuleEquiv x).1 := by
  have h := (rep p K r).asModuleEquiv_map_smul (MonoidAlgebra.single g 1) x
  rw [Representation.asAlgebraHom_single_one] at h
  exact congrArg Subtype.val h

/-- Step 1. -/
theorem simple (r : ℕ) (hr : r < p) : IsSimpleModule K[SL p] (V p K r) := by
  let e := (rep p K r).asModuleEquiv
  have dim : finrank K (V p K r) = r + 1 := e.finrank_eq.trans (finrank_forms K r)
  have : Nontrivial (V p K r) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun W => ?_ }
  let j : V p K r →ₗ[K] MvPolynomial (Fin 2) K :=
    (homogeneousSubmodule (Fin 2) K r).subtype ∘ₗ e.toLinearMap
  have ji : Function.Injective j := Subtype.val_injective.comp e.injective
  refine or_iff_not_imp_left.mpr fun h0 => ?_
  have h := forms_simple K hr ((W.restrictScalars K).map j) (by
      rintro _ ⟨x, -, rfl⟩; exact (e x).2) (fun h => h0 (by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ji ?_
      have : j x ∈ (W.restrictScalars K).map j := ⟨x, hx, rfl⟩
      rw [h] at this
      rw [(Submodule.mem_bot K).mp this, map_zero])) (by
      rintro g hg _ ⟨x, hx, rfl⟩
      exact ⟨_, W.smul_mem (MonoidAlgebra.single ⟨g, hg⟩ 1) hx, act p K r ⟨g, hg⟩ x⟩)
  refine top_unique fun x _ => ?_
  have : j x ∈ (W.restrictScalars K).map j := by rw [h]; exact (e x).2
  obtain ⟨y, hy, hxy⟩ := this
  exact ji hxy ▸ hy

end Forms

/-! ### Step 2: the p-regular classes -/
section Classes
open Polynomial
variable {p : ℕ} [Fact p.Prime]

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

/-- `g² = t g - 1`. -/
theorem sq_eq (g : Mat p) (h : g.det = 1) : g * g = g.trace • g - 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;>
    first | linear_combination -h | ring

/-- The polynomial `x² - t x + 1` is 0 at `g`. -/
theorem aeval_char (g : Mat p) (h : g.det = 1) :
    aeval g (X ^ 2 - C g.trace * X + 1 : (ZMod p)[X]) = 0 := by
  simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, map_one, sq, sq_eq g h]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  abel

/-- If `t ≠ ±2`, the polynomial `x² - t x + 1` has no double zeros. -/
theorem sep {t : ZMod p} (h1 : t ≠ 2) (h2 : t ≠ -2) : (X ^ 2 - C t * X + 1 : (ZMod p)[X]).Separable := by
  have d : 4 - t ^ 2 ≠ 0 := by
    have : 4 - t ^ 2 = -((t - 2) * (t + 2)) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr h1) (fun h => h2 (eq_neg_of_add_eq_zero_left h)))
  refine ⟨C (4 - t ^ 2)⁻¹ * 4, -C (4 - t ^ 2)⁻¹ * (2 * X - C t), ?_⟩
  have e : derivative (X ^ 2 - C t * X + 1 : (ZMod p)[X]) = 2 * X - C t := by
    simp [one_add_one_eq_two]
    exact map_ofNat C 2
  have u : C (4 - t ^ 2)⁻¹ * (4 - C t ^ 2) = 1 := by
    have : (4 - C t ^ 2 : (ZMod p)[X]) = C (4 - t ^ 2) := by
      simp
      exact (map_ofNat C 4).symm
    rw [this, ← C_mul, inv_mul_cancel₀ d, C_1]
  rw [e]
  linear_combination u

/-- If the minimal polynomial has no double zeros and `q(g)` is nilpotent, `q(g) = 0`. This is how
it is used that `g` is diagonalisable over a larger field. -/
theorem reduced {g : Mat p} {f : (ZMod p)[X]} (hf : f.Separable) (hg : aeval g f = 0) {q : (ZMod p)[X]}
    {n : ℕ} (hq : aeval g q ^ n = 0) : aeval g q = 0 := by
  have sq : Squarefree (minpoly (ZMod p) g) := hf.squarefree.squarefree_of_dvd (minpoly.dvd _ _ hg)
  have d : minpoly (ZMod p) g ∣ q ^ (n + 1) := minpoly.dvd _ _ (by rw [map_pow, pow_succ, hq, zero_mul])
  have := (sq.dvd_pow_iff_dvd (Nat.succ_ne_zero n)).mp d
  exact aeval_eq_zero_of_dvd_aeval_eq_zero this (minpoly.aeval _ _)

theorem val_pow (g : SL p) (n : ℕ) : (g ^ n).val = g.val ^ n := Matrix.SpecialLinearGroup.coe_pow g n

/-- A p-regular element with the trace `2ε`, `ε = ±1`, is `ε`: `x^m - 1` has no double zeros, and
both eigenvalues are `ε`. -/
theorem eq_scalar (g : SL p) (hg : ¬ p ∣ orderOf g) {e : ZMod p} (he : e * e = 1)
    (ht : g.val.trace = 2 * e) : g.val = e • 1 := by
  have m0 : ((orderOf g : ℕ) : ZMod p) ≠ 0 := fun h => hg ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hs : (X ^ orderOf g - C 1 : (ZMod p)[X]).Separable :=
    separable_X_pow_sub_C 1 m0 one_ne_zero
  have h1 : aeval g.val (X ^ orderOf g - C 1 : (ZMod p)[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, ← val_pow, pow_orderOf_eq_one, C_1, map_one]
    exact sub_self _
  have h2 : aeval g.val (X - C e : (ZMod p)[X]) ^ 2 = 0 := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sq, mul_sub, sub_mul, sub_mul,
      sq_eq g.val g.2, ht]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, he, two_mul, add_smul,
      one_smul]
    abel
  have h := reduced hs h1 h2
  rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_eq_smul_one] at h

/-- If `t ≠ ±2`, the order of `g` is not divisible by `p`. -/
theorem regular_of_trace (g : SL p) (h1 : g.val.trace ≠ 2) (h2 : g.val.trace ≠ -2) :
    ¬ p ∣ orderOf g := by
  have hp := (Fact.out : p.Prime)
  rintro ⟨n, hn⟩
  have pos : 0 < orderOf g := orderOf_pos g
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have q : aeval g.val (X ^ n - 1 : (ZMod p)[X]) ^ p = 0 := by
    rw [← map_pow, sub_pow_char, one_pow, ← pow_mul, mul_comm n, ← hn, map_sub, map_pow, aeval_X,
      ← val_pow, pow_orderOf_eq_one, map_one]
    exact sub_self _
  have h := reduced (sep h1 h2) (aeval_char g.val g.2) q
  rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero, ← val_pow] at h
  have := orderOf_dvd_of_pow_eq_one (x := g) (n := n) (Subtype.ext h)
  have := Nat.le_of_dvd n0 this
  rw [hn] at this
  exact absurd (Nat.le_of_mul_le_mul_right (by rwa [one_mul]) n0) (not_le.mpr hp.one_lt)

/-- The matrix `g_t`. -/
def gt (t : ZMod p) : SL p := ⟨!![0, -1; 1, t], by simp [Matrix.det_fin_two]⟩

/-- There is a vector `v` such that `v, gv` is a basis, if `g` is not a multiple of 1. In this basis
`g` has the matrix `g_t`. -/
theorem conj_gl (g : Mat p) (h : g.det = 1) (hs : ∀ e : ZMod p, g ≠ e • 1) :
    ∃ b : Mat p, b.det ≠ 0 ∧ g * b = b * (gt g.trace).val := by
  have basis : ∃ x y : ZMod p, x * (g 1 0 * x + g 1 1 * y) - (g 0 0 * x + g 0 1 * y) * y ≠ 0 := by
    by_contra! H
    have a := H 1 0
    have b := H 0 1
    have c := H 1 1
    simp only [mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
      neg_eq_zero] at a b c
    rw [a, b, zero_add, add_zero, sub_eq_zero] at c
    refine hs (g 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c]
  obtain ⟨x, y, hv⟩ := basis
  refine ⟨!![x, g 0 0 * x + g 0 1 * y; y, g 1 0 * x + g 1 1 * y], ?_, ?_⟩
  · rwa [Matrix.det_fin_two_of]
  · rw [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gt, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
    · linear_combination (-x) * h
    · linear_combination (-y) * h

/-- The form `u² + t u w + w²` takes every nonzero value, if `t ≠ ±2`. -/
theorem norm_form {t : ZMod p} (h1 : t ≠ 2) (h2 : t ≠ -2) (d : ZMod p) (hd : d ≠ 0) :
    ∃ u w : ZMod p, u ^ 2 + t * u * w + w ^ 2 = d := by
  have hp := (Fact.out : p.Prime)
  let f : (ZMod p)[X] := X ^ 2 - C t * X + 1
  have fdeg : f.natDegree = 2 := by
    have : f = C 1 * X ^ 2 + C (-t) * X + C 1 := by simp [f, sub_eq_add_neg]
    rw [this]; exact natDegree_quadratic one_ne_zero
  by_cases root : ∃ l, f.IsRoot l
  · -- the eigenvalues are in `F_p`: the two factors are arbitrary
    obtain ⟨l, hl⟩ := root
    have hl : l ^ 2 - t * l + 1 = 0 := by simpa [f, IsRoot] using hl
    have ne : l - (t - l) ≠ 0 := fun h => by
      have ht : t = 2 * l := by linear_combination -h
      have : (l - 1) * (l + 1) = 0 := by rw [ht] at hl; linear_combination -hl
      rcases mul_eq_zero.mp this with h | h
      · exact h1 (by rw [ht, sub_eq_zero.mp h, mul_one])
      · exact h2 (by rw [ht, eq_neg_of_add_eq_zero_left h]; ring)
    -- solve `u + w λ = d`, `u + w (t - λ) = 1`
    obtain ⟨w, hw⟩ : ∃ w, w * (l - (t - l)) = d - 1 := ⟨(d - 1) / (l - (t - l)), div_mul_cancel₀ _ ne⟩
    refine ⟨d - w * l, w, ?_⟩
    have a : d - w * l + w * (t - l) = 1 := by linear_combination -hw
    linear_combination d * a + w ^ 2 * hl
  · -- otherwise it is the norm `z^(p+1)` of `z = u + w λ` in the field with `p²` elements
    have irr : Irreducible f := (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega)
      (by omega)).mpr (Multiset.eq_zero_of_forall_notMem fun l hl => root ⟨l, (mem_roots'.mp hl).2⟩)
    have : Fact (Irreducible f) := ⟨irr⟩
    let L := AdjoinRoot f
    let l : L := AdjoinRoot.root f
    let ι := algebraMap (ZMod p) L
    have ιinj : Function.Injective ι := ι.injective
    have hl : l ^ 2 - ι t * l + 1 = 0 := by
      have := AdjoinRoot.eval₂_root f
      simp only [f, eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, eval₂_one] at this
      exact this
    let pb := AdjoinRoot.powerBasis irr.ne_zero
    have dim : finrank (ZMod p) L = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, fdeg]
    have : Module.Finite (ZMod p) L := pb.finite
    have : Finite L := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite L
    have card : Fintype.card L = p ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), dim, ZMod.card]
    have : CharP L p := charP_of_injective_algebraMap ιinj p
    -- every element is `u + w λ`
    have coord (z : L) : ∃ u w : ZMod p, z = ι u + ι w * l := by
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      have fm : f.Monic := by
        have : f = C 1 * X ^ 2 + C (-t) * X + C 1 := by simp [f, sub_eq_add_neg]
        rw [Monic, this, leadingCoeff_quadratic one_ne_zero]
      have e : AdjoinRoot.mk f q = AdjoinRoot.mk f (q %ₘ f) := by
        rw [AdjoinRoot.mk_eq_mk]
        exact ⟨q /ₘ f, by rw [sub_eq_iff_eq_add, add_comm]; exact (modByMonic_add_div q f).symm⟩
      have dg : (q %ₘ f).natDegree ≤ 1 := by
        have := natDegree_modByMonic_lt q fm (fun h => by rw [h, natDegree_one] at fdeg; omega)
        omega
      rw [e, eq_X_add_C_of_natDegree_le_one dg]
      refine ⟨(q %ₘ f).coeff 0, (q %ₘ f).coeff 1, ?_⟩
      rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
      rfl
    -- the Frobenius map sends `λ` to the other root `t - λ`
    have fr (a : ZMod p) : ι a ^ p = ι a := by rw [← map_pow, ZMod.pow_card]
    have lp : l ^ p = ι t - l := by
      have h := congrArg (· ^ p) hl
      simp only [add_pow_char, sub_pow_char, one_pow, mul_pow, fr, zero_pow hp.ne_zero] at h
      rw [← pow_mul, mul_comm 2, pow_mul] at h
      have : (l ^ p - l) * (l ^ p - (ι t - l)) = 0 := by linear_combination h - hl
      refine sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left fun h => ?_)
      -- `λ` is not in `F_p`
      have roots : l ∈ Set.range ι := by
        classical
        by_contra hr
        let s : Finset L := insert l (Finset.univ.image ι)
        have cs : s.card = p + 1 := by
          rw [Finset.card_insert_of_notMem (by simpa using hr), Finset.card_image_of_injective _ ιinj,
            Finset.card_univ, ZMod.card]
        have dq := natDegree_X_pow_sub_X (R := L) hp.one_lt
        have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (X ^ p - X : L[X]) s (fun x hx => by
          rw [eval_sub, eval_pow, eval_X]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            rw [fr, sub_self]) (by rw [dq, cs]; omega)
        exact X_pow_sub_X_ne_zero (R := L) hp.one_lt this
      obtain ⟨a, ha⟩ := roots
      refine root ⟨a, ιinj ?_⟩
      rw [map_zero]
      simpa [f, ← ha, ← map_pow, ← map_mul, ← map_sub] using hl
    -- `z ↦ z^(p+1)` maps the cyclic group of order `p² - 1` onto the subgroup of order `p - 1`
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Lˣ)
    let D : Lˣ := Units.map ι.toMonoidHom (Units.mk0 d hd)
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite γ).mem_powers_iff_mem_zpowers.mpr (hγ D)
    have Dp : D ^ (p - 1) = 1 := by
      rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
    have ord : orderOf γ = (p + 1) * (p - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_units, Nat.card_eq_fintype_card, card,
        ← Nat.sq_sub_sq, one_pow]
    have dvd : p + 1 ∣ k := by
      have hk : γ ^ k = D := hk
      rw [← hk, ← pow_mul] at Dp
      have := orderOf_dvd_of_pow_eq_one Dp
      rw [ord] at this
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hp.one_lt) this
    obtain ⟨m, rfl⟩ := dvd
    obtain ⟨u, w, hz⟩ := coord (γ ^ m : Lˣ).val
    refine ⟨u, w, ιinj ?_⟩
    have e : ((γ ^ m : Lˣ).val) ^ (p + 1) = ι d := by
      have hk : γ ^ ((p + 1) * m) = D := hk
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m, hk]
      rfl
    have e2 : (ι u + ι w * l) ^ (p + 1) = (ι u + ι w * (ι t - l)) * (ι u + ι w * l) := by
      rw [pow_succ, add_pow_char, mul_pow, fr, fr, lp]
    rw [← e, hz, e2]
    simp only [map_add, map_mul, map_pow]
    linear_combination (ι w ^ 2) * hl

/-- Two elements of `SL₂(F_p)` with the same trace `t ≠ ±2` are conjugate, since both are conjugate
to `g_t`. -/
theorem conj_sl (g : SL p) (h1 : g.val.trace ≠ 2) (h2 : g.val.trace ≠ -2) :
    IsConj (gt g.val.trace) g := by
  set t := g.val.trace with ht
  have ns (e : ZMod p) : g.val ≠ e • 1 := fun h => by
    have d := g.2
    rw [h, Matrix.det_fin_two] at d
    have d : e * e = 1 := by simpa using d
    have tr : t = 2 * e := by rw [ht, h]; simp; ring
    have : (e - 1) * (e + 1) = 0 := by linear_combination d
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (by rw [tr, sub_eq_zero.mp h, mul_one])
    · exact h2 (by rw [tr, eq_neg_of_add_eq_zero_left h]; ring)
  obtain ⟨b, hb, e⟩ := conj_gl g.val g.2 ns
  -- multiply on the right by `u + w g_t`, which commutes with `g_t`
  obtain ⟨u, w, huw⟩ := norm_form h1 h2 (b.det)⁻¹ (inv_ne_zero hb)
  let c : Mat p := u • 1 + w • (gt t).val
  have dc : c.det = (b.det)⁻¹ := by
    rw [← huw, Matrix.det_fin_two]
    simp [c, gt]
    ring
  have cc : c * (gt t).val = (gt t).val * c := by
    simp only [c, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  let h : SL p := ⟨b * c, by rw [Matrix.det_mul, dc, mul_inv_cancel₀ hb]⟩
  refine isConj_iff.mpr ⟨h, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change b * c * (gt t).val = g.val * (b * c)
  rw [mul_assoc, cc, ← mul_assoc, ← e, mul_assoc]

variable (p) in
/-- Step 2: there are exactly `p` conjugacy classes of p-regular elements: the trace is a bijection
to `F_p`. -/
theorem card_classes : Nat.card (RegularClasses p (SL p)) = p := by
  have hp := (Fact.out : p.Prime)
  have inv (g h : SL p) (H : IsConj g h) : g.val.trace = h.val.trace := by
    obtain ⟨c, rfl⟩ := isConj_iff.mp H
    change _ = (c.val * g.val * (c⁻¹).val).trace
    rw [Matrix.trace_mul_comm, ← mul_assoc]
    have : (c⁻¹).val * c.val = 1 := congrArg Subtype.val (inv_mul_cancel c)
    rw [this, one_mul]
  let tr : RegularClasses p (SL p) → ZMod p := fun c =>
    Quotient.lift (fun g : SL p => g.val.trace) inv c.1
  have trm (g : SL p) (hg) : tr ⟨ConjClasses.mk g, hg⟩ = g.val.trace := rfl
  have bij : Function.Bijective tr := by
    constructor
    · rintro ⟨_, g, rfl, hg⟩ ⟨_, h, rfl, hh⟩ e
      rw [trm, trm] at e
      apply Subtype.ext
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      have sc (s : ZMod p) (hs : s * s = 1) (ht : g.val.trace = 2 * s) : IsConj g h := by
        have : g = h := Subtype.ext
          ((eq_scalar g hg hs ht).trans (eq_scalar h hh hs (e ▸ ht)).symm)
        rw [this]
      by_cases h1 : g.val.trace = 2
      · exact sc 1 (by ring) (by rw [h1, mul_one])
      by_cases h2 : g.val.trace = -2
      · exact sc (-1) (by ring) (by rw [h2]; ring)
      · have a := conj_sl g h1 h2
        have b := conj_sl h (e ▸ h1) (e ▸ h2)
        rw [← e] at b
        exact a.symm.trans b
    · intro t
      have give (g : SL p) (hg : ¬ p ∣ orderOf g) (ht : g.val.trace = t) : ∃ c, tr c = t :=
        ⟨⟨ConjClasses.mk g, g, rfl, hg⟩, (trm g _).trans ht⟩
      have one : (1 : SL p).val.trace = 2 := by
        change (1 : Mat p).trace = 2
        simp
      have reg1 : ¬ p ∣ orderOf (1 : SL p) := by
        rw [orderOf_one]; exact fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)
      by_cases h1 : t = 2
      · exact give 1 reg1 (one.trans h1.symm)
      by_cases h2 : t = -2
      · by_cases p2 : p = 2
        · refine give 1 reg1 (one.trans ?_)
          have z : (2 : ZMod p) = 0 := by
            have := (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [p2])
            exact_mod_cast this
          rw [h2, z, neg_zero]
        · refine give (-1) (fun h => ?_) ?_
          · have o : orderOf (-1 : SL p) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [neg_one_sq])
            exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (h.trans o))
          · change (-(1 : Mat p)).trace = t
            rw [Matrix.trace_neg]
            exact (congrArg Neg.neg one).trans h2.symm
      · have ht : (gt t).val.trace = t := by simp [gt, Matrix.trace_fin_two]
        exact give (gt t) (regular_of_trace _ (by rwa [ht]) (by rwa [ht])) ht
  rw [Nat.card_congr (Equiv.ofBijective tr bij), Nat.card_zmod]
end Classes

/-! ### Step 3 -/
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]

/-- grp.modular-representations.sl-two.proof: `V_r` is the space of forms of degree `r` in two
variables with the action `(g f)(X, Y) = f(aX + cY, bX + dY)`, it has dimension `r + 1`, and
`V_0, …, V_(p-1)` is a complete list of the simple `K[SL₂(F_p)]`-modules without repetition. -/
theorem slTwo [IsAlgClosed K] :
    (∀ (r : ℕ) (a b c d : ZMod p) (h : (!![a, b; c, d] : Matrix _ _ (ZMod p)).det = 1) (x : V p K r),
      ((rep p K r).asModuleEquiv ((MonoidAlgebra.single (⟨!![a, b; c, d], h⟩ : SL p) 1 : K[SL p]) • x)).1 =
        MvPolynomial.aeval
          ![MvPolynomial.C (inc p K a) * MvPolynomial.X 0 + MvPolynomial.C (inc p K c) * MvPolynomial.X 1,
            MvPolynomial.C (inc p K b) * MvPolynomial.X 0 + MvPolynomial.C (inc p K d) * MvPolynomial.X 1]
          ((rep p K r).asModuleEquiv x).1) ∧
    (∀ r, finrank K (V p K r) = r + 1) ∧
    IsSimpleList K[SL p] (fun r : Fin p => V p K r) := by
  have dim (r : ℕ) : finrank K (V p K r) = r + 1 :=
    (rep p K r).asModuleEquiv.finrank_eq.trans (finrank_forms K r)
  have dist (i j : Fin p) (h : Nonempty (V p K i ≃ₗ[K[SL p]] V p K j)) : i = j := by
    have := (h.some.restrictScalars K).finrank_eq
    rw [dim, dim] at this
    exact Fin.ext (by omega)
  refine ⟨fun r a b c d h x => act p K r _ x, dim, fun r => simple p K r r.2, dist, fun m hm => ?_⟩
  -- there are exactly `p` simple modules
  obtain ⟨T, _, _, hT⟩ := (Simple.brauer.{u, 0, 0} p K (SL p)).1
  have ex (r : Fin p) : ∃ i, Nonempty (T i ≃ₗ[K[SL p]] V p K r) := by
    have := simple p K r r.2
    exact hT.complete (V p K r)
  choose f hf using ex
  have fi : Function.Injective f := fun i j h => dist i j (by
    obtain ⟨a⟩ := hf i
    rw [h] at a
    exact ⟨a.symm.trans (hf j).some⟩)
  have fs : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fi, by rw [Fintype.card_fin, Fintype.card_fin, card_classes]⟩).2
  obtain ⟨i, ⟨e⟩⟩ := hT.cover m hm
  obtain ⟨r, rfl⟩ := fs i
  exact ⟨r, ⟨(hf r).some.symm.trans e⟩⟩

end
end Arche.Lessons.ModularRepresentations.SlTwo
