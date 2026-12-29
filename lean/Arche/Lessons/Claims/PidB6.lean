import Arche.Lessons.Next.N9Grid.OnePolynomial
import Arche.Lessons.LinearSecond.Transpose
import Arche.Lessons.LinearSecond.FalseSimilar

/-!
# Claims of the reading `dev.mod.grid.similar.one-basis-or-two` and its drills

`charmatrix A` is Mathlib's name for `t I - A`; `delta M k` is the ideal of the `k × k` minors of
`M`, so `delta M k = Ideal.span {d}` says that `d` is their greatest common divisor.
-/

open Polynomial Matrix Module
open Arche.Lessons.ModulesPid.SmithUnique (delta Form uniqueness)
open Arche.Lessons.ModulesPid.RationalForm (Factors normal toBlocks Pieces act)
open Arche.Lessons.LinearSecond.FalseSimilar (invariant_factors)
open Arche.Lessons.Next.N9Grid.Similar (phi const phi_const phi_sum phi_surjective step2 carry Mod)
open Arche.Lessons.Next.N9Grid.OnePolynomial (delta_mono delta_full)
open Arche.Lessons.Next.N9Grid

namespace Arche.Lessons.Claims.PidB6

/-! ## m1 -/

/-- `m1`. -/
theorem symmetric_two {K : Type*} [Field K] (a b c d : K) :
    (b ≠ 0 → c ≠ 0 →
      diagonal ![c, b] * !![a, b; c, d] = (!![a, b; c, d])ᵀ * diagonal ![c, b]) ∧
    (c = 0 → b ≠ 0 →
      !![a - d, b; b, 0] * !![a, b; c, d] = (!![a, b; c, d])ᵀ * !![a - d, b; b, 0] ∧
      IsUnit !![a - d, b; b, 0]) := by
  have e : diagonal ![c, b] = !![c, 0; 0, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun _ _ => ?_, fun hc hb => ⟨?_, ?_⟩⟩
  · rw [e]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · subst hc; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
    simpa using hb

/-! ## m2 -/

/-- `m2`. -/
theorem in_relations {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (s : Finset ℕ) (v : ℕ → Fin n → R) (h : ∑ i ∈ s, (A ^ i) *ᵥ v i = 0) :
    ∃ w' : Fin n → R[X],
      (∑ i ∈ s, (X : R[X]) ^ i • fun j => C (v i j)) = charmatrix A *ᵥ w' := by
  have : (∑ i ∈ s, (X : R[X]) ^ i • const (v i)) ∈ LinearMap.ker (phi A) := by
    rw [LinearMap.mem_ker, phi_sum, h, map_zero]
  rw [step2] at this
  obtain ⟨w', hw⟩ := this
  exact ⟨w', hw.symm⟩

/-! ## m3 -/

/-- `m3`. `U = ∑ t^i U_i` over a finite set of exponents, `P = ∑ B^i U_i`. -/
theorem find_P {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (U V : (Matrix (Fin n) (Fin n) R[X])ˣ) (h : U.val * charmatrix A * V.val = charmatrix B)
    (s : Finset ℕ) (Ui : ℕ → Matrix (Fin n) (Fin n) R)
    (hU : U.val = ∑ i ∈ s, (X : R[X]) ^ i • (Ui i).map C) :
    IsUnit (∑ i ∈ s, B ^ i * Ui i) ∧
      (∑ i ∈ s, B ^ i * Ui i) * A = B * (∑ i ∈ s, B ^ i * Ui i) := by
  set P := ∑ i ∈ s, B ^ i * Ui i with hP
  let ψ : (Fin n → R[X]) →ₗ[R[X]] Mod B := (phi B).comp U.val.mulVecLin
  have hψ (v : Fin n → R) : ψ (const v) = AEval'.of B.mulVecLin (P *ᵥ v) := by
    have e : U.val *ᵥ const v = ∑ i ∈ s, (X : R[X]) ^ i • const (Ui i *ᵥ v) := by
      rw [hU, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec]
      congr 1
      funext j
      simp [const, Matrix.mulVec, dotProduct]
    change phi B (U.val *ᵥ const v) = _
    rw [e, phi_sum, hP, Matrix.sum_mulVec]
    simp_rw [Matrix.mulVec_mulVec]
  have kill (w : Fin n → R[X]) : ψ (charmatrix A *ᵥ w) = 0 := by
    have m : U.val *ᵥ (charmatrix A *ᵥ w) ∈ LinearMap.range (charmatrix B).mulVecLin := by
      rw [← carry U V h]
      exact Submodule.mem_map_of_mem ⟨w, rfl⟩
    rw [← step2] at m
    exact m
  have ch (v : Fin n → R) :
      charmatrix A *ᵥ const v = (X : R[X]) • const v - const (A *ᵥ v) := by
    rw [Similar.charmatrix_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 1
    funext j
    simp [const, Matrix.mulVec, dotProduct]
  have comm (v : Fin n → R) : P *ᵥ (A *ᵥ v) = B *ᵥ (P *ᵥ v) := by
    have z := kill (const v)
    rw [ch, map_sub, map_smul, hψ, hψ, sub_eq_zero] at z
    have x := Similar.X_pow_of B 1 (P *ᵥ v)
    rw [pow_one, pow_one] at x
    rw [x] at z
    exact ((AEval'.of B.mulVecLin).injective z).symm
  have sur : Function.Surjective P.mulVec := by
    intro y
    let w : Fin n → R[X] := U⁻¹.val *ᵥ const y
    let u := (AEval'.of A.mulVecLin).symm (phi A w)
    have m : w - const u ∈ LinearMap.range (charmatrix A).mulVecLin := by
      rw [← step2, LinearMap.mem_ker, map_sub, phi_const, LinearEquiv.apply_symm_apply, sub_self]
    obtain ⟨z, hz⟩ := m
    have e := kill z
    rw [show charmatrix A *ᵥ z = w - const u from hz, map_sub, sub_eq_zero, hψ] at e
    have l : ψ w = AEval'.of B.mulVecLin y := by
      change phi B (U.val *ᵥ (U⁻¹.val *ᵥ const y)) = _
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, phi_const]
    rw [l] at e
    exact ⟨u, ((AEval'.of B.mulVecLin).injective e).symm⟩
  constructor
  · obtain ⟨Q, hQ⟩ := mulVec_surjective_iff_exists_right_inverse.mp sur
    exact (isUnit_iff_isUnit_det P).mpr (isUnit_det_of_right_inverse hQ)
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, comm]

/-! ## m4 -/

/-- A polynomial kills `A` exactly if it multiplies everything into the relations. -/
lemma kills_iff {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval A p = 0 ↔
      ∀ w : Fin n → R[X], p • w ∈ LinearMap.range (charmatrix A).mulVecLin := by
  have key (v : Fin n → R) : p • AEval'.of A.mulVecLin v
      = AEval'.of A.mulVecLin ((aeval A p) *ᵥ v) := by
    have e : aeval A.mulVecLin p = (aeval A p).mulVecLin := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, Matrix.mulVecLin_add, hp, hq]
      | monomial m c =>
        refine LinearMap.ext fun x => ?_
        rw [aeval_monomial, aeval_monomial, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
          mul_apply_eq_comp, Module.algebraMap_end_apply,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]
    refine (AEval.of_aeval_smul (R := R) (M := Fin n → R) (a := A.mulVecLin) p v).symm.trans ?_
    rw [Module.End.smul_def, e, Matrix.mulVecLin_apply]
  simp_rw [← step2, LinearMap.mem_ker, map_smul]
  constructor
  · intro h w
    obtain ⟨v, hv⟩ := (AEval'.of A.mulVecLin).surjective (phi A w)
    rw [← hv, key, h, zero_mulVec, map_zero]
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    have := h (const (Pi.single i 1))
    rw [phi_const, key, LinearEquiv.map_eq_zero_iff] at this
    rw [this, zero_mulVec]

/-- With a diagonal form `diag a`, a polynomial kills `A` exactly if every `a i` divides it. -/
lemma kills_diag {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (U V : (Matrix (Fin n) (Fin n) R[X])ˣ) (a : Fin n → R[X])
    (h : U.val * charmatrix A * V.val = diagonal a) (p : R[X]) :
    aeval A p = 0 ↔ ∀ i, a i ∣ p := by
  have inv (w : Fin n → R[X]) : U⁻¹.val *ᵥ (U.val *ᵥ w) = w := by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have inv' (w : Fin n → R[X]) : U.val *ᵥ (U⁻¹.val *ᵥ w) = w := by
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have mem (w : Fin n → R[X]) : w ∈ LinearMap.range (charmatrix A).mulVecLin ↔
      ∃ z, U.val *ᵥ w = diagonal a *ᵥ z := by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨V⁻¹.val *ᵥ x, ?_⟩
      rw [← h, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ V.val,
        Units.mul_inv, Matrix.mul_one]
    · rintro ⟨z, hz⟩
      refine ⟨V.val *ᵥ z, ?_⟩
      rw [mulVecLin_apply, ← inv w, hz, ← h, mulVec_mulVec, mulVec_mulVec]
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [kills_iff]
  simp_rw [mem]
  constructor
  · intro H i
    obtain ⟨z, hz⟩ := H (U⁻¹.val *ᵥ Pi.single i 1)
    rw [mulVec_smul, inv'] at hz
    have := congrFun hz i
    simp [mulVec_diagonal] at this
    exact ⟨z i, this⟩
  · intro H w
    choose c hc using H
    refine ⟨fun i => c i * (U.val *ᵥ w) i, ?_⟩
    funext i
    rw [mulVec_smul, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← hc]

/-- `m4`. The diagonal `a 0, …, a n` of `t I - A` (size `n + 1 ≥ 1`), monic and each dividing the
next: the last entry is the minimal polynomial, the product the characteristic polynomial. -/
theorem last_is_minpoly {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (U V : (Matrix (Fin (n+1)) (Fin (n+1)) K[X])ˣ) (a : Fin (n+1) → K[X])
    (h : U.val * charmatrix A * V.val = diagonal a) (monic : ∀ i, (a i).Monic)
    (chain : ∀ i j, i ≤ j → a i ∣ a j) :
    minpoly K A = a (Fin.last n) ∧ A.charpoly = ∏ i, a i := by
  constructor
  · have z : aeval A (a (Fin.last n)) = 0 :=
      (kills_diag A U V a h _).mpr fun i => chain i (Fin.last _) (Fin.le_last i)
    have d := (kills_diag A U V a h _).mp (minpoly.aeval K A) (Fin.last n)
    exact eq_of_monic_of_associated (minpoly.monic A.isIntegral) (monic _)
      (associated_of_dvd_dvd (minpoly.dvd K A z) d)
  · have e := congrArg Matrix.det h
    rw [det_mul, det_mul, det_diagonal] at e
    have u : IsUnit U.val.det := (isUnit_iff_isUnit_det _).mp U.isUnit
    have v : IsUnit V.val.det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have assoc : Associated A.charpoly (∏ i, a i) := by
      rw [← e, mul_comm U.val.det, mul_assoc]
      exact associated_mul_unit_right _ _ (u.mul v)
    exact eq_of_monic_of_associated (charpoly_monic A) (monic_prod_of_monic _ _ fun i _ => monic i)
      assoc

/-! ## m5 -/

variable {K : Type*} [Field K]

lemma factors_ext {s t : Factors K} (h : List.ofFn s.f = List.ofFn t.f) : s = t := by
  obtain ⟨k, d, f, deg, pos, monic, chain⟩ := s
  obtain ⟨k', d', f', deg', pos', monic', chain'⟩ := t
  obtain rfl : k = k' := by simpa using congrArg List.length h
  obtain rfl : f = f' := List.ofFn_injective h
  obtain rfl : d = d' := funext fun i => (deg i).symm.trans (deg' i)
  rfl

lemma natDegree_prod_factors (s : Factors K) : (∏ i, s.f i).natDegree = ∑ i, s.d i := by
  rw [natDegree_prod_of_monic _ _ fun i _ => s.monic i]
  exact Finset.sum_congr rfl fun i _ => s.deg i

/-- If the last factor has the full degree, it is the only one. -/
lemma one_factor {m : ℕ} (d : Fin (m+1) → ℕ) (pos : ∀ i, 0 < d i)
    (h : ∑ i, d i = d (Fin.last m)) : m = 0 := by
  rw [Fin.sum_univ_castSucc] at h
  have : ∑ _i : Fin m, 1 ≤ ∑ i : Fin m, d i.castSucc := Finset.sum_le_sum fun i _ => pos _
  simp at this
  omega

/-- The list of factors, computed from the last one and the product, up to degree three. -/
noncomputable def canon (μ χ : K[X]) : List K[X] :=
  if μ.natDegree = χ.natDegree then [χ]
  else if μ.natDegree = 1 then List.replicate χ.natDegree μ else [χ /ₘ μ, μ]

lemma ofFn_canon {m : ℕ} (d : Fin (m+1) → ℕ) (f : Fin (m+1) → K[X])
    (deg : ∀ i, (f i).natDegree = d i) (pos : ∀ i, 0 < d i) (monic : ∀ i, (f i).Monic)
    (chain : ∀ i j, i ≤ j → f i ∣ f j) (small : ∑ i, d i ≤ 3) :
    List.ofFn f = canon (f (Fin.last m)) (∏ i, f i) := by
  have hn : (∏ i, f i).natDegree = ∑ i, d i := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic i]
    exact Finset.sum_congr rfl fun i _ => deg i
  have low : m ≤ ∑ i : Fin m, d i.castSucc := by
    have : ∑ _i : Fin m, 1 ≤ ∑ i : Fin m, d i.castSucc := Finset.sum_le_sum fun i _ => pos _
    simpa using this
  have split := Fin.sum_univ_castSucc d
  unfold canon
  rw [hn, deg]
  split_ifs with h1 h2
  · obtain rfl := one_factor d pos h1.symm
    simp
  · have le (i) : d i = 1 := by
      have := natDegree_le_of_dvd (chain i (Fin.last _) (Fin.le_last i)) (monic _).ne_zero
      rw [deg, deg, h2] at this
      have := pos i
      omega
    have fe (i) : f i = f (Fin.last m) :=
      (eq_of_monic_of_dvd_of_natDegree_le (monic i) (monic (Fin.last m))
        (chain i (Fin.last _) (Fin.le_last i)) (by simp [deg, le])).symm
    have s : ∑ i, d i = m + 1 := by simp [le]
    rw [s, ← List.ofFn_const]
    exact congrArg _ (funext fe)
  · have := pos (Fin.last m)
    have m1 : m = 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd (by simp) h1
      · omega
    subst m1
    have p : (∏ i, f i) /ₘ f (Fin.last 1) = f 0 := by
      rw [Fin.prod_univ_two]
      rw [mul_comm]
      exact mul_divByMonic_cancel_left _ (monic _)
    rw [p]
    simp [List.ofFn_succ]

lemma units_of_similar {n : ℕ} {M N : Matrix (Fin n) (Fin n) K}
    (h : Arche.Lessons.ModulesPid.RationalForm.Similar M N) :
    SimilarMinors.IsSimilar M N := by
  obtain ⟨P, Q, l, r, e⟩ := h
  refine ⟨⟨Q, P, r, l⟩, ?_⟩
  change Q * M * P = N
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, r, Matrix.one_mul]

lemma similar_of_factors {n : ℕ} (hn : 0 < n) (M N : Matrix (Fin n) (Fin n) K)
    (H : ∀ s t : Factors K, Arche.Lessons.ModulesPid.RationalForm.Similar M (normal s) →
      Arche.Lessons.ModulesPid.RationalForm.Similar N (normal t) → s = t) :
    SimilarMinors.IsSimilar M N := by
  obtain ⟨s, hs, _⟩ := (invariant_factors hn M).1
  obtain ⟨t, ht, _⟩ := (invariant_factors hn N).1
  exact units_of_similar ((((invariant_factors hn M).2 s hs).2.2 N t ht).mpr (H s t hs ht))

/-- What the normal form says about `M`: a last factor which is the minimal polynomial, the product
which is the characteristic polynomial, and the sum of the degrees. -/
lemma data {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) K) (s : Factors K)
    (hs : Arche.Lessons.ModulesPid.RationalForm.Similar M (normal s)) :
    (∃ j : Fin s.k, (∀ i, i ≤ j) ∧ minpoly K M = s.f j) ∧ M.charpoly = ∏ i, s.f i ∧
      ∑ i, s.d i = n := by
  obtain ⟨h1, h2, _⟩ := (invariant_factors hn M).2 s hs
  refine ⟨h1, h2, ?_⟩
  rw [← natDegree_prod_factors, ← h2, charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- `m5`. Size at most three: the two polynomials decide. -/
theorem small_similar {n : ℕ} (h3 : n ≤ 3) (M N : Matrix (Fin n) (Fin n) K)
    (hc : M.charpoly = N.charpoly) (hm : minpoly K M = minpoly K N) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * M * P⁻¹.val = N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  refine similar_of_factors hn M N fun s t hs ht => ?_
  have one (M : Matrix (Fin n) (Fin n) K) (s : Factors K)
      (hs : Arche.Lessons.ModulesPid.RationalForm.Similar M (normal s)) :
      List.ofFn s.f = canon (minpoly K M) M.charpoly := by
    obtain ⟨⟨j, last, e⟩, p, sum⟩ := data hn M s hs
    rw [e, p]
    obtain ⟨k, d, f, deg, pos, monic, chain⟩ := s
    change ∑ i, d i = n at sum
    cases k with
    | zero => exact j.elim0
    | succ m =>
      obtain rfl : j = Fin.last m := le_antisymm (Fin.le_last j) (last _)
      exact ofFn_canon d f deg pos monic chain (by omega)
  exact factors_ext (by rw [one M s hs, one N t ht, hc, hm])

/-- If for both matrices the characteristic polynomial is the minimal one, they are similar. -/
theorem full_similar {n : ℕ} (hn : 0 < n) (M N : Matrix (Fin n) (Fin n) K)
    (hc : M.charpoly = N.charpoly) (hM : minpoly K M = M.charpoly)
    (hN : minpoly K N = N.charpoly) : SimilarMinors.IsSimilar M N := by
  refine similar_of_factors hn M N fun s t hs ht => ?_
  have one (M : Matrix (Fin n) (Fin n) K) (s : Factors K)
      (hs : Arche.Lessons.ModulesPid.RationalForm.Similar M (normal s))
      (hM : minpoly K M = M.charpoly) : List.ofFn s.f = [M.charpoly] := by
    obtain ⟨⟨j, last, e⟩, p, sum⟩ := data hn M s hs
    have dj : s.d j = n := by
      rw [← s.deg, ← e, hM, charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [p]
    obtain ⟨k, d, f, deg, pos, monic, chain⟩ := s
    change ∑ i, d i = n at sum
    change d j = n at dj
    cases k with
    | zero => exact j.elim0
    | succ m =>
      obtain rfl : j = Fin.last m := le_antisymm (Fin.le_last j) (last _)
      obtain rfl := one_factor d pos (sum.trans dj.symm)
      simp
  exact factors_ext (by rw [one M s hs hM, one N t ht hN, hc])

/-! ## m6 -/

section Blocks
variable (F : Type*) [Field F]

/-- The diagonal blocks `N, N`. -/
def NN : Matrix (Fin 4) (Fin 4) F := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
/-- The diagonal blocks `N, 0, 0`. -/
def N00 : Matrix (Fin 4) (Fin 4) F := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

lemma char_NN : charmatrix (NN F) = !![X, -1, 0, 0; 0, X, 0, 0; 0, 0, X, -1; 0, 0, 0, X] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [NN]

lemma char_N00 : charmatrix (N00 F) = !![X, -1, 0, 0; 0, X, 0, 0; 0, 0, X, 0; 0, 0, 0, X] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [N00]

noncomputable def U1 : (Matrix (Fin 4) (Fin 4) F[X])ˣ where
  val := !![-1, 0, 0, 0; 0, 0, -1, 0; X, 1, 0, 0; 0, 0, X, 1]
  inv := !![-1, 0, 0, 0; X, 0, 1, 0; 0, -1, 0, 0; 0, X, 0, 1]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def V1 : (Matrix (Fin 4) (Fin 4) F[X])ˣ where
  val := !![0, 0, 1, 0; 1, 0, X, 0; 0, 0, 0, 1; 0, 1, 0, X]
  inv := !![-X, 1, 0, 0; 0, 0, -X, 1; 1, 0, 0, 0; 0, 0, 1, 0]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def U2 : (Matrix (Fin 4) (Fin 4) F[X])ˣ where
  val := !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; X, 1, 0, 0]
  inv := !![-1, 0, 0, 0; X, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def V2 : (Matrix (Fin 4) (Fin 4) F[X])ˣ where
  val := !![0, 0, 0, 1; 1, 0, 0, X; 0, 1, 0, 0; 0, 0, 1, 0]
  inv := !![-X, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]
  val_inv := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def a1 : Fin 4 → F[X] := ![1, 1, X ^ 2, X ^ 2]
noncomputable def a2 : Fin 4 → F[X] := ![1, X, X, X ^ 2]

lemma diag_NN : (U1 F).val * charmatrix (NN F) * (V1 F).val = diagonal (a1 F) := by
  rw [char_NN]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [U1, V1, a1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma diag_N00 : (U2 F).val * charmatrix (N00 F) * (V2 F).val = diagonal (a2 F) := by
  rw [char_N00]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [U2, V2, a2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma form_of_diag {M : Matrix (Fin 4) (Fin 4) F[X]} (a : ℕ → F[X])
    (h : M = diagonal (fun i : Fin 4 => a i))
    (c : a 0 ∣ a 1 ∧ a 1 ∣ a 2 ∧ a 2 ∣ a 3) : Form M a := by
  refine ⟨fun i j => ?_, fun i j ij hj => ?_⟩
  · rw [h, diagonal_apply]
    by_cases e : i = j
    · subst e; simp
    · simp [e, Fin.val_inj]
  · have next : ∀ k < 3, a k ∣ a (k+1) := by
      intro k hk
      interval_cases k
      exacts [c.1, c.2.1, c.2.2]
    have hj : j < 4 := by simpa using hj
    have all : ∀ j, i ≤ j → j < 4 → a i ∣ a j := by
      intro j ij
      induction ij with
      | refl => exact fun _ => dvd_rfl
      | step h ih => exact fun hj => (ih (by omega)).trans (next _ (by omega))
    exact all j ij hj

/-- `m6`. The greatest common divisors of the minors of sizes `1, 2, 3, 4`. -/
theorem blocks_divisors :
    (delta (charmatrix (NN F)) 1 = Ideal.span {1} ∧ delta (charmatrix (NN F)) 2 = Ideal.span {1} ∧
      delta (charmatrix (NN F)) 3 = Ideal.span {(X : F[X]) ^ 2} ∧
      delta (charmatrix (NN F)) 4 = Ideal.span {(X : F[X]) ^ 4}) ∧
    (delta (charmatrix (N00 F)) 1 = Ideal.span {1} ∧
      delta (charmatrix (N00 F)) 2 = Ideal.span {(X : F[X])} ∧
      delta (charmatrix (N00 F)) 3 = Ideal.span {(X : F[X]) ^ 2} ∧
      delta (charmatrix (N00 F)) 4 = Ideal.span {(X : F[X]) ^ 4}) := by
  have f1 : Form ((U1 F).val * charmatrix (NN F) * (V1 F).val)
      (fun i => if i < 2 then (1 : F[X]) else X ^ 2) := by
    refine form_of_diag F _ ?_ (by simp)
    rw [diag_NN]; congr 1; funext i; fin_cases i <;> simp [a1]
  have f2 : Form ((U2 F).val * charmatrix (N00 F) * (V2 F).val)
      (fun i => if i = 0 then (1 : F[X]) else if i = 3 then X ^ 2 else X) := by
    refine form_of_diag F _ ?_ (by simp [dvd_pow_self])
    rw [diag_N00]; congr 1; funext i; fin_cases i <;> simp [a2]
  have h1 := (uniqueness _ (U1 F) (V1 F) _ f1).1
  have h2 := (uniqueness _ (U2 F) (V2 F) _ f2).1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h1 1 (by decide)]; simp
  · rw [h1 2 (by decide)]; simp [Finset.prod_range_succ]
  · rw [h1 3 (by decide)]; simp [Finset.prod_range_succ]
  · rw [h1 4 (by decide)]; simp [Finset.prod_range_succ, ← pow_add]
  · rw [h2 1 (by decide)]; simp
  · rw [h2 2 (by decide)]; simp [Finset.prod_range_succ]
  · rw [h2 3 (by decide)]; simp [Finset.prod_range_succ, sq]
  · rw [h2 4 (by decide)]; simp [Finset.prod_range_succ]; congr 2; ring

end Blocks

/-! ## m7 -/

/-- `m7`. -/
theorem two_languages :
    (∀ (G : Type*) [AddCommGroup G] [Finite G] (e : ℕ),
      IsLeast {e : ℕ | 1 ≤ e ∧ ∀ g : G, e • g = 0} e → ∃ m : ℕ, Nat.card G ∣ e ^ m) ∧
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (T : Module.End F V), ∃ m : ℕ, T.charpoly ∣ (minpoly F T) ^ m) := by
  constructor
  · intro G _ _ e ⟨⟨e1, ann⟩, _⟩
    have c0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    refine ⟨Nat.card G, ?_⟩
    rw [← Nat.factorization_le_iff_dvd c0 (pow_ne_zero _ (by omega))]
    intro p
    by_cases hp : p.Prime ∧ p ∣ Nat.card G
    · have : Fact p.Prime := ⟨hp.1⟩
      obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hp.2
      have pe : p ∣ e := hg ▸ addOrderOf_dvd_of_nsmul_eq_zero (ann g)
      have one : 1 ≤ e.factorization p :=
        hp.1.factorization_pos_of_dvd (by omega) pe
      have lt := Nat.factorization_lt p c0
      rw [Nat.factorization_pow, _root_.smul_apply, smul_eq_mul]
      exact lt.le.trans (Nat.le_mul_of_pos_right _ one)
    · have : (Nat.card G).factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        tauto
      omega
  · intro F V _ _ _ _ T
    let b := Module.finBasis F V
    let M := LinearMap.toMatrix b b T
    have e1 : M.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
    have e2 : minpoly F M = minpoly F T :=
      minpoly.algEquiv_eq (LinearMap.toMatrixAlgEquiv b) T
    rw [← e1, ← e2]
    rcases Nat.eq_zero_or_pos (Module.finrank F V) with z | hn
    · have : IsEmpty (Fin (Module.finrank F V)) := by rw [z]; infer_instance
      refine ⟨0, ?_⟩
      rw [charpoly, det_isEmpty]
      exact one_dvd _
    · obtain ⟨s, hs, _⟩ := (invariant_factors hn M).1
      obtain ⟨⟨j, last, e⟩, p, _⟩ := data hn M s hs
      refine ⟨s.k, ?_⟩
      rw [p, e]
      have : ∏ i, s.f i ∣ ∏ _i : Fin s.k, s.f j :=
        Finset.prod_dvd_prod_of_dvd _ _ fun i _ => s.chain i j (last i)
      simpa using this

/-! ## m8 -/

/-- `m8`. -/
theorem symmetric_S {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ S : Matrix (Fin n) (Fin n) K, IsUnit S ∧ S.IsSymm ∧ S * A = Aᵀ * S :=
  LinearSecond.Transpose.selfAdjoint A

/-! ## m9 -/

/-- `m9`. -/
theorem char_enough {n : ℕ} (hn : 2 ≤ n) (A B : Matrix (Fin n) (Fin n) K)
    (hc : A.charpoly = B.charpoly)
    (hA : ∀ p : K[X], (∀ r c : Fin (n-1) → Fin n, p ∣ ((charmatrix A).submatrix r c).det) →
      p.natDegree = 0)
    (hB : ∀ p : K[X], (∀ r c : Fin (n-1) → Fin n, p ∣ ((charmatrix B).submatrix r c).det) →
      p.natDegree = 0) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = B := by
  have top (M : Matrix (Fin n) (Fin n) K)
      (h : ∀ p : K[X], (∀ r c : Fin (n-1) → Fin n, p ∣ ((charmatrix M).submatrix r c).det) →
        p.natDegree = 0) : delta (charmatrix M) (n-1) = ⊤ := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (delta (charmatrix M) (n-1))).principal
    have div (r c : Fin (n-1) → Fin n) : g ∣ ((charmatrix M).submatrix r c).det := by
      have : ((charmatrix M).submatrix r c).det ∈ delta (charmatrix M) (n-1) :=
        Ideal.subset_span ⟨r, c, rfl⟩
      rw [hg] at this
      exact Ideal.mem_span_singleton.mp this
    have g0 : g ≠ 0 := by
      intro z
      have := h X fun r c => by
        rw [z] at div
        rw [zero_dvd_iff.mp (div r c)]
        exact dvd_zero _
      simp at this
    have : IsUnit g := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree g0, h g div]
      rfl
    rw [hg]
    exact Ideal.span_singleton_eq_top.mpr this
  refine (SimilarMinors.step1 A B).mpr fun k _ hk => ?_
  rcases Nat.lt_or_ge k n with lt | ge
  · have le : k ≤ n - 1 := by omega
    have (M : Matrix (Fin n) (Fin n) K) (t : delta (charmatrix M) (n-1) = ⊤) :
        delta (charmatrix M) k = ⊤ :=
      top_le_iff.mp (t ▸ delta_mono (charmatrix M) le)
    rw [this A (top A hA), this B (top B hB)]
  · obtain rfl : k = n := le_antisymm hk ge
    rw [delta_full, delta_full]
    change Ideal.span {A.charpoly} = Ideal.span {B.charpoly}
    rw [hc]

/-! ## Drill: pairs of two -/

/-- A multiple of the identity matrix. -/
def Scalar (M : Matrix (Fin 2) (Fin 2) ℚ) : Prop := ∃ a : ℚ, M = Matrix.scalar (Fin 2) a

lemma not_similar_of_scalar {M N : Matrix (Fin 2) (Fin 2) ℚ} (hM : Scalar M) (ne : M ≠ N) :
    ¬ SimilarMinors.IsSimilar M N := by
  obtain ⟨a, rfl⟩ := hM
  rintro ⟨P, hP⟩
  apply ne
  rw [← hP, ← (scalar_commute a (fun _ => Commute.all _ _) P.val).eq, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

lemma minpoly_of_not_scalar {M : Matrix (Fin 2) (Fin 2) ℚ} (h : ¬ Scalar M) :
    minpoly ℚ M = M.charpoly := by
  have m := minpoly.monic (M.isIntegral)
  have d := minpoly_dvd_charpoly M
  refine (eq_of_monic_of_dvd_of_natDegree_le m (charpoly_monic M) d ?_).symm
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  by_contra lt
  have pos := minpoly.natDegree_pos (M.isIntegral)
  have one : (minpoly ℚ M).natDegree = 1 := by omega
  apply h
  refine ⟨-(minpoly ℚ M).coeff 0, ?_⟩
  have z := minpoly.aeval ℚ M
  rw [m.eq_X_add_C one, map_add, aeval_X, aeval_C] at z
  exact (eq_neg_of_add_eq_zero_left z).trans (by rw [← map_neg]; rfl)

/-- The criterion for size two that the explanation uses. -/
lemma size_two (M N : Matrix (Fin 2) (Fin 2) ℚ) (hc : M.charpoly = N.charpoly)
    (hM : ¬ Scalar M) (hN : ¬ Scalar N) : SimilarMinors.IsSimilar M N :=
  small_similar (by norm_num) M N hc
    (by rw [minpoly_of_not_scalar hM, minpoly_of_not_scalar hN, hc])

/-- For size two compare the characteristic polynomials, and whether a matrix is a multiple of the
identity matrix. -/
lemma size_two_iff (M N : Matrix (Fin 2) (Fin 2) ℚ) :
    SimilarMinors.IsSimilar M N ↔ M.charpoly = N.charpoly ∧ (Scalar M ↔ Scalar N) := by
  have back {M N : Matrix (Fin 2) (Fin 2) ℚ} (h : SimilarMinors.IsSimilar M N) :
      SimilarMinors.IsSimilar N M := by
    obtain ⟨P, hP⟩ := h
    refine ⟨P⁻¹, ?_⟩
    rw [inv_inv, ← hP]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have keep {M N : Matrix (Fin 2) (Fin 2) ℚ} (h : SimilarMinors.IsSimilar M N) (hM : Scalar M) :
      Scalar N := by
    by_cases e : M = N
    · exact e ▸ hM
    · exact absurd h (not_similar_of_scalar hM e)
  constructor
  · intro h
    refine ⟨?_, keep h, keep (back h)⟩
    obtain ⟨P, rfl⟩ := h
    rw [Matrix.coe_units_inv]
    exact (charpoly_units_conj P M).symm
  · rintro ⟨hc, hs⟩
    by_cases hM : Scalar M
    · obtain ⟨a, rfl⟩ := hM
      obtain ⟨b, rfl⟩ := hs.mp ⟨a, rfl⟩
      have c (x : ℚ) : (Matrix.scalar (Fin 2) x).charpoly = (X - C x) ^ 2 := by
        have : Matrix.scalar (Fin 2) x = diagonal fun _ => x := rfl
        rw [this, charpoly_diagonal]
        simp
      rw [c, c] at hc
      have := congrArg (eval a) hc
      simp at this
      have e : a = b := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this.symm)
      exact ⟨1, by rw [e]; simp⟩
    · exact size_two M N hc hM (mt hs.mpr hM)

/-- `dev.mod.grid.similar.one-basis-or-two/pairs-of-two`. Options 0, 2, 3 are similar, options 1
and 4 are not; with the characteristic polynomials and the scalar matrices of the explanation. -/
theorem pairs_of_two :
    (∀ M N : Matrix (Fin 2) (Fin 2) ℚ,
      SimilarMinors.IsSimilar M N ↔ M.charpoly = N.charpoly ∧ (Scalar M ↔ Scalar N)) ∧
    SimilarMinors.IsSimilar !![(1:ℚ), 1; 0, 2] !![1, 0; 0, 2] ∧
    ¬ SimilarMinors.IsSimilar !![(1:ℚ), 1; 0, 1] !![1, 0; 0, 1] ∧
    SimilarMinors.IsSimilar !![(0:ℚ), 2; 1, 0] !![0, 1; 2, 0] ∧
    SimilarMinors.IsSimilar !![(0:ℚ), 1; 1, 0] !![1, 0; 0, -1] ∧
    ¬ SimilarMinors.IsSimilar !![(2:ℚ), 1; 0, 2] !![2, 0; 0, 2] ∧
    (!![(1:ℚ), 1; 0, 2].charpoly = (X - 1) * (X - 2) ∧
      !![(1:ℚ), 0; 0, 2].charpoly = (X - 1) * (X - 2) ∧
      !![(0:ℚ), 2; 1, 0].charpoly = X ^ 2 - 2 ∧ !![(0:ℚ), 1; 2, 0].charpoly = X ^ 2 - 2 ∧
      !![(0:ℚ), 1; 1, 0].charpoly = X ^ 2 - 1 ∧ !![(1:ℚ), 0; 0, -1].charpoly = X ^ 2 - 1) ∧
    (¬ Scalar !![(1:ℚ), 1; 0, 2] ∧ ¬ Scalar !![(1:ℚ), 0; 0, 2] ∧ ¬ Scalar !![(0:ℚ), 2; 1, 0] ∧
      ¬ Scalar !![(0:ℚ), 1; 2, 0] ∧ ¬ Scalar !![(0:ℚ), 1; 1, 0] ∧
      ¬ Scalar !![(1:ℚ), 0; 0, -1]) ∧
    (¬ Scalar !![(1:ℚ), 1; 0, 1] ∧ Scalar !![(1:ℚ), 0; 0, 1] ∧ ¬ Scalar !![(2:ℚ), 1; 0, 2] ∧
      Scalar !![(2:ℚ), 0; 0, 2]) := by
  have nz (M : Matrix (Fin 2) (Fin 2) ℚ) (h : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) :
      ¬ Scalar M := by
    rintro ⟨a, rfl⟩
    simp at h
  have sc (a : ℚ) : Scalar !![a, 0; 0, a] :=
    ⟨a, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have n1 : ¬ Scalar !![(1:ℚ), 1; 0, 2] := nz _ (by simp)
  have n2 : ¬ Scalar !![(1:ℚ), 0; 0, 2] := nz _ (by simp)
  have n3 : ¬ Scalar !![(0:ℚ), 2; 1, 0] := nz _ (by simp)
  have n4 : ¬ Scalar !![(0:ℚ), 1; 2, 0] := nz _ (by simp)
  have n5 : ¬ Scalar !![(0:ℚ), 1; 1, 0] := nz _ (by simp)
  have n6 : ¬ Scalar !![(1:ℚ), 0; 0, -1] := nz _ (by norm_num)
  have c1 : !![(1:ℚ), 1; 0, 2].charpoly = (X - 1) * (X - 2) := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, map_ofNat, C_add]; ring
  have c2 : !![(1:ℚ), 0; 0, 2].charpoly = (X - 1) * (X - 2) := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, map_ofNat, C_add]; ring
  have c3 : !![(0:ℚ), 2; 1, 0].charpoly = X ^ 2 - 2 := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, map_ofNat]; ring
  have c4 : !![(0:ℚ), 1; 2, 0].charpoly = X ^ 2 - 2 := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, map_ofNat]; ring
  have c5 : !![(0:ℚ), 1; 1, 0].charpoly = X ^ 2 - 1 := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two]; ring
  have c6 : !![(1:ℚ), 0; 0, -1].charpoly = X ^ 2 - 1 := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two]; ring
  refine ⟨size_two_iff, size_two _ _ (c1.trans c2.symm) n1 n2, ?_, size_two _ _ (c3.trans c4.symm) n3 n4,
    size_two _ _ (c5.trans c6.symm) n5 n6, ?_, ⟨c1, c2, c3, c4, c5, c6⟩,
    ⟨n1, n2, n3, n4, n5, n6⟩, nz _ (by simp), sc 1, nz _ (by simp), sc 2⟩
  · intro ⟨P, hP⟩
    have : SimilarMinors.IsSimilar !![(1:ℚ), 0; 0, 1] !![1, 1; 0, 1] := by
      refine ⟨P⁻¹, ?_⟩
      rw [inv_inv, ← hP]
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact not_similar_of_scalar (sc 1) (fun e => by simpa using congrFun (congrFun e 0) 1) this
  · intro ⟨P, hP⟩
    have : SimilarMinors.IsSimilar !![(2:ℚ), 0; 0, 2] !![2, 1; 0, 2] := by
      refine ⟨P⁻¹, ?_⟩
      rw [inv_inv, ← hP]
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact not_similar_of_scalar (sc 2) (fun e => by simpa using congrFun (congrFun e 0) 1) this

/-! ## Drill: degrees of the divisors -/

def D : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![2, 2, 3]

lemma char_D : charmatrix D = diagonal ![(X : ℚ[X]) - 2, X - 2, X - 3] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [D, map_ofNat]

/-- `dev.mod.grid.similar.one-basis-or-two/degrees-of-divisors`. -/
theorem degrees_of_divisors :
    IsCoprime ((X : ℚ[X]) - 2) (X - 3) ∧
    delta (charmatrix D) 1 = Ideal.span {1} ∧
    delta (charmatrix D) 2 = Ideal.span {(X : ℚ[X]) - 2} ∧
    delta (charmatrix D) 3 = Ideal.span {((X : ℚ[X]) - 2) ^ 2 * (X - 3)} ∧
    (1 : ℚ[X]).natDegree = 0 ∧ ((X : ℚ[X]) - 2).natDegree = 1 ∧
    (((X : ℚ[X]) - 2) ^ 2 * (X - 3)).natDegree = 3 ∧
    {p : ℚ[X] | ∃ r c : Fin 2 → Fin 3, StrictMono r ∧ StrictMono c ∧
        ((charmatrix D).submatrix r c).det = p}
      = {0, ((X : ℚ[X]) - 2) ^ 2, (X - 2) * (X - 3)} ∧
    (charmatrix D).det = ((X : ℚ[X]) - 2) ^ 2 * (X - 3) := by
  have cop : ((X : ℚ[X]) - 2) - (X - 3) = 1 := by ring
  have e2 : (X : ℚ[X]) - 2 = X - C 2 := by simp [map_ofNat]
  have e3 : (X : ℚ[X]) - 3 = X - C 3 := by simp [map_ofNat]
  have m1 (i : Fin 3) : ![(X : ℚ[X]) - 2, X - 2, X - 3] i ∈ delta (charmatrix D) 1 :=
    Ideal.subset_span ⟨fun _ => i, fun _ => i, by
      rw [det_fin_one, submatrix_apply, char_D, diagonal_apply_eq]⟩
  have d1 : delta (charmatrix D) 1 = Ideal.span {1} := by
    rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one, ← cop]
    exact Ideal.sub_mem _ (m1 0) (m1 2)
  have minor (i j : Fin 3) (h : i ≠ j) :
      ![(X : ℚ[X]) - 2, X - 2, X - 3] i * ![(X : ℚ[X]) - 2, X - 2, X - 3] j
        ∈ delta (charmatrix D) 2 :=
    Ideal.subset_span ⟨![i, j], ![i, j], by
      rw [det_fin_two]; simp [char_D, h, h.symm]⟩
  have d2 : delta (charmatrix D) 2 = Ideal.span {(X : ℚ[X]) - 2} := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨r, c, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, e2]
      rw [dvd_iff_isRoot, IsRoot, ← coe_evalRingHom, RingHom.map_det, det_fin_two]
      simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply, char_D]
      generalize r 0 = i
      generalize r 1 = j
      generalize c 0 = k
      generalize c 1 = l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [diagonal, coe_evalRingHom]
    · rw [Ideal.span_singleton_le_iff_mem]
      have e : (X : ℚ[X]) - 2 = (X - 2) * (X - 2) - (X - 2) * (X - 3) := by ring
      rw [e]
      exact Ideal.sub_mem _ (by simpa using minor 0 1 (by decide))
        (by simpa using minor 0 2 (by decide))
  have d3 : delta (charmatrix D) 3 = Ideal.span {((X : ℚ[X]) - 2) ^ 2 * (X - 3)} := by
    rw [delta_full, char_D, det_diagonal]
    congr 2
    simp [Fin.prod_univ_three, sq]
  have n2 : ((X : ℚ[X]) - 2).natDegree = 1 := by rw [e2]; exact natDegree_X_sub_C _
  have n3 : (((X : ℚ[X]) - 2) ^ 2 * (X - 3)).natDegree = 3 := by
    have h2 : ((X : ℚ[X]) - 2).Monic := by rw [e2]; exact monic_X_sub_C _
    have h3 : ((X : ℚ[X]) - 3).Monic := by rw [e3]; exact monic_X_sub_C _
    rw [(h2.pow 2).natDegree_mul h3, h2.natDegree_pow, n2, e3, natDegree_X_sub_C]
  have dt : (charmatrix D).det = ((X : ℚ[X]) - 2) ^ 2 * (X - 3) := by
    rw [char_D, det_diagonal]
    simp [Fin.prod_univ_three, sq]
  refine ⟨⟨1, -1, by ring⟩, d1, d2, d3, natDegree_one, n2, n3, ?_, dt⟩
  have pairs (r : Fin 2 → Fin 3) (h : StrictMono r) : r = ![0, 1] ∨ r = ![0, 2] ∨ r = ![1, 2] := by
    have l : r 0 < r 1 := h (by decide)
    have e : r = ![r 0, r 1] := by funext i; fin_cases i <;> rfl
    rw [e]
    generalize r 0 = a at l
    generalize r 1 = b at l
    fin_cases a <;> fin_cases b <;> simp at l ⊢
  have val (r c : Fin 2 → Fin 3) : ((charmatrix D).submatrix r c).det
      = charmatrix D (r 0) (c 0) * charmatrix D (r 1) (c 1)
        - charmatrix D (r 0) (c 1) * charmatrix D (r 1) (c 0) := by
    rw [det_fin_two]; rfl
  ext p
  constructor
  · rintro ⟨r, c, hr, hc, rfl⟩
    rw [val]
    rcases pairs r hr with rfl | rfl | rfl <;> rcases pairs c hc with rfl | rfl | rfl <;>
      simp only [char_D, diagonal_apply] <;> simp [sq]
  · have m (a b : Fin 3) (h : a < b) : StrictMono ![a, b] := by
      intro i j ij
      fin_cases i <;> fin_cases j <;> simp at ij ⊢
      exact h
    rintro (rfl | rfl | rfl)
    · exact ⟨![0, 1], ![0, 2], m _ _ (by decide), m _ _ (by decide), by
        rw [val]; simp only [char_D, diagonal_apply]; simp⟩
    · exact ⟨![0, 1], ![0, 1], m _ _ (by decide), m _ _ (by decide), by
        rw [val]; simp only [char_D, diagonal_apply]; simp [sq]⟩
    · exact ⟨![0, 2], ![0, 2], m _ _ (by decide), m _ _ (by decide), by
        rw [val]; simp only [char_D, diagonal_apply]; simp⟩

/-! ## Drill: what is enough -/

lemma charpoly_NN : (NN ℚ).charpoly = X ^ 4 := by
  rw [charpoly, char_NN, det_of_isUpperTriangular]
  · simp [Fin.prod_univ_four, pow_succ]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma charpoly_N00 : (N00 ℚ).charpoly = X ^ 4 := by
  rw [charpoly, char_N00, det_of_isUpperTriangular]
  · simp [Fin.prod_univ_four, pow_succ]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma minpoly_NN : minpoly ℚ (NN ℚ) = X ^ 2 ∧ minpoly ℚ (N00 ℚ) = X ^ 2 := by
  constructor
  · refine (last_is_minpoly (NN ℚ) (U1 ℚ) (V1 ℚ) (a1 ℚ) (diag_NN ℚ) ?_ ?_).1
    · intro i; fin_cases i <;> simp [a1, monic_X_pow]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp [a1] at h ⊢
  · refine (last_is_minpoly (N00 ℚ) (U2 ℚ) (V2 ℚ) (a2 ℚ) (diag_N00 ℚ) ?_ ?_).1
    · intro i; fin_cases i <;> simp [a2, monic_X_pow, monic_X]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp [a2] at h ⊢

lemma NN_not_N00 : ¬ SimilarMinors.IsSimilar (NN ℚ) (N00 ℚ) := by
  intro h
  have e := (SimilarMinors.step1 _ _).mp h 2 (by norm_num) (by norm_num)
  rw [(blocks_divisors ℚ).1.2.1, (blocks_divisors ℚ).2.2.1, Ideal.span_singleton_one, eq_comm,
    Ideal.span_singleton_eq_top] at e
  exact not_isUnit_X e

/-- `dev.mod.grid.similar.one-basis-or-two/what-is-enough`. Options 0 and 1 fail, options 2, 3
and 4 imply similarity; with the sentence of the explanation on a minimal polynomial of degree 4. -/
theorem what_is_enough :
    (¬ ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, A.charpoly = B.charpoly →
      SimilarMinors.IsSimilar A B) ∧
    (¬ ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, A.charpoly = B.charpoly →
      minpoly ℚ A = minpoly ℚ B → SimilarMinors.IsSimilar A B) ∧
    (∀ A B : Matrix (Fin 4) (Fin 4) ℚ, A.charpoly = B.charpoly → minpoly ℚ A = A.charpoly →
      minpoly ℚ B = B.charpoly → SimilarMinors.IsSimilar A B) ∧
    (∀ A B : Matrix (Fin 4) (Fin 4) ℚ,
      (∃ U V : (Matrix (Fin 4) (Fin 4) ℚ[X])ˣ, U.val * charmatrix A * V.val = charmatrix B) →
        SimilarMinors.IsSimilar A B) ∧
    (∀ A B : Matrix (Fin 4) (Fin 4) ℚ,
      SimilarMinors.IsSimilar (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) →
        SimilarMinors.IsSimilar A B) ∧
    (∀ (A : Matrix (Fin 4) (Fin 4) ℚ) (U V : (Matrix (Fin 4) (Fin 4) ℚ[X])ˣ) (a : Fin 4 → ℚ[X]),
      U.val * charmatrix A * V.val = diagonal a → (∀ i, (a i).Monic) →
      (∀ i j, i ≤ j → a i ∣ a j) → (minpoly ℚ A).natDegree = 4 →
        a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1) ∧
    ((NN ℚ).charpoly = (N00 ℚ).charpoly ∧ minpoly ℚ (NN ℚ) = minpoly ℚ (N00 ℚ) ∧
      ¬ SimilarMinors.IsSimilar (NN ℚ) (N00 ℚ)) := by
  refine ⟨fun H => ?_, fun H => ?_, fun A B => full_similar (by norm_num) A B,
    fun A B h => Similar.step3 h, fun A B h => SimilarMinors.step3 _ A B h, ?_,
    by rw [charpoly_NN, charpoly_N00], by rw [minpoly_NN.1, minpoly_NN.2], NN_not_N00⟩
  · exact NN_not_N00 (H _ _ (by rw [charpoly_NN, charpoly_N00]))
  · exact NN_not_N00 (H _ _ (by rw [charpoly_NN, charpoly_N00])
      (by rw [minpoly_NN.1, minpoly_NN.2]))
  · intro A U V a h monic chain deg
    obtain ⟨m, c⟩ := last_is_minpoly A U V a h monic chain
    have s := congrArg natDegree c
    rw [charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun i _ => monic i,
      Fin.sum_univ_four, Fintype.card_fin] at s
    rw [m] at deg
    change (a 3).natDegree = 4 at deg
    exact ⟨(monic 0).natDegree_eq_zero.mp (by omega), (monic 1).natDegree_eq_zero.mp (by omega),
      (monic 2).natDegree_eq_zero.mp (by omega)⟩

/-! ## Drill: no square factor -/

/-- `V` is spanned by `v, Tv, T²v, …` for some `v`. -/
def Cyc {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (T : Module.End F V) : Prop :=
  ∃ v : V, Submodule.span F (Set.range fun m : ℕ => (T ^ m) v) = ⊤

lemma cyc_matrix {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) F)
    (sq : ∀ q : F[X], Irreducible q → ¬ q ^ 2 ∣ M.charpoly) : Cyc M.mulVecLin := by
  obtain ⟨s, hs, _⟩ := (invariant_factors hn M).1
  obtain ⟨⟨j, last, _⟩, p, _⟩ := data hn M s hs
  have only (i : Fin s.k) : i = j := by
    by_contra ne
    have nu : ¬ IsUnit (s.f i) := by
      intro u
      have := natDegree_eq_zero_of_isUnit u
      rw [s.deg] at this
      exact absurd this (s.pos i).ne'
    obtain ⟨q, hq, dv⟩ := WfDvdMonoid.exists_irreducible_factor nu (s.monic i).ne_zero
    apply sq q hq
    rw [p, pow_two]
    have two : s.f i * s.f j ∣ ∏ l, s.f l := by
      rw [← Finset.prod_pair ne]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    exact (mul_dvd_mul dv (dv.trans (s.chain i j (last i)))).trans two
  obtain ⟨E, hE⟩ := (toBlocks M s).mpr hs
  refine ⟨E (Pi.single j 1), ?_⟩
  have pow (m : ℕ) : (M.mulVecLin ^ m) (E (Pi.single j 1))
      = E (Pi.single j (AdjoinRoot.root (s.f j) ^ m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mulVecLin_apply, hE]
      congr 1
      funext i
      obtain rfl := only i
      simp [act, pow_succ']
  let L : AdjoinRoot (s.f j) →ₗ[F] (Fin n → F) :=
    E.toLinearMap.comp (LinearMap.single F (fun i => AdjoinRoot (s.f i)) j)
  have surj : Function.Surjective L := by
    intro y
    refine ⟨E.symm y j, ?_⟩
    have : Pi.single j (E.symm y j) = E.symm y := by
      funext i
      obtain rfl := only i
      simp
    change E (Pi.single j (E.symm y j)) = y
    rw [this, E.apply_symm_apply]
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr surj]
  rintro _ ⟨x, rfl⟩
  let pb := AdjoinRoot.powerBasis' (s.monic j)
  have hx : x ∈ Submodule.span F (Set.range pb.basis) := by rw [pb.basis.span_eq]; trivial
  have := Submodule.mem_map_of_mem (f := L) hx
  rw [Submodule.map_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨m.val, ?_⟩
  change (M.mulVecLin ^ (m : ℕ)) _ = L (pb.basis m)
  rw [pow, pb.basis_eq_pow]
  rfl

lemma one_not_cyc : ¬ Cyc (1 : Module.End ℚ (Fin 2 → ℚ)) := by
  rintro ⟨v, hv⟩
  have le : Submodule.span ℚ (Set.range fun m : ℕ => ((1 : Module.End ℚ (Fin 2 → ℚ)) ^ m) v)
      ≤ Submodule.span ℚ {v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    simp
  rw [hv, top_le_iff] at le
  have h1 := finrank_span_le_card (R := ℚ) ({v} : Set (Fin 2 → ℚ))
  rw [le, finrank_top] at h1
  simp at h1

lemma squarefree_card_cyclic (G : Type*) [AddCommGroup G] [Finite G]
    (h : Squarefree (Nat.card G)) : IsAddCyclic G := by
  have hd : Nat.card G ∣ AddMonoid.exponent G := by
    rw [← Nat.prod_primeFactors_of_squarefree h]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hp)
    rw [← hx]
    exact AddMonoid.addOrder_dvd_exponent x
  exact IsAddCyclic.of_exponent_eq_card
    (Nat.dvd_antisymm AddGroup.exponent_dvd_nat_card hd)

/-- `dev.mod.grid.similar.one-basis-or-two/no-square-factor`. Option 0 is true over every field;
options 1 and 2 are false, with the identity on a space of dimension two. -/
theorem no_square_factor :
    (∀ (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (T : Module.End F V), (∀ q : F[X], Irreducible q → ¬ q ^ 2 ∣ T.charpoly) → Cyc T) ∧
    (¬ ∀ T : Module.End ℚ (Fin 2 → ℚ),
      (∀ q : ℚ[X], Irreducible q → ¬ q ^ 2 ∣ minpoly ℚ T) → Cyc T) ∧
    (¬ ∀ T : Module.End ℚ (Fin 2 → ℚ),
      (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ finrank ℚ (Fin 2 → ℚ)) → Cyc T) ∧
    ¬ Cyc (1 : Module.End ℚ (Fin 2 → ℚ)) ∧
    (∀ q : ℚ[X], Irreducible q → ¬ q ^ 2 ∣ minpoly ℚ (1 : Module.End ℚ (Fin 2 → ℚ))) ∧
    (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2) ∧
    (∀ (G : Type*) [AddCommGroup G] [Finite G], Squarefree (Nat.card G) → IsAddCyclic G) := by
  have mp : ∀ q : ℚ[X], Irreducible q → ¬ q ^ 2 ∣ minpoly ℚ (1 : Module.End ℚ (Fin 2 → ℚ)) := by
    intro q hq d
    rw [minpoly.one, show (X : ℚ[X]) - 1 = X - C 1 by simp] at d
    have l := natDegree_le_of_dvd d (X_sub_C_ne_zero 1)
    rw [natDegree_pow, natDegree_X_sub_C] at l
    have := hq.natDegree_pos
    omega
  have pr : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ 2 := by
    intro p hp d
    have := Nat.le_of_dvd (by norm_num) d
    have := Nat.pow_le_pow_left hp.two_le 2
    omega
  refine ⟨?_, fun H => one_not_cyc (H 1 mp),
    fun H => one_not_cyc (H 1 fun p hp => by rw [finrank_fin_fun]; exact pr p hp),
    one_not_cyc, mp, pr, fun G _ _ h => squarefree_card_cyclic G h⟩
  · intro F V _ _ _ _ T sq
    let b := Module.finBasis F V
    let M := LinearMap.toMatrix b b T
    have e1 : M.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
    rcases Nat.eq_zero_or_pos (Module.finrank F V) with z | hn
    · have : Subsingleton V := finrank_zero_iff.mp z
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨v, hv⟩ := cyc_matrix hn M (e1 ▸ sq)
    refine ⟨b.equivFun.symm v, ?_⟩
    have step (x : Fin (finrank F V) → F) : T (b.equivFun.symm x) = b.equivFun.symm (M *ᵥ x) := by
      apply b.equivFun.injective
      rw [b.equivFun.apply_symm_apply]
      have := LinearMap.toMatrix_mulVec_repr b b T (b.equivFun.symm x)
      have r : ⇑(b.repr (b.equivFun.symm x)) = x := by
        rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
      rw [r] at this
      exact this.symm
    have pow (m : ℕ) : (T ^ m) (b.equivFun.symm v)
        = b.equivFun.symm ((M.mulVecLin ^ m) v) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, step, pow_succ', mul_apply_eq_comp,
          mulVecLin_apply]
    have : (Set.range fun m : ℕ => (T ^ m) (b.equivFun.symm v))
        = b.equivFun.symm.toLinearMap '' Set.range (fun m : ℕ => (M.mulVecLin ^ m) v) := by
      rw [← Set.range_comp]
      exact congrArg _ (funext pow)
    rw [this, Submodule.span_image, hv, Submodule.map_top, LinearEquiv.range]

/-! ## Drill: read the list -/

/-- The list `t, t(t-1), t²(t-1)`. -/
noncomputable def a : Fin 3 → ℚ[X] := ![X, X * (X - 1), X ^ 2 * (X - 1)]

/-- The direct sum of the `ℚ[t]/(a i)`. -/
abbrev W := (i : Fin 3) → AdjoinRoot (a i)

/-- The operator: multiplication by `t`. -/
noncomputable def T : Module.End ℚ W :=
  LinearMap.pi fun i => (LinearMap.mulLeft ℚ (AdjoinRoot.root (a i))).comp (LinearMap.proj i)

lemma monic_one : ((X : ℚ[X]) - 1).Monic := by simpa using monic_X_sub_C (1 : ℚ)

lemma a_monic (i : Fin 3) : (a i).Monic := by
  fin_cases i
  · exact monic_X
  · exact monic_X.mul monic_one
  · exact (monic_X_pow 2).mul monic_one

lemma a_deg (i : Fin 3) : (a i).natDegree = i.val + 1 := by
  have h : ((X : ℚ[X]) - 1).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
  fin_cases i
  · exact natDegree_X
  · change (X * (X - 1) : ℚ[X]).natDegree = 2
    rw [monic_X.natDegree_mul monic_one, natDegree_X, h]
  · change (X ^ 2 * (X - 1) : ℚ[X]).natDegree = 3
    rw [(monic_X_pow 2).natDegree_mul monic_one, natDegree_X_pow, h]

lemma a_chain (i : Fin 3) : a i ∣ a 2 := by
  fin_cases i
  · change (X : ℚ[X]) ∣ X ^ 2 * (X - 1)
    exact dvd_mul_of_dvd_left (dvd_pow_self X two_ne_zero) _
  · change (X : ℚ[X]) * (X - 1) ∣ X ^ 2 * (X - 1)
    exact mul_dvd_mul_right (dvd_pow_self X two_ne_zero) _
  · exact dvd_rfl

lemma aeval_T (p : ℚ[X]) (x : W) (i : Fin 3) :
    (aeval T p) x i = AdjoinRoot.mk (a i) p * x i := by
  induction p using Polynomial.induction_on generalizing x with
  | C c => simp [Algebra.smul_def]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp, ih, aeval_X, map_mul _ (_ * _),
      AdjoinRoot.mk_X, mul_assoc]
    rfl

lemma minpoly_T : minpoly ℚ T = a 2 := by
  have iff (p : ℚ[X]) : aeval T p = 0 ↔ a 2 ∣ p := by
    constructor
    · intro h
      have := congrFun (LinearMap.congr_fun h (Pi.single 2 1)) 2
      rw [aeval_T] at this
      exact AdjoinRoot.mk_eq_zero.mp (by simpa using this)
    · intro h
      refine LinearMap.ext fun x => funext fun i => ?_
      rw [aeval_T, AdjoinRoot.mk_eq_zero.mpr ((a_chain i).trans h), zero_mul]
      rfl
  have (i : Fin 3) : Module.Finite ℚ (AdjoinRoot (a i)) := (a_monic i).finite_adjoinRoot
  have int : IsIntegral ℚ T := IsIntegral.of_finite ℚ T
  exact eq_of_monic_of_associated (minpoly.monic int) (a_monic 2)
    (associated_of_dvd_dvd (minpoly.dvd ℚ T ((iff _).mpr dvd_rfl))
      ((iff _).mp (minpoly.aeval ℚ T)))

/-- In `ℚ[t]/(a)` with `t ∣ a` the vectors killed by `t` form a space of dimension one. -/
lemma ker_one (f : ℚ[X]) (hf : f.Monic) (hX : X ∣ f) :
    finrank ℚ (LinearMap.ker (LinearMap.mulLeft ℚ (AdjoinRoot.root f))) = 1 := by
  obtain ⟨g, hg⟩ := hX
  have g0 : g ≠ 0 := fun z => hf.ne_zero (by rw [hg, z, mul_zero])
  have gne : AdjoinRoot.mk f g ≠ 0 := by
    rw [Ne, AdjoinRoot.mk_eq_zero]
    intro d
    have l := natDegree_le_of_dvd d g0
    rw [hg, natDegree_mul X_ne_zero g0, natDegree_X] at l
    omega
  have tg : AdjoinRoot.root f * AdjoinRoot.mk f g = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_mul, ← hg, AdjoinRoot.mk_self]
  have e : LinearMap.ker (LinearMap.mulLeft ℚ (AdjoinRoot.root f))
      = Submodule.span ℚ {AdjoinRoot.mk f g} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← AdjoinRoot.mk_X, ← map_mul,
        AdjoinRoot.mk_eq_zero, hg, mul_dvd_mul_iff_left X_ne_zero] at hx
      obtain ⟨q, rfl⟩ := hx
      refine Submodule.mem_span_singleton.mpr ⟨q.coeff 0, ?_⟩
      conv_rhs => rw [← X_mul_divX_add q]
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul,
        AdjoinRoot.mk_eq_mk]
      exact ⟨-q.divX, by rw [hg]; ring⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact tg
  rw [e, finrank_span_singleton gne]

/-- `dev.mod.grid.similar.one-basis-or-two/read-the-list`. Dimension `6`, degree of the minimal
polynomial `3`, dimension of the kernel `3`; with the sentences of the explanation. -/
theorem read_the_list :
    finrank ℚ W = 6 ∧ (minpoly ℚ T).natDegree = 3 ∧ finrank ℚ (LinearMap.ker T) = 3 ∧
    finrank ℚ W = ∑ i, (a i).natDegree ∧ minpoly ℚ T = a 2 ∧
    (∀ i, X ∣ a i ∧
      finrank ℚ (LinearMap.ker (LinearMap.mulLeft ℚ (AdjoinRoot.root (a i)))) = 1) := by
  have (i : Fin 3) : Module.Finite ℚ (AdjoinRoot (a i)) := (a_monic i).finite_adjoinRoot
  have (i : Fin 3) : Module.Free ℚ (AdjoinRoot (a i)) := Module.Free.of_divisionRing ℚ _
  have dim (i : Fin 3) : finrank ℚ (AdjoinRoot (a i)) = (a i).natDegree := by
    rw [(AdjoinRoot.powerBasis' (a_monic i)).finrank]
    rfl
  have total : finrank ℚ W = ∑ i, (a i).natDegree := by
    rw [finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => dim i
  have hX (i : Fin 3) : X ∣ a i := by
    fin_cases i
    · exact dvd_rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_left (dvd_pow_self X two_ne_zero) _
  have one (i : Fin 3) := ker_one (a i) (a_monic i) (hX i)
  have ker : finrank ℚ (LinearMap.ker T) = 3 := by
    let K := fun i => LinearMap.ker (LinearMap.mulLeft ℚ (AdjoinRoot.root (a i)))
    let e : LinearMap.ker T ≃ₗ[ℚ] ((i : Fin 3) → K i) :=
      { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_pi_fintype]
    simp only [K, one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨?_, ?_, ker, total, minpoly_T, fun i => ⟨hX i, one i⟩⟩
  · rw [total]; simp [a_deg, Fin.sum_univ_three]
  · rw [minpoly_T, a_deg]; rfl

end Arche.Lessons.Claims.PidB6
