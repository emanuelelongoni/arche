import Arche.Lessons.First.L2Annihilate.Vector
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A basis that the `q`-th power rotates. An equation of degree less than `n` for the map
`x ↦ x^q` would be a polynomial with too many roots. -/

namespace Arche.Lessons.Next.N3Finite.NormalBasis
open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation (IsMinimal)
open Arche.Lessons.First.L2Annihilate.Vector (VectorMinimal cyclic_vector basis_iff kills_iff)

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K] {q n : ℕ}

lemma finite_base (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] : Finite F := Finite.of_injective _ (algebraMap F K).injective

/-- The map `x ↦ x^q` is linear over the field `F` with `q` elements. -/
lemma power_map (hF : Nat.card F = q) : ∃ φ : End F K, ∀ x, φ x = x ^ q := by
  have : Finite F := finite_base F K
  have := Fintype.ofFinite F
  exact ⟨(FiniteField.frobeniusAlgHom F K).toLinearMap, fun x => by
    rw [← hF, Nat.card_eq_fintype_card]; rfl⟩

omit [Finite K] in
lemma power_iterate {φ : End F K} (hφ : ∀ x, φ x = x ^ q) (i : ℕ) (x : K) :
    (φ ^ i) x = x ^ q ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hφ, ← pow_mul, ← pow_succ]

variable (K) in
include K in
lemma one_lt_base (hF : Nat.card F = q) : 1 < q := by
  have : Finite F := finite_base F K
  exact hF ▸ Finite.one_lt_card

lemma pos_dimension (hK : Nat.card K = q ^ n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := Finite.one_lt_card (α := K); simp [hK] at this
  · exact h

/-- The space has dimension `n`. -/
lemma dimension (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) : finrank F K = n := by
  have : Finite F := finite_base F K
  have h := Module.natCard_eq_pow_finrank (K := F) (V := K)
  rw [hF, hK] at h
  exact (Nat.pow_right_injective (one_lt_base K hF) h).symm

/-- Step 1, first half: `φⁿ = 1`. -/
lemma power_n (hK : Nat.card K = q ^ n) {φ : End F K} (hφ : ∀ x, φ x = x ^ q) : φ ^ n = 1 := by
  have := Fintype.ofFinite K
  ext x
  rw [power_iterate hφ, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card, one_apply_eq_self]

/-- Step 1, second half: a relation `c₀ + c₁φ + ⋯ + cₙ₋₁φⁿ⁻¹ = 0` gives the polynomial
`c₀X + c₁X^q + ⋯`, which has more roots than its degree. -/
lemma no_small_equation (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) {φ : End F K}
    (hφ : ∀ x, φ x = x ^ q) (c : ℕ → F) (h : ∑ i ∈ Finset.range n, c i • φ ^ i = 0) :
    ∀ i < n, c i = 0 := by
  have := Fintype.ofFinite K
  have hq := one_lt_base K hF
  have hn := pos_dimension hK
  let g : K[X] := ∑ i ∈ Finset.range n, C (algebraMap F K (c i)) * X ^ q ^ i
  have deg : g.natDegree ≤ q ^ (n - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right hq.le ?_)
    have := Finset.mem_range.mp hi; omega
  have roots (x : K) : g.eval x = 0 := by
    have := LinearMap.congr_fun h x
    simpa [g, eval_finsetSum, LinearMap.sum_apply, power_iterate hφ, Algebra.smul_def] using this
  have zero : g = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g Finset.univ (fun x _ => roots x) ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK]
    exact deg.trans_lt (Nat.pow_lt_pow_right hq (by omega))
  intro i hi
  have hc := congrArg (fun p : K[X] => p.coeff (q ^ i)) zero
  simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero,
    (Nat.pow_right_injective hq).eq_iff, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hi)] at hc
  exact (map_eq_zero _).mp hc

lemma natDegree_equation {F : Type*} [Field F] (n : ℕ) : (X ^ n - 1 : F[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : F))

/-- Step 1. The minimal polynomial of `φ` over `F` is `Xⁿ - 1`. -/
lemma minimal (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) {φ : End F K}
    (hφ : ∀ x, φ x = x ^ q) : IsMinimal φ (X ^ n - 1 : F[X]) := by
  have hn := pos_dimension hK
  have monic : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_C 1 hn.ne'
  have deg : (X ^ n - 1 : F[X]).natDegree = n := natDegree_equation n
  have kills : aeval φ (X ^ n - 1 : F[X]) = 0 := by simp [power_n hK hφ]
  refine ⟨monic, fun h => ⟨fun hh => ?_, ?_⟩⟩
  · -- the remainder of `h` annihilates `φ` and has degree less than `n`
    let r := h %ₘ (X ^ n - 1)
    have hr : aeval φ r = 0 := by
      have := congrArg (aeval φ) (modByMonic_add_div h (X ^ n - 1 : F[X]))
      rwa [map_add, map_mul, kills, zero_mul, add_zero, hh] at this
    have dr : r.natDegree < n := by
      have := natDegree_modByMonic_lt h monic (fun e => by simp [e] at deg; omega)
      rwa [deg] at this
    rw [aeval_eq_sum_range' dr] at hr
    have zero := no_small_equation hF hK hφ _ hr
    rw [← modByMonic_eq_zero_iff_dvd monic]
    ext i
    by_cases hi : i < n
    · exact zero i hi
    · exact coeff_eq_zero_of_natDegree_lt (by change r.natDegree < i; omega)
  · rintro ⟨s, rfl⟩
    rw [map_mul, kills, zero_mul]

/-- Step 3. Apply the `q`-th power to the sum. -/
lemma rotate (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (b : K) (c : ℕ → F) :
    (∑ i ∈ Finset.range n, algebraMap F K (c i) * b ^ q ^ i) ^ q =
      algebraMap F K (c (n - 1)) * b +
        ∑ i ∈ Finset.range (n - 1), algebraMap F K (c i) * b ^ q ^ (i + 1) := by
  obtain ⟨φ, hφ⟩ := power_map (K := K) hF
  have hn := pos_dimension hK
  have move (i : ℕ) : φ (algebraMap F K (c i) * b ^ q ^ i) =
      algebraMap F K (c i) * b ^ q ^ (i + 1) := by
    rw [← Algebra.smul_def, map_smul, hφ, ← pow_mul, ← pow_succ, Algebra.smul_def]
  have last : b ^ q ^ n = b := by
    rw [← power_iterate hφ, power_n hK hφ, one_apply_eq_self]
  rw [← hφ, map_sum, Finset.sum_congr rfl fun i _ => move i]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, last, Nat.add_sub_cancel, add_comm]

omit [Finite K] in
/-- The powers `b, b^q, …` are the vectors `b, φ(b), …`. -/
lemma same_vectors {φ : End F K} (hφ : ∀ x, φ x = x ^ q) (b : K) :
    (∃ B : Basis (Fin n) F K, ∀ i, B i = b ^ q ^ (i : ℕ)) ↔
      ∃ B : Basis (Fin n) F K, ∀ i, B i = (φ ^ (i : ℕ)) b := by
  simp only [power_iterate hφ]

omit [Finite K] in
/-- Step 2. If the minimal polynomial of the map has degree `n`, one vector gives the basis. -/
lemma vector_of_degree [FiniteDimensional F K] {φ : End F K} {m : F[X]} (hm : IsMinimal φ m)
    (deg : m.natDegree = n) (dim : finrank F K = n) :
    ∃ b : K, ∃ B : Basis (Fin n) F K, ∀ i, B i = (φ ^ (i : ℕ)) b := by
  obtain ⟨b, hb⟩ := cyclic_vector hm
  exact ⟨b, (basis_iff dim hb).mpr deg⟩

/-- fld.power.normal-basis.proof: let `K` have `q ^ n` elements and let `F` be a subfield with `q`
elements. (a) There is `b` for which `b, b^q, …, b^(q^(n-1))` is a basis of `K` over `F`.
(b) For such `b` the `q`-th power moves each coordinate one place on, and the last one to the
first place. -/
theorem normal_basis (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] (q n : ℕ)
    (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) :
    (∃ b : K, ∃ B : Basis (Fin n) F K, ∀ i, B i = b ^ q ^ (i : ℕ)) ∧
    ∀ b : K, (∃ B : Basis (Fin n) F K, ∀ i, B i = b ^ q ^ (i : ℕ)) →
      ∀ (x : K) (c : ℕ → F), x = ∑ i ∈ Finset.range n, algebraMap F K (c i) * b ^ q ^ i →
        x ^ q = algebraMap F K (c (n - 1)) * b +
          ∑ i ∈ Finset.range (n - 1), algebraMap F K (c i) * b ^ q ^ (i + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := power_map (K := K) hF
    obtain ⟨b, hb⟩ :=
      vector_of_degree (minimal hF hK hφ) (natDegree_equation n) (dimension hF hK)
    exact ⟨b, (same_vectors hφ b).mpr hb⟩
  intro b _ x c hx
  rw [hx]
  exact rotate hF hK b c

end Arche.Lessons.Next.N3Finite.NormalBasis
