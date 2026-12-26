import Arche.Lessons.MissingAlgebra.Primary.Decomposition
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-! The square of a prime ideal need not be primary (ring.climb.false-prime-power.witness). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.LineOnCone

open MvPolynomial Arche.Lessons.MissingAlgebra.Primary.Decomposition

universe u

noncomputable section

/-- The refuted claim: in a commutative Noetherian ring the square of a prime ideal is primary. -/
def Claim : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (P : Ideal R), P.IsPrime → PrimaryIdeal (P ^ 2)

variable (K : Type u) [Field K]

/-- The polynomial ring `K[x, y, z]`. -/
abbrev A := MvPolynomial (Fin 3) K

/-- The ideal `(xy - z²)`. -/
abbrev cone : Ideal (A K) := Ideal.span {X 0 * X 1 - X 2 ^ 2}

/-- The ring `R = K[x, y, z]/(xy - z²)`. -/
abbrev R := A K ⧸ cone K

/-- The class of `x`. -/
abbrev x : R K := Ideal.Quotient.mk (cone K) (X 0)
/-- The class of `y`. -/
abbrev y : R K := Ideal.Quotient.mk (cone K) (X 1)
/-- The class of `z`. -/
abbrev z : R K := Ideal.Quotient.mk (cone K) (X 2)

/-- The ideal `P = (x, z)` of `R`. -/
abbrev P : Ideal (R K) := Ideal.span {x K, z K}

/-- On the cone `xy = z²`. -/
theorem relation : x K * y K = z K ^ 2 := by
  rw [← map_mul, ← map_pow]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)

/-- The map `R → K[y]` that sends `x` and `z` to `0`. -/
def toLine : R K →ₐ[K] Polynomial K :=
  Ideal.Quotient.liftₐ (cone K) (aeval ![0, Polynomial.X, 0]) (by
    intro a ha
    have : cone K ≤ RingHom.ker (aeval ![0, Polynomial.X, 0] : A K →ₐ[K] Polynomial K).toRingHom := by
      rw [Ideal.span_le]
      rintro _ rfl
      simp [RingHom.mem_ker]
    exact this ha)

theorem toLine_mk (f : A K) : toLine K (Ideal.Quotient.mk (cone K) f)
    = aeval ![0, Polynomial.X, 0] f := rfl

theorem toLine_x : toLine K (x K) = 0 := by simp [toLine_mk]
theorem toLine_y : toLine K (y K) = Polynomial.X := by simp [toLine_mk]
theorem toLine_z : toLine K (z K) = 0 := by simp [toLine_mk]

/-- Modulo `P` each element is a polynomial in `y`. -/
theorem mod_line (r : R K) : r - Polynomial.aeval (y K) (toLine K r) ∈ P K := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h : (Ideal.Quotient.mkₐ K (P K)).comp (Ideal.Quotient.mkₐ K (cone K))
      = ((Ideal.Quotient.mkₐ K (P K)).comp
          ((Polynomial.aeval (y K)).comp (toLine K))).comp (Ideal.Quotient.mkₐ K (cone K)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    fin_cases i
    · change Ideal.Quotient.mk (P K) (x K)
        = Ideal.Quotient.mk (P K) (Polynomial.aeval (y K) (toLine K (x K)))
      rw [toLine_x, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · change Ideal.Quotient.mk (P K) (y K)
        = Ideal.Quotient.mk (P K) (Polynomial.aeval (y K) (toLine K (y K)))
      rw [toLine_y, Polynomial.aeval_X]
    · change Ideal.Quotient.mk (P K) (z K)
        = Ideal.Quotient.mk (P K) (Polynomial.aeval (y K) (toLine K (z K)))
      rw [toLine_z, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h f)

/-- Step 1. `P` is the kernel of `R → K[y]`. -/
theorem P_eq_ker : P K = RingHom.ker (toLine K : R K →+* Polynomial K) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro r (rfl | rfl)
    exacts [toLine_x K, toLine_z K]
  · intro r hr
    have := mod_line K r
    rwa [show toLine K r = 0 from hr, map_zero, sub_zero] at this

theorem toLine_surjective : Function.Surjective (toLine K) := fun p => by
  refine ⟨Polynomial.aeval (y K) p, ?_⟩
  have h : (toLine K).comp (Polynomial.aeval (y K)) = AlgHom.id K _ :=
    Polynomial.algHom_ext (by simp [toLine_y])
  exact DFunLike.congr_fun h p

/-- Step 1. `R/P ≅ K[y]`. -/
def quotientLine : (R K ⧸ P K) ≃ₐ[K] Polynomial K :=
  (Ideal.quotientEquivAlgOfEq K (P_eq_ker K)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toLine_surjective K))

theorem quotientLine_y : quotientLine K (Ideal.Quotient.mk (P K) (y K)) = Polynomial.X :=
  toLine_y K

/-- Step 1. `P` is prime. -/
theorem P_prime : (P K).IsPrime := by
  rw [P_eq_ker]
  exact RingHom.ker_isPrime _

/-- Step 1. No power of `y` lies in `P`. -/
theorem y_pow (n : ℕ) : y K ^ n ∉ P K := by
  rw [P_eq_ker]
  change toLine K (y K ^ n) ≠ 0
  rw [map_pow, toLine_y]
  exact pow_ne_zero n Polynomial.X_ne_zero

/-- Step 2. An element of `P²` is `ax² + bxz + cz²`. -/
theorem mem_sq {r : R K} (h : r ∈ P K ^ 2) :
    ∃ a b c, r = a * x K ^ 2 + b * (x K * z K) + c * z K ^ 2 := by
  rw [pow_two, Ideal.span_mul_span] at h
  induction h using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_mul.mp hr
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact ⟨1, 0, 0, by ring⟩
    · exact ⟨0, 1, 0, by ring⟩
    · exact ⟨0, 1, 0, by ring⟩
    · exact ⟨0, 0, 1, by ring⟩
  | zero => exact ⟨0, 0, 0, by ring⟩
  | add r s _ _ hr hs =>
    obtain ⟨a, b, c, rfl⟩ := hr
    obtain ⟨a', b', c', rfl⟩ := hs
    exact ⟨a + a', b + b', c + c', by ring⟩
  | smul t r _ hr =>
    obtain ⟨a, b, c, rfl⟩ := hr
    exact ⟨t * a, t * b, t * c, by rw [smul_eq_mul]; ring⟩

/-- A product with two variables has no monomial `x`. -/
theorem no_linear (a : A K) (i j : Fin 3) :
    (a * (X i * X j)).coeff (Finsupp.single 0 1) = 0 := by
  rw [← mul_assoc, coeff_mul_X']
  split_ifs with h
  · have hj : j = 0 := by
      by_contra hj
      exact (Finsupp.mem_support_iff.mp h) (Finsupp.single_eq_of_ne hj)
    subst hj
    rw [tsub_self, coeff_mul_X']
    simp
  · rfl

/-- Step 2. `x ∉ P²`, by the monomials of degree `1` in `K[x, y, z]`. -/
theorem x_notMem : x K ∉ P K ^ 2 := by
  intro h
  obtain ⟨a, b, c, e⟩ := mem_sq K h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  simp only [← map_mul, ← map_pow, ← map_add] at e
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp e)
  have e' : (X 0 : A K) = a * (X 0 * X 0) + b * (X 0 * X 2) + c * (X 2 * X 2)
      + (d * (X 0 * X 1) - d * (X 2 * X 2)) := by linear_combination -hd
  have : (X 0 : A K).coeff (Finsupp.single 0 1) = _ :=
    congrArg (fun p : A K => p.coeff (Finsupp.single 0 1)) e'
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply,
    sub_apply] at this
  rw [ no_linear, no_linear, no_linear, no_linear,
    no_linear, coeff_X] at this
  simp at this

/-- The powers of a maximal ideal are primary: outside `M` each element is a unit modulo `Mⁿ`. -/
theorem maximal_power {S : Type u} [CommRing S] {M : Ideal S} (hM : M.IsMaximal) {n : ℕ}
    (hn : 1 ≤ n) : (∀ b ∉ M, ∃ c, 1 - b * c ∈ M ^ n) ∧ PrimaryIdeal (M ^ n) := by
  have unit : ∀ b ∉ M, ∃ c, 1 - b * c ∈ M ^ n := by
    intro b hb
    obtain ⟨c, m, hm, e⟩ := hM.exists_inv hb
    obtain ⟨t, ht⟩ : b * c ∣ 1 - (1 - b * c) ^ n := by
      have := sub_dvd_pow_sub_pow (1 : S) (1 - b * c) n
      rwa [one_pow, sub_sub_cancel] at this
    refine ⟨c * t, ?_⟩
    rw [← mul_assoc, ← ht, sub_sub_cancel]
    refine Ideal.pow_mem_pow ?_ n
    rwa [show 1 - b * c = m by linear_combination -e]
  refine ⟨unit, fun h => hM.ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self (by omega))), ?_⟩
  intro a b hab
  by_cases hb : b ∈ M
  · exact Or.inr ⟨n, hn, Ideal.pow_mem_pow hb n⟩
  · obtain ⟨c, hc⟩ := unit b hb
    left
    rw [show a = a * (1 - b * c) + c * (a * b) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ hc) (Ideal.mul_mem_left _ _ hab)

/-- In a principal ideal domain the powers of a prime ideal are primary. -/
theorem pid_power {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] {Q : Ideal S}
    (hQ : Q.IsPrime) {n : ℕ} (hn : 1 ≤ n) : PrimaryIdeal (Q ^ n) := by
  by_cases h0 : Q = ⊥
  · subst h0
    rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot]
    exact ⟨hQ.ne_top, fun a b hab => (hQ.mem_or_mem hab).imp id fun h => ⟨1, le_rfl, by simpa⟩⟩
  · exact (maximal_power (IsPrime.to_maximal_ideal (hpi := hQ) h0) hn).2

/-- ring.climb.false-prime-power.witness. For every field `K`, in `R = K[x, y, z]/(xy - z²)` and
with `P = (x, z)`: the ring is Noetherian, `R/P ≅ K[y]`, `P` is prime and contains no power of `y`;
`xy = z²` lies in `P²`, but `x` and all powers of `y` do not. So the claim is false. Powers of
maximal ideals, and of prime ideals in principal ideal domains, are primary. -/
theorem line_on_cone :
    (IsNoetherianRing (R K) ∧
      (∃ e : (R K ⧸ P K) ≃ₐ[K] Polynomial K, e (Ideal.Quotient.mk (P K) (y K)) = Polynomial.X) ∧
      (P K).IsPrime ∧ (∀ n, y K ^ n ∉ P K) ∧
      x K * y K = z K ^ 2 ∧ x K * y K ∈ P K ^ 2 ∧ x K ∉ P K ^ 2 ∧
      (∀ n ≥ 1, y K ^ n ∉ P K ^ 2) ∧ ¬ PrimaryIdeal (P K ^ 2)) ∧
    ¬ Claim.{u} ∧
    (∀ (S : Type u) [CommRing S] (M : Ideal S), M.IsMaximal → ∀ n ≥ 1,
      (∀ b ∉ M, IsUnit (Ideal.Quotient.mk (M ^ n) b)) ∧ PrimaryIdeal (M ^ n)) ∧
    ∀ (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] (Q : Ideal S), Q.IsPrime →
      ∀ n ≥ 1, PrimaryIdeal (Q ^ n) := by
  have hxy : x K * y K ∈ P K ^ 2 := by
    rw [relation]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2
  have hy : ∀ n ≥ 1, y K ^ n ∉ P K ^ 2 := fun n _ h =>
    y_pow K n (Ideal.pow_le_self two_ne_zero h)
  have not_primary : ¬ PrimaryIdeal (P K ^ 2) := fun h => by
    rcases h.2 _ _ hxy with h | ⟨n, hn, h⟩
    exacts [x_notMem K h, hy n hn h]
  refine ⟨⟨inferInstance, ⟨quotientLine K, quotientLine_y K⟩, P_prime K, y_pow K, relation K, hxy,
    x_notMem K, hy, not_primary⟩, fun h => not_primary (h (R K) (P K) (P_prime K)), ?_, ?_⟩
  · intro S _ M hM n hn
    refine ⟨fun b hb => ?_, (maximal_power hM hn).2⟩
    obtain ⟨c, hc⟩ := (maximal_power hM hn).1 b hb
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (M ^ n) c) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (M ^ n))]
    exact (Ideal.Quotient.eq.mpr hc).symm
  · exact fun S _ _ _ Q hQ n hn => pid_power hQ hn

end

end Arche.Lessons.Next.N9Climb.LineOnCone
