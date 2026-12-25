import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.factors.pid-unique.two-halves`, stated in
the problem "One polynomial for all equations".
-/

open Polynomial

/-- `m` is a polynomial such that `f(M) = 0` exactly for the multiples `f` of `m`. Here `aeval M f` is
`f(M)`. -/
def Generates {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : ℝ[X]) : Prop :=
  ∀ f : ℝ[X], aeval M f = 0 ↔ m ∣ f

/-- `m'` is `m` times a constant other than `0`. -/
def UpToConstant (m m' : ℝ[X]) : Prop := ∃ c : ℝ, c ≠ 0 ∧ m' = C c * m

theorem upToConstant {m m' : ℝ[X]} (h : m ∣ m') (h' : m' ∣ m) : UpToConstant m m' := by
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd h h'
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.mp w.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hw, ← e, mul_comm]⟩

/-- The claim `m7`. The first part says what `f(M)` is. The second is (a), with the addition that `m` is
unique up to a constant factor. The third is (b): the matrices `0`, `1` and all others with `M² = M`, and an
example of the third kind for `n = 2`. The last part is (c). -/
theorem certificate :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (f : ℝ[X]),
      aeval M f = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • M ^ i) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      (∃ m : ℝ[X], m ≠ 0 ∧ Generates M m) ∧
        ∀ m m' : ℝ[X], Generates M m → Generates M m' → UpToConstant m m') ∧
    ((∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (m : ℝ[X]), 1 ≤ n → M ^ 2 = M → Generates M m →
      (M = 0 → UpToConstant X m) ∧ (M = 1 → UpToConstant (X - 1) m) ∧
        (M ≠ 0 → M ≠ 1 → UpToConstant (X * (X - 1)) m)) ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M ^ 2 = M ∧ M ≠ 0 ∧ M ≠ 1) ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (m g h : ℝ[X]), Generates M m → m = g * h →
      0 < g.natDegree → 0 < h.natDegree → aeval M g ≠ 0 ∧ aeval M h ≠ 0 ∧ aeval M g * aeval M h = 0 := by
  refine ⟨fun n M f => aeval_eq_sum_range M, fun n M => ⟨⟨minpoly ℝ M, minpoly.ne_zero
    (Algebra.IsIntegral.isIntegral M), fun f => (minpoly.dvd_iff).symm⟩, fun m m' h h' =>
    upToConstant ((h m').mp ((h' m').mpr dvd_rfl)) ((h' m).mp ((h m).mpr dvd_rfl))⟩,
    ⟨fun n M m hn hM hm => ?_, ?_⟩, ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h0 : aeval M m = 0 := (hm m).mpr dvd_rfl
    have hu : ¬ IsUnit m := fun hu => by
      have h1 := (hm 1).mpr hu.dvd
      rw [map_one] at h1
      exact one_ne_zero h1
    have hX1 : (X - 1 : ℝ[X]) = X - C 1 := by rw [C_1]
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · have h1 : m ∣ X := (hm X).mp (by rw [aeval_X, h])
      exact upToConstant ((irreducible_X.dvd_iff.mp h1).resolve_left hu).dvd h1
    · have h1 : m ∣ X - 1 := (hm _).mp (by rw [map_sub, aeval_X, map_one, h, sub_self])
      have hi : Irreducible (X - 1 : ℝ[X]) := hX1 ▸ irreducible_X_sub_C 1
      exact upToConstant ((hi.dvd_iff.mp h1).resolve_left hu).dvd h1
    · have h1 : m ∣ X * (X - 1) := (hm _).mp (by
        rw [map_mul, map_sub, aeval_X, map_one, mul_sub, mul_one, ← sq, hM, sub_self])
      -- `m` divides neither `X` nor `X - 1`, so both divide `m`
      have hi : Irreducible (X - 1 : ℝ[X]) := hX1 ▸ irreducible_X_sub_C 1
      have n1 : ¬ m ∣ X := fun h2 => h (by simpa using (hm X).mpr h2)
      have n2 : ¬ m ∣ X - 1 := fun h2 => h' (sub_eq_zero.mp (by simpa using (hm _).mpr h2))
      have d1 : X ∣ m := by
        by_contra hd
        exact n2 ((irreducible_X.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h1)
      have d2 : X - 1 ∣ m := by
        by_contra hd
        exact n1 ((hi.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_right h1)
      have hc : IsCoprime (X : ℝ[X]) (X - 1) := ⟨1, -1, by ring⟩
      exact upToConstant (hc.mul_dvd d1 d2) h1
  · refine ⟨!![1, 0; 0, 0], ?_, fun h => ?_, fun h => ?_⟩
    · rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 1) 1
  · rintro n M m g h hm rfl hg hh
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have hh0 : h ≠ 0 := by rintro rfl; simp at hh
    have hd := natDegree_mul hg0 hh0
    refine ⟨fun e => ?_, fun e => ?_, ?_⟩
    · have := natDegree_le_of_dvd ((hm g).mp e) hg0
      omega
    · have := natDegree_le_of_dvd ((hm h).mp e) hh0
      omega
    · rw [← map_mul]
      exact (hm _).mpr dvd_rfl

end Arche.Developments.TwoHalves.Claim7
