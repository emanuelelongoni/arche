import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.content.descend.hidden-six`, stated in the problem
"Matrices with whole entries".
-/

open Polynomial

open Matrix

/-- All coefficients of the rational polynomial `h` are whole numbers. -/
def Whole (h : ℚ[X]) : Prop := ∀ n, ∃ z : ℤ, h.coeff n = z

/-- The polynomial `m` has rational coefficients and leading coefficient `1`, the matrix `M` put into
it gives `0`, and no other such polynomial has a smaller degree. -/
def IsLeastFor {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (m : ℚ[X]) : Prop :=
  m.Monic ∧ aeval (M.map (algebraMap ℤ ℚ)) m = 0 ∧
    ∀ f : ℚ[X], f.Monic → aeval (M.map (algebraMap ℤ ℚ)) f = 0 → m.natDegree ≤ f.natDegree

section General

variable {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)

/-- Every rational eigenvalue of an integer matrix is an integer. -/
theorem eigenvalue {r : ℚ} {v : n → ℚ} (hv : v ≠ 0)
    (h : M.map (algebraMap ℤ ℚ) *ᵥ v = r • v) : ∃ z : ℤ, r = z := by
  have h0 : (M.map (algebraMap ℤ ℚ)).charpoly.eval r = 0 := by
    rw [eval_charpoly]
    refine exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    rw [sub_mulVec, h, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_self]
  rw [charpoly_map, eval_map] at h0
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic M.charpoly_monic (r := r) h0
  exact ⟨z, hz.symm⟩

theorem aeval_charpoly_map :
    aeval (M.map (algebraMap ℤ ℚ)) (M.charpoly.map (algebraMap ℤ ℚ)) = 0 := by
  rw [← charpoly_map]
  exact aeval_self_charpoly _

theorem isIntegral_map : IsIntegral ℚ (M.map (algebraMap ℤ ℚ)) :=
  ⟨_, M.charpoly_monic.map _, by rw [← aeval_def]; exact aeval_charpoly_map M⟩

theorem isLeastFor_iff (m : ℚ[X]) :
    IsLeastFor M m ↔ m = minpoly ℚ (M.map (algebraMap ℤ ℚ)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact minpoly.unique _ _ h1 h2 fun f hf h0 => by
      rw [degree_eq_natDegree h1.ne_zero, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast h3 f hf h0
  · rintro rfl
    exact ⟨minpoly.monic (isIntegral_map M), minpoly.aeval _ _, fun f hf h0 =>
      natDegree_le_natDegree (minpoly.min _ _ hf h0)⟩

/-- The polynomial of least degree has whole coefficients. -/
theorem whole {m : ℚ[X]} (h : IsLeastFor M m) : Whole m := by
  have hd : m ∣ M.charpoly.map (algebraMap ℤ ℚ) := by
    rw [(isLeastFor_iff M m).1 h]
    exact minpoly.dvd _ _ (aeval_charpoly_map M)
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ M.charpoly_monic hd
  rw [h.1.leadingCoeff, C_1, mul_one] at hg
  intro k
  exact ⟨g.coeff k, by rw [← hg, coeff_map]; rfl⟩

end General

/-- The two complex eigenvalues of an integer `2 × 2` matrix, counted as roots of `det (X - M)`, have
the trace as their sum. -/
theorem trace_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (algebraMap ℤ ℂ)).charpoly.roots.card = 2 ∧
      (M.map (algebraMap ℤ ℂ)).charpoly.roots.sum = M.trace := by
  constructor
  · rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  · rw [← trace_eq_sum_roots_charpoly]
    simp [trace_fin_two]

/-- If a power of `M` is the identity matrix, the complex eigenvalues of `M` have absolute value `1`,
and the trace has at most the absolute value `2`. -/
theorem trace_le {M : Matrix (Fin 2) (Fin 2) ℤ} {k : ℕ} (hk : 1 ≤ k) (h : M ^ k = 1) :
    |M.trace| ≤ 2 := by
  set A := M.map (algebraMap ℤ ℂ) with hA
  have hAk : A ^ k = 1 := by
    have := congrArg (algebraMap ℤ ℂ).mapMatrix h
    rwa [map_pow, map_one] at this
  have h1 : ∀ z ∈ A.charpoly.roots, ‖z‖ = 1 := by
    intro z hz
    have hs : z ∈ spectrum ℂ A :=
      mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz)
    have hp := _root_.spectrum.pow_mem_pow A k hs
    rw [hAk, spectrum.one_eq, Set.mem_singleton_iff] at hp
    exact Complex.norm_eq_one_of_pow_eq_one hp (by omega)
  have h2 : ‖A.charpoly.roots.sum‖ ≤ 2 := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, (trace_eq M).1]
    norm_num
  rw [(trace_eq M).2, Complex.norm_intCast] at h2
  exact_mod_cast h2

/-- First part: every rational eigenvalue of an integer matrix, of any size, is an integer. Second
part: among the rational polynomials with leading coefficient `1` into which `M` can be put with the
result `0`, there is exactly one of least degree, and it has whole coefficients. Third part: if `M` is
an integer `2 × 2` matrix and `M ^ k` is the identity matrix for some `k ≥ 1`, its trace is one of
`-2, -1, 0, 1, 2`. Fourth part: all five values occur. The last part says that the trace is the sum
of the two complex eigenvalues. -/
theorem certificate :
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (r : ℚ) (v : n → ℚ), v ≠ 0 →
      M.map (algebraMap ℤ ℚ) *ᵥ v = r • v → ∃ z : ℤ, r = z) ∧
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (M : Matrix n n ℤ),
      (∃! m, IsLeastFor M m) ∧ ∀ m, IsLeastFor M m → Whole m) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ), 1 ≤ k → M ^ k = 1 →
      M.trace ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) ∧
    (∀ s ∈ ({-2, -1, 0, 1, 2} : Set ℤ), ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ),
      1 ≤ k ∧ M ^ k = 1 ∧ M.trace = s) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) ℤ, (M.map (algebraMap ℤ ℂ)).charpoly.roots.card = 2 ∧
      (M.map (algebraMap ℤ ℂ)).charpoly.roots.sum = M.trace := by
  refine ⟨fun n _ _ M r v hv h => eigenvalue M hv h, fun n _ _ M =>
    ⟨⟨_, (isLeastFor_iff M _).2 rfl, fun m => (isLeastFor_iff M m).1⟩, fun m => whole M⟩,
    ?_, ?_, trace_eq⟩
  · intro M k hk h
    have := abs_le.1 (trace_le hk h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨!![-1, 0; 0, -1], 2, by norm_num, by decide, by decide⟩
    · exact ⟨!![0, -1; 1, -1], 6, by norm_num, by decide, by decide⟩
    · exact ⟨!![0, -1; 1, 0], 4, by norm_num, by decide, by decide⟩
    · exact ⟨!![0, -1; 1, 1], 6, by norm_num, by decide, by decide⟩
    · exact ⟨1, 1, by norm_num, by decide, by decide⟩

end Arche.Developments.HiddenSix.Claim8
