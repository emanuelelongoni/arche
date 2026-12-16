import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Roman I 9.68 at zero. Work in any coordinates exhibiting the channels.
Lean numbers slots from 0. No choice or construction of Jordan basis is assumed
beyond the given coordinate equivalence and one-tick rule. -/

namespace Arche.Channels

open Module Polynomial

noncomputable section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Rows (K : Type*) (s : ι → ℕ) := (i : ι) → Fin (s i) → K

def nullity (N : End K V) (k : ℕ) := finrank K (LinearMap.ker (N ^ k))

theorem signKernel (N : End K V) (k : ℕ) :
    LinearMap.ker ((-N) ^ k) = LinearMap.ker (N ^ k) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_pow]
  · rw [ho.neg_pow]
    ext x
    simp

section
variable {N : End K V} {s : ι → ℕ} (e : V ≃ₗ[K] Rows K s)
  (h : ∀ x i (j : Fin (s i)), e (N x) i j =
      if hj : j.val + 1 < s i then e x i ⟨j.val + 1, hj⟩ else 0)

include h

theorem iterate (x : V) (i : ι) (j : Fin (s i)) (k : ℕ) :
    e ((N ^ k) x) i j =
      if hj : j.val + k < s i then e x i ⟨j.val + k, hj⟩ else 0 := by
  induction k generalizing j with
  | zero => simp [j.isLt]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, h]
    split
    · rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm 1 k]
    · rw [dite_eq_right (by omega)]

theorem silent (x : V) (k : ℕ) :
    (N ^ k) x = 0 ↔ ∀ i (j : Fin (s i)), k ≤ j.val → e x i j = 0 := by
  constructor
  · intro hx i j hj
    have read := iterate e h x i ⟨j.val - k, by omega⟩ k
    simpa [hx, Nat.sub_add_cancel hj, j.isLt] using read.symm
  · intro hx
    apply e.injective
    rw [map_zero]
    funext i j
    rw [iterate e h]
    split
    · exact hx _ _ (by simp)
    · rfl

/-- Drop the forced zeroes, with zero padding as inverse. -/
def freeSlots (k : ℕ) :
    LinearMap.ker (N ^ k) ≃ₗ[K] Rows K (fun i => min k (s i)) where
  toFun x i j := e x i ⟨j.val, (lt_min_iff.mp j.isLt).2⟩
  map_add' x y := by funext i j; simp
  map_smul' c x := by funext i j; simp
  invFun y := ⟨e.symm (fun i j => if hj : j.val < min k (s i) then y i ⟨j.val, hj⟩ else 0),
    by
      rw [LinearMap.mem_ker, silent e h, e.apply_symm_apply]
      intro i j hj
      exact dite_eq_right (by omega)⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    simp only [e.apply_symm_apply]
    funext i j
    split
    · rfl
    · exact ((silent e h x k).mp x.property i j (by omega)).symm
  right_inv y := by
    funext i j
    simp [(lt_min_iff.mp j.isLt).1]

variable [Fintype ι]

theorem count (k : ℕ) : nullity N k = ∑ i, min k (s i) := by
  rw [nullity, (freeSlots e h k).finrank_eq]
  unfold Rows
  rw [finrank_pi_fintype]
  simp

theorem rises (k : ℕ) :
    nullity N (k + 1) - nullity N k = ∑ i, if k < s i then 1 else 0 := by
  have add : nullity N (k + 1) = nullity N k + ∑ i, if k < s i then 1 else 0 := by
    rw [count e h, count e h, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  omega

theorem drops (k : ℕ) : (Finset.univ.filter (fun i => s i = k + 1)).card =
    (nullity N (k + 1) - nullity N k) - (nullity N (k + 2) - nullity N (k + 1)) := by
  rw [rises e h k, rises e h (k+1)]
  have splitCount : (∑ i, if k < s i then 1 else 0) =
      (∑ i, if s i = k + 1 then 1 else 0) + ∑ i, if k + 1 < s i then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [splitCount, Nat.add_sub_cancel]
  simp

theorem twiceMiddle (k : ℕ) : (Finset.univ.filter (fun i => s i = k + 1)).card +
    nullity (-N) k + nullity (-N) (k + 2) = 2 * nullity (-N) (k + 1) := by
  have signed (j : ℕ) : nullity (-N) j = nullity N j := by
    rw [nullity, nullity, signKernel]
  rw [signed, signed, signed, drops e h]
  have increasing (n : ℕ) : nullity N n ≤ nullity N (n+1) := by
    rw [count e h, count e h]
    exact Finset.sum_le_sum fun i _ => by omega
  have decreasing : nullity N (k+2) - nullity N (k+1) ≤ nullity N (k+1) - nullity N k := by
    rw [rises e h k, rises e h (k+1)]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  have h1 := increasing k
  have h2 : nullity N (k+1) ≤ nullity N (k+2) := increasing (k+1)
  generalize nullity N k = a, nullity N (k+1) = b, nullity N (k+2) = c at h1 h2 decreasing ⊢
  omega

theorem recover (h0 : N ^ 4 = 0)
    (h1 : nullity N 1 = 3) (h2 : nullity N 2 = 5)
    (h3 : nullity N 3 = 6) (h4 : nullity N 4 = 7) (k : ℕ) :
    (Finset.univ.filter (fun i => s i = k + 1)).card =
      if k = 0 ∨ k = 1 ∨ k = 3 then 1 else 0 := by
  have hz : nullity N 0 = 0 := by simp [count e h]
  have tail (n : ℕ) (hn : 4 ≤ n) : nullity N n = 7 := by
    rw [← h4, nullity, nullity, pow_eq_zero_of_le hn h0, h0]
  rw [drops e h]
  by_cases hk : k < 4
  · interval_cases k <;> simp [hz, h1, h2, h3, h4, tail 5 (by decide)]
  · rw [tail k (by omega), tail (k + 1) (by omega), tail (k + 2) (by omega)]
    split <;> omega

end

/-- The actual recorder, without a change of basis. -/
def tick (K : Type*) [Field K] (s : ι → ℕ) : End K (Rows K s) where
  toFun x i j := if hj : j.val + 1 < s i then x i ⟨j.val + 1, hj⟩ else 0
  map_add' x y := by funext i j; simp; split <;> simp
  map_smul' c x := by funext i j; simp

theorem stop (K : Type*) [Field K] (s : ι → ℕ) (k : ℕ) (bound : ∀ i, s i ≤ k) :
    tick K s ^ k = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply]
  apply (silent (N := tick K s) (s := s) (LinearEquiv.refl K _) (fun _ _ _ => rfl) x k).mpr
  intro i j hj
  have := bound i
  omega

theorem totals (K : Type*) [Field K] [Fintype ι] (s : ι → ℕ) (k : ℕ) :
    nullity (tick K s) k = ∑ i, min k (s i) :=
  count (LinearEquiv.refl K _) (fun _ _ _ => rfl) k

abbrev recorder := tick ℂ ![4, 2, 1]

theorem runningTotals :
    recorder ^ 4 = 0 ∧ nullity recorder 1 = 3 ∧ nullity recorder 2 = 5 ∧
    nullity recorder 3 = 6 ∧ nullity recorder 4 = 7 := by
  refine ⟨stop _ _ _ (by decide), ?_⟩
  simp only [recorder, totals]
  decide

/-- Roman I, print 367, item 1 vs the later subtraction at k = 1. -/
theorem firstDrop :
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i < 1)).card = 0 ∧
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i = 1)).card = 1 ∧
    (nullity recorder 1 - nullity recorder 0) - (nullity recorder 2 - nullity recorder 1) = 1 ∧
    (Finset.univ.filter (fun i => (![4, 2, 1] : Fin 3 → ℕ) i < 1)).card ≠
      (nullity recorder 1 - nullity recorder 0) - (nullity recorder 2 - nullity recorder 1) := by
  simp only [recorder, totals]
  decide

abbrev first := tick ℂ ![3, 1]
abbrev second := tick ℂ ![2, 2]

/-- Quote the characteristic polynomial of a nilpotent operator only after
checking the power bound. Compute the ambient dimension from the rows. -/
theorem polynomial [Fintype ι] (s : ι → ℕ) (k : ℕ) (bound : ∀ i, s i ≤ k) :
    (tick ℂ s).charpoly = X ^ (∑ i, s i) := by
  have hn : IsNilpotent (tick ℂ s) := ⟨k, stop _ _ _ bound⟩
  rw [hn.charpoly_eq_X_pow_finrank]
  unfold Rows
  rw [finrank_pi_fintype]
  simp

theorem twins :
    first ^ 3 = 0 ∧ second ^ 2 = 0 ∧
    first.charpoly = X ^ 4 ∧ second.charpoly = X ^ 4 ∧
    first.charpoly = second.charpoly ∧
    nullity first 1 = 2 ∧ nullity second 1 = 2 ∧
    nullity first 2 = 3 ∧ nullity second 2 = 4 ∧ nullity first 2 ≠ nullity second 2 := by
  refine ⟨stop _ _ _ (by decide), stop _ _ _ (by decide), ?_⟩
  rw [first, second, polynomial _ 3 (by decide), polynomial _ 2 (by decide)]
  simp [totals, Fin.sum_univ_two]

theorem splitPower (N : End K V) (k : ℕ) (h : N ^ k = 0) :
    minpoly K N ∣ X ^ k ∧ (minpoly K N).Splits := by
  have hd : minpoly K N ∣ X ^ k := minpoly.dvd K N (by simpa using h)
  exact ⟨hd, (Splits.X_pow k).of_dvd (pow_ne_zero _ X_ne_zero) hd⟩

section Normal

open Module.End
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (T : End ℂ E) (hn : T.adjoint * T = T * T.adjoint)

include hn

/-- The error in the proposed adjoint eigenvalue belongs to the eigenspace
and is orthogonal to it. Mathlib takes the second inner product slot linear. -/
theorem onEigen {z : ℂ} {v : E} (hv : T v = z • v) :
    T.adjoint v = conj z • v := by
  let w := T.adjoint v - conj z • v
  have commute : T (T.adjoint v) = T.adjoint (T v) := DFunLike.congr_fun hn.symm v
  have hw : T w = z • w := by
    unfold w
    rw [map_sub, commute, map_smul, hv, map_smul, smul_sub, smul_comm (conj z) z]
  apply sub_eq_zero.mp
  change w = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  calc
    inner ℂ w w = inner ℂ v (T w) - z * inner ℂ v w := by
      change inner ℂ (T.adjoint v - conj z • v) w = _
      rw [inner_sub_left, LinearMap.adjoint_inner_left, inner_smul_left]
      simp
    _ = 0 := by rw [hw, inner_smul_right, sub_self]

theorem separate :
    OrthogonalFamily ℂ (fun z : T.Eigenvalues => eigenspace T z)
      fun z => (eigenspace T z).subtypeₗᵢ := by
  rintro a b hab ⟨v, hv⟩ ⟨w, hw⟩
  rw [mem_eigenspace_iff] at hv hw
  change inner ℂ v w = 0
  have key := LinearMap.adjoint_inner_left T w v
  rw [onEigen T hn hv, hw, inner_smul_left, inner_smul_right] at key
  simp only [starRingEnd_self_apply] at key
  exact (mul_eq_zero.mp (show (a.val - b.val) * inner ℂ v w = 0 by
    rw [sub_mul, key, sub_self])).resolve_left (sub_ne_zero.mpr fun h => hab (Subtype.ext h))

theorem fill : (⨆ z : T.Eigenvalues, eigenspace T z)ᗮ = ⊥ := by
  change (⨆ z : { z // eigenspace T z ≠ ⊥ }, eigenspace T z)ᗮ = ⊥
  rw [iSup_ne_bot_subtype]
  let P := (⨆ z, eigenspace T z)ᗮ
  have inv : ∀ ⦃v⦄, v ∈ P → T v ∈ P := by
    intro v hv
    unfold P at *
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    apply T.iInf_invariant _ v hv
    intro z x hx w hw
    rw [← LinearMap.adjoint_inner_left, onEigen T hn (mem_eigenspace_iff.mp hw)]
    simp [inner_smul_left, hx w hw]
  by_contra hp
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hp
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T.restrict inv)
  have disj : eigenspace T z ⟂ P :=
    (Submodule.isOrtho_orthogonal_right _).mono_left (le_iSup _ _)
  exact hz (eigenspace_restrict_eq_bot inv disj.disjoint)

theorem orthonormal :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
      ∀ i, ∃ z : ℂ, T (b i) = z • b i := by
  have family := separate T hn
  have full := family.isInternal_iff.mpr (fill T hn)
  refine ⟨full.subordinateOrthonormalBasis rfl family, fun i => ?_⟩
  exact ⟨(full.subordinateOrthonormalBasisIndex rfl i family).val,
    mem_eigenspace_iff.mp (full.subordinateOrthonormalBasis_subordinate rfl i family)⟩

theorem returnToReport (ht : T ^ 4 = 0) (hd : finrank ℂ E = 7) :
    T = 0 ∧ nullity T 1 = 7 ∧ nullity T 1 ≠ 3 := by
  obtain ⟨b, hb⟩ := orthonormal T hn
  have zero : T = 0 := by
    apply b.toBasis.ext
    intro i
    obtain ⟨z, hz⟩ := hb i
    have nonzero : b i ≠ 0 := b.toBasis.ne_zero i
    have hv : T.HasEigenvector z (b i) := ⟨mem_eigenspace_iff.mpr hz, nonzero⟩
    have kill := hv.pow_apply 4
    rw [ht, LinearMap.zero_apply] at kill
    have hz0 : z = 0 := by simpa [nonzero] using kill.symm
    change T (b i) = 0
    rw [hz, hz0, zero_smul]
  have read : nullity T 1 = 7 := by
    rw [nullity, pow_one, zero, LinearMap.ker_zero, finrank_top, hd]
  exact ⟨zero, read, by omega⟩

end Normal
end
end Arche.Channels
