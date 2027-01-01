import Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Tail
import Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Parseval
import Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Tie

open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences
open Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual
open Module

variable {m n k : ℕ} {A : Table m n}

def perm (h : 0 < k) (hn : k < n) :=
  Equiv.swap (⟨k-1, by omega⟩ : Fin n) ⟨k,hn⟩

lemma val (h : 0 < k) (hn : k < n) (i : Fin n) :
    ((perm h hn).symm i).val =
      if i.val = k-1 then k else if i.val = k then k-1 else i.val := by
  simp [perm, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]

/-- Exchange both singular frames, leaving the ordered list unchanged. -/
def swapped (d : SVD A.toEuclideanLin n m) (h : 0 < k) (hn : k < n) (hm : k < m)
    (tie : d.σ ⟨k-1, by omega⟩ = d.σ ⟨k,hn⟩) : SVD A.toEuclideanLin n m where
  v := d.v.reindex (perm h hn)
  u := d.u.reindex (perm h hm)
  σ := d.σ
  anti := d.anti
  nn := d.nn
  eqn i j ij := by
    have same : d.σ ((perm h hn).symm i) = d.σ i := by
      by_cases a : i.val = k-1
      · have e : i = ⟨k-1, by omega⟩ := Fin.ext a
        rw [e]
        simp [perm, tie]
      by_cases b : i.val = k
      · have e : i = ⟨k,hn⟩ := Fin.ext b
        rw [e]
        simp [perm, tie]
      simp [perm, Equiv.swap_apply_def, Fin.ext_iff, a, b]
    rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply, ← same]
    apply d.eqn
    rw [val, val, ij]
  tail i hi := by
    have e : (perm h hn).symm i = i := by
      apply Fin.ext
      rw [val, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [OrthonormalBasis.reindex_apply, e]
    exact d.tail i hi

def errorSq (A B : Table m n) := ∑ r : Fin m, ∑ j : Fin n, (A r j - B r j)^2

def Best (A : Table m n) (k : ℕ) (B : Table m n) : Prop :=
  B.rank ≤ k ∧ ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ = sv A k ∧
  ∀ C : Table m n, C.rank ≤ k → errorSq A B ≤ errorSq A C

lemma best (d : SVD A.toEuclideanLin n m) (hs : d.σ = (decomp A).σ) (hn : k < n) :
    ∃ B, Best A k B ∧ ∀ i, B.toEuclideanLin (d.v i) =
      if i.val < k then A.toEuclideanLin (d.v i) else 0 := by
  obtain ⟨L, act, rank, op, _⟩ := lowRank d k
  let B : Table m n := Matrix.toEuclideanLin.symm L
  have e : B.toEuclideanLin = L := LinearEquiv.apply_symm_apply _ _
  refine ⟨B, ⟨?_, ?_, ?_⟩, by rw [e]; exact act⟩
  · rw [Matrix.rank_eq_finrank_range_toLin B
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal, e]
    exact rank
  · rw [map_sub, e, op, hs]
    rfl
  · intro C hC
    refine le_trans (le_of_eq ?_) (m2 A C k hC).2
    rw [← Tail.sum_tail A k hn, errorSq]
    simp_rw [← Matrix.sub_apply]
    rw [← Parseval.squares (A-B) d.v, map_sub, e, ← hs]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.sub_apply, act]
    split
    · simp
    · rw [sub_zero, attained d]

/-- At the positive tie, either of the tied directions can be retained.
The same two distinct truncations work for both criteria. -/
theorem certificate (A : Table m n) (k : ℕ) (h : 1 ≤ k) (hk : k < min m n)
    (tie : sv A (k-1) = sv A k) (pos : 0 < sv A k) :
    ∃ B C : Table m n, B ≠ C ∧ Best A k B ∧ Best A k C := by
  obtain ⟨hm, hn⟩ := lt_min_iff.mp hk
  let i : Fin n := ⟨k-1, by omega⟩
  let j : Fin n := ⟨k,hn⟩
  let d := decomp A
  have eq : d.σ i = d.σ j := by simpa [sv, show k-1 < n by omega, hn, d, i, j] using tie
  let d' := swapped d h hn hm eq
  obtain ⟨B, hb, b⟩ := best d rfl hn
  obtain ⟨C, hc, c⟩ := best d' rfl hn
  refine ⟨B, C, ?_, hb, hc⟩
  intro same
  have e : d'.v i = d.v j := by simp [d', swapped, perm, i, j]
  specialize c i
  specialize b j
  rw [e, ite_eq_left (show i.val < k by simp [i]; omega)] at c
  rw [same, ite_eq_right (lt_irrefl k)] at b
  rw [b] at c
  have z := attained d j
  rw [← c, norm_zero] at z
  exact pos.ne (by simpa [sv, hn, d, j] using z)

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Tie

