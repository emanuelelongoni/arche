import Arche.Lessons.Mixing.Shared
import Arche.Lessons.MarkovChains.Reversible

/-! The eigenvalues of a reversible chain in decreasing order, with multiplicity, as the roots of
the characteristic polynomial, and their agreement with the orthonormal basis of
prob.chains.reversible. -/

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.MarkovChains.Reversible
noncomputable section
namespace Arche.Lessons.Mixing.Eigenvalues
variable {S : Type} [Fintype S] [DecidableEq S]

/-- A stochastic matrix with a positive distribution `p` in detailed balance. -/
structure Rev (P : Matrix S S ℝ) (p : S → ℝ) : Prop where
  chain : Chain P
  pos : ∀ x, 0 < p x
  one : ∑ x, p x = 1
  bal : ∀ x y, p x * P x y = p y * P y x

omit [DecidableEq S] in
lemma Rev.mem {P : Matrix S S ℝ} {p : S → ℝ} (h : Rev P p) : p ∈ simplex S :=
  ⟨fun x => (h.pos x).le, h.one⟩

lemma Rev.frame [Nonempty S] {P : Matrix S S ℝ} {p : S → ℝ} (h : Rev P p) :
    ∃ B : Frame p P, (∀ j, |B.l j| ≤ 1) ∧
      (∀ (k : ℕ) x y, (P^k) x y = p y * ∑ j, B.l j ^ k * B.f j x * B.f j y) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ j, j ≠ B.first → |B.l j| ≤ r) →
      ∀ k : ℕ, ∀ x y, |(P^k) x y - p y| ≤ r^k * Real.sqrt (p y / p x) :=
  reversible h.pos h.one h.chain.1 h.chain.2 h.bal

/-- The real eigenvalues `λ₁ ≥ λ₂ ≥ ⋯` with multiplicity. -/
def eigs (P : Matrix S S ℝ) : List ℝ := P.charpoly.roots.sort (· ≥ ·)

/-- `λ₂`, the second entry of the decreasing list. -/
def lam2 (P : Matrix S S ℝ) : ℝ := (eigs P).getD 1 0

/-- `max_{j ≥ 2} |λ_j|`. -/
def lamStar (P : Matrix S S ℝ) : ℝ := ((eigs P).tail.map abs).foldr max 0

variable {P : Matrix S S ℝ} {p : S → ℝ}

lemma roots_eq (B : Frame p P) : P.charpoly.roots = univ.val.map B.l := by
  let U : Matrix S S ℝ := Matrix.of fun x j => B.f j x
  let V : Matrix S S ℝ := Matrix.of fun j x => p x * B.f j x
  have VU : V * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← B.orth i j]
    rfl
  have UV : U * V = 1 := mul_eq_one_comm.mp VU
  have PU : P * U = U * diagonal B.l := by
    ext x j
    rw [mul_diagonal]
    exact (congrFun (B.eigen j) x).trans (mul_comm _ _)
  have e : P = U * diagonal B.l * V := by rw [← PU, mul_assoc, UV, mul_one]
  have ch : P.charpoly = (diagonal B.l).charpoly := by
    conv_lhs => rw [e, charpoly_mul_comm, ← mul_assoc, VU, one_mul]
  rw [ch, charpoly_diagonal,
    Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp

/-- The list starts with `λ₁ = 1`, which belongs to the constant function. -/
lemma eigs_eq (B : Frame p P) (h : ∀ j, |B.l j| ≤ 1) :
    eigs P = 1 :: ((univ.erase B.first).val.map B.l).sort (· ≥ ·) := by
  rw [eigs, roots_eq B, ← insert_erase (mem_univ B.first),
    insert_val_of_notMem (notMem_erase _ _), Multiset.map_cons, B.unit, Multiset.sort_cons]
  · rw [insert_erase (mem_univ _)]
  · intro b hb
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
    exact (abs_le.mp (h j)).2

lemma length_eigs (B : Frame p P) : (eigs P).length = Fintype.card S := by
  rw [eigs, roots_eq B, Multiset.length_sort, Multiset.card_map]; rfl

lemma other (B : Frame p P) (n2 : 2 ≤ Fintype.card S) : ∃ j, j ≠ B.first := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp n2
  exact exists_ne B.first

lemma lam2_spec (B : Frame p P) (h : ∀ j, |B.l j| ≤ 1) (n2 : 2 ≤ Fintype.card S) :
    (∃ j, j ≠ B.first ∧ B.l j = lam2 P) ∧ ∀ i, i ≠ B.first → B.l i ≤ lam2 P := by
  have mem (r : ℝ) : r ∈ ((univ.erase B.first).val.map B.l).sort (· ≥ ·) ↔
      ∃ j, j ≠ B.first ∧ B.l j = r := by
    simp only [Multiset.mem_sort, Multiset.mem_map, mem_val, mem_erase, mem_univ, and_true]
  have srt := Multiset.pairwise_sort ((univ.erase B.first).val.map B.l) (· ≥ ·)
  rw [lam2, eigs_eq B h]
  obtain ⟨j, hj⟩ := other B n2
  rcases hs : ((univ.erase B.first).val.map B.l).sort (· ≥ ·) with _ | ⟨a, t⟩
  · have := (mem _).mpr ⟨j, hj, rfl⟩
    rw [hs] at this
    simp at this
  · rw [hs] at mem srt
    refine ⟨(mem a).mp (by simp), fun i hi => ?_⟩
    have := (mem _).mpr ⟨i, hi, rfl⟩
    rcases List.mem_cons.mp this with e | e
    · exact e.le
    · exact (List.pairwise_cons.mp srt).1 _ e

lemma foldr_spec (l : List ℝ) :
    0 ≤ (l.map abs).foldr max 0 ∧ (∀ r ∈ l, |r| ≤ (l.map abs).foldr max 0) ∧
      (l ≠ [] → ∃ r ∈ l, |r| = (l.map abs).foldr max 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨le_max_of_le_right i1, ?_, fun _ => ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact le_max_left _ _
      · exact le_max_of_le_right (i2 r hr)
    · rcases le_total ((l.map abs).foldr max 0) |a| with c | c
      · exact ⟨a, by simp, (max_eq_left c).symm⟩
      · by_cases e : l = []
        · subst e; exact ⟨a, by simp, (max_eq_left (abs_nonneg a)).symm⟩
        · obtain ⟨r, hr, e⟩ := i3 e
          exact ⟨r, by simp [hr], e.trans (max_eq_right c).symm⟩

lemma lamStar_nonneg : 0 ≤ lamStar P := (foldr_spec _).1

lemma lamStar_spec (B : Frame p P) (h : ∀ j, |B.l j| ≤ 1) (n2 : 2 ≤ Fintype.card S) :
    (∃ j, j ≠ B.first ∧ |B.l j| = lamStar P) ∧ ∀ i, i ≠ B.first → |B.l i| ≤ lamStar P := by
  have mem (r : ℝ) : r ∈ (eigs P).tail ↔ ∃ j, j ≠ B.first ∧ B.l j = r := by
    simp only [eigs_eq B h, List.tail_cons, Multiset.mem_sort, Multiset.mem_map, mem_val,
      mem_erase, mem_univ, and_true]
  obtain ⟨_, s2, s3⟩ := foldr_spec (eigs P).tail
  obtain ⟨j, hj⟩ := other B n2
  obtain ⟨r, hr, e⟩ := s3 (List.ne_nil_of_mem ((mem _).mpr ⟨j, hj, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := (mem r).mp hr
  exact ⟨⟨i, hi, e⟩, fun i hi => s2 _ ((mem _).mpr ⟨i, hi, rfl⟩)⟩

end Arche.Lessons.Mixing.Eigenvalues
