import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

/-! Which prime over 3 divides the two elements, and the resulting principal ideals. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Powers

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

lemma normP : size P = 3 := P_norm
lemma normQ : size Q = 2 := Q_norm

lemma ramified : Q.val ^ 2 = span {(2 : O)} := by
  have hh : Q.val = (bar Q).val := by
    refine Arche.Lessons.GenusTheory.Shared.eq_of_le ?_ (bar_size Q).symm (nonzero _)
    change span ({2, w} : Set O) ≤ _
    apply span_le.mpr
    intro z hz
    apply Classes.mem_conj.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_span_pair.mpr ⟨1, 0, by decide⟩
    · exact mem_span_pair.mpr ⟨0, -1, by decide⟩
  rw [sq]
  nth_rw 2 [hh]
  rw [bar_product, normQ]
  rfl

lemma Q_nonprincipal : ¬ Q.val.IsPrincipal := by
  intro h
  obtain ⟨z, hz⟩ := h.principal
  have n : (absNorm Q.val : ℤ) = 2 := by exact_mod_cast normQ
  rw [hz, absNorm_elem, coords] at n
  exact avoid 2 (by decide) (by decide) _ _ n

lemma no_bar {z : O} (h : z ∈ P.val) (u : O) (e : z + star z - u * 3 = 1) :
    z ∉ (bar P).val := by
  intro hb
  have a : (3 : O) ∈ P.val := subset_span (by simp)
  apply P_prime.one_notMem
  rw [← e]
  exact P.val.sub_mem (P.val.add_mem h (Classes.mem_conj.mp hb)) (P.val.mul_mem_left u a)

lemma small : nm (2 - w) = 18 ∧ 2 - w ∈ P.val ∧ 2 - w ∉ (bar P).val ∧ 2 - w ∈ Q.val := by
  have h : 2 - w ∈ P.val := mem_span_pair.mpr ⟨1, -1, by decide⟩
  exact ⟨by decide, h, no_bar h 1 (by decide), mem_span_pair.mpr ⟨1, -1, by decide⟩⟩

lemma large : nm (5 + 2*w) = 81 ∧ 5 + 2*w ∈ P.val ∧ 5 + 2*w ∉ (bar P).val := by
  have h : 5 + 2*w ∈ P.val := mem_span_pair.mpr ⟨1, 2, by decide⟩
  exact ⟨by decide, h, no_bar h 3 (by decide)⟩

/-- All the factors over 3 in the norm have to come from the same side. -/
lemma power_dvd {z : O} (hz : z ∉ (bar P).val) (i : ℕ) (n : (3 : ℤ) ^ i ∣ nm z) :
    P.val ^ i ∣ span {z} := by
  have hP := (prime_iff_isPrime (nonzero P)).mpr P_prime
  have h : ¬ P.val ∣ span {star z} := fun h =>
    hz (Classes.mem_conj.mpr ((span_singleton_le_iff_mem _).mp (dvd_iff_le.mp h)))
  apply hP.pow_dvd_of_dvd_mul_right i h
  rw [span_singleton_mul_span_singleton, Classes.norm_star]
  have h3 : P.val * (bar P).val = span {(3 : O)} := by rw [bar_product, normP]; rfl
  refine dvd_trans (pow_dvd_pow_of_dvd (show P.val ∣ span {(3 : O)} from ⟨_, h3.symm⟩) i) ?_
  rw [span_singleton_pow, dvd_iff_le, span_singleton_le_iff_mem, mem_span_singleton]
  simpa using map_dvd (Int.castRingHom O) n

lemma small_ideal : span {2 - w} = Q.val * P.val ^ 2 := by
  obtain ⟨hn, _, hb, hq⟩ := small
  have hd := power_dvd hb 2 (by rw [hn]; decide)
  have he : Q.val ∣ span {2 - w} := dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hq)
  have h : Q.val * P.val ^ 2 ∣ span {2 - w} := by
    obtain ⟨J, e⟩ := hd
    rw [e] at he ⊢
    have pr := (prime_iff_isPrime (nonzero Q)).mpr Q_prime
    rcases pr.dvd_or_dvd he with h | h
    · have h' : size Q ∣ size P := absNorm_dvd_absNorm_of_le (dvd_iff_le.mp (pr.dvd_of_dvd_pow h))
      rw [normQ, normP] at h'
      exact absurd h' (by decide)
    · rw [mul_comm Q.val]
      exact mul_dvd_mul_left _ h
  refine Arche.Lessons.GenusTheory.Shared.eq_of_le (dvd_iff_le.mp h) ?_
    (mul_ne_zero (nonzero Q) (pow_ne_zero _ (nonzero P)))
  rw [map_mul, map_pow, show absNorm Q.val = 2 from normQ, show absNorm P.val = 3 from normP]
  have h' := (absNorm_elem (2 - w)).trans hn
  omega

lemma fourth : span {5 + 2*w} = P.val ^ 4 := by
  obtain ⟨hn, _, hb⟩ := large
  refine Arche.Lessons.GenusTheory.Shared.eq_of_le
    (dvd_iff_le.mp (power_dvd hb 4 (by rw [hn]; decide))) ?_ (pow_ne_zero _ (nonzero P))
  rw [map_pow, show absNorm P.val = 3 from normP]
  have h' := (absNorm_elem (5 + 2*w)).trans hn
  omega

lemma q_inverse : (cl Q)⁻¹ = cl Q := by
  have h : Q.val * Q.val = span {(2 : O)} := (sq _).symm.trans ramified
  exact (eq_inv_of_mul_eq_one_right (Classes.mk0_principal (I := Q) (J := Q) h)).symm

lemma square_class : c ^ 2 = cl Q := by
  have h : Q.val * (P ^ 2 : NZ).val = span {2 - w} := small_ideal.symm
  have h' := eq_inv_of_mul_eq_one_right (Classes.mk0_principal (I := Q) (J := P ^ 2) h)
  rw [map_pow] at h'
  exact h'.trans q_inverse

lemma q_ne : cl Q ≠ 1 :=
  fun h => Q_nonprincipal ((ClassGroup.mk0_eq_one_iff Q.property).mp h)

lemma order : orderOf c = 4 := by
  have h₂ : c ^ 2 ≠ 1 := square_class ▸ q_ne
  have h₄ : c ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, square_class, sq]
    exact Classes.mk0_principal (I := Q) (J := Q) ((sq _).symm.trans ramified)
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rwa [pow_one]) h₄

lemma inverse : c⁻¹ = c ^ 3 := by
  apply Eq.symm
  apply eq_inv_of_mul_eq_one_right
  rw [← pow_succ', show 3 + 1 = 4 from rfl, ← order]
  exact pow_orderOf_eq_one c

lemma different (i : ℕ) (h : i < 3) : c ^ 3 ≠ c ^ i := by
  intro e
  have e' : 3 = i := pow_injOn_Iio_orderOf
    (by change 3 < orderOf c; rw [order]; decide) (by change i < orderOf c; rw [order]; omega) e
  omega

lemma minus_class : cls b4 = c ^ 3 := by
  rcases all56 (c ^ 3) with e | e | e | e
  · rw [unit56] at e
    exact (different 0 (by decide) (by simpa using e)).elim
  · rw [← Q_class, ← square_class] at e
    exact (different 2 (by decide) e).elim
  · rw [← P_class] at e
    exact (different 1 (by decide) (by simpa using e)).elim
  · exact e.symm

lemma cycle (d : C) : d = 1 ∨ d = c ∨ d = c ^ 2 ∨ d = c ^ 3 := by
  have h := all56 d
  rw [unit56, ← Q_class, ← square_class, ← P_class, minus_class] at h
  tauto

lemma generates (d : C) : d ∈ Subgroup.zpowers c := by
  rcases cycle d with rfl | rfl | rfl | rfl
  · exact (Subgroup.zpowers c).one_mem
  · exact Subgroup.mem_zpowers c
  · exact Subgroup.npow_mem_zpowers _ _
  · exact Subgroup.npow_mem_zpowers _ _

/-- Count a rational prime in a given row only if an actual ideal of that class has this norm. -/
def occurs (p : ℕ) (d : C) : Prop :=
  p.Prime ∧ ∃ I : NZ, I.val.IsPrime ∧ size I = p ∧ cl I = d

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Powers
