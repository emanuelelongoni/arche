import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Powers
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Forms

/-! Represented norms and the classes of both ideals over a rational prime. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Colours

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

open Powers

def represents (f : F) (p : ℕ) := ∃ x y : ℤ, eval f x y = p

/-- This uses the inverse class of the oriented lattice. No coprimality with
the discriminant is needed, in particular at 2 or 7. -/
lemma represent (f : F) (p : ℕ) :
    occurs p (cls f)⁻¹ ↔ p.Prime ∧ represents f p := by
  obtain ⟨I, hi⟩ := SharedForms.realize f
  rw [← cls_eq (I := I) hi]
  constructor
  · rintro ⟨hp, J, _, rfl, hJ⟩
    exact ⟨hp, Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Forms.represented hi hJ⟩
  rintro ⟨hp, hv⟩
  obtain ⟨z, hz, e⟩ := (Classes.values_iff hi _).mp hv
  obtain ⟨J, hJ⟩ := dvd_iff_le.mpr ((span_singleton_le_iff_mem I.val).mpr hz)
  have pos := Arche.Lessons.GenusTheory.Shared.absNorm_pos (nonzero I)
  have hn : absNorm J = p := by
    have H := absNorm_elem z
    rw [hJ, map_mul, Nat.cast_mul, e] at H
    exact_mod_cast mul_left_cancel₀ (show (absNorm I.val : ℤ) ≠ 0 by omega) H
  let L : NZ := ⟨J, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (hn ▸ hp.ne_zero)⟩
  exact ⟨hp, L, prime_of_norm hp hn, hn,
    eq_inv_of_mul_eq_one_right (Classes.mk0_principal (I := I) (J := L) hJ.symm)⟩

lemma options (I J : NZ) {p : ℕ} (hp : p.Prime) (hi : size I = p) (hj : size J = p) :
    J = I ∨ J = bar I := by
  have hd : J.val ∣ I.val * (bar I).val := by
    rw [bar_product, hi, ← hj, ← bar_product J]
    exact dvd_mul_right _ _
  have pr := (prime_iff_isPrime (nonzero J)).mpr (prime_of_norm hp hj)
  have eq (L : NZ) (h : J.val ∣ L.val) (e : size L = p) : J = L :=
    Subtype.ext (Arche.Lessons.GenusTheory.Shared.eq_of_le (dvd_iff_le.mp h)
      (e.trans hj.symm) (nonzero J)).symm
  exact (pr.dvd_or_dvd hd).imp (fun h => eq I h hi) (fun h => eq _ h ((bar_size I).trans hi))

lemma either (I : NZ) {p : ℕ} (hp : p.Prime) (hi : size I = p) (d : C) :
    occurs p d ↔ cl I = d ∨ (cl I)⁻¹ = d := by
  constructor
  · rintro ⟨_, J, _, hj, e⟩
    rcases options I J hp hi hj with rfl | rfl
    · exact .inl e
    · exact .inr ((bar_class I).symm.trans e)
  rintro (e | e)
  · exact ⟨hp, I, prime_of_norm hp hi, hi, e⟩
  · have hb := (bar_size I).trans hi
    exact ⟨hp, bar I, prime_of_norm hp hb, hb, (bar_class I).trans e⟩

lemma occurs_inverse (p : ℕ) (d : C) : occurs p d⁻¹ ↔ occurs p d := by
  have aux (a : C) : occurs p a → occurs p a⁻¹ := by
    rintro ⟨hp, I, _, hi, rfl⟩
    exact (either I hp hi _).mpr (.inr rfl)
  exact ⟨fun h => by simpa only [inv_inv] using aux _ h, aux d⟩

lemma rows (p : ℕ) :
    (occurs p 1 ↔ p.Prime ∧ represents b1 p) ∧
    (occurs p (c ^ 2) ↔ p.Prime ∧ represents b2 p) ∧
    (occurs p c ↔ p.Prime ∧ represents b3 p) ∧
    (occurs p (c ^ 3) ↔ p.Prime ∧ represents b3 p) := by
  have h (f : F) := (occurs_inverse p (cls f)).symm.trans (represent f p)
  refine ⟨by rw [← unit56]; exact h _, by rw [square_class, Q_class]; exact h _,
    by rw [P_class]; exact h _, ?_⟩
  rw [← inverse, occurs_inverse, P_class]
  exact h _

lemma classification (I : NZ) {p : ℕ} (hp : p.Prime) (hi : size I = p) :
    (cl I = 1 ↔ ∃ x y : ℤ, x ^ 2 + 14 * y ^ 2 = p) ∧
    (cl I = c ^ 2 ↔ ∃ x y : ℤ, 2 * x ^ 2 + 7 * y ^ 2 = p) ∧
    (cl I = c ∨ cl I = c ^ 3 ↔ ∃ x y : ℤ, 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2 = p) ∧
    (cl I = c ↔ cl (bar I) = c ^ 3) ∧ (cl I = c ^ 3 ↔ cl (bar I) = c) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := rows p
  have H (d : C) := either I hp hi d
  have qi : (c ^ 2)⁻¹ = c ^ 2 := by rw [square_class, q_inverse]
  rw [H, inv_eq_one, or_self, and_iff_right hp] at h₁
  rw [H, inv_eq_iff_eq_inv, qi, or_self, and_iff_right hp] at h₂
  rw [H, inv_eq_iff_eq_inv, inverse, and_iff_right hp] at h₃
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [represents, eval, b1] using h₁
  · simpa [represents, eval, b2] using h₂
  · exact h₃
  · rw [bar_class, ← inverse, inv_inj]
  · rw [bar_class, inv_eq_iff_eq_inv, inverse]

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Colours
