import Arche.Lessons.Next.N1Gaussian.NoSize
import Arche.Lessons.Rings.MinusNineteen

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Distance
open Arche.Lessons.Next.N1Gaussian Shared QuadraticAlgebra
open Arche.QuadraticNorm Arche.Lessons.Rings.Euclid

lemma not_pid (n : ℕ) (hn : 3 ≤ n) : ¬ IsPrincipalIdealRing (R 0 n) := by
  have hd : (0 : ℤ)^2 < 4*n := by omega
  let : IsDomain (R 0 n) := Shared.isDomain hd
  intro hpid
  have ht : ∀ z : R 0 n, norm z ≠ 2 := by
    intro z
    rw [Shared.norm_eq]
    simp only [zero_mul,add_zero]
    have h : (3:ℤ) ≤ n := by omega
    by_cases hy : z.im = 0
    · rw [hy]
      by_cases hx : z.re ≤ -2
      · nlinarith
      by_cases hx' : 2 ≤ z.re
      · nlinarith
      have : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
      rcases this with e|e|e <;> norm_num [e]
    have hy1 : 1 ≤ z.im^2 := by
      rcases lt_or_gt_of_ne hy with hh|hh <;> nlinarith
    nlinarith [sq_nonneg z.re]
  have pr : Prime (2 : R 0 n) :=
    (NoSize.irreducible hd ht (.inl (NoSize.norm_two 0 n))).prime
  let z : R 0 n := ⟨n,1⟩
  have dvd : (2 : R 0 n) ∣ z * star z := by
    rw [Shared.mul_conj, Shared.norm_eq]
    have he : (2 : ℤ) ∣ (n : ℤ)^2 + n := by
      rw [sq, ← mul_add_one]
      exact (Int.even_mul_succ_self _).two_dvd
    simpa [z] using (map_dvd (Int.castRingHom (R 0 n)) he)
  have bad (w : R 0 n) (hw : (2 : R 0 n) ∣ w) : (2 : ℤ) ∣ w.im :=
    (Shared.int_dvd_iff.mp (by norm_num; exact hw : ((2:ℤ) : R 0 n) ∣ w)).2
  rcases pr.dvd_or_dvd dvd with h|h
  · have := bad z h
    norm_num [z] at this
  · have := bad (star z) h
    norm_num [z] at this

lemma scale (a q : ℂ) (h : 1 ≤ ‖a / 2 - q‖) : ‖(2:ℂ)‖ ≤ ‖a - q*2‖ := by
  rw [show a - q*2 = (a/2-q)*2 by ring, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) h

theorem what_is_proved :
    (∀ a q : ℂ, 1 ≤ ‖a / 2 - q‖ → ‖(2:ℂ)‖ ≤ ‖a - q*2‖) ∧
    (∀ n : ℕ, 3 ≤ n →
      (∀ q : L n, 1 ≤ ‖embed n ⟨1,1⟩ / 2 - embed n q‖ ∧
        ‖(2:ℂ)‖ ≤ ‖embed n ⟨1,1⟩ - embed n q * 2‖) ∧
      ¬ HasDivision (delta n)) ∧
    (∀ n : ℕ, 3 ≤ n → ¬ NoSize.Euclidean (R 0 n) ∧ ¬ IsPrincipalIdealRing (R 0 n)) ∧
    IsPrincipalIdealRing Arche.Minus19.R ∧ ¬ IsEuclideanDomain Arche.Minus19.R := by
  refine ⟨scale, ?_, fun n hn => ⟨NoSize.no_size.1 n hn,not_pid n hn⟩,
    Arche.Minus19.principal, Arche.Minus19.obstruction.2⟩
  intro n hn
  refine ⟨fun q => ?_,fails hn⟩
  have h := obstruction hn q
  have e := formula ((⟨1,1⟩ : L n) - q*2)
  rw [map_sub,map_mul,map_ofNat] at e
  have k : (4:ℝ) ≤ (N ((⟨1,1⟩ : L n) - q*2) : ℝ) := by exact_mod_cast (by omega : (4:ℤ) ≤ N ((⟨1,1⟩ : L n) - q*2))
  rw [show embed n ⟨1,1⟩ - embed n q * 2 =
    (embed n ⟨1,1⟩ / 2 - embed n q)*2 by ring,norm_mul,Complex.norm_ofNat] at e
  have d : 1 ≤ ‖embed n ⟨1,1⟩ / 2 - embed n q‖ := by
    nlinarith [norm_nonneg (embed n ⟨1,1⟩ / 2 - embed n q)]
  exact ⟨d, scale _ _ d⟩

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Distance
