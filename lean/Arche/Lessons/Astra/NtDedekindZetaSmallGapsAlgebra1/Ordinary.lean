import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Model
import Arche.Lessons.DedekindZeta.Quadratic

/-! Step 4, continued. Neither ordinary character is principal. The discriminant character
is one on norms coprime to the discriminant, by splitting and prime factorisation. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Ordinary

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared SharedPrimes SharedQuadratic
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

abbrev DC (K : Type*) [Field K] [NumberField K] := DirichletCharacter ℂ (discr K).natAbs

def DiscChar (δ : DC K) : Prop := ∀ p : ℕ, p.Prime → δ p = (value K p : ℂ)

lemma prime_norm_one (h₂ : finrank ℚ K = 2) {δ : DC K} (hd : DiscChar δ)
    (P : Pr K) (hc : (Euler.N P).Coprime (discr K).natAbs) : δ (Euler.N P) = 1 := by
  obtain ⟨p,hp⟩ := prime_exists P
  unfold Euler.N at *
  rcases SharedQuadratic.cases h₂ p.2 with ⟨N,_,h⟩ | ⟨N,_,h⟩ | ⟨N,_,h⟩
  · rw [N.norm _ hp, pow_one, hd _ p.2, h, Int.cast_one]
  · rw [N.norm _ hp, Nat.cast_pow, map_pow, hd _ p.2, h]
    norm_num
  · rw [N.norm _ hp, pow_one] at hc
    exact (p.2.coprime_iff_not_dvd.mp hc
      (Int.natCast_dvd.mp ((value_eq_zero_iff h₂ p.2).mp h))).elim

lemma norm_one (h₂ : finrank ℚ K = 2) {δ : DC K} (hd : DiscChar δ)
    (I : Ideal (𝓞 K)) : I ≠ 0 → (absNorm I).Coprime (discr K).natAbs → δ (absNorm I) = 1 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact (h rfl).elim
  | h₂ I hI =>
    have e : I = 1 := by rw [Ideal.one_eq_top, Ideal.isUnit_iff.mp hI]
    rw [e, map_one, Nat.cast_one, map_one]
    exact fun _ _ => rfl
  | h₃ I P hI hP ih =>
    intro _ hc
    rw [map_mul, Nat.coprime_mul_iff_left] at hc
    have H := prime_norm_one h₂ hd ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩ hc.1
    rw [map_mul, Nat.cast_mul, map_mul, ih hI hc.2, mul_one]
    exact H

structure Data (χ : X K) (ψ δ : DC K) : Prop where
  discrChar : DiscChar δ
  signs : ∀ n : ℕ, n.Coprime (discr K).natAbs → ψ n ^ 2 = 1
  eval : ∀ I : Ideals K, (absNorm I.val).Coprime (discr K).natAbs →
    ψ (absNorm I.val) = ev χ (ClassGroup.mk0 I)
  first : ψ ≠ 1
  second : ψ * δ ≠ 1

theorem characters (h₂ : finrank ℚ K = 2) (hD : discr K < 0)
    {χ : X K} (hχ : χ ≠ 1) (hr : χ⁻¹ = χ) :
    ∃ ψ δ : DC K, Data χ ψ δ := by
  obtain ⟨ψ,hs,he⟩ := Model.induce h₂ hD χ hr
  obtain ⟨δ,hd,_⟩ := Quadratic.exists_char h₂
  have hd' : DiscChar δ := fun p hp => by rw [hd p hp.pos, chi_prime K hp]
  obtain ⟨c,hc⟩ : ∃ c, ev χ c ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun c => Units.ext (h c))
  obtain ⟨I,hi,hu⟩ := Model.coprime_class h₂ hD c
  have hw := he I hu
  rw [hi] at hw
  have h1 : (1 : DC K) (absNorm I.val) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hu)
  refine ⟨ψ,δ,hd',hs,he,fun h => hc ?_,fun h => hc ?_⟩
  · rw [← hw, h]
    exact h1
  · rw [← h, MulChar.mul_apply, norm_one h₂ hd' I.val (nonZeroDivisors.coe_ne_zero I) hu,
      hw, mul_one] at h1
    exact h1

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Ordinary
