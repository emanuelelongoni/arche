import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Ordinary

/-! Step 5. Group the twisted ideal Euler product by rational prime and compare its factors
with the two ordinary L-series. Keep all ramified prime factors explicitly. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.LocalFactors

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Ordinary SharedPrimes SharedQuadratic
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

scoped instance fibre (p : Nat.Primes) : Fintype (Over K p) :=
  (over_finite K p.2).fintype

def above (p : Nat.Primes) (P : Over K p) : Pr K :=
  ⟨P.1, P.2.1, ne_bot_of_mem_primesOver (bot_ne p.2) P.2⟩

def factors (χ : X K) (s : ℂ) (p : Nat.Primes) : ℂ :=
  ∏ P : Over K p, (1 - z χ s (above p P))⁻¹

/-- Each nonzero prime ideal lies above exactly one rational prime. -/
lemma grouped (χ : X K) {s : ℂ} (hs : 1 < s.re) : HasProd (factors χ s) (L χ s) := by
  let e : (Σ p : Nat.Primes, Over K p) ≃ Pr K :=
    Equiv.ofBijective (fun x => above x.1 x.2) (by
      constructor
      · rintro ⟨p, P, hP⟩ ⟨q, Q, hQ⟩ h
        have h : P = Q := congrArg HeightOneSpectrum.asIdeal h
        subst h
        obtain rfl : p = q := Subtype.ext (prime_unique hP hQ)
        rfl
      · intro P
        obtain ⟨p, hp⟩ := prime_exists P
        exact ⟨⟨p, P.asIdeal, hp⟩, rfl⟩)
  exact (e.hasProd_iff.mpr (euler χ hs)).sigma (fun p =>
    hasProd_fintype (fun P : Over K p => (1 - z χ s (above p P))⁻¹))

def ordinary (ψ : DC K) (s : ℂ) (p : Nat.Primes) := (1 - ψ p * (p : ℂ)^(-s))⁻¹

lemma uniform {χ : X K} {ψ δ : DC K} (h : Data χ ψ δ) (s : ℂ) (p : Nat.Primes) {n : ℕ}
    (hc : n.Coprime (discr K).natAbs) (hN : ∀ P ∈ Over K p, absNorm P = n) :
    factors χ s p = (1 - ψ n * (n : ℂ)^(-s))⁻¹ ^ (Over K p).ncard := by
  have he (P : Over K p) : z χ s (above p P) = ψ n * (n : ℂ)^(-s) := by
    have H := h.eval (Euler.toIdeal (above p P)) (by
      change (absNorm P.1).Coprime _
      rwa [hN _ P.2])
    rw [z_eq, pc, ← H]
    change ψ (absNorm P.1) * (absNorm P.1 : ℂ)^(-s) = _
    rw [hN _ P.2]
  unfold factors
  simp_rw [he]
  rw [Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard]

lemma good_factor (h₂ : finrank ℚ K = 2) {χ : X K} {ψ δ : DC K} (h : Data χ ψ δ)
    (s : ℂ) (p : Nat.Primes) (hc : Nat.Coprime p (discr K).natAbs) :
    factors χ s p = ordinary ψ s p * ordinary (ψ*δ) s p := by
  have he := h.discrChar p p.2
  unfold ordinary
  rw [MulChar.mul_apply, he]
  rcases SharedQuadratic.cases h₂ p.2 with ⟨N,_,v⟩ | ⟨N,_,v⟩ | ⟨N,_,v⟩
  · have hn := N.norm
    simp only [pow_one] at hn
    rw [uniform h s p hc hn, N.count, v]
    simp [sq]
  · have ep : (((p : ℕ)^2 : ℕ) : ℂ) ^ (-s) = ((p : ℂ)^(-s)) ^ 2 := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul]
    rw [uniform h s p (hc.pow_left 2) N.norm, N.count, pow_one, ep, Nat.cast_pow, map_pow,
      h.signs _ hc, v, ← mul_inv]
    congr 1
    push_cast
    linear_combination ((p : ℂ)^(-s))^2 * h.signs p hc
  · exact (p.2.coprime_iff_not_dvd.mp hc
      (Int.natCast_dvd.mp ((value_eq_zero_iff h₂ p.2).mp v))).elim

variable (K) in
def ram : Finset Nat.Primes :=
  ((discr K).natAbs.primeFactors.finite_toSet.preimage
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective).injOn).toFinset

lemma in_ram (p : Nat.Primes) :
    p ∈ ram K ↔ ¬Nat.Coprime p (discr K).natAbs := by
  have hd := discr_ne_zero K
  simp [ram, Nat.mem_primeFactors, p.2, hd, p.2.coprime_iff_not_dvd]

def correction (χ : X K) (s : ℂ) := ∏ p ∈ ram K, factors χ s p

lemma local_eq (h₂ : finrank ℚ K = 2) {χ : X K} {ψ δ : DC K} (h : Data χ ψ δ)
    (s : ℂ) (p : Nat.Primes) :
    factors χ s p = ordinary ψ s p * ordinary (ψ*δ) s p *
      (if p ∈ ram K then factors χ s p else 1) := by
  by_cases hp : p ∈ ram K
  · have hu : ¬IsUnit ((p : ℕ) : ZMod (discr K).natAbs) :=
      (ZMod.isUnit_iff_coprime _ _).not.mpr ((in_ram p).mp hp)
    rw [ite_eq_left hp, ordinary, ordinary, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    simp
  · rw [ite_eq_right hp, mul_one]
    exact good_factor h₂ h s p (not_not.mp ((in_ram p).not.mp hp))

lemma has_correction (χ : X K) (s : ℂ) :
    HasProd (fun p => if p ∈ ram K then factors χ s p else 1) (correction χ s) := by
  have h := hasProd_prod_of_ne_finset_one (s := ram K)
    (f := fun p => if p ∈ ram K then factors χ s p else 1)
    (fun p hp => ite_eq_right hp) (L := SummationFilter.unconditional _)
  have he : (∏ p ∈ ram K, if p ∈ ram K then factors χ s p else 1) = correction χ s :=
    Finset.prod_congr rfl fun _ hp => ite_eq_left hp
  rwa [he] at h

lemma ordinary_product (ψ : DC K) {s : ℂ} (hs : 1 < s.re) :
    HasProd (ordinary ψ s) (ψ.LFunction s) := by
  rw [ψ.LFunction_eq_LSeries hs]
  exact (Arche.Lessons.AnalyticPrimes.Characters.product ψ hs).2.1

theorem compare (h₂ : finrank ℚ K = 2) {χ : X K} {ψ δ : DC K} (h : Data χ ψ δ)
    {s : ℂ} (hs : 1 < s.re) :
    L χ s = ψ.LFunction s * (ψ*δ).LFunction s * correction χ s := by
  refine (grouped χ hs).unique ?_
  exact (((ordinary_product ψ hs).mul (ordinary_product (ψ*δ) hs)).mul
    (has_correction χ s)).congr_fun fun p => local_eq h₂ h s p


lemma nz (χ : X K) (P : Pr K) : 1 - z χ 1 P ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht := z_lt χ (s := 1) (by norm_num) P
  rw [← h] at ht
  norm_num at ht

lemma correction_nz (χ : X K) : correction χ 1 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => inv_ne_zero (nz _ _)

lemma correction_cont (χ : X K) : ContinuousAt (correction χ) 1 := by
  unfold correction factors
  rw [ContinuousAt]
  refine tendsto_finsetProd _ fun p _ => tendsto_finsetProd _ fun P _ => ?_
  change ContinuousAt (fun s => (1 - z χ s (above p P))⁻¹) 1
  refine ContinuousAt.inv₀ (continuousAt_const.sub ?_) (nz _ _)
  simp_rw [z_eq]
  have h : (Euler.N (above p P) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (Euler.two_le_N _)))
  fun_prop (disch := simp)

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.LocalFactors
