import Mathlib
import Arche.Lessons.DedekindZeta.Euler

/-! Class characters, their orthogonality relations and the twisted ideal Euler product. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Function
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable (K : Type*) [Field K] [NumberField K]

abbrev Cl := ClassGroup (𝓞 K)
abbrev Ideals := (Ideal (𝓞 K))⁰
abbrev Pr := HeightOneSpectrum (𝓞 K)
abbrev X := Cl K →* ℂˣ

scoped instance chars : Fintype (X K) := Fintype.ofFinite _

theorem char_card : Fintype.card (X K) = classNumber K := by
  rw [← Nat.card_eq_fintype_card, classNumber, ← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Cl K) ℂ

variable {K}

/-- The class of a nonzero prime ideal. -/
def pc (P : Pr K) : Cl K := ClassGroup.mk0 (Euler.toIdeal P)

/-- Prime ideals in a prescribed class with rational prime norm. -/
def good (c : Cl K) : Set (Pr K) := {P | pc P = c ∧ (Euler.N P).Prime}

def ev (χ : X K) : Cl K →* ℂ := (Units.coeHom ℂ).comp χ

omit [NumberField K] in
@[simp] lemma ev_one (a : Cl K) : ev 1 a = 1 := rfl
omit [NumberField K] in
@[simp] lemma ev_inv (χ : X K) (a : Cl K) : ev χ⁻¹ a = (ev χ a)⁻¹ := by
  change ((χ a)⁻¹ : ℂˣ).val = (χ a).val⁻¹
  simp
omit [NumberField K] in
@[simp] lemma ev_mul (χ ψ : X K) (a : Cl K) : ev (χ * ψ) a = ev χ a * ev ψ a := rfl
omit [NumberField K] in
@[simp] lemma ev_ne_zero (χ : X K) (a : Cl K) : ev χ a ≠ 0 := (χ a).ne_zero
@[simp] lemma norm_ev (χ : X K) (a : Cl K) : ‖ev χ a‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one _ (Fintype.card_ne_zero (α := Cl K))
  rw [← map_pow, pow_card_eq_one, map_one]

lemma ev_conj (χ : X K) (a : Cl K) : conj (ev χ a) = ev χ⁻¹ a := by
  apply mul_left_cancel₀ (ev_ne_zero χ a)
  rw [ev_inv, mul_inv_cancel₀ (ev_ne_zero χ a),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ev]
  simp

/-- Orthogonality in the class variable. -/
lemma sum_classes {χ : X K} (hχ : χ ≠ 1) : ∑ c, ev χ c = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ev χ a ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun a => Units.ext (h a))
  have h : ev χ a * (∑ c, ev χ c) = ∑ c, ev χ c := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (ev χ)
  by_contra hn
  exact ha (mul_right_cancel₀ hn (h.trans (one_mul _).symm))

/-- Orthogonality in the character variable. -/
lemma sum_chars (a : Cl K) :
    ∑ χ : X K, ev χ a = if a = 1 then (classNumber K : ℂ) else 0 := by
  split_ifs with h
  · subst a
    simp [char_card]
  obtain ⟨ψ, hp⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Cl K) ℂ h
  have hp' : ev ψ a ≠ 1 := fun e => hp (Units.ext e)
  have he : ev ψ a * (∑ χ : X K, ev χ a) = ∑ χ : X K, ev χ a := by
    rw [Finset.mul_sum]
    simp_rw [← ev_mul]
    exact Equiv.sum_comp (Equiv.mulLeft ψ) (fun χ => ev χ a)
  by_contra hn
  exact hp' (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

def twist (χ : X K) (s : ℂ) : Ideals K →* ℂ :=
  ((ev χ).comp ClassGroup.mk0) * Euler.term K s

lemma twist_eq (χ : X K) (s : ℂ) (I : Ideals K) :
    twist χ s I = ev χ (ClassGroup.mk0 I) * (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) := rfl

@[simp] lemma norm_twist (χ : X K) (s : ℂ) (I : Ideals K) :
    ‖twist χ s I‖ = ‖Euler.term K s I‖ := by
  simp [twist]

def L (χ : X K) (s : ℂ) := ∑' I, twist χ s I

lemma summable_twist (χ : X K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I => ‖twist χ s I‖ := by
  simpa only [norm_twist] using (show Summable fun I => ‖Euler.term K s I‖ from
    Euler.summable_norm K hs)

lemma L_one {s : ℂ} (hs : 1 < s.re) : L (1 : X K) s = dedekindZeta K s := by
  simpa [L, twist] using (Euler.zeta_eq K hs).1.tsum_eq

lemma L_conj (χ : X K) (s : ℝ) : conj (L χ s) = L (χ⁻¹) s := by
  rw [L, L, Complex.conj_tsum]
  refine tsum_congr fun I => ?_
  simp only [twist, MonoidHom.mul_apply, MonoidHom.comp_apply, Euler.term_ofReal,
    map_mul, ev_conj, Complex.conj_ofReal]

def z (χ : X K) (s : ℂ) (P : Pr K) := twist χ s (Euler.toIdeal P)

lemma z_eq (χ : X K) (s : ℂ) (P : Pr K) :
    z χ s P = ev χ (pc P) * (Euler.N P : ℂ) ^ (-s) := rfl

lemma z_real (χ : X K) (s : ℝ) (P : Pr K) :
    z χ s P = ev χ (pc P) * (((Euler.N P : ℝ) ^ (-s) : ℝ) : ℂ) := by
  simp only [z, twist, MonoidHom.mul_apply, MonoidHom.comp_apply, Euler.term_ofReal,
    Euler.realTerm_prime, pc]

lemma norm_z (χ : X K) (s : ℂ) (P : Pr K) :
    ‖z χ s P‖ = (Euler.N P : ℝ) ^ (-s.re) := by
  rw [z, norm_twist, Euler.norm_term, Euler.realTerm_prime]

lemma z_lt (χ : X K) {s : ℂ} (hs : 0 < s.re) (P : Pr K) : ‖z χ s P‖ < 1 := by
  rw [z, norm_twist]
  exact Euler.prime_term_lt K hs P

/-- For a finite set of primes use unique factorisation, then exhaust all ideals by the
smooth ones. The absolute majorant is the untwisted zeta series. -/
lemma euler (χ : X K) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P => (1 - z χ s P)⁻¹) (L χ s) := by
  have hfin (S : Finset (Pr K)) :
      ∏ P ∈ S, (1 - z χ s P)⁻¹ = ∑' I, (Euler.Smooth K S).indicator (twist χ s) I := by
    have h := (Euler.finite_product (twist χ s) S fun P _ => z_lt χ (by linarith : 0 < s.re) P).2
    rw [← tsum_subtype]
    exact h.tsum_eq.symm
  rw [HasProd, SummationFilter.unconditional_filter, L]
  simp only [hfin]
  refine tendsto_tsum_of_dominated_convergence (summable_twist χ hs) (fun I => ?_)
    (Eventually.of_forall fun S I => norm_indicator_le_norm_self _ _)
  refine tendsto_const_nhds.congr' ?_
  have hfI : {P : Pr K | Euler.N P ≤ absNorm (I : Ideal (𝓞 K))}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le _
  filter_upwards [eventually_ge_atTop hfI.toFinset] with S hS
  refine (Set.indicator_of_mem (fun P hP => hS ?_) _).symm
  exact (Set.Finite.mem_toFinset _).2 (Nat.le_of_dvd (Euler.norm_pos I) (map_dvd absNorm hP))

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared
