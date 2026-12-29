import Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Descent

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Invariant
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Orders Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion Arche.Lessons.Astra.NtClassOneTheLastOne1.Descent

variable {p : ℕ} {L M : PeriodPair} {c : ℂ}

lemma conjugate_om (h : PrimeData p) (σ : Sym) (r : RationalMultiples L) (s : Scaled p c L)
    (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃) : Preserves M (om p) := by
  have hn : om p ≠ 0 := by
    intro he
    have him : (om p).im ≠ 0 := (tau p h).im_pos.ne'
    exact him (by simp [he])
  have ha := conjugate_periods r (fun _ hl => multiply s (om_mem p) hl) hn h₂ h₃
  rcases pm_delta σ p with e|e
  · have he : σ (om p) = om p := by simp [om,map_ofNat,e]
    rwa [he] at ha
  · have he : σ (om p) = 1-om p := by
      rw [om,map_div₀,map_add,map_one,map_ofNat,e]
      ring
    rw [he] at ha
    intro x hx
    convert sub_mem hx (ha x hx) using 1
    ring

/-- Rationality of j for a principal order. The formal transport of
multiplication by ω makes the conjugate lattice an O-module again.
It therefore gives the same modular invariant. -/
theorem rational (h : PrimeData p) [IsPrincipalIdealRing (ints p)] (s : Scaled p c L)
    (r : RationalMultiples L) (hn : L.g₂^3-27*L.g₃^2 ≠ 0)
    (uniform : ∀ a b : ℂ, a^3-27*b^2 ≠ 0 → ∃ M : PeriodPair, M.g₂ = a ∧ M.g₃ = b)
    (same : ∀ (M : PeriodPair) (u : ℂ), Scaled p u M → invariant M = invariant L) :
    ∃ q : ℚ, (q:ℂ) = invariant L := by
  suffices hh : invariant L ∈ Set.range (algebraMap ℚ ℂ) from hh
  apply (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  let σ : Sym := τ.toRingEquiv
  have hc : (σ L.g₂)^3 - 27*(σ L.g₃)^2 ≠ 0 := by
    simpa only [map_sub,map_mul,map_ofNat,map_pow] using (map_ne_zero σ).mpr hn
  obtain ⟨M,hm,hk⟩ := uniform _ _ hc
  obtain ⟨d,hd⟩ := principal h (conjugate_om h σ r s hm.symm hk.symm)
  change σ (invariant L) = _
  calc
    _ = invariant M := by rw [invariant, invariant, hm, hk]; simp only [map_div₀,map_ofNat,map_mul,map_sub,map_pow]
    _ = _ := same M d hd

lemma integer {x : ℂ} (hi : IsIntegral ℤ x) (hr : ∃ q : ℚ, (q:ℂ) = x) : ∃ n : ℤ, x = (n:ℂ) := by
  obtain ⟨q,rfl⟩ := hr
  have hq : IsIntegral ℤ q := isIntegral_ratCast_iff.mp hi
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨n, by rw [← hn];simp⟩

/-- Solving j = 1728 g/(g-27) yields g₂=g₃=g. -/
def normalized (n : ℤ) : ℂ := 27*(n:ℂ)/((n:ℂ)-1728)

lemma normalize {n : ℤ} (hj : (n:ℝ) < -15^3) :
    let a := normalized n
    a ≠ 0 ∧ a^3-27*a^2 ≠ 0 ∧ 1728*a^3/(a^3-27*a^2) = (n:ℂ) ∧ ∀ σ : Sym, σ a = a := by
  have h1 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast (show (n:ℝ) ≠ 0 by linarith))
  have h2 : (n:ℂ) - 1728 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1728 by exact_mod_cast (show (n:ℝ) ≠ 1728 by linarith)))
  have ha : normalized n ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h1) h2
  have he : normalized n * ((n:ℂ)-1728) = 27*n := div_mul_cancel₀ _ h2
  have hb : normalized n ≠ 27 := by
    intro hz; rw [hz] at he
    have : (46656:ℂ) = 0 := by linear_combination -he
    norm_num at this
  have hd : normalized n ^ 3 - 27*normalized n^2 ≠ 0 := by
    rw [show normalized n^3 - 27*normalized n^2 = (normalized n-27)*normalized n^2 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero _ ha)
  refine ⟨ha, hd, (div_eq_iff hd).mpr ?_, fun σ => ?_⟩
  · linear_combination -(normalized n)^2*he
  · simp [normalized,map_ofNat]
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Invariant

