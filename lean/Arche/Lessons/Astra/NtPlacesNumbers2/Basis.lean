import Arche.Lessons.Astra.NtPlacesNumbers2.Norm

/-! The full integral basis. The norm removes the possible factors 2 and 3 of the common denominator. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Basis

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


theorem reduction {p k a b c : ℤ} (pr : Prime p) (cop : ¬ p ∣ k) (six : p*k = 6)
    (div : p^3 ∣ a^3 + 6*b^3 + 36*c^3 - 18*a*b*c) : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  obtain ⟨n,h⟩ := div
  rw [show (36:ℤ) = 6^2 by decide,show (18:ℤ) = 3*6 by decide,← six] at h
  have ha : p ∣ a := pr.dvd_of_dvd_pow (n := 3)
    ⟨p^2*n-k*b^3-p*k^2*c^3+3*k*a*b*c,by linear_combination h⟩
  refine ⟨ha,?_⟩
  obtain ⟨u,rfl⟩ := ha
  have hb' : p ∣ k*b^3 := by
    refine ⟨p*n-p*u^3-k^2*c^3+3*k*u*b*c,?_⟩
    apply mul_left_cancel₀ pr.ne_zero
    linear_combination h
  have hb := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hb').resolve_left cop)
  refine ⟨hb,?_⟩
  obtain ⟨v,rfl⟩ := hb
  have hc : p ∣ k^2*c^3 := by
    refine ⟨n-u^3-p*k*v^3+3*k*u*v*c,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 pr.ne_zero)
    linear_combination h
  exact pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hc).resolve_left fun e => cop (pr.dvd_of_dvd_pow e))

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

theorem remove {p k : ℤ} (pr : Prime p) (cop : ¬ p ∣ k) (six : p*k = 6) {x : 𝓞 K}
    (h : ∃ a b c : ℤ, (p : 𝓞 K)*x = elem m a b c) : ∃ a b c : ℤ, x = elem m a b c := by
  obtain ⟨a,b,c,h⟩ := h
  have dv : p^3 ∣ a^3 + 6*b^3 + 36*c^3 - 18*a*b*c := by
    rw [← Norm.normZ m,← h,map_mul]
    have n : Algebra.norm ℤ (p : 𝓞 K) = p^3 := by
      simpa [RingOfIntegers.rank,degree m] using Algebra.norm_algebraMap (S := 𝓞 K) p
    rw [n]
    exact dvd_mul_right _ _
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := reduction pr cop six dv
  refine ⟨u,v,w,?_⟩
  apply mul_left_cancel₀ (show (p:𝓞 K) ≠ 0 by exact_mod_cast pr.ne_zero)
  rw [h]
  unfold elem
  push_cast
  ring

theorem spanZ (x : 𝓞 K) : ∃ a b c : ℤ, x = elem m a b c := by
  apply remove m Int.prime_three (k := 2) (by decide) (by decide)
  apply remove m Int.prime_three (k := 2) (by decide) (by decide)
  apply remove m Int.prime_two (k := 3) (by decide) (by decide)
  obtain ⟨a,b,c,h⟩ := Norm.clear m x
  exact ⟨a,b,c,by push_cast; rw [← h]; ring⟩

def vec : Fin 3 → 𝓞 K := ![1,m.t,m.t^2]

theorem sum (g : Fin 3 → ℤ) :
    ∑ i, g i • vec m i = elem m (g 0) (g 1) (g 2) := by
  simp [Fin.sum_univ_succ,vec,elem,zsmul_eq_mul,add_assoc]

theorem independent : LinearIndependent ℤ (vec m) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  rw [sum] at h
  have eq := coeffs m (h.trans (show (0:𝓞 K) = elem m 0 0 0 by simp [elem]))
  fin_cases i
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2

theorem generates : ⊤ ≤ Submodule.span ℤ (Set.range (vec m)) := by
  intro x _
  obtain ⟨a,b,c,h⟩ := spanZ m x
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨![a,b,c],(sum m ![a,b,c]).trans h.symm⟩

def basisZ : Module.Basis (Fin 3) ℤ (𝓞 K) := Module.Basis.mk (independent m) (generates m)

end Arche.Lessons.Astra.NtPlacesNumbers2.Basis
