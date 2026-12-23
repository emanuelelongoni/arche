import Mathlib

open Filter PeriodPair
open scoped Topology
namespace Arche.Lessons.Elliptic.Field

/-- ana.elliptic.field.proof, step 1. Reflection preserves the orders of
an even function. -/
theorem paired (f : ℂ → ℂ) (he : ∀ z, f (-z) = f z) (u : ℂ) :
    meromorphicOrderAt f u = meromorphicOrderAt f (-u) := by
  have e : f ∘ (fun z => -z) = f := funext he
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f)
    (g := fun z : ℂ => -z) (x := u) (by fun_prop) (by simp)
  rwa [e] at h

/-- ana.elliptic.field.proof, step 1. At a fixed class, reflection
negates the local variable. An odd order would negate the leading coefficient. -/
theorem evenOrder (L : PeriodPair) (f : ℂ → ℂ) (hf : Meromorphic f)
    (hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z)
    (he : ∀ z, f (-z) = f z) (u : ℂ) (hu : u + u ∈ L.lattice)
    (n : ℤ) (hn : meromorphicOrderAt f u = n) : Even n := by
  have reflect (z : ℂ) : f (u + u - z) = f z := by
    rw [sub_eq_neg_add, hp _ _ hu, he]
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_eq_int_iff (hf u)).mp hn
  by_contra h
  have ho : Odd n := Int.not_even_iff_odd.mp h
  have ht : Tendsto (fun z => u + u - z) (𝓝[≠] u) (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun z : ℂ => u + u - z) u := by fun_prop
      simpa using hcont.continuousWithinAt (s := ({u} : Set ℂ)ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ u)
      change u + u - z ≠ u
      exact fun e => hz (by linear_combination -e)
  have heq : g =ᶠ[𝓝[≠] u] fun z => -g (u + u - z) := by
    filter_upwards [hfac, ht.eventually hfac, self_mem_nhdsWithin] with z hz hr (hne' : z ≠ u)
    change f (u + u - z) = (u + u - z - u)^n • g (u + u - z) at hr
    rw [reflect, hz, show u + u - z - u = -(z-u) by ring, ho.neg_zpow,
      smul_eq_mul, smul_eq_mul, neg_mul, ← mul_neg] at hr
    exact mul_left_cancel₀ (zpow_ne_zero n (sub_ne_zero.mpr hne')) hr
  have hg' := hg.continuousAt.continuousWithinAt (s := ({u} : Set ℂ)ᶜ) |>.tendsto
  exact hne (CharZero.eq_neg_self_iff.mp
    (tendsto_nhds_unique hg' (((hg'.comp ht).neg).congr' heq.symm)))

/-- ana.elliptic.field.proof, step 2. Split by parity and divide the
odd part by the odd derivative, with identities interpreted off its zeros. -/
theorem parity (L : PeriodPair) (f : ℂ → ℂ) :
    ∃ a b : ℂ → ℂ, (∀ z, a (-z) = a z) ∧ (∀ z, b (-z) = b z) ∧
      (∀ z, ℘'[L] z ≠ 0 → f z = a z + b z * ℘'[L] z) ∧
      ((∀ z, f (-z) = f z) → b = 0) := by
  refine ⟨fun z => (f z + f (-z))/2, fun z => ((f z - f (-z))/2) / ℘'[L] z,
    ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [neg_neg, add_comm]
  · intro z
    simp only [neg_neg, L.derivWeierstrassP_neg]
    ring
  · intro z hz
    rw [div_mul_cancel₀ _ hz]
    ring
  · intro he
    ext z
    simp [he]

end Arche.Lessons.Elliptic.Field
