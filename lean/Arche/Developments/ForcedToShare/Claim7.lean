import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim7

open Polynomial

/-!
Certificate for the claim `m7` of `dev.lin.dimension.meeting.forced-to-share`, stated in the problem
"Two polynomials without a common factor". In Mathlib the polynomial 0 has `natDegree` 0, so
"`a = 0` or the degree of `a` is less than `n`" is written out.
-/

/-- The claim `m7`. -/
theorem certificate {K : Type*} [Field K] (f g : K[X]) (m n : ℕ) (hf : f.natDegree = m)
    (hg : g.natDegree = n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfg : ¬ ∃ d : K[X], 1 ≤ d.natDegree ∧ d ∣ f ∧ d ∣ g) :
    -- there is exactly one pair
    (∃! c : K[X] × K[X], c.1 * f + c.2 * g = 1 ∧ (c.1 = 0 ∨ c.1.natDegree < n) ∧
      (c.2 = 0 ∨ c.2.natDegree < m)) ∧
    -- what is divisible by `f` and by `g` is divisible by `f g`
    (∀ h : K[X], f ∣ h → g ∣ h → f * g ∣ h) := by
  subst hf hg
  have hf0 : f ≠ 0 := by rintro rfl; simp at hm
  have hg0 : g ≠ 0 := by rintro rfl; simp at hn
  have hco : IsCoprime f g := by
    refine isCoprime_of_dvd f g (fun h => hf0 h.1) fun z hz hz0 h1 h2 => hfg ⟨z, ?_, h1, h2⟩
    by_contra hlt
    exact hz (isUnit_iff_degree_eq_zero.2
      (by rw [degree_eq_natDegree hz0]; exact_mod_cast (by omega : z.natDegree = 0)))
  refine ⟨?_, fun h h1 h2 => hco.mul_dvd h1 h2⟩
  obtain ⟨u, v, huv⟩ := hco
  -- divide `u` by `g` and keep the remainder
  have hdiv : g * (u / g) + u % g = u := EuclideanDomain.div_add_mod u g
  have heq : (u % g) * f + (v + f * (u / g)) * g = 1 := by
    linear_combination huv + f * hdiv
  have ha : u % g = 0 ∨ (u % g).natDegree < g.natDegree :=
    Or.inr (natDegree_mod_lt u (by omega))
  refine ⟨(u % g, v + f * (u / g)), ⟨heq, ha, ?_⟩, ?_⟩
  · by_cases hb : v + f * (u / g) = 0
    · exact Or.inl hb
    refine Or.inr ?_
    have h1 : (v + f * (u / g)) * g = 1 - (u % g) * f := by linear_combination heq
    have h2 := natDegree_mul hb hg0
    have h3 : (1 - (u % g) * f).natDegree ≤ max (natDegree (1 : K[X])) ((u % g) * f).natDegree :=
      natDegree_sub_le _ _
    have h4 : ((u % g) * f).natDegree ≤ (u % g).natDegree + f.natDegree := natDegree_mul_le
    have h5 := natDegree_mod_lt u (by omega : g.natDegree ≠ 0)
    rw [← h1, h2, natDegree_one] at h3
    simp only [Nat.zero_max] at h3
    change (v + f * (u / g)).natDegree < f.natDegree
    omega
  · rintro ⟨a, b⟩ ⟨h, h1, -⟩
    change a * f + b * g = 1 at h
    have hd : g ∣ (a - u % g) * f := ⟨v + f * (u / g) - b, by linear_combination h - heq⟩
    have hd' : g ∣ a - u % g :=
      (IsCoprime.dvd_of_dvd_mul_right (⟨v, u, by linear_combination huv⟩ : IsCoprime g f) hd)
    have hz : a - u % g = 0 := by
      by_contra hne
      have h2 := natDegree_le_of_dvd hd' hne
      have h3 := natDegree_sub_le a (u % g)
      have h5 := natDegree_mod_lt u (by omega : g.natDegree ≠ 0)
      have h6 : a.natDegree < g.natDegree := by
        rcases h1 with h1 | h1
        · change a = 0 at h1
          rw [h1, natDegree_zero]; omega
        · exact h1
      have := max_lt h6 h5
      omega
    have hA : a = u % g := sub_eq_zero.1 hz
    refine Prod.ext hA (mul_right_cancel₀ hg0 ?_)
    change b * g = (v + f * (u / g)) * g
    linear_combination h - heq - f * hA

end Arche.Developments.ForcedToShare.Claim7
