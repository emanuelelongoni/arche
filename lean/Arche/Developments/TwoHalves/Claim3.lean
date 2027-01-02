import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.factors.pid-unique.two-halves`, stated in
the section "One generator".
-/

open Polynomial

/-- The claim `m3`. In a nonzero ideal of the whole numbers there is a smallest positive number, and it
generates the ideal. In a nonzero ideal of `K[X]` there is a nonzero polynomial of least degree, and each
such polynomial generates the ideal. So both rings are principal ideal domains. -/
theorem certificate :
    (∀ I : Ideal ℤ, I ≠ ⊥ → ∃ g ∈ I, 0 < g ∧ ∀ h ∈ I, 0 < h → g ≤ h) ∧
    (∀ (I : Ideal ℤ) (g : ℤ), g ∈ I → 0 < g → (∀ h ∈ I, 0 < h → g ≤ h) → ∀ n, n ∈ I ↔ g ∣ n) ∧
    (IsDomain ℤ ∧ ∀ I : Ideal ℤ, ∃ g, ∀ n, n ∈ I ↔ g ∣ n) ∧
    ∀ (K : Type*) [Field K],
      (∀ I : Ideal K[X], I ≠ ⊥ → ∃ g ∈ I, g ≠ 0 ∧ ∀ h ∈ I, h ≠ 0 → g.natDegree ≤ h.natDegree) ∧
      (∀ (I : Ideal K[X]) (g : K[X]), g ∈ I → g ≠ 0 →
        (∀ h ∈ I, h ≠ 0 → g.natDegree ≤ h.natDegree) → ∀ f, f ∈ I ↔ g ∣ f) ∧
      (IsDomain K[X] ∧ ∀ I : Ideal K[X], ∃ g, ∀ f, f ∈ I ↔ g ∣ f) := by
  classical
  have z1 (I : Ideal ℤ) (hI : I ≠ ⊥) : ∃ g ∈ I, 0 < g ∧ ∀ h ∈ I, 0 < h → g ≤ h := by
    obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ I :=
      ⟨a.natAbs, Int.natAbs_pos.mpr h0, by
        rcases Int.natAbs_eq a with h | h
        · rwa [← h]
        · rw [show (a.natAbs : ℤ) = -a by omega]
          exact I.neg_mem ha⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).2, by exact_mod_cast (Nat.find_spec hex).1,
      fun h hh hp => ?_⟩
    have := Nat.find_min' hex (m := h.toNat) ⟨by omega, by rwa [Int.toNat_of_nonneg hp.le]⟩
    omega
  have z2 (I : Ideal ℤ) (g : ℤ) (hg : g ∈ I) (h0 : 0 < g) (hm : ∀ h ∈ I, 0 < h → g ≤ h) (n : ℤ) :
      n ∈ I ↔ g ∣ n := by
    refine ⟨fun hn => ?_, fun ⟨k, hk⟩ => hk ▸ I.mul_mem_right k hg⟩
    -- the remainder lies in the ideal and is smaller than `g`
    have hr : n % g ∈ I := by
      rw [Int.emod_def]
      exact I.sub_mem hn (I.mul_mem_right _ hg)
    have h1 := Int.emod_nonneg n h0.ne'
    have h2 := Int.emod_lt_of_pos n h0
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra hne
    have := hm _ hr (by omega)
    omega
  refine ⟨z1, z2, ⟨inferInstance, fun I => ?_⟩, fun K _ => ?_⟩
  · by_cases hI : I = ⊥
    · exact ⟨0, fun n => by rw [hI, Ideal.mem_bot, zero_dvd_iff]⟩
    · obtain ⟨g, hg, h0, hm⟩ := z1 I hI
      exact ⟨g, z2 I g hg h0 hm⟩
  have p1 (I : Ideal K[X]) (hI : I ≠ ⊥) :
      ∃ g ∈ I, g ≠ 0 ∧ ∀ h ∈ I, h ≠ 0 → g.natDegree ≤ h.natDegree := by
    obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hex : ∃ n : ℕ, ∃ g ∈ I, g ≠ 0 ∧ g.natDegree = n := ⟨_, a, ha, h0, rfl⟩
    obtain ⟨g, hg, hg0, hd⟩ := Nat.find_spec hex
    exact ⟨g, hg, hg0, fun h hh hh0 => hd ▸ Nat.find_min' hex ⟨h, hh, hh0, rfl⟩⟩
  have p2 (I : Ideal K[X]) (g : K[X]) (hg : g ∈ I) (h0 : g ≠ 0)
      (hm : ∀ h ∈ I, h ≠ 0 → g.natDegree ≤ h.natDegree) (f : K[X]) : f ∈ I ↔ g ∣ f := by
    refine ⟨fun hf => ?_, fun ⟨k, hk⟩ => hk ▸ I.mul_mem_right k hg⟩
    have hr : f % g ∈ I := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact I.sub_mem hf (I.mul_mem_right _ hg)
    refine EuclideanDomain.mod_eq_zero.mp ?_
    by_contra hne
    have h1 := natDegree_lt_natDegree hne (EuclideanDomain.mod_lt f h0 : (f % g).degree < g.degree)
    have h2 := hm _ hr hne
    omega
  refine ⟨p1, p2, inferInstance, fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, fun n => by rw [hI, Ideal.mem_bot, zero_dvd_iff]⟩
  · obtain ⟨g, hg, h0, hm⟩ := p1 I hI
    exact ⟨g, p2 I g hg h0 hm⟩

end Arche.Developments.TwoHalves.Claim3
