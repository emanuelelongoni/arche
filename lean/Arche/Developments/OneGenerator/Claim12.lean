import Arche.Lessons.First.W6Modules.Cyclic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim12

/-!
Certificate for the claim `m12` of `dev.mod.first.cyclic.one-element`, stated in the problem
"When is one element enough for two?". An ideal of the commutative ring `R` is a submodule of the module
`R`, and `R` acts on the pairs in `R/I × R/J` at both places at once.
-/

open Arche.Lessons.First.W6Modules

section

variable {R : Type*} [CommRing R] (I J : Submodule R R)

/-- The pair of cosets of `u` and `v`. -/
def pair (u v : R) : (R ⧸ I) × (R ⧸ J) := (Submodule.Quotient.mk u, Submodule.Quotient.mk v)

theorem smul_pair (r u v : R) : r • pair I J u v = pair I J (r * u) (r * v) := rfl

theorem pair_eq (u v u' v' : R) :
    pair I J u v = pair I J u' v' ↔ u - u' ∈ I ∧ v - v' ∈ J := by
  rw [pair, pair, Prod.ext_iff]
  exact and_congr (Submodule.Quotient.eq I) (Submodule.Quotient.eq J)

theorem pair_surjective (q : (R ⧸ I) × (R ⧸ J)) : ∃ u v, q = pair I J u v := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective I q.1
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective J q.2
  exact ⟨u, v, Prod.ext hu.symm hv.symm⟩

/-- (a) -/
theorem kills (r : R) : r • pair I J 1 1 = 0 ↔ r ∈ I ⊓ J := by
  have h : (0 : (R ⧸ I) × (R ⧸ J)) = pair I J 0 0 := rfl
  rw [smul_pair, h, pair_eq, mul_one, sub_zero, Submodule.mem_inf]

/-- (b) -/
theorem generates {a b : R} (ha : a ∈ I) (hb : b ∈ J) (h : 1 = a + b) (q : (R ⧸ I) × (R ⧸ J)) :
    ∃ r : R, r • pair I J 1 1 = q := by
  obtain ⟨u, v, rfl⟩ := pair_surjective I J q
  refine ⟨u * b + v * a, ?_⟩
  rw [smul_pair, pair_eq]
  constructor
  · have e : (u * b + v * a) * 1 - u = (v - u) * a := by linear_combination -u * h
    rw [e]; exact I.smul_mem _ ha
  · have e : (u * b + v * a) * 1 - v = (u - v) * b := by linear_combination -v * h
    rw [e]; exact J.smul_mem _ hb

/-- (c) With `ru - 1`, `rv`, `su` and `sv - 1` in the ideals, `1` is written as `a + b`. -/
theorem splits {p : (R ⧸ I) × (R ⧸ J)} (hp : ∀ q, ∃ r : R, r • p = q) :
    ∃ a ∈ I, ∃ b ∈ J, 1 = a + b := by
  obtain ⟨u, v, rfl⟩ := pair_surjective I J p
  obtain ⟨r, hr⟩ := hp (pair I J 1 0)
  obtain ⟨s, hs⟩ := hp (pair I J 0 1)
  rw [smul_pair, pair_eq] at hr hs
  rw [sub_zero] at hr hs
  -- `1 = -(sv)(ru - 1) + ((su)(rv) - (sv - 1))`
  refine ⟨-(s * v) * (r * u - 1), I.smul_mem _ hr.1, s * u * (r * v) - (s * v - 1),
    J.sub_mem (J.smul_mem _ hr.2) hs.2, by ring⟩

end

/-- For `m, n ≥ 1`: `1` is a multiple of `m` plus a multiple of `n` exactly when `m` and `n` have no
common divisor greater than `1`. -/
theorem clocks (m n : ℕ) (hm : 1 ≤ m) :
    (∃ a ∈ Submodule.span ℤ {(m : ℤ)}, ∃ b ∈ Submodule.span ℤ {(n : ℤ)}, 1 = a + b) ↔
      ¬ ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ n := by
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, h⟩ ⟨d, hd, hdm, hdn⟩
    have h1 : (d : ℤ) ∣ 1 := by
      rw [h]
      exact dvd_add (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hdm) k)
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hdn) l)
    have := Int.le_of_dvd one_pos h1
    omega
  · intro h
    have hg : Nat.gcd m n = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
      exact h ⟨Nat.gcd m n, by omega, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    obtain ⟨k, l, hkl⟩ := Nat.isCoprime_iff_coprime.2 hg
    exact ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, hkl.symm⟩

/-- The claim `m12`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (I J : Submodule R R),
      -- the annihilator of `(1 + I, 1 + J)` is the intersection of `I` and `J`
      (∀ r : R, r • pair I J 1 1 = 0 ↔ r ∈ I ⊓ J) ∧
      -- if `1 = a + b` with `a` in `I` and `b` in `J`, this pair generates all pairs, and `R/(I ∩ J)` is
      -- isomorphic to the module of all pairs, by `r + I ∩ J ↦ (r + I, r + J)`
      ((∃ a ∈ I, ∃ b ∈ J, 1 = a + b) → (∀ q, ∃ r : R, r • pair I J 1 1 = q) ∧
        ∃ e : (R ⧸ I ⊓ J) ≃ₗ[R] (R ⧸ I) × (R ⧸ J),
          ∀ r : R, e (Submodule.Quotient.mk r) = pair I J r r) ∧
      -- if there is an element that generates all pairs, then `1 = a + b` for some `a` in `I` and `b` in `J`
      ((∃ p : (R ⧸ I) × (R ⧸ J), ∀ q, ∃ r : R, r • p = q) → ∃ a ∈ I, ∃ b ∈ J, 1 = a + b)) ∧
    -- for `ℤ`, `mℤ` and `nℤ` with `m, n ≥ 1` both are possible if and only if `m` and `n` have no common
    -- divisor greater than `1`
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ((∃ a ∈ Submodule.span ℤ {(m : ℤ)}, ∃ b ∈ Submodule.span ℤ {(n : ℤ)}, 1 = a + b) ↔
        ¬ ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ n) ∧
      ((∃ p : (ℤ ⧸ Submodule.span ℤ {(m : ℤ)}) × (ℤ ⧸ Submodule.span ℤ {(n : ℤ)}),
          ∀ q, ∃ r : ℤ, r • p = q) ↔ ¬ ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ n)) := by
  refine ⟨fun R _ I J => ⟨kills I J, ?_, fun ⟨p, hp⟩ => splits I J hp⟩, fun m n hm _ =>
    ⟨clocks m n hm, ⟨fun ⟨p, hp⟩ => (clocks m n hm).1 (splits _ _ hp), fun h => ?_⟩⟩⟩
  · rintro ⟨a, ha, b, hb, h⟩
    have g := generates I J ha hb h
    refine ⟨g, ?_⟩
    have hann : Cyclic.ann (R := R) (pair I J 1 1) = I ⊓ J := by
      ext r; rw [Cyclic.mem_ann, kills]
    have gen : Cyclic.Generates R (pair I J 1 1) :=
      Submodule.eq_top_iff'.2 fun q => Submodule.mem_span_singleton.2 (g q)
    refine ⟨(Submodule.quotEquivOfEq _ _ hann.symm).trans (Cyclic.generatorIso _ gen), fun r => ?_⟩
    change r • pair I J 1 1 = _
    rw [smul_pair, mul_one]
  · obtain ⟨a, ha, b, hb, h1⟩ := (clocks m n hm).2 h
    exact ⟨_, generates _ _ ha hb h1⟩

end Arche.Developments.OneGenerator.Claim12
