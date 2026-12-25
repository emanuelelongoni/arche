import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! # Containment in a conjugate, and the orbits of one Sylow subgroup on all of them

`Sylow p G` is the type of maximal `p`-subgroups of `G`, and `g • S` is the conjugate `g S g⁻¹`. -/

namespace Arche.Lessons.Catalogue.Sylow.ContainmentAndOrbits

open Subgroup Pointwise MulAction

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- Every `p`-subgroup `T` of a finite group lies in a conjugate of a given Sylow subgroup `S`: it
lies in some Sylow subgroup, and that one is a conjugate of `S`.
Atom: `grp.sylow.containment.proof-enlarge-then-conjugate`. -/
theorem containment (hp : p.Prime) (S : Sylow p G) (T : Subgroup G) (hT : IsPGroup p T) :
    ∃ g : G, T ≤ (S : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  have := Fact.mk hp
  obtain ⟨R, hR⟩ := hT.exists_le_sylow
  obtain ⟨g, rfl⟩ := exists_smul_eq G S R
  exact ⟨g, hR⟩

omit [Finite G] in
/-- The stabiliser of `R` in `S` is `S ∩ N(R)`, which is `S ∩ R`. -/
lemma stabiliser (S R : Sylow p G) :
    stabilizer (S : Subgroup G) R = (R : Subgroup G).subgroupOf S := by
  have a : S.toSubgroup ⊓ normalizer (R : Set G) = S.toSubgroup ⊓ R :=
    S.isPGroup.inf_normalizer_sylow R
  ext s
  have b : s • R = R ↔ (s : G) ∈ normalizer (R : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer (g := (s : G))
  rw [mem_stabilizer_iff, b, mem_subgroupOf]
  constructor
  · intro h
    have c : (s : G) ∈ S.toSubgroup ⊓ R := a ▸ ⟨s.2, h⟩
    exact c.2
  · intro h
    exact le_normalizer h

/-- `[S : S ∩ R]` is a power of `p`, and it is not `1` when `R ≠ S`. -/
lemma index_power (hp : p.Prime) (S R : Sylow p G) :
    (∃ k, ((S ⊓ R : Subgroup G)).relIndex S = p ^ k) ∧
    (R ≠ S → p ≤ ((S ⊓ R : Subgroup G)).relIndex S) := by
  have := Fact.mk hp
  have pow : ∃ k, ((S ⊓ R : Subgroup G)).relIndex S = p ^ k := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (hn ▸ index_dvd_card ((S ⊓ R : Subgroup G).subgroupOf S))
    exact ⟨k, hk⟩
  refine ⟨pow, fun ne => ?_⟩
  obtain ⟨k, hk⟩ := pow
  rcases k with _ | k
  · exfalso
    have le : S.toSubgroup ≤ S.toSubgroup ⊓ R.toSubgroup := relIndex_eq_one.mp (by simpa using hk)
    exact ne (Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup
      (le.trans (inf_le_right : S.toSubgroup ⊓ R.toSubgroup ≤ R.toSubgroup))))
  · rw [hk, pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos k)

/-- Let a Sylow subgroup `S` act on all Sylow `p`-subgroups by conjugation. The orbit of `R` has
`[S : S ∩ R]` elements; the number of Sylow subgroups is the sum of these indices over one
representative `r ω` of each orbit `ω`; if `[S : S ∩ R] ≥ p ^ j` for all `R ≠ S`, with `j ≥ 1`, then
the number of Sylow subgroups is `1` modulo `p ^ j`; and for `j = 1` this hypothesis always holds.
Atom: `grp.sylow.counting-mod-higher-power.proof-orbits-of-one-sylow`. -/
theorem congruence (hp : p.Prime) (S : Sylow p G) :
    (∀ R : Sylow p G,
      Nat.card (orbit (S : Subgroup G) R) = (S ⊓ R : Subgroup G).relIndex S) ∧
    (∀ r : orbitRel.Quotient (S : Subgroup G) (Sylow p G) → Sylow p G,
      (∀ ω, Quotient.mk'' (r ω) = ω) →
      Nat.card (Sylow p G) = ∑ᶠ ω, (S ⊓ r ω : Subgroup G).relIndex S) ∧
    (∀ j : ℕ, 1 ≤ j → (∀ R : Sylow p G, R ≠ S → p ^ j ≤ (S ⊓ R : Subgroup G).relIndex S) →
      Nat.card (Sylow p G) ≡ 1 [MOD p ^ j]) ∧
    ∀ R : Sylow p G, R ≠ S → p ^ 1 ≤ (S ⊓ R : Subgroup G).relIndex S := by
  classical
  have := Fact.mk hp
  have size (R : Sylow p G) :
      Nat.card (orbit (S : Subgroup G) R) = (S ⊓ R : Subgroup G).relIndex S := by
    rw [inf_relIndex_left, relIndex, ← stabiliser S R, index_stabilizer, Nat.card_coe_set_eq]
  have total (r : orbitRel.Quotient (S : Subgroup G) (Sylow p G) → Sylow p G)
      (hr : ∀ ω, Quotient.mk'' (r ω) = ω) :
      Nat.card (Sylow p G) = ∑ᶠ ω, (S ⊓ r ω : Subgroup G).relIndex S := by
    have := Fintype.ofFinite (orbitRel.Quotient (S : Subgroup G) (Sylow p G))
    rw [finsum_eq_sum_of_fintype,
      Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer' (S : Subgroup G) (Sylow p G) hr),
      Nat.card_sigma]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← size, ← Nat.card_congr (orbitEquivQuotientStabilizer _ _)]
  refine ⟨size, total, fun j _ hj => ?_, fun R hR => ?_⟩
  · -- the orbit of `S` is `{S}`; every other orbit has a multiple of `p ^ j` elements
    have := Fintype.ofFinite (orbitRel.Quotient (S : Subgroup G) (Sylow p G))
    let o : orbitRel.Quotient (S : Subgroup G) (Sylow p G) := Quotient.mk'' S
    have one : Nat.card (orbit (S : Subgroup G) S) = 1 := by
      rw [size, inf_idem, relIndex_self]
    have only : ∀ R : Sylow p G, (Quotient.mk'' R : orbitRel.Quotient (S : Subgroup G) _) = o →
        R = S := by
      intro R h
      have m : R ∈ orbit (S : Subgroup G) S := orbitRel_apply.mp (Quotient.exact' h)
      have sub := (Nat.card_eq_one_iff_unique.mp one).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨R, m⟩ : orbit (S : Subgroup G) S)
        ⟨S, mem_orbit_self S⟩)
    obtain ⟨r, hr⟩ : ∃ r : orbitRel.Quotient (S : Subgroup G) (Sylow p G) → Sylow p G,
        ∀ ω, Quotient.mk'' (r ω) = ω := ⟨Quotient.out, Quotient.out_eq'⟩
    rw [total r hr, finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    have first : (S ⊓ r o : Subgroup G).relIndex S = 1 := by
      rw [only _ (hr o), inf_idem, relIndex_self]
    have rest : p ^ j ∣ ∑ ω ∈ Finset.univ.erase o,
        (S ⊓ r ω : Subgroup G).relIndex S := by
      refine Finset.dvd_sum fun ω hω => ?_
      have ne : r ω ≠ S := by
        intro h
        apply (Finset.mem_erase.mp hω).1
        rw [← hr ω, h]
      obtain ⟨k, hk⟩ := (index_power hp S (r ω)).1
      have le := hj _ ne
      rw [hk] at le ⊢
      exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)
    rw [first]
    simpa using (Nat.ModEq.refl 1).add ((Nat.modEq_zero_iff_dvd).mpr rest)
  · rw [pow_one]
    exact (index_power hp S R).2 hR

end Arche.Lessons.Catalogue.Sylow.ContainmentAndOrbits
