import Arche.Lessons.Sylow.ConjugateAndCounted

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Actions

open Subgroup MulAction
open Arche.Lessons.Sylow.ConjugateAndCounted (absorb)

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- The product formula argument for SR is the lesson's absorb lemma. -/
theorem only_one_stays (S R : Sylow p G) (h : ∀ s : S, (s : G) • R = R) : R = S := by
  have hn : S.toSubgroup ≤ normalizer R := fun x hx =>
    Sylow.smul_eq_iff_mem_normalizer.mp (h ⟨x,hx⟩)
  have incl := absorb R S.toSubgroup S.isPGroup hn
  exact Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup incl)

theorem one_orbit (S : Sylow p G) :
    orbit G S = Set.univ ∧
    Nat.card (Sylow p G) = Nat.card G / Nat.card (normalizer (S : Set G)) ∧
    Nat.card (Sylow p G) ∣ Nat.card G / Nat.card S := by
  have full : orbit G S = Set.univ := S.orbit_eq_top
  have count : Nat.card (Sylow p G) = (normalizer (S : Set G)).index := by
    rw [← S.stabilizer_eq_normalizer, index_eq_card,
        ← Nat.card_congr (orbitEquivQuotientStabilizer G S), full]
    exact Nat.card_congr (Equiv.Set.univ _).symm
  refine ⟨full, count.trans (index_eq_card_div _), ?_⟩
  rw [count, ← index_eq_card_div S.toSubgroup]
  exact index_dvd_of_le le_normalizer

theorem fixed_cosets {j : ℕ} (H : Subgroup G) (h : Nat.card H = p ^ j) :
    (∀ g : G, (g : G ⧸ H) ∈ fixedPoints H (G ⧸ H) ↔ g ∈ normalizer (H : Set G)) ∧
    Nat.card (normalizer (H : Set G)) / Nat.card H ≡ Nat.card G / Nat.card H [MOD p] ∧
    (p ∣ Nat.card G / Nat.card H → H < normalizer (H : Set G) ∧
      ∃ K : Subgroup G, Nat.card K = p ^ (j+1) ∧ H ≤ K) ∧
    (∃ S : Sylow p G, H ≤ S.toSubgroup) := by
  have count : Nat.card (normalizer (H : Set G)) / Nat.card H = H.relIndex (normalizer (H : Set G)) := by
    have e := H.relIndex_mul_card (normalizer (H : Set G))
    rw [inf_eq_left.mpr le_normalizer] at e
    rw [← e, Nat.mul_div_cancel _ Nat.card_pos]
  have congr := (IsPGroup.of_card h).card_modEq_card_fixedPoints (G ⧸ H)
  rw [Nat.card_congr (Sylow.fixedPointsMulLeftCosetsEquivQuotient H)] at congr
  rw [count, ← H.index_eq_card_div]
  have hc : H.relIndex (normalizer (H : Set G)) ≡ H.index [MOD p] := congr.symm
  refine ⟨fun _ => Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer, hc, ?_, (IsPGroup.of_card h).exists_le_sylow⟩
  intro hd
  have hdvd : p ^ (j+1) ∣ Nat.card G := by
    rw [pow_succ', ← h, ← H.index_mul_card]
    exact mul_dvd_mul_right hd _
  refine ⟨?_, Sylow.exists_subgroup_card_pow_succ hdvd h⟩
  refine lt_of_le_not_ge le_normalizer fun hn => hp.out.not_dvd_one ?_
  rw [relIndex_eq_one.mpr hn] at hc
  exact Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr hd))

end Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Actions
