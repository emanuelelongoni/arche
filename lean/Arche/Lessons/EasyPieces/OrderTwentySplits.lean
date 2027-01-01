import Mathlib

/-! Certificate of `x.tech.split-with-a-section.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.OrderTwentySplits

open scoped Pointwise

theorem main (G : Type*) [Group G] (hG : Nat.card G = 20) :
    Nat.card (Sylow 5 G) = 1 ∧
    ∃ P H : Subgroup G,
      P.Normal ∧
      Nat.card P = 5 ∧
      Nat.card H = 4 ∧
      (∀ Q : Subgroup G, Nat.card Q = 5 → Q = P) ∧
      P ⊓ H = ⊥ ∧
      P ⊔ H = ⊤ ∧
      P.IsComplement' H ∧
      ∃ φ : H →* MulAut P, Nonempty (P ⋊[φ] H ≃* G) := by
  haveI hFin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  haveI h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  -- Existence of a subgroup of order 5, promoted to a Sylow 5-subgroup.
  obtain ⟨P0, hP0card⟩ : ∃ P0 : Subgroup G, Nat.card P0 = 5 := by
    simpa using Sylow.exists_subgroup_card_pow_prime 5 (n := 1) (by rw [hG]; norm_num)
  have hP0pg : IsPGroup 5 P0 := IsPGroup.of_card (n := 1) (by rw [hP0card]; norm_num)
  have hP0index : P0.index = 4 := by
    have h := P0.card_mul_index
    rw [hP0card, hG] at h
    omega
  let P : Sylow 5 G := hP0pg.toSylow (by rw [hP0index]; norm_num)
  have hPcoe : (P : Subgroup G) = P0 := by simp [P]
  have hPcard : Nat.card (P : Subgroup G) = 5 := by rw [hPcoe, hP0card]
  haveI : Finite (Sylow 5 G) := Sylow.finite_of_finiteIndex P
  -- Sylow counting: n_5 divides 4 and is congruent to 1 mod 5.
  have hPindex : (P : Subgroup G).index = 4 := by
    have h := (P : Subgroup G).card_mul_index
    rw [hPcard, hG] at h
    omega
  have hdvd : Nat.card (Sylow 5 G) ∣ 4 := by
    have h := Sylow.card_dvd_index P
    rwa [hPindex] at h
  have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
  have hcard1 : Nat.card (Sylow 5 G) = 1 := by
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    have hle : Nat.card (Sylow 5 G) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hmod' : Nat.card (Sylow 5 G) % 5 = 1 := by simpa [Nat.ModEq] using hmod
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
  haveI hsub : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  have hPnormal : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  -- Uniqueness of the subgroup of order 5.
  have huniq : ∀ Q : Subgroup G, Nat.card Q = 5 → Q = (P : Subgroup G) := by
    intro Q hQ
    have hQpg : IsPGroup 5 Q := IsPGroup.of_card (n := 1) (by rw [hQ]; norm_num)
    have hQindex : Q.index = 4 := by
      have h := Q.card_mul_index
      rw [hQ, hG] at h
      omega
    let Qs : Sylow 5 G := hQpg.toSylow (by rw [hQindex]; norm_num)
    have hQs : (Qs : Subgroup G) = Q := by simp [Qs]
    have hQsP : Qs = P := Subsingleton.elim Qs P
    rw [← hQs, hQsP]
  -- Existence of a subgroup of order 4.
  obtain ⟨H, hHcard⟩ : ∃ H : Subgroup G, Nat.card H = 4 := by
    have hdvd2 : 2 ^ 2 ∣ Nat.card G := by rw [hG]; norm_num
    simpa using Sylow.exists_subgroup_card_pow_prime 2 (n := 2) hdvd2
  -- Coprime orders give complementary subgroups and the semidirect product.
  have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card H) := by
    rw [hPcard, hHcard]; norm_num
  have hmul : Nat.card (P : Subgroup G) * Nat.card H = Nat.card G := by
    rw [hPcard, hHcard, hG]
  have hcomp : (P : Subgroup G).IsComplement' H :=
    Subgroup.isComplement'_of_coprime hmul hcop
  have hinter : (P : Subgroup G) ⊓ H = ⊥ := disjoint_iff.mp hcomp.disjoint
  have hsup : (P : Subgroup G) ⊔ H = ⊤ := hcomp.sup_eq_top
  haveI : (P : Subgroup G).Normal := hPnormal
  have hsem : ∃ φ : H →* MulAut (P : Subgroup G),
      Nonempty ((P : Subgroup G) ⋊[φ] H ≃* G) := by
    refine ⟨(P : Subgroup G).normalizerMonoidHom.comp
      (Subgroup.inclusion ((P : Subgroup G).normalizer_eq_top ▸ le_top)), ?_⟩
    exact ⟨SemidirectProduct.mulEquivSubgroup hcomp⟩
  exact ⟨hcard1, (P : Subgroup G), H, hPnormal, hPcard, hHcard, huniq,
    hinter, hsup, hcomp, hsem⟩

end Arche.Lessons.EasyPieces.OrderTwentySplits
