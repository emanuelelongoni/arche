import Arche.Developments.SylowOrderPqHowManyGroups.Check01
import Arche.Developments.SylowOrderPqHowManyGroups.Check02

namespace Arche.Developments.SylowOrderPqHowManyGroups.Check04

/-- Up to isomorphism there is only one group with `n` elements. -/
def OnlyOne (n : ℕ) : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Nat.card G = n → Nat.card H = n → Nonempty (G ≃* H)

/-- If `n` and `φ(n)` have no common factor, every group with `n` elements is cyclic. -/
lemma cyc {n : ℕ} (h0 : n ≠ 0) (h : n.Coprime n.totient) (G : Type*) [Group G]
    (hG : Nat.card G = n) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact Check01.cyclic_of_coprime_totient (by rwa [hG])

/-- So there is only one. -/
lemma one {n : ℕ} (h0 : n ≠ 0) (h : n.Coprime n.totient) : OnlyOne n := by
  intro G H _ _ hG hH
  have := cyc h0 h G hG
  have := cyc h0 h H hH
  exact ⟨mulEquivOfCyclicCardEq (hG.trans hH.symm)⟩

/-- A group with `n` elements that is not cyclic is a second one beside the cyclic group. -/
lemma not_one {n : ℕ} (h0 : n ≠ 0) (G : Type) [Group G] (hG : Nat.card G = n)
    (hnc : ¬ IsCyclic G) : ¬ OnlyOne n := by
  intro h
  have : NeZero n := ⟨h0⟩
  obtain ⟨e⟩ := h (Multiplicative (ZMod n)) G (by simp) hG
  exact hnc (isCyclic_of_surjective e e.surjective)

/-- Among `45`, `51`, `105`, `255` and `561`, there is only one group with that many elements
exactly for `51`, `255` and `561`: there every group is cyclic. For `45` the group `C₃ × C₁₅`, and
for `105` the product of the group of order `21` with `C₅`, are not cyclic. -/
theorem certificate :
    ¬ OnlyOne 45 ∧ OnlyOne 51 ∧ ¬ OnlyOne 105 ∧ OnlyOne 255 ∧ OnlyOne 561 ∧
    (∀ (G : Type*) [Group G], Nat.card G = 51 ∨ Nat.card G = 255 ∨ Nat.card G = 561 →
      IsCyclic G) := by
  have h51 : Nat.Coprime 51 (Nat.totient 51) := by decide +kernel
  have h255 : Nat.Coprime 255 (Nat.totient 255) := by decide +kernel
  have h561 : Nat.Coprime 561 (Nat.totient 561) := by decide +kernel
  refine ⟨?_, one (by norm_num) h51, ?_, one (by norm_num) h255,
    one (by norm_num) h561, ?_⟩
  · refine not_one (by norm_num) (Multiplicative (ZMod 3) × Multiplicative (ZMod 15))
      (by simp) fun h => ?_
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
    have h1 : g ^ 15 = 1 := by clear hg; revert g; decide +kernel
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h2
    simp at h2
  · refine not_one (by norm_num) (Check02.aff 7 3 × Multiplicative (ZMod 5)) ?_ fun h => ?_
    · rw [Nat.card_prod, Check02.certificate.2.1]; simp
    · obtain ⟨a, b, hab⟩ := Check02.not_comm_aff 7 3 2 (by decide) (by decide)
      exact hab (congrArg Prod.fst (IsCyclic.commGroup.mul_comm
        (a, (1 : Multiplicative (ZMod 5))) (b, 1)))
  · rintro G _ (h | h | h)
    · exact cyc (by norm_num) h51 G h
    · exact cyc (by norm_num) h255 G h
    · exact cyc (by norm_num) h561 G h

end Arche.Developments.SylowOrderPqHowManyGroups.Check04
