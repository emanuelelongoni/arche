import Arche.Lessons.GroupSeries.OperatorJordanHolder

/-!
The operator composition series of a group, of a normal admissible subgroup and of the quotient.
-/

namespace Arche.Lessons.GroupSeries.OperatorNormalSubgroup

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.OperatorIsomorphisms Arche.Lessons.GroupSeries.OperatorJordanHolder

universe u v w

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G}

/-- `S` has the factors of `T` together with those of `Q`, with multiplicity and up to
`W`-isomorphism. The three series may belong to three `W`-groups. -/
def FactorsSplit {A : Type u} [Group A] {B : Type u} [Group B] (op : W → G →* G)
    (opA : W → A →* A) (opB : W → B →* B) (S : Series G) (T : Series A) (Q : Series B) : Prop :=
  ∃ σ : Fin S.length ≃ Fin T.length ⊕ Fin Q.length, ∀ i,
    (∀ j, σ i = .inl j → OpFactorIso op opA (S.term i.castSucc) (S.term i.succ)
      (T.term j.castSucc) (T.term j.succ)) ∧
    ∀ j, σ i = .inr j → OpFactorIso op opB (S.term i.castSucc) (S.term i.succ)
      (Q.term j.castSucc) (Q.term j.succ)

section Steps

variable {S : Series G} (hS : IsOpComposition op S) (N : Subgroup G) [N.Normal]
  (hN : Admissible op N)
include hS hN

/-- Each index contributes to exactly one side. If `Gᵢ ∩ N ≤ Gᵢ₊₁`, the step in `N` is trivial and
the step in `G / N` is `W`-isomorphic to `Gᵢ / Gᵢ₊₁`; otherwise it is the other way round. -/
theorem step {i : ℕ} (hi : i < S.length) :
    (tm (restrict S N) (i + 1) = tm (restrict S N) i ∧
      tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1) ≠
        tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i ∧
      OpFactorIso op (quotOp op N hN) (tm S i) (tm S (i + 1))
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1))) ∨
    (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1) =
        tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i ∧
      tm (restrict S N) (i + 1) ≠ tm (restrict S N) i ∧
      OpFactorIso op (subOp op N hN) (tm S i) (tm S (i + 1)) (tm (restrict S N) i)
        (tm (restrict S N) (i + 1))) := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  have hs := h i hi
  have hle := tm_antitone S i.le_succ
  have nA : ((tm S i ⊓ N).subgroupOf (tm S i)).Normal := normalIn_iff.2 fun g hg k hk _ =>
    ⟨(tm S i).mul_mem ((tm S i).mul_mem hg hk.1) ((tm S i).inv_mem hg), ‹N.Normal›.conj_mem k hk.2 g⟩
  rcases le_or_sup_eq hs (a (i + 1)) inf_le_left nA (admissible_inf (a i) hN) with hA | hA
  · left
    have e : tm (restrict S N) (i + 1) = tm (restrict S N) i :=
      le_antisymm (tm_antitone _ i.le_succ) (by
        rw [tm_restrict, tm_restrict]; exact fun x hx => hA ⟨hx, x.2⟩)
    have hn := isSubnormal_iff.1 (image_isSubnormal hS.1.1 (QuotientGroup.mk'_surjective N)) i hi
    have iso : OpFactorIso op (quotOp op N hN) (tm S i) (tm S (i + 1))
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1)) := by
      rw [tm_image, tm_image] at hn ⊢
      refine opFactorIso_of_hom hn (a i) (admissible_map (mk'_isOpHom hN) (a i))
        (admissible_map (mk'_isOpHom hN) (a (i + 1))) ((QuotientGroup.mk' N).subgroupMap (tm S i))
        (fun _ _ => rfl) (fun y => ?_) fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
      · obtain ⟨x, rfl⟩ := (QuotientGroup.mk' N).subgroupMap_surjective (tm S i) y
        exact ⟨x, by rw [inv_mul_cancel]; exact one_mem _⟩
      · rintro ⟨k, hk, e'⟩
        have hk' : k⁻¹ * (x : G) ∈ N := QuotientGroup.eq.1 e'
        have := mul_mem hk (hA ⟨(tm S i).mul_mem ((tm S i).inv_mem (hle hk)) x.2, hk'⟩)
        simpa using this
    exact ⟨e, fun e' => hs.2.1.not_ge ((factorIso_le_iff (factorIso_of_op iso)).2 e'.ge), iso⟩
  · right
    have e : tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1) =
        tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i :=
      le_antisymm (tm_antitone _ i.le_succ) (by
        rw [tm_image, tm_image, ← hA, Subgroup.map_sup]
        refine sup_le le_rfl ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).2 hx.2]
        exact one_mem _)
    have iso : OpFactorIso (subOp op N hN) op (tm (restrict S N) i) (tm (restrict S N) (i + 1))
        (tm S i) (tm S (i + 1)) := by
      rw [tm_restrict, tm_restrict]
      refine opFactorIso_of_hom hs.1 (admissible_comap (subtype_isOpHom hN) (a i)) (a i)
        (a (i + 1)) (N.subtype.subgroupComap (tm S i)) (fun _ _ => rfl) (fun y => ?_)
        fun x => Iff.rfl
      obtain ⟨y, hy⟩ := y
      obtain ⟨k, hk, l, hl, rfl⟩ := (mem_sup_of_normal hs.1 hle inf_le_left).1 (hA.ge hy)
      refine ⟨⟨⟨l, hl.2⟩, hl.1⟩, Subgroup.mem_subgroupOf.2 ?_⟩
      have := normalIn_iff.1 hs.1 l⁻¹ (inv_mem hl.1) k⁻¹ (inv_mem hk) (inv_mem (hle hk))
      change (k * l)⁻¹ * l ∈ tm S (i + 1)
      simpa [mul_assoc] using this
    exact ⟨e, fun e' => hs.2.1.not_ge ((factorIso_le_iff (factorIso_of_op iso)).1 e'.ge),
      opFactorIso_symm iso⟩

end Steps

/-- Repeated terms are removed from a `W`-series whose non-trivial factors are `W`-simple. -/
theorem reduced_isOpComposition {A : Type v} [Group A] {opA : W → A →* A} {R : Series A}
    (a : ∀ i, Admissible opA (tm R i))
    (h : ∀ i < R.length, tm R (i + 1) ≠ tm R i → OpSimpleFactor opA (tm R i) (tm R (i + 1))) :
    IsOpComposition opA (reduced R) := by
  obtain ⟨e, he⟩ := exists_reduced_pos R
  refine isOpComposition_iff.2 ⟨reduced_admissible a, fun k hk => ?_⟩
  rw [(he ⟨k, hk⟩).1, (he ⟨k, hk⟩).2]
  exact h _ (e ⟨k, hk⟩).1.2 (e ⟨k, hk⟩).2

/-- grp.series.operator-composition-series-induced-by-normal-subgroup: the induced series, without
their repeated terms, are `W`-composition series of `N` and `G / N`, and share the factors of `S`. -/
theorem induced {S : Series G} (hS : IsOpComposition op S) (N : Subgroup G) [N.Normal]
    (hN : Admissible op N) :
    IsOpComposition (subOp op N hN) (reduced (restrict S N)) ∧
    IsOpComposition (quotOp op N hN)
      (reduced (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))) ∧
    FactorsSplit op (subOp op N hN) (quotOp op N hN) S (reduced (restrict S N))
      (reduced (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))) := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  have hst := fun i (hi : i < S.length) => step hS N hN hi
  have aR : ∀ i, Admissible (subOp op N hN) (tm (restrict S N) i) := fun i => by
    rw [tm_restrict]; exact admissible_comap (subtype_isOpHom hN) (a i)
  have aI : ∀ i, Admissible (quotOp op N hN)
      (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i) := fun i => by
    rw [tm_image]; exact admissible_map (mk'_isOpHom hN) (a i)
  have lR : (restrict S N).length = S.length := rfl
  have lI : (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)).length = S.length :=
    rfl
  generalize restrict S N = R at hst aR lR ⊢
  generalize image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) = I at hst aI lI ⊢
  have hle := fun i => tm_antitone S (Nat.le_succ i)
  refine ⟨reduced_isOpComposition aR fun i hi hne => ?_,
    reduced_isOpComposition aI fun i hi hne => ?_, ?_⟩
  · rcases hst i (lR ▸ hi) with h' | h'
    · exact absurd h'.1 hne
    · exact opSimpleFactor_of_iso (tm_antitone _ i.le_succ) (aR _) (hle i) (a _)
        (opFactorIso_symm h'.2.2) (h i (lR ▸ hi))
  · rcases hst i (lI ▸ hi) with h' | h'
    · exact opSimpleFactor_of_iso (tm_antitone _ i.le_succ) (aI _) (hle i) (a _)
        (opFactorIso_symm h'.2.2) (h i (lI ▸ hi))
    · exact absurd h'.1 hne
  · obtain ⟨e, he⟩ := exists_reduced_pos R
    obtain ⟨e', he'⟩ := exists_reduced_pos I
    classical
    let p : Fin S.length → Prop := fun i => tm R (i + 1) ≠ tm R i
    let f : {i : Fin R.length // tm R (i + 1) ≠ tm R i} ≃ {i // p i} :=
      (finCongr lR).subtypeEquiv fun i => Iff.rfl
    let f' : {i : Fin I.length // tm I (i + 1) ≠ tm I i} ≃ {i // ¬ p i} :=
      (finCongr lI).subtypeEquiv fun i => by
        change _ ↔ ¬ (tm R (i + 1) ≠ tm R i)
        rcases hst i (lI ▸ i.2) with h' | h'
        · exact iff_of_true h'.2.1 (not_not.2 h'.1)
        · exact iff_of_false (not_not.2 h'.1) (not_not.2 h'.2.1)
    let τ : Fin (reduced R).length ⊕ Fin (reduced I).length ≃ Fin S.length :=
      (Equiv.sumCongr (e.toEquiv.trans f) (e'.toEquiv.trans f')).trans (Equiv.sumCompl p)
    refine ⟨τ.symm, fun i => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · have hi : i = τ (.inl j) := (Equiv.symm_apply_eq τ).1 hj
      have hv : (i : ℕ) = ((e j).1 : ℕ) := congrArg Fin.val hi
      simp only [term_succ, term_castSucc]
      rw [(he j).1, (he j).2, hv]
      rcases hst _ ((e j).1.2.trans_eq lR) with h' | h'
      · exact absurd h'.1 (e j).2
      · exact h'.2.2
    · have hi : i = τ (.inr j) := (Equiv.symm_apply_eq τ).1 hj
      have hv : (i : ℕ) = ((e' j).1 : ℕ) := congrArg Fin.val hi
      simp only [term_succ, term_castSucc]
      rw [(he' j).1, (he' j).2, hv]
      rcases hst _ ((e' j).1.2.trans_eq lI) with h' | h'
      · exact h'.2.2
      · exact absurd h'.1 (e' j).2

/-- By the Jordan–Hölder theorem the matching does not depend on the series chosen. -/
theorem FactorsSplit.congr {A B : Type u} [Group A] [Group B] {opA : W → A →* A}
    {opB : W → B →* B} {S S' : Series G} {T T' : Series A} {Q Q' : Series B}
    (h : FactorsSplit op opA opB S T Q) (hS : OpEquivalent op op S' S)
    (hT : OpEquivalent opA opA T T') (hQ : OpEquivalent opB opB Q Q') :
    FactorsSplit op opA opB S' T' Q' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨α, hS⟩ := hS
  obtain ⟨β, hT⟩ := hT
  obtain ⟨γ, hQ⟩ := hQ
  refine ⟨(α.trans σ).trans (Equiv.sumCongr β γ), fun i => ?_⟩
  obtain ⟨h1, h2⟩ := h (α i)
  simp only [Equiv.trans_apply]
  rcases hx : σ (α i) with j | j
  · refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
    obtain rfl : β j = k := by simpa using hk
    exact opFactorIso_trans (hS i) (opFactorIso_trans (h1 j hx) (hT j))
  · refine ⟨fun k hk => by simp at hk, fun k hk => ?_⟩
    obtain rfl : γ j = k := by simpa using hk
    exact opFactorIso_trans (hS i) (opFactorIso_trans (h2 j hx) (hQ j))

/-- grp.series.operator-normal-subgroup-and-quotient.proof-cut-the-series-by-n -/
theorem cut_by_normal_subgroup (op : W → G →* G) (hG : ∃ S : Series G, IsOpComposition op S)
    (N : Subgroup G) [N.Normal] (hN : Admissible op N) :
    (∃ T : Series N, IsOpComposition (subOp op N hN) T) ∧
    (∃ Q : Series (G ⧸ N), IsOpComposition (quotOp op N hN) Q) ∧
    ∀ (S : Series G) (T : Series N) (Q : Series (G ⧸ N)), IsOpComposition op S →
      IsOpComposition (subOp op N hN) T → IsOpComposition (quotOp op N hN) Q →
      FactorsSplit op (subOp op N hN) (quotOp op N hN) S T Q ∧
      S.length = T.length + Q.length := by
  obtain ⟨S₀, h₀⟩ := hG
  obtain ⟨h1, h2, h3⟩ := induced h₀ N hN
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, fun S T Q hS hT hQ => ?_⟩
  have h := h3.congr (jordan_holder S S₀ hS h₀) (jordan_holder _ T h1 hT) (jordan_holder _ Q h2 hQ)
  refine ⟨h, ?_⟩
  obtain ⟨σ, _⟩ := h
  simpa using Fintype.card_congr σ

end Arche.Lessons.GroupSeries.OperatorNormalSubgroup
