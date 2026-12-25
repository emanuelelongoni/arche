import Arche.Lessons.GroupSeries.OperatorNormalSubgroup

/-!
A fixed operator composition series induces operator composition series of a normal admissible
subgroup and of the quotient, and each index contributes its factor to exactly one of the two.
-/

namespace Arche.Lessons.GroupSeries.OperatorSeriesCutByIndex

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.OperatorIsomorphisms Arche.Lessons.GroupSeries.OperatorJordanHolder
open Arche.Lessons.GroupSeries.OperatorNormalSubgroup (reduced_isOpComposition)

universe u w

variable {W : Type w} {G : Type u} [Group G] {op : W → G →* G}

/-- The image `BN / N` of a subgroup `B` in `G / N`. -/
abbrev proj (N : Subgroup G) [N.Normal] (B : Subgroup G) : Subgroup (G ⧸ N) :=
  B.map (QuotientGroup.mk' N)

/-- The series of the subgroups `N ∩ Gᵢ` of `N`. -/
abbrev inner (S : Series G) (N : Subgroup G) : Series N := restrict S N

/-- The series of the subgroups `GᵢN / N` of `G / N`. -/
abbrev outer (S : Series G) (N : Subgroup G) [N.Normal] : Series (G ⧸ N) :=
  image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

section Steps

variable {S : Series G} (hS : IsOpComposition op S) (N : Subgroup G) [hNn : N.Normal]
  (hN : Admissible op N) {i : ℕ} (hi : i < S.length)
include hS hN hi

/-- The `Aᵢ = N ∩ Gᵢ`: either `Aᵢ = Aᵢ₊₁`, or `AᵢGᵢ₊₁ = Gᵢ` and `Aᵢ/Aᵢ₊₁ ≅ Gᵢ/Gᵢ₊₁`, by the second
isomorphism theorem. -/
theorem inner_step : tm S i ⊓ N = tm S (i + 1) ⊓ N ∨ (tm S (i + 1) ⊔ tm S i ⊓ N = tm S i ∧
    OpFactorIso op (subOp op N hN) (tm S i) (tm S (i + 1)) ((tm S i).subgroupOf N)
      ((tm S (i + 1)).subgroupOf N)) := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  have hs := h i hi
  have hle := tm_antitone S i.le_succ
  have nA : ((tm S i ⊓ N).subgroupOf (tm S i)).Normal := normalIn_iff.2 fun g hg k hk _ =>
    ⟨(tm S i).mul_mem ((tm S i).mul_mem hg hk.1) ((tm S i).inv_mem hg), hNn.conj_mem k hk.2 g⟩
  rcases le_or_sup_eq hs (a (i + 1)) inf_le_left nA (admissible_inf (a i) hN) with hA | hA
  · exact .inl (le_antisymm (le_inf hA inf_le_right) (inf_le_inf_right _ hle))
  · refine .inr ⟨hA, opFactorIso_symm (opFactorIso_of_hom hs.1
      (admissible_comap (subtype_isOpHom hN) (a i)) (a i) (a (i + 1))
      (N.subtype.subgroupComap (tm S i)) (fun _ _ => rfl) ?_ fun x => Iff.rfl)⟩
    rintro ⟨y, hy⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := (mem_sup_of_normal hs.1 hle inf_le_left).1 (hA.ge hy)
    refine ⟨⟨⟨l, hl.2⟩, hl.1⟩, Subgroup.mem_subgroupOf.2 ?_⟩
    have := normalIn_iff.1 hs.1 l⁻¹ (inv_mem hl.1) k⁻¹ (inv_mem hk) (inv_mem (hle hk))
    change (k * l)⁻¹ * l ∈ tm S (i + 1)
    simpa [mul_assoc] using this

/-- The `Bᵢ = GᵢN`: the kernel `Gᵢ ∩ Gᵢ₊₁N` of `ψ : Gᵢ → Bᵢ/Bᵢ₊₁` is `Gᵢ` or `Gᵢ₊₁`. In the first case
`Bᵢ = Bᵢ₊₁`, in the second `Gᵢ/Gᵢ₊₁ ≅ Bᵢ/Bᵢ₊₁`, by the first isomorphism theorem. -/
theorem outer_step : tm S i ⊔ N = tm S (i + 1) ⊔ N ∨
    OpFactorIso op (quotOp op N hN) (tm S i) (tm S (i + 1)) (proj N (tm S i))
      (proj N (tm S (i + 1))) := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  have hs := h i hi
  have hle := tm_antitone S i.le_succ
  have hn := isSubnormal_iff.1 (image_isSubnormal hS.1.1 (QuotientGroup.mk'_surjective N)) i hi
  rw [tm_image, tm_image] at hn
  have hker : ∀ x, x ∈ tm S (i + 1) ⊔ N ↔ QuotientGroup.mk' N x ∈ proj N (tm S (i + 1)) :=
    fun x => by rw [← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have nK : ((tm S i ⊓ (tm S (i + 1) ⊔ N)).subgroupOf (tm S i)).Normal :=
    normalIn_iff.2 fun g hg k hk _ => by
      refine ⟨(tm S i).mul_mem ((tm S i).mul_mem hg hk.1) ((tm S i).inv_mem hg), ?_⟩
      refine (hker _).2 ?_
      rw [map_mul, map_mul, map_inv]
      exact normalIn_iff.1 hn _ ⟨g, hg, rfl⟩ _ ((hker k).1 hk.2) ⟨k, hk.1, rfl⟩
  rcases hs.2.2 _ (le_inf hle le_sup_left) inf_le_left nK
    (admissible_inf (a i) (admissible_sup (a (i + 1)) hN)) with hK | hK
  · refine .inr (opFactorIso_of_hom hn (a i) (admissible_map (mk'_isOpHom hN) (a i))
      (admissible_map (mk'_isOpHom hN) (a (i + 1))) ((QuotientGroup.mk' N).subgroupMap (tm S i))
      (fun _ _ => rfl) (fun y => ?_) fun x => ?_)
    · obtain ⟨x, rfl⟩ := (QuotientGroup.mk' N).subgroupMap_surjective (tm S i) y
      exact ⟨x, by rw [inv_mul_cancel]; exact one_mem _⟩
    · refine Iff.trans ?_ (hker x)
      exact ⟨fun hx => Subgroup.mem_sup_left hx, fun hx => hK.le ⟨x.2, hx⟩⟩
  · exact .inl (le_antisymm (sup_le (inf_eq_left.1 hK) le_sup_right) (sup_le_sup_right hle N))

/-- Exactly one side is non-trivial; that the two steps are not both trivial is Dedekind's law. -/
theorem exactly_one : (tm S i ⊓ N ≠ tm S (i + 1) ⊓ N ∧ tm S i ⊔ N = tm S (i + 1) ⊔ N) ∨
    (tm S i ⊓ N = tm S (i + 1) ⊓ N ∧ tm S i ⊔ N ≠ tm S (i + 1) ⊔ N) := by
  have hs := (isOpComposition_iff.1 hS).2 i hi
  by_cases hA : tm S i ⊓ N = tm S (i + 1) ⊓ N
  · refine .inr ⟨hA, fun hB => hs.2.1.not_ge fun x hx => ?_⟩
    obtain ⟨g, hg, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      (hB.le (Subgroup.mem_sup_left hx))
    have hn' : n ∈ tm S i ⊓ N := ⟨by
      simpa using (tm S i).mul_mem ((tm S i).inv_mem (hs.2.1.le hg)) hx, hn⟩
    exact mul_mem hg (hA.le hn').1
  · refine .inl ⟨hA, ?_⟩
    have h := ((inner_step hS N hN hi).resolve_left hA).1
    exact le_antisymm (sup_le (h.ge.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right hs.2.1.le N)

end Steps

/-- grp.series.operator-composition-series-induced-by-normal-subgroup.proof-intersect-and-project

The bijection `σ` sends an index of `S` to the step that it induces after the deletion of repeated
terms: a step of the series of `N` (left) or of `G / N` (right). -/
theorem induced_by_index (op : W → G →* G) (S : Series G) (hS : IsOpComposition op S)
    (N : Subgroup G) [N.Normal] (hN : Admissible op N) :
    IsOpComposition (subOp op N hN) (reduced (inner S N)) ∧
    IsOpComposition (quotOp op N hN) (reduced (outer S N)) ∧
    (∃ σ : Fin S.length ≃ Fin (reduced (inner S N)).length ⊕ Fin (reduced (outer S N)).length, ∀ i,
      (∀ j, σ i = .inl j →
        (reduced (inner S N)).term j.castSucc = (S.term i.castSucc).subgroupOf N ∧
        (reduced (inner S N)).term j.succ = (S.term i.succ).subgroupOf N ∧
        proj N (S.term i.castSucc) = proj N (S.term i.succ) ∧
        OpFactorIso op (subOp op N hN) (S.term i.castSucc) (S.term i.succ)
          ((reduced (inner S N)).term j.castSucc) ((reduced (inner S N)).term j.succ)) ∧
      ∀ j, σ i = .inr j →
        (reduced (outer S N)).term j.castSucc = proj N (S.term i.castSucc) ∧
        (reduced (outer S N)).term j.succ = proj N (S.term i.succ) ∧
        (S.term i.castSucc).subgroupOf N = (S.term i.succ).subgroupOf N ∧
        OpFactorIso op (quotOp op N hN) (S.term i.castSucc) (S.term i.succ)
          ((reduced (outer S N)).term j.castSucc) ((reduced (outer S N)).term j.succ)) ∧
    (reduced (inner S N)).length + (reduced (outer S N)).length = S.length := by
  obtain ⟨a, h⟩ := isOpComposition_iff.1 hS
  have hle := fun i => tm_antitone S (Nat.le_succ i)
  have eA : ∀ i j, (tm (inner S N) i = tm (inner S N) j ↔ tm S i ⊓ N = tm S j ⊓ N) := fun i j => by
    rw [tm_restrict, tm_restrict, Subgroup.subgroupOf_inj]
  have eB : ∀ i j, (tm (outer S N) i = tm (outer S N) j ↔ tm S i ⊔ N = tm S j ⊔ N) := fun i j => by
    rw [tm_image, tm_image, Subgroup.map_eq_map_iff, QuotientGroup.ker_mk']
  have aA : ∀ i, Admissible (subOp op N hN) (tm (inner S N) i) := fun i => by
    rw [tm_restrict]; exact admissible_comap (subtype_isOpHom hN) (a i)
  have aB : ∀ i, Admissible (quotOp op N hN) (tm (outer S N) i) := fun i => by
    rw [tm_image]; exact admissible_map (mk'_isOpHom hN) (a i)
  have isoA : ∀ i < S.length, tm (inner S N) (i + 1) ≠ tm (inner S N) i →
      OpFactorIso op (subOp op N hN) (tm S i) (tm S (i + 1)) (tm (inner S N) i)
        (tm (inner S N) (i + 1)) := fun i hi hne => by
    have := ((inner_step hS N hN hi).resolve_left fun e => hne ((eA _ _).2 e.symm)).2
    rwa [← tm_restrict, ← tm_restrict] at this
  have isoB : ∀ i < S.length, tm (outer S N) (i + 1) ≠ tm (outer S N) i →
      OpFactorIso op (quotOp op N hN) (tm S i) (tm S (i + 1)) (tm (outer S N) i)
        (tm (outer S N) (i + 1)) := fun i hi hne => by
    have := (outer_step hS N hN hi).resolve_left fun e => hne ((eB _ _).2 e.symm)
    rw [tm_image, tm_image]
    exact this
  have hone : ∀ i < S.length, (tm (outer S N) (i + 1) ≠ tm (outer S N) i ↔
      ¬ tm (inner S N) (i + 1) ≠ tm (inner S N) i) := fun i hi => by
    rw [ne_eq, ne_eq, eA, eB, eq_comm, eq_comm (a := tm S (i + 1) ⊓ N)]
    rcases exactly_one hS N hN hi with h' | h'
    · exact iff_of_false (not_not.2 h'.2) (not_not.2 h'.1)
    · exact iff_of_true h'.2 (not_not.2 h'.1)
  have hR : IsOpComposition (subOp op N hN) (reduced (inner S N)) :=
    reduced_isOpComposition aA fun i hi hne => opSimpleFactor_of_iso (tm_antitone _ i.le_succ)
      (aA _) (hle i) (a _) (opFactorIso_symm (isoA i hi hne)) (h i hi)
  have hI : IsOpComposition (quotOp op N hN) (reduced (outer S N)) :=
    reduced_isOpComposition aB fun i hi hne => opSimpleFactor_of_iso (tm_antitone _ i.le_succ)
      (aB _) (hle i) (a _) (opFactorIso_symm (isoB i hi hne)) (h i hi)
  obtain ⟨e, he⟩ := exists_reduced_pos (inner S N)
  obtain ⟨e', he'⟩ := exists_reduced_pos (outer S N)
  classical
  let p : Fin S.length → Prop := fun i => tm (inner S N) (i + 1) ≠ tm (inner S N) i
  let f' : {i : Fin S.length // tm (outer S N) (i + 1) ≠ tm (outer S N) i} ≃ {i // ¬ p i} :=
    Equiv.subtypeEquivRight fun i => hone i i.2
  let τ : Fin (reduced (inner S N)).length ⊕ Fin (reduced (outer S N)).length ≃ Fin S.length :=
    (Equiv.sumCongr e.toEquiv (e'.toEquiv.trans f')).trans (Equiv.sumCompl p)
  refine ⟨hR, hI, ⟨τ.symm, fun i => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩, ?_⟩
  · have hv : (i : ℕ) = ((e j).1 : ℕ) := congrArg Fin.val ((Equiv.symm_apply_eq τ).1 hj)
    have hne := (e j).2
    rw [← hv] at hne
    simp only [term_succ, term_castSucc]
    rw [(he j).1, (he j).2, ← hv]
    refine ⟨tm_restrict S N _, tm_restrict S N _, ?_, isoA i i.2 hne⟩
    have := not_not.1 (mt (hone i i.2).1 (not_not.2 hne))
    rw [tm_image, tm_image] at this
    exact this.symm
  · have hv : (i : ℕ) = ((e' j).1 : ℕ) := congrArg Fin.val ((Equiv.symm_apply_eq τ).1 hj)
    have hne := (e' j).2
    rw [← hv] at hne
    simp only [term_succ, term_castSucc]
    rw [(he' j).1, (he' j).2, ← hv]
    refine ⟨tm_image S _ _ _, tm_image S _ _ _, ?_, isoB i i.2 hne⟩
    have := not_not.1 ((hone i i.2).1 hne)
    rw [tm_restrict, tm_restrict] at this
    exact this.symm
  · simpa using Fintype.card_congr τ

end Arche.Lessons.GroupSeries.OperatorSeriesCutByIndex
