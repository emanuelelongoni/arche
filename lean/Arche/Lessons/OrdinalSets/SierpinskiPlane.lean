import Mathlib

namespace Arche.Lessons.OrdinalSets.SierpinskiPlane

open Set Cardinal Ordinal

private abbrev W := (ω₁ : Ordinal.{0}).ToType

private lemma sizeW : #W = ℵ₁ := by simp [W]

private lemma small (i : W) : (Iio i).Countable := by
  have h := mk_Iio_lt i (by rw [sizeW, ord_aleph, type_toType])
  rw [sizeW, lt_aleph_one_iff, mk_le_aleph0_iff] at h
  exact countable_coe_iff.mp h

private lemma large : Uncountable W :=
  aleph0_lt_mk_iff.mp (by rw [sizeW]; exact aleph0_lt_aleph_one)

private lemma pick {X : Type} [Uncountable X] : Nonempty (W ↪ X) :=
  (le_def _ _).mp (by rw [sizeW, aleph_one_le_iff, aleph0_lt_mk_iff]; infer_instance)

private lemma ch :
    (∀ S : Set ℝ, ¬ S.Countable → #S = #ℝ) ↔ #ℝ = ℵ₁ := by
  constructor
  · intro h
    obtain ⟨e⟩ := pick (X := ℝ)
    have he := mk_range_eq e e.injective
    rw [sizeW] at he
    exact (h _ (fun hc => aleph0_lt_aleph_one.not_ge
      (he ▸ mk_le_aleph0_iff.mpr hc.to_subtype : ℵ₁ ≤ ℵ₀))).symm.trans he
  · intro h S hs
    apply le_antisymm (mk_set_le _)
    rw [h, aleph_one_le_iff, ← not_le, mk_le_aleph0_iff, countable_coe_iff]
    exact hs

private lemma bound {X I : Type} (s : I → Set X) (hi : #I ≤ ℵ₁)
    (hs : ∀ i, (s i).Countable) : #(⋃ i, s i) ≤ ℵ₁ := by
  apply (mk_iUnion_le s).trans
  exact (mul_le_mul' hi (ciSup_le' fun i =>
    (mk_le_aleph0_iff.mpr (hs i).to_subtype).trans aleph0_lt_aleph_one.le)).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le)

/-- logic.sets.sierpinski-plane.proof -/
theorem plane : (∀ S : Set ℝ, ¬ S.Countable → #S = #ℝ) ↔
    ∃ A B : Set (ℝ × ℝ), A ∪ B = Set.univ ∧
      (∀ x, {y | (x,y) ∈ A}.Countable) ∧ (∀ y, {x | (x,y) ∈ B}.Countable) := by
  rw [ch]
  constructor
  · intro h
    obtain ⟨e⟩ := Cardinal.eq.mp (h.trans sizeW.symm)
    refine ⟨{p | e p.2 ≤ e p.1}, {p | e p.1 < e p.2}, ?_, ?_, ?_⟩
    · exact eq_univ_of_forall fun (p : ℝ × ℝ) => le_or_gt (e p.2) (e p.1)
    · intro x
      apply ((small (e x)).insert (e x) |>.preimage e.injective).mono
      intro y hy
      exact (lt_or_eq_of_le (show e y ≤ e x from hy)).symm
    · exact fun y => (small (e y)).preimage e.injective
  · rintro ⟨A,B,cover,vert,horiz⟩
    obtain ⟨u⟩ := pick (X := ℝ)
    let s (i : W) := {y | (u i,y) ∈ A}
    have hy := bound s sizeW.le fun i => vert (u i)
    have allY : (⋃ i, s i) = Set.univ := by
      apply eq_univ_of_forall
      intro y
      by_contra hn
      have sub : range u ⊆ {x | (x,y) ∈ B} := by
        rintro _ ⟨i,rfl⟩
        have h : (u i,y) ∈ A ∪ B := by rw [cover]; trivial
        exact Or.resolve_left h fun ha => hn (mem_iUnion.mpr ⟨i, ha⟩)
      have hc := mk_le_aleph0_iff.mpr ((horiz y).mono sub).to_subtype
      rw [mk_range_eq u u.injective, sizeW] at hc
      exact aleph0_lt_aleph_one.not_ge hc
    rw [allY, mk_univ] at hy
    exact le_antisymm hy (mk_real.symm ▸ aleph_one_le_continuum)

end Arche.Lessons.OrdinalSets.SierpinskiPlane
