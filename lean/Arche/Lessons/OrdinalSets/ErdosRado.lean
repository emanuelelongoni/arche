import Mathlib

namespace Arche.Lessons.OrdinalSets.ErdosRado

open Set Cardinal Ordinal

private abbrev W := (ω₁ : Ordinal.{0}).ToType

private lemma sizeW : #W = ℵ₁ := by simp [W]

private lemma small (i : W) : (Iio i).Countable := by
  have h := mk_Iio_lt i (by rw [sizeW, ord_aleph, type_toType])
  rw [sizeW, lt_aleph_one_iff, mk_le_aleph0_iff] at h
  exact countable_coe_iff.mp h

private lemma large : Uncountable W :=
  aleph0_lt_mk_iff.mp (by rw [sizeW]; exact aleph0_lt_aleph_one)


private lemma recursion {X : Type}
    (P : ∀ i : W, (Iio i → X) → X → Prop)
    (step : ∀ i f, ∃ x, P i f x) :
    ∃ a : W → X, ∀ i, P i (fun j => a j) (a i) := by
  classical
  let F (i : W) (f : ∀ j : W, j < i → X) :=
    (step i (fun j => f j j.property)).choose
  refine ⟨wellFounded_lt.fix (C := fun _ : W => X) F, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  exact (step i _).choose_spec

variable {X K : Type} [Countable K] (c : X → X → K)

private def Copies (S T : Set X) :=
  ∀ C ⊆ S, C.Countable → ∀ x : X, x ∉ C →
    ∃ a ∈ T, a ∉ C ∧ ∀ z ∈ C, c a z = c x z

private lemma extendStage (S : Set X) (hs : #S ≤ 𝔠) :
    ∃ T : Set X, #T ≤ 𝔠 ∧ S ⊆ T ∧ Copies c S T := by
  classical
  let Code := ℕ → Option (S × K)
  have hc : #Code ≤ 𝔠 := by
    have h := aleph0_le_continuum.{0}
    have hp : #(S × K) ≤ 𝔠 := by
      simp only [mk_prod, Cardinal.lift_id]
      exact (mul_le_mul' hs ((mk_le_aleph0_iff.mpr (inferInstance : Countable K)).trans h)).trans_eq
        (mul_eq_self h)
    simp only [Code, mk_arrow, Cardinal.lift_id, mk_nat, mk_option]
    exact (power_le_power_right ((add_le_add hp (one_le_aleph0.trans h)).trans_eq
      (add_eq_left h le_rfl))).trans_eq continuum_power_aleph0
  let Fits (d : Code) (x : X) := ∀ p : S × K, some p ∈ range d →
    x ≠ p.1.val ∧ c x p.1 = p.2
  let D := {d : Code // ∃ x, Fits d x}
  let rep : D → X := fun d => d.property.choose
  refine ⟨S ∪ range rep, ?_, subset_union_left, ?_⟩
  · have hr : #(range rep) ≤ 𝔠 := mk_range_le.trans ((mk_set_le {d | ∃ x, Fits d x}).trans hc)
    exact (mk_union_le _ _).trans ((add_le_add hs hr).trans_eq
      (add_eq_left aleph0_le_continuum le_rfl))
  intro C sub hC x hx
  let graph (z : C) : Option (S × K) := some (⟨z, sub z.property⟩, c x z)
  have := hC.to_subtype
  obtain ⟨d,hd⟩ := ((countable_range graph).insert none).exists_eq_range
    (insert_nonempty _ _)
  have fit : Fits d x := by
    intro p hp
    rw [← hd] at hp
    rcases hp with he | ⟨z,hz⟩
    · cases he
    · cases Option.some.inj hz
      exact ⟨fun he => hx (he.symm ▸ z.property), rfl⟩
  let b : D := ⟨d,x,fit⟩
  have good (z : C) : rep b ≠ z ∧ c (rep b) z = c x z := by
    apply b.property.choose_spec (⟨z, sub z.property⟩, c x z)
    change graph z ∈ range d
    rw [← hd]
    exact Or.inr (mem_range_self z)
  exact ⟨rep b, Or.inr (mem_range_self b), fun hz => (good ⟨_,hz⟩).1 rfl,
    fun z hz => (good ⟨z,hz⟩).2⟩

private lemma unionBound {I : Type} (s : I → Set X) (hi : #I ≤ 𝔠)
    (hs : ∀ i, #(s i) ≤ 𝔠) : #(⋃ i, s i) ≤ 𝔠 :=
  (mk_iUnion_le s).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq
    (mul_eq_self aleph0_le_continuum))

-- Store the successor stages. Their union before i is precisely the input at i.
private lemma closureStage : ∃ A : Set X, #A ≤ 𝔠 ∧ Copies c A A := by
  let Stage := {T : Set X // #T ≤ 𝔠}
  let prev (i : W) (f : Iio i → Stage) := ⋃ j, (f j).val
  obtain ⟨s,hs⟩ := recursion (X := Stage)
    (fun i f t => prev i f ⊆ t.val ∧ Copies c (prev i f) t.val) (by
      intro i f
      have hi := (mk_le_aleph0_iff.mpr (small i).to_subtype).trans aleph0_le_continuum
      obtain ⟨t,ht,rest⟩ := extendStage c (prev i f)
        (unionBound _ hi fun j => (f j).property)
      exact ⟨⟨t,ht⟩,rest⟩)
  refine ⟨⋃ i, (s i).val, unionBound _ (sizeW.le.trans aleph_one_le_continuum)
    (fun i => (s i).property), ?_⟩
  intro C sub hC x hx
  have := hC.to_subtype
  choose k hk using fun z : C => mem_iUnion.mp (sub z.property)
  have hb := countable_iUnion fun z : C => (small (k z)).insert (k z)
  obtain ⟨i,hi⟩ := Set.nonempty_compl.mpr (fun he =>
    (not_countable_iff.mpr large) (countable_univ_iff.mp (he ▸ hb)))
  have inside : C ⊆ prev i (fun j => s j) := by
    intro z hz
    let a : C := ⟨z,hz⟩
    have lt : k a < i := by
      by_contra! h
      exact hi (mem_iUnion.mpr ⟨a,(lt_or_eq_of_le h).symm⟩)
    exact mem_iUnion.mpr ⟨⟨k a,lt⟩,hk a⟩
  obtain ⟨a,ha,rest⟩ := (hs i).2 C inside hC x hx
  exact ⟨a,mem_iUnion.mpr ⟨i,ha⟩,rest⟩

/-- logic.sets.erdos-rado.proof. Diagonal values of the symmetric colouring are unused. -/
theorem erdosRado (hX : #ℝ < #X) (sym : ∀ x y, c x y = c y x) :
    ∃ Y : Set X, ¬ Y.Countable ∧ ∃ b, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c x y = b := by
  obtain ⟨A,hA,copy⟩ := closureStage c
  rw [mk_real] at hX
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr (show A ≠ Set.univ by
    intro he
    rw [he,mk_univ] at hA
    exact hX.not_ge hA)
  obtain ⟨a,ha⟩ := recursion (X := A)
    (fun _ f t => ∀ j, t ≠ f j ∧ c t (f j) = c x (f j)) (by
      intro i f
      have := (small i).to_subtype
      let g := fun j => (f j).val
      have sub : range g ⊆ A := range_subset_iff.mpr fun j => (f j).property
      obtain ⟨t,ht,hn,he⟩ := copy _ sub (countable_range g) x (fun h => hx (sub h))
      exact ⟨⟨t,ht⟩,fun j => ⟨fun h => hn ⟨j,congrArg Subtype.val h.symm⟩,
        he _ (mem_range_self j)⟩⟩)
  let v := fun i => (a i).val
  have pair (i j : W) (h : j < i) : v i ≠ v j ∧ c (v i) (v j) = c x (v j) :=
    ⟨fun he => (ha i ⟨j,h⟩).1 (Subtype.ext he), (ha i ⟨j,h⟩).2⟩
  have inj : Function.Injective v := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => (pair i j h).1 he)
      (le_of_not_gt fun h => (pair j i h).1 he.symm)
  have := large
  obtain ⟨b,hb⟩ := exists_uncountable_fiber (fun i => c x (v i))
    ((mk_le_aleph0_iff.mpr (inferInstance : Countable K)).trans_lt (aleph0_lt_mk_iff.mpr large))
  refine ⟨v '' ((fun i => c x (v i)) ⁻¹' {b}), fun h =>
    (not_countable_iff.mpr hb) (countable_of_injective_of_countable_image
      inj.injOn h).to_subtype, b, ?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hn
  rcases lt_or_gt_of_ne (show i ≠ j from fun he => hn (congrArg v he)) with l | g
  · exact (sym _ _).trans ((pair j i l).2.trans hi)
  · exact (pair i j g).2.trans hj

end Arche.Lessons.OrdinalSets.ErdosRado
