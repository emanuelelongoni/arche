import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.Astra.LinearPslSimple1.Small
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement
noncomputable section
namespace Arche.Lessons.Astra.LinearPslSimple1.Derived
variable {F : Type*} [Field F]

private abbrev Q := QuaternionGroup 2
private abbrev K := ZMod 3
private abbrev S := SL(2,K)
private def q : Q → S
  | .a i => ![1, Matrix.SpecialLinearGroup.mk !![0,1;-1,0] (by decide),
      -1, Matrix.SpecialLinearGroup.mk !![0,-1;1,0] (by decide)] (i : Fin 4)
  | .xa i => ![Matrix.SpecialLinearGroup.mk !![1,1;1,-1] (by decide),
      Matrix.SpecialLinearGroup.mk !![-1,1;1,1] (by decide),
      Matrix.SpecialLinearGroup.mk !![-1,-1;-1,1] (by decide),
      Matrix.SpecialLinearGroup.mk !![1,-1;-1,-1] (by decide)] (i : Fin 4)

set_option maxHeartbeats 1200000 in
private def qt : Q →* S where
  toFun := q
  map_one' := by decide
  map_mul' := by decide


private lemma qinj : Function.Injective qt := by
  apply (injective_iff_map_eq_one qt).2
  change ∀ x, q x = 1 → x = 1
  decide


private def φ (e : K ≃+* F) : Q →* SL(2,F) := (mapEquiv (Fin 2) e).toMonoidHom.comp qt
private lemma minus (e : K ≃+* F) : φ e (.a 2) = -1 := by
  change mapEquiv (Fin 2) e (qt (.a 2)) = _
  rw [show qt (.a 2) = -1 by decide]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp [coe_mapEquiv_apply, Matrix.one_apply]

private lemma center (g : SL(2,F)) :
    g ∈ Subgroup.center SL(2,F) ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  simp only [Fintype.card_fin, sq_eq_one_iff]
  constructor
  · rintro ⟨a, h, ha⟩
    rcases h with rfl|rfl
    · left; apply Subtype.ext; simpa using ha.symm
    · right; apply Subtype.ext; rw [← ha, map_neg, map_one, coe_neg, coe_one]
  · rintro (rfl|rfl)
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [map_neg,map_one,coe_neg,coe_one]⟩

private lemma qderived (e : K ≃+* F) : ⁅(φ e).range,(φ e).range⁆ = Subgroup.center SL(2,F) := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← map_commutatorElement, center]
    have h : ∀ x y : Q, ⁅x,y⁆ = 1 ∨ ⁅x,y⁆ = .a 2 := by decide
    rcases h x y with he|he
    · exact Or.inl (by rw [he,map_one])
    · exact Or.inr (by rw [he,minus])
  · intro g hg
    rcases (center g).mp hg with rfl|rfl
    · exact Subgroup.one_mem _
    · rw [← minus e, ← show ⁅(.a 1 : Q),(.xa 0 : Q)⁆ = .a 2 by decide, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator ⟨_,rfl⟩ ⟨_,rfl⟩

private lemma cards [Fintype F] (h : Nat.card F = 3) :
    Nat.card (GL (Fin 2) F) = 48 ∧ Nat.card SL(2,F) = 24 := by
  rw [Nat.card_eq_fintype_card] at h
  rw [Matrix.card_GL_field, Matrix.card_SL_field, h]
  decide

private lemma dcard [Fintype F] (h : Nat.card F = 3) (e : K ≃+* F) :
    (commutator SL(2,F)).index = 3 ∧ Nat.card (commutator SL(2,F)) = 8 ∧
    Subgroup.center SL(2,F) ≤ commutator SL(2,F) := by
  have hle : Subgroup.center SL(2,F) ≤ commutator SL(2,F) := by
    rw [← qderived e]
    exact Subgroup.commutator_mono le_top le_top
  let π := QuotientGroup.mk' (Subgroup.center SL(2,F))
  have hs := QuotientGroup.mk'_surjective (Subgroup.center SL(2,F))
  have hi : (commutator SL(2,F)).index = 3 := by
    have hk : π.ker ≤ commutator SL(2,F) := by rwa [QuotientGroup.ker_mk']
    rw [← Subgroup.comap_map_eq_self hk, Subgroup.index_comap_of_surjective _ hs,
      map_commutator_of_surjective hs]
    have hh := (commutator PSL(2,F)).card_mul_index
    rw [(Small.threeCard h).1, (Small.threeCard h).2] at hh
    exact (show (commutator PSL(2,F)).index = 3 by omega)
  have hc := (commutator SL(2,F)).card_mul_index
  rw [hi,(cards h).2] at hc
  exact ⟨hi, by omega, hle⟩

private lemma inD (hi : (commutator SL(2,F)).index = 3) {x : SL(2,F)} (h : x^4 = 1) :
    x ∈ commutator SL(2,F) := by
  rw [Subgroup.index_eq_card] at hi
  let π := QuotientGroup.mk' (commutator SL(2,F))
  have h3 := pow_card_eq_one' (x := π x)
  rw [hi] at h3
  have h4 : (π x)^4 = 1 := by rw [← map_pow,h,map_one]
  rw [show 4 = 3+1 by rfl,pow_succ,h3,one_mul] at h4
  exact (QuotientGroup.eq_one_iff _).mp h4

private lemma isD [Fintype F] (h : Nat.card F = 3) (e : K ≃+* F) :
    (φ e).range = commutator SL(2,F) := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x,rfl⟩
    apply inD (dcard h e).1
    rw [← map_pow, show x^4 = 1 from (by decide : ∀ y : Q, y^4 = 1) x,map_one]
  · have inj : Function.Injective (φ e) := (mapEquiv (Fin 2) e).injective.comp qinj
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, (dcard h e).2.1, Nat.card_eq_fintype_card]
    decide


private lemma description [Fintype F] (h : Nat.card F = 3) (e : K ≃+* F) (x : SL(2,F)) :
    x ∈ commutator SL(2,F) ↔ x = 1 ∨ x = -1 ∨ x.val.trace = 0 := by
  constructor
  · rw [← isD h e]
    rintro ⟨a,rfl⟩
    have hh : ∀ b : Q, b = 1 ∨ b = .a 2 ∨ (q b).val.trace = 0 := by decide
    rcases hh a with rfl|rfl|ha
    · exact Or.inl (map_one _)
    · exact Or.inr (Or.inl (minus e))
    right; right
    change (mapEquiv (Fin 2) e (q a)).val.trace = 0
    simpa [Matrix.trace_fin_two, coe_mapEquiv_apply] using congrArg e ha
  · rintro (rfl|rfl|ht)
    · exact Subgroup.one_mem _
    · exact (dcard h e).2.2 ((center _).mpr (.inr rfl))
    have hd := x.property
    rw [det_fin_two] at hd
    rw [trace_fin_two] at ht
    have hh : x*x = -1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination x.val 0 0 * ht - hd
              | linear_combination x.val 0 1 * ht
              | linear_combination x.val 1 0 * ht
              | linear_combination x.val 1 1 * ht - hd
    apply inD (dcard h e).1
    rw [show 4 = 2*2 by rfl, pow_mul, sq x, hh]
    simp

private lemma gl_comm (h : (2:F) ≠ 0) :
    commutator (GL (Fin 2) F) = (toGL : SL(2,F) →* GL (Fin 2) F).range := by
  apply le_antisymm
  · rw [range_toGL_eq_ker_det]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]
  apply le_of_eq
  symm
  apply Shared.generate
  intro i j hij c
  let d : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1,0;0,1]
    (by simp [Matrix.det_fin_two])
  let t (z : F) := toGL (Matrix.SpecialLinearGroup.transvection hij z)
  change t c ∈ commutator _
  have ht : ⁅d,t (-c/2)⁆ = t c := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change (!![-1,0;0,1] : Matrix (Fin 2) (Fin 2) F) * (Matrix.SpecialLinearGroup.transvection hij (-c/2)).val =
      (Matrix.SpecialLinearGroup.transvection hij c).val * (Matrix.SpecialLinearGroup.transvection hij (-c/2)).val *
        !![-1,0;0,1]
    ext k l
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      fin_cases k <;> fin_cases l <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
        simp [transvection_coe]
      field_simp
      ring
  rw [← ht]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

open Arche.Lessons.CertFour.LinIwasawa.SmallFields in
theorem two (h : Nat.card F = 2) :
    Nat.card (commutator SL(2,F)) = 3 ∧
    Nat.card (GL (Fin 2) F) = 6 ∧ Nat.card (commutator (GL (Fin 2) F)) = 3 ∧
    Subgroup.derivedSeries (GL (Fin 2) F) 2 = ⊥ := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  obtain ⟨_,_,_,ht,hq⟩ := Arche.Lessons.CertFour.LinIwasawa.SmallFields.two h
  let t := MulEquiv.ofBijective _ ht
  let π := MulEquiv.ofBijective _ hq
  have hc := (Small.card_comm π).trans (Small.twoCard h).2
  have hg := (Small.card_comm t).symm.trans hc
  refine ⟨hc,(Nat.card_congr (t.symm.trans π).toEquiv).trans (Small.twoCard h).1,hg,?_⟩
  change ⁅commutator (GL (Fin 2) F),commutator (GL (Fin 2) F)⁆ = ⊥
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have := isCyclic_of_prime_card hg
  rw [← Subgroup.map_subtype_commutator, (commutator_eq_bot_iff (commutator (GL (Fin 2) F))).mpr (by infer_instance), Subgroup.map_bot]


private lemma six [Fintype F] (h : Nat.card F = 3) (e : K ≃+* F) (h2 : (2:F) ≠ 0)
    (hz : Nat.card (Subgroup.center SL(2,F)) = 2) :
    {x : SL(2,F) | x.val.trace = 0}.ncard = 6 := by
  have hd := (dcard h e).2
  have he : {x : SL(2,F) | x.val.trace = 0} =
      (commutator SL(2,F) : Set SL(2,F)) \ (Subgroup.center SL(2,F) : Set SL(2,F)) := by
    ext x
    change x.val.trace = 0 ↔ x ∈ commutator SL(2,F) ∧ x ∉ Subgroup.center SL(2,F)
    rw [description h e, center]
    constructor
    · intro ht
      refine ⟨Or.inr (Or.inr ht), ?_⟩
      rintro (rfl|rfl) <;> simp [h2] at ht
    · tauto
  rw [he, Set.ncard_sdiff hd.2]
  change Nat.card (commutator SL(2,F)) - Nat.card (Subgroup.center SL(2,F)) = 6
  rw [hd.1,hz]

open Subgroup in
theorem three (h : Nat.card F = 3) :
    Nat.card (GL (Fin 2) F) = 48 ∧ Nat.card SL(2,F) = 24 ∧
    Nat.card (commutator SL(2,F)) = 8 ∧
    Subgroup.center SL(2,F) ≤ commutator SL(2,F) ∧
    Nonempty (QuaternionGroup 2 ≃* commutator SL(2,F)) ∧
    (∀ x : SL(2,F), x ∈ commutator SL(2,F) ↔ x = 1 ∨ x = -1 ∨ x.val.trace = 0) ∧
    {x : SL(2,F) | x.val.trace = 0}.ncard = 6 ∧
    (∀ x : SL(2,F), x ∈ Subgroup.center SL(2,F) ↔ x = 1 ∨ x = -1) ∧
    Subgroup.derivedSeries (GL (Fin 2) F) 1 = (toGL : SL(2,F) →* GL (Fin 2) F).range ∧
    Subgroup.derivedSeries (GL (Fin 2) F) 2 = (commutator SL(2,F)).map toGL ∧
    Subgroup.derivedSeries (GL (Fin 2) F) 3 = (Subgroup.center SL(2,F)).map toGL ∧
    Subgroup.derivedSeries (GL (Fin 2) F) 4 = ⊥ ∧
    Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 1) = 24 ∧
    Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 2) = 8 ∧
    Nat.card (Subgroup.derivedSeries (GL (Fin 2) F) 3) = 2 := by
  classical
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let := Fintype.ofFinite F
  let e := ZMod.ringEquivOfPrime F (by decide : Nat.Prime 3)
    (Nat.card_eq_fintype_card.symm.trans h)
  have h2 := e.injective.ne (by decide : (2 : K) ≠ 0)
  rw [map_ofNat,map_zero] at h2
  have hz := (Subgroup.center SL(2,F)).card_eq_card_quotient_mul_card_subgroup
  rw [(cards h).2, (Small.threeCard h).1] at hz
  have hz2 : Nat.card (Subgroup.center SL(2,F)) = 2 := by omega
  have hq : Nonempty (QuaternionGroup 2 ≃* commutator SL(2,F)) := by
    rw [← isD h e]
    exact ⟨MonoidHom.ofInjective (f := φ e) ((mapEquiv (Fin 2) e).injective.comp qinj)⟩
  have hs : Subgroup.derivedSeries (GL (Fin 2) F) 1 = (toGL : SL(2,F) →* GL (Fin 2) F).range :=
    gl_comm h2
  have hq2 : Subgroup.derivedSeries (GL (Fin 2) F) 2 = (commutator SL(2,F)).map toGL := by
    rw [Subgroup.derivedSeries_succ, hs, MonoidHom.range_eq_map, ← Subgroup.map_commutator]
    rfl
  have hq3 : Subgroup.derivedSeries (GL (Fin 2) F) 3 = (Subgroup.center SL(2,F)).map toGL := by
    rw [Subgroup.derivedSeries_succ, hq2, ← Subgroup.map_commutator, ← isD h e, qderived]
  refine ⟨(cards h).1,(cards h).2,(dcard h e).2.1,(dcard h e).2.2,hq,
      description h e,six h e h2 hz2,Arche.Lessons.Astra.LinearPslSimple1.Derived.center,hs,hq2,hq3,?_,?_,?_,?_⟩
  · rw [Subgroup.derivedSeries_succ, hq3, ← Subgroup.map_commutator,
      ← Subgroup.map_subtype_commutator,
      (commutator_eq_bot_iff (Subgroup.center SL(2,F))).mpr (by infer_instance), Subgroup.map_bot,Subgroup.map_bot]
  · rw [hs,MonoidHom.range_eq_map,Subgroup.card_map_of_injective toGL_injective,card_top,(cards h).2]
  · rw [hq2,Subgroup.card_map_of_injective toGL_injective,(dcard h e).2.1]
  · rw [hq3,Subgroup.card_map_of_injective toGL_injective,hz2]

end Arche.Lessons.Astra.LinearPslSimple1.Derived
