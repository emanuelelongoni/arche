import Arche.Lessons.Astra.ClaimsRotations1.Distance

namespace Arche.Lessons.Astra.ClaimsRotations1.Four

open Matrix Real Third Distance
open Arche.Lessons.Linear.PolesOfRotationGroup
open Arche.Lessons.Linear.RotationGroupsOfSolids

noncomputable section

def pin : V := fun _ => (√3)⁻¹

lemma pinUnit : pin ⬝ᵥ pin = 1 := by
  simp [pin,dotProduct,Fin.sum_univ_three]
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma cube : pin ⬝ᵥ act d₁ pin = -1/3 := by
  norm_num [pin,act,d₁,mulVec,dotProduct,Fin.sum_univ_three]
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma golden : pin ⬝ᵥ act turn pin = √5/3 := by
  norm_num [pin,act,turn,mulVec,dotProduct,Fin.sum_univ_three,goldenRatio]
  field_simp
  linear_combination -2 * √5 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

lemma candidates (x : ℝ) (hx : Allowed x) :
    ∃ (q : V) (hq : q ⬝ᵥ q = 1), third q hq ∈ Rot ico ∧ pin ⬝ᵥ q = x := by
  have fin : Finite (Rot ico) := Nat.finite_of_card_ne_zero (by rw [catalogue.2.2.1]; decide)
  have hc : cyc ∈ Rot ico := onI (by simp [gens])
  have fixed : act cyc pin = pin := by
    funext i
    fin_cases i <;> norm_num [act,cyc,pin,mulVec,dotProduct,Fin.sum_univ_three]
  have pos := orderThree pinUnit hc fixed cycOrder
  have neg := orderThree (negative pinUnit) hc
    ((mulVec_neg _ _).trans (congrArg Neg.neg fixed)) cycOrder
  have move {v : V} {hv : v ⬝ᵥ v = 1} (h : third v hv ∈ Rot ico)
      {g : S} (hg : g ∈ Rot ico) : third (act g v) (Twelve.moved hv g) ∈ Rot ico := by
    unfold third
    rw [Twelve.conjugate]
    exact (Rot ico).mul_mem ((Rot ico).mul_mem hg h) ((Rot ico).inv_mem hg)
  have hd : d₁ ∈ Rot ico := onI (by simp [gens])
  have ht : turn ∈ Rot ico := onI (by simp [gens])
  have flip (g : S) : pin ⬝ᵥ act g (-pin) = -(pin ⬝ᵥ act g pin) := by
    rw [show act g (-pin) = -act g pin from mulVec_neg _ _,dotProduct_neg]
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨_,_,move neg hd,by rw [flip,cube]; ring⟩
  · exact ⟨_,_,move pos hd,cube⟩
  · exact ⟨_,_,move pos ht,golden⟩
  · exact ⟨_,_,move neg ht,by rw [flip,golden]; ring⟩

/-- All four products of pins occur, even within a single finite group. -/
theorem certificate :
    (∀ (a b : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (d : ℝ),
      a ⬝ᵥ b = cos d → 0 < d → d < π → Finite (generated a b ha hb) → Allowed (cos d)) ∧
    ∀ x : ℝ, Allowed x → ∃ (a b : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (d : ℝ),
      0 < d ∧ d < π ∧ a ⬝ᵥ b = cos d ∧ cos d = x ∧ Finite (generated a b ha hb) := by
  refine ⟨fun _ _ ha hb _ => necessary ha hb,fun x hx => ?_⟩
  obtain ⟨q,hq,hm,he⟩ := candidates x hx
  have bounds : -1 < x ∧ x < 1 := by
    have le : √5 < 3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have ge : 0 ≤ √5 := sqrt_nonneg _
    rcases hx with rfl|rfl|rfl|rfl <;> constructor <;> linarith
  have hcos := cos_arccos bounds.1.le bounds.2.le
  refine ⟨pin,q,pinUnit,hq,arccos x,arccos_pos.mpr bounds.2,arccos_lt_pi.mpr bounds.1,
    he.trans hcos.symm,hcos,?_⟩
  have fin : Finite (Rot ico) := Nat.finite_of_card_ne_zero (by rw [catalogue.2.2.1]; decide)
  have hp : third pin pinUnit ∈ Rot ico := by
    apply orderThree pinUnit (show cyc ∈ Rot ico from onI (by simp [gens])) _ cycOrder
    funext i
    fin_cases i <;> norm_num [act,cyc,pin,mulVec,dotProduct,Fin.sum_univ_three]
  have sub : generated pin q pinUnit hq ≤ Rot ico := by
    apply Subgroup.closure_le.mpr
    rintro g (rfl|rfl)
    · exact hp
    · exact hm
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

end
end Arche.Lessons.Astra.ClaimsRotations1.Four
