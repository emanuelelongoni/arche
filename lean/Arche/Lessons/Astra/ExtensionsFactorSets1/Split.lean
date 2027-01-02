import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.GroupFromCocycle

namespace Arche.Lessons.Astra.ExtensionsFactorSets1.Split

open Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.GroupFromCocycle (actionHom)

noncomputable section
variable {Q A E : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Group E]
    {S : GroupExtension (Multiplicative A) E Q} [Acts S]

/-- Put the correction on the left of the original lift. -/
def corrected (s : S.Section) (c : Q → A) : S.Section :=
  ⟨fun x => inc S (c x) * s x, fun x => by simp [inc]⟩

omit [DistribMulAction Q A] [Acts S] in
lemma corrected_one (s : S.Section) (hs : s 1 = 1) (c : Q → A) (hc : c 1 = 0) :
    corrected s c 1 = 1 := by
  change inc S (c 1) * s 1 = 1
  rw [hc,inc_zero,hs,one_mul]

lemma corrected_mul (s : S.Section) (c : Q → A) :
    (∀ x y, corrected s c (x*y) = corrected s c x * corrected s c y) ↔
      ∀ x y, c x + x • c y - c (x*y) = -factor s x y := by
  have he (x y : Q) : factor (corrected s c) x y =
      factor s x y + (c x + x • c y - c (x*y)) := by
    rw [Arche.Sections.expand s (corrected s c) c (fun _ => rfl),act_eq]
  constructor
  · intro hm x y
    have hz : factor (corrected s c) x y = 0 := by
      apply inj (S := S)
      rw [entry,hm,mul_inv_cancel,inc_zero]
    rw [he] at hz
    exact eq_neg_of_add_eq_zero_right hz
  · intro hc x y
    rw [pair (corrected s c) x y,he,hc,add_neg_cancel,inc_zero,one_mul]

/-- A zero class supplies a cochain whose negative corrects the section. -/
theorem split_iff (s : S.Section) (hs : s 1 = 1) : Nonempty S.Splitting ↔ cls S = 0 := by
  constructor
  · exact fun ⟨σ⟩ => class_of_splitting S σ
  · intro h
    rw [anySection s hs, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨c,hc,hd⟩ := h
    have neg : ∀ x y, (-c) x + x • (-c) y - (-c) (x*y) = -factor s x y := by
      intro x y
      have eq : factor s x y = c x + x • c y - c (x*y) := hd x y
      rw [eq]
      simp only [Pi.neg_apply,smul_neg]
      abel
    exact ⟨{ toFun := corrected s (-c)
             map_one' := corrected_one s hs (-c) (by simp [hc])
             map_mul' := (corrected_mul s (-c)).mpr neg
             rightInverse_rightHom := fun x => (corrected s (-c)).rightHom_section x }⟩

/-- The standard extension with the prescribed action, using the actual
semidirect product, inclusion, and projection. -/
abbrev standard (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :=
  SemidirectProduct.toGroupExtension (actionHom Q A)

instance standardActs : Acts (standard Q A) where
  conj g a := by
    rw [mul_inv_eq_iff_eq_mul]
    apply SemidirectProduct.ext
    · change g.left * (actionHom Q A g.right) (Multiplicative.ofAdd a) =
        (actionHom Q A g.right) (Multiplicative.ofAdd a) * (actionHom Q A 1) g.left
      rw [map_one]
      exact mul_comm _ _
    · exact (mul_one _).trans (one_mul _).symm

lemma standard_zero : cls (standard Q A) = 0 :=
  class_of_splitting _ (SemidirectProduct.inr_splitting (actionHom Q A))

/-- The zero cocycle model and the usual semidirect product represent
the same extension, with kernel and quotient maps respected. -/
lemma standard_twist :
    Nonempty ((standard Q A).Equiv (Twist.ext' (0 : Z2 Q A))) := by
  apply equivalent
  rw [standard_zero,class_twist,QuotientAddGroup.mk_zero]

theorem certificate (s : S.Section) (hs : s 1 = 1) :
    (∀ c : Q → A, c 1 = 0 →
      corrected s c 1 = 1 ∧ (∀ x, corrected s c x = inc S (c x) * s x) ∧
      ((∀ x y, corrected s c (x*y) = corrected s c x * corrected s c y) ↔
        ∀ x y, c x + x • c y - c (x*y) = -factor s x y)) ∧
    (Nonempty S.Splitting ↔ cls S = 0) ∧
    cls (standard Q A) = 0 ∧
    Nonempty ((standard Q A).Equiv (Twist.ext' (0 : Z2 Q A))) ∧
    (Nonempty S.Splitting ↔ Nonempty (S.Equiv (standard Q A))) := by
  refine ⟨fun c hc => ⟨corrected_one s hs c hc,fun _ => rfl,corrected_mul s c⟩,
    split_iff s hs,standard_zero,standard_twist,?_⟩
  rw [split_iff s hs]
  constructor
  · exact fun h => equivalent (h.trans standard_zero.symm)
  · exact fun ⟨e⟩ => (invariant e).trans standard_zero

end
end Arche.Lessons.Astra.ExtensionsFactorSets1.Split
