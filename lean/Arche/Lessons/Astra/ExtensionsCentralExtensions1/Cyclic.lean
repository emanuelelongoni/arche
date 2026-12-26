import Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct
import Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower

namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Cyclic

open Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.FreeQuotient
open Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
open Arche.Lessons.Astra.ExtensionsSplitExtensions1.Retractions (Direct)
open scoped Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct
open Multiplicative

noncomputable section
universe u v w
variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] {t : Q}

abbrev multiples (n : ℕ) (A : Type*) [AddCommGroup A] := (nsmulAddMonoidHom (α := A) n).range

section Finite

private theorem norm_formula (t : Q) (b : A) : norm t b = Nat.card Q • b := by
  rw [show norm t b = ∑ _i ∈ Finset.range (Nat.card Q), b from partialNorm_apply t _ b,
    Finset.sum_const,Finset.card_range]

def forget (t : Q) : fixed A t ≃+ A where
  toFun := Subtype.val
  invFun a := ⟨a,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem norm_map (t : Q) :
    (normRange A t).map (forget t).toAddMonoidHom = multiples (Nat.card Q) A := by
  ext a
  constructor
  · rintro ⟨x, ⟨b,hb⟩, rfl⟩
    exact ⟨b, (norm_formula t b).symm.trans hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨Nat.card Q • b,rfl⟩,⟨b,norm_formula t b⟩,rfl⟩

variable [Finite Q]

private theorem iso (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    ∃ e : H2 Q A ≃+ A ⧸ multiples (Nat.card Q) A,
      ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
        (g : G) (a : A), S.rightHom g = t → g ^ Nat.card Q = inc S a →
          e (cls S) = QuotientAddGroup.mk a := by
  obtain ⟨e,_,he,_⟩ := (h2_of_cyclic.{u,v,w,0,0} (A := A) ht).1.iso
  refine ⟨e.trans (QuotientAddGroup.congr _ _ (forget t) (norm_map t)), ?_⟩
  intro G _ S _ g a hg ha
  rw [AddEquiv.trans_apply,he S g ⟨a,rfl⟩ hg ha]
  rfl

abbrev Source (A : Type*) := Multiplicative A × Multiplicative ℤ
def relationGen (a : A) (n : ℕ) : Source A := (ofAdd (-a),ofAdd (n : ℤ))

variable {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]

private theorem present (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (u : G) (hu : S.rightHom u = t)
    (a : A) (ha : u ^ Nat.card Q = inc S a) :
    (∀ x y : G, x * y = y * x) ∧
    ∃ f : Source A →* G, (∀ b k, f (ofAdd b,ofAdd k) = inc S b * u ^ k) ∧
      Function.Surjective f ∧ f.ker = Subgroup.zpowers (relationGen a (Nat.card Q)) ∧
      Nonempty ((Source A ⧸ Subgroup.zpowers (relationGen a (Nat.card Q))) ≃* G) := by
  let f : Source A →* G := {
    toFun p := S.inl p.1 * (zpowersHom G u) p.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨b,i⟩ ⟨c,j⟩
      have hc : Commute (zpowersHom G u i) (S.inl c) :=
        mul_inv_eq_iff_eq_mul.mp (Acts.conj (S := S) _ c.toAdd)
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_assoc,hc.left_comm] }
  have surj : Function.Surjective f := by
    intro g
    obtain ⟨k,hk⟩ := ht (S.rightHom g)
    change t ^ k = S.rightHom g at hk
    obtain ⟨b,hb⟩ := kernel S (e := g * (u ^ k)⁻¹)
      (by rw [map_mul,map_inv,map_zpow,hu,hk,mul_inv_cancel])
    exact ⟨(ofAdd b,ofAdd k), (mul_inv_eq_iff_eq_mul.mp hb.symm).symm⟩
  have ker : f.ker = Subgroup.zpowers (relationGen a (Nat.card Q)) := by
    apply le_antisymm
    · rintro ⟨b,k⟩ hk
      change S.inl b * u ^ k.toAdd = 1 at hk
      have div : (Nat.card Q : ℤ) ∣ k.toAdd := by
        have h := congrArg S.rightHom hk
        rw [map_mul,S.rightHom_inl,one_mul,map_zpow,hu,map_one] at h
        rw [← order_eq ht,orderOf_dvd_iff_zpow_eq_one]
        exact h
      obtain ⟨m,hm⟩ := div
      rw [hm,zpow_mul,zpow_natCast,ha] at hk
      refine ⟨m,Prod.ext ?_ ?_⟩
      · change (ofAdd (-a)) ^ m = b
        apply S.inl_injective
        rw [map_zpow, show S.inl (ofAdd (-a)) = (inc S a)⁻¹ from inc_neg S a, inv_zpow,
          mul_eq_one_iff_eq_inv.mp hk]
      · change m • (Nat.card Q : ℤ) = k.toAdd
        rw [zsmul_eq_mul,mul_comm,hm,Int.cast_id]
    · apply Subgroup.zpowers_le.mpr
      change inc S (-a) * u ^ (Nat.card Q : ℤ) = 1
      rw [zpow_natCast,ha,inc_neg,inv_mul_cancel]
  refine ⟨?_, f,fun _ _ => rfl,surj,ker,?_⟩
  · intro x y
    obtain ⟨b,rfl⟩ := surj x
    obtain ⟨c,rfl⟩ := surj y
    rw [← map_mul,← map_mul,mul_comm b c]
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f surj)⟩

end Finite

/-- For infinite cyclic quotients no commutativity of the kernel is needed
for splitting. Centrality makes the extension a direct product. -/
theorem infinite_case [Infinite Q] (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    (∀ {N G : Type w} [Group N] [Group G] (S : GroupExtension N G Q), Nonempty S.Splitting) ∧
    ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S], Direct S := by
  obtain ⟨b,_⟩ := basis_of_infinite_cyclic t ht
  exact ⟨fun S => (free_quotient_splits S b (⊥ : Subgroup Q)).2.2.1,
    fun S _ => (Direct.by_normal S).1.mp (free_quotient_splits S b (⊥ : Subgroup Q)).2.2.1⟩

/-- The bijection on classes is the factor-set bijection followed by the
cyclic cohomology isomorphism with the norm specialized to multiplication by n. -/
theorem finite_case [Finite Q] (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    ∃ e : H2 Q A ≃+ A ⧸ multiples (Nat.card Q) A,
      Function.Bijective (fun c : Quotient (relation Q A) => e (induced c)) ∧
      ∀ {G : Type max u v} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
        (u : G), S.rightHom u = t →
        ∃ a : A, u ^ Nat.card Q = inc S a ∧
          e (cls S) = QuotientAddGroup.mk a ∧
          (∀ x y : G, x * y = y * x) ∧
          (∃ f : Source A →* G, (∀ b k, f (ofAdd b,ofAdd k) = inc S b * u ^ k) ∧
            Function.Surjective f ∧ f.ker = Subgroup.zpowers (relationGen a (Nat.card Q)) ∧
            Nonempty ((Source A ⧸ Subgroup.zpowers (relationGen a (Nat.card Q))) ≃* G)) ∧
          (Nonempty S.Splitting ↔ a ∈ multiples (Nat.card Q) A) ∧
          (a ∈ multiples (Nat.card Q) A → Direct S) := by
  obtain ⟨e,he⟩ := iso.{u,v,max u v} (A := A) ht
  refine ⟨e, e.bijective.comp (bijection Q A), ?_⟩
  intro G _ S _ u hu
  obtain ⟨a,ha⟩ := lift_power S hu
  have h := he S u a.val hu ha
  have split : Nonempty S.Splitting ↔ a.val ∈ multiples (Nat.card Q) A := by
    rw [(Direct.by_normal S).2.1, ← map_eq_zero_iff e e.injective, h, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ab,p⟩ := present S ht u hu a.val ha
  exact ⟨a.val,ha,h,ab,p,split,(Direct.by_normal S).1.mp ∘ split.mpr⟩

theorem certificate :
    (type_of% (@finite_case)) ∧ (type_of% (@infinite_case)) :=
  ⟨@finite_case,@infinite_case⟩

end
end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Cyclic
