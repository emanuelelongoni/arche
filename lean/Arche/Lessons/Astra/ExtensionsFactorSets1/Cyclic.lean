import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient

namespace Arche.Lessons.Astra.ExtensionsFactorSets1.Cyclic

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Finset
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient (mk_eq_of_sub)

noncomputable section

universe u v w w'

variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A]
  [Finite Q] {t : Q}

section Lifts

variable {G : Type w} {G' : Type w'} [Group G] [Group G']
  (S : GroupExtension (Multiplicative A) G Q) [Acts S]
  (S' : GroupExtension (Multiplicative A) G' Q) [Acts S']

theorem lifts {g : G} (hg : S.rightHom g = t) :
    ∃! a : fixed A t, g ^ Nat.card Q = inc S a.val := by
  obtain ⟨a,ha⟩ := lift_power S hg
  exact ⟨a,ha,fun b hb => Subtype.ext (inj (hb.symm.trans ha))⟩

theorem replace_lift {g : G} {a : fixed A t} (hg : S.rightHom g = t)
    (ha : g ^ Nat.card Q = inc S a.val) (b : A) :
    S.rightHom (inc S b * g) = t ∧
      (inc S b * g) ^ Nat.card Q = inc S (a.val + norm t b) := by
  constructor
  · rw [map_mul,below,one_mul,hg]
  · rw [change_lift S hg,ha,← inc_add,add_comm]

omit [Finite Q] [Acts S] [Acts S'] in
theorem equiv_lift (e : S.Equiv S') {g : G} {a : fixed A t} (hg : S.rightHom g = t)
    (ha : g ^ Nat.card Q = inc S a.val) :
    S'.rightHom (e g) = t ∧ (e g) ^ Nat.card Q = inc S' a.val := by
  rw [e.rightHom_map,hg,← map_pow,ha]
  exact ⟨rfl,e.map_inl _⟩

omit [Acts S] in
theorem invariant_coset (e : S.Equiv S') {g : G} {a : fixed A t} (hg : S.rightHom g = t)
    (ha : g ^ Nat.card Q = inc S a.val) {g' : G'} {a' : fixed A t}
    (hg' : S'.rightHom g' = t) (ha' : g' ^ Nat.card Q = inc S' a'.val) :
    (a' : fixed A t ⧸ normRange A t) = a := by
  obtain ⟨ht,hpow⟩ := equiv_lift S S' e hg ha
  obtain ⟨b,hb⟩ := kernel S' (e := g' * (e g)⁻¹)
    (by rw [map_mul,map_inv,hg',ht,mul_inv_cancel])
  have eq : g' = inc S' b * e g := by rw [hb,inv_mul_cancel_right]
  rw [eq,(replace_lift S' ht hpow b).2] at ha'
  apply mk_eq_of_sub
  refine ⟨b,?_⟩
  change norm t b = a'.val - a.val
  rw [← inj ha',add_sub_cancel_left]

end Lifts

/-- The norm and the cocycle sum are bundled additive homomorphisms.
The lift comparison allows different middle groups and unrelated lifts. -/
structure Formulas (A : Type v) [AddCommGroup A] [DistribMulAction Q A] (t : Q) : Prop where
  fixed_all : ∀ a : A, a ∈ fixed A t ↔ ∀ q : Q, q • a = a
  norm_sum : ∀ a : A, norm t a = ∑ k ∈ range (Nat.card Q), t ^ k • a
  norm_fixed : ∀ a : A, norm t a ∈ fixed A t
  lift : ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (g : G), S.rightHom g = t → ∃! a : fixed A t, g ^ Nat.card Q = inc S a.val
  change : ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (g : G) (a : fixed A t), S.rightHom g = t → g ^ Nat.card Q = inc S a.val →
    ∀ b : A, S.rightHom (inc S b * g) = t ∧
      (inc S b * g) ^ Nat.card Q = inc S (a.val + norm t b)
  equivalent : ∀ {G : Type w} {G' : Type w'} [Group G] [Group G']
    (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (S' : GroupExtension (Multiplicative A) G' Q) [Acts S'] (_ : S.Equiv S')
    (g : G) (a : fixed A t), S.rightHom g = t → g ^ Nat.card Q = inc S a.val →
    ∀ (g' : G') (a' : fixed A t), S'.rightHom g' = t → g' ^ Nat.card Q = inc S' a'.val →
      (a' : fixed A t ⧸ normRange A t) = a
  section_formula : ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q)
    [Acts S] (s : S.Section), s 1 = 1 →
    s t ^ Nat.card Q = inc S (∑ k ∈ Ico 1 (Nat.card Q), factor s (t ^ k) t)
  phi_sum : ∀ f : Z2 Q A, (phi t f).val = ∑ k ∈ Ico 1 (Nat.card Q), f.val (t ^ k) t
  phi_fixed : ∀ f : Z2 Q A, phiSum t f.val ∈ fixed A t
  telescope : ∀ c : Q → A, c 1 = 0 →
    phiSum t (fun x y => c x + x • c y - c (x * y)) = norm t (c t)
  coboundaries : ∀ f : Z2 Q A, f ∈ B2 Q A → phi t f ∈ normRange A t

theorem certificate (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    Formulas.{u,v,w,w'} A t where
  fixed_all := fixed_iff ht
  norm_sum := partialNorm_apply t _
  norm_fixed := norm_mem
  lift S _ _ hg := lifts S hg
  change S _ _ _ hg ha := replace_lift S hg ha
  equivalent S _ S' _ e _ _ hg ha _ _ hg' ha' := invariant_coset S S' e hg ha hg' ha'
  section_formula S _ s hs := section_card S s hs
  phi_sum _ := rfl
  phi_fixed := phi_mem
  telescope := phi_coboundary
  coboundaries _ := phi_of_coboundary


end
end Arche.Lessons.Astra.ExtensionsFactorSets1.Cyclic
