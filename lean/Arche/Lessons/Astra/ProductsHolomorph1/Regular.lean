import Arche.Lessons.Products.Holomorph

namespace Arche.Lessons.Astra.ProductsHolomorph1.Regular

open Arche.Lessons.Products.Holomorph
open scoped Pointwise

variable {X : Type*} (T : Subgroup (Equiv.Perm X)) (x : X)
  (r : Function.Bijective (fun t : T => t.val x))

abbrev N := Subgroup.normalizer (T : Set (Equiv.Perm X))
abbrev fix := N T ⊓ MulAction.stabilizer (Equiv.Perm X) x

noncomputable def embed : MulAut T →* Equiv.Perm X :=
  (N T).subtype.comp ((holRegularNormalizerIso T x r).symm.toMonoidHom.comp SemidirectProduct.inr)

lemma stab : (embed T x r).range = fix T x := by
  have iffFix (u : HolomorphGroup T) :
      ((holRegularNormalizerIso T x r).symm u).val x = x ↔
        u ∈ (SemidirectProduct.inr : MulAut T →* HolomorphGroup T).range := by
    rw [← holRegularTransportFixesIdentity T x r, ← holAffineFixesIdentity]
    let e := holRegularPermTransport T x r
    change e (e.symm (holAffineRepresentation T u)) 1 = 1 ↔ _
    rw [MulEquiv.apply_symm_apply]
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨((holRegularNormalizerIso T x r).symm _).property, (iffFix _).mpr ⟨a,rfl⟩⟩
  · rintro ⟨hq,hx⟩
    obtain ⟨u,hu⟩ := (holRegularNormalizerIso T x r).symm.surjective ⟨q,hq⟩
    have h : ((holRegularNormalizerIso T x r).symm u).val x = x := by rw [hu]; exact hx
    obtain ⟨a,rfl⟩ := (iffFix _).mp h
    exact ⟨a,congrArg Subtype.val hu⟩

theorem regular :
    (∀ y : X, Function.Bijective (fun t : T => t.val y)) ∧
    (∀ t : T, holRegularPermTransport T x r t.val = holLeftTranslation T t) ∧
    T.map (holRegularPermTransport T x r).toMonoidHom = HolLeftTranslations T ∧
    Nonempty (N T ≃* HolomorphGroup T) ∧
    Nonempty (fix T x ≃* MulAut T) ∧ T ⊓ fix T x = ⊥ ∧
    (↑T : Set (Equiv.Perm X)) * (↑(fix T x) : Set (Equiv.Perm X)) = ↑(N T) ∧
    Nonempty (Subgroup.centralizer (T : Set (Equiv.Perm X)) ≃* T) ∧
    (∀ U : Subgroup (Equiv.Perm X),
      U ∈ Set.range (fun γ : Equiv.Perm X => T.map (MulAut.conj γ).toMonoidHom) ↔
        Function.Bijective (fun u : U => u.val x) ∧ Nonempty (T ≃* U)) ∧
    (Finite X → Nat.card (N T) = Nat.card X * Nat.card (MulAut T) ∧
      (holExercise12RegularCopies T X x).ncard =
        (Nat.card X).factorial / (Nat.card X * Nat.card (MulAut T)) ∧
      (holExercise12RegularCopies T X x).ncard =
        (Nat.card X - 1).factorial / Nat.card (MulAut T)) := by
  refine ⟨holRegularAtEveryPoint T x r, holRegularTransportIsLeftTranslation T x r,
    holRegularMapIsLeft T x r, ⟨holRegularNormalizerIso T x r⟩, ?_, ?_, ?_,
    ⟨holRegularCentralizerIso T x r⟩, holRegularConjugacyClassification T x r, fun h => ?_⟩
  · have inj : Function.Injective (embed T x r) := by
      intro a b hab
      have h := (holRegularNormalizerIso T x r).symm.injective
        (show (holRegularNormalizerIso T x r).symm (SemidirectProduct.inr a) =
        (holRegularNormalizerIso T x r).symm (SemidirectProduct.inr b) from Subtype.ext hab)
      exact congrArg (fun u : HolomorphGroup T => u.right) h
    exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr (stab T x r))).symm⟩
  · apply bot_unique
    rintro q ⟨hq,_,hx⟩
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val
      (r.injective (show (⟨q,hq⟩ : T).val x = (1 : T).val x from hx)))
  · ext q
    constructor
    · rintro ⟨t,ht,f,hf,rfl⟩
      exact (N T).mul_mem (Subgroup.le_normalizer ht) hf.1
    · intro hq
      obtain ⟨t,ht⟩ := r.surjective (q x)
      refine ⟨t.val,t.property,t.val⁻¹ * q,⟨(N T).mul_mem
        ((N T).inv_mem (Subgroup.le_normalizer t.property)) hq,?_⟩,mul_inv_cancel_left _ _⟩
      change t.val.symm (q x) = x
      exact t.val.symm_apply_eq.mpr ht.symm
  · have hc := holExercise12ConjugatesCount (holRegularCoordinates T x r) x
    refine ⟨holRegularNormalizerCard T x r,hc,?_⟩
    have : Nonempty X := ⟨x⟩
    have hp : 0 < Nat.card X := Nat.card_pos
    rw [hc, ← Nat.div_div_eq_div_mul]
    congr 1
    generalize Nat.card X = n at *
    cases n with
    | zero => omega
    | succ n => rw [Nat.factorial_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos n), Nat.add_sub_cancel]

section Counterexample

open Equiv
abbrev S := Perm (Fin 4)
def a : S := swap 0 1
def b : S := swap 0 1 * swap 2 3
abbrev C := Multiplicative (ZMod 2)

def pair (p : S) (hp : p*p=1) : C →* S where
  toFun z := if z = 1 then 1 else p
  map_one' := ite_eq_left rfl
  map_mul' := by
    have casesC : ∀ z : C, z=1 ∨ z=Multiplicative.ofAdd 1 := by decide
    intro z w
    rcases casesC z with rfl | rfl <;> rcases casesC w with rfl | rfl <;> simp [hp]
    exact fun h => (h (by decide)).elim

abbrev A := (pair a (by decide)).range
abbrev B := (pair b (by decide)).range

lemma casesA (q : S) : q ∈ A ↔ q = 1 ∨ q = a := by
  constructor
  · rintro ⟨z,rfl⟩
    change (if z=1 then (1:S) else a) = 1 ∨ _
    by_cases hz : z = 1
    · exact Or.inl (ite_eq_left hz)
    · exact Or.inr (ite_eq_right hz)
  · rintro (rfl|rfl)
    · exact A.one_mem
    · exact ⟨Multiplicative.ofAdd 1,rfl⟩

theorem failure :
    Nonempty (A ≃* B) ∧
    B ∉ Set.range (fun γ : S => A.map (MulAut.conj γ).toMonoidHom) ∧
    ¬ Nonempty (N A ≃* HolomorphGroup A) := by
  let e : C ≃* A := MonoidHom.ofInjective (show Function.Injective (pair a (by decide)) from
    by unfold Function.Injective; decide)
  let f : C ≃* B := MonoidHom.ofInjective (show Function.Injective (pair b (by decide)) from
    by unfold Function.Injective; decide)
  refine ⟨⟨e.symm.trans f⟩,?_,?_⟩
  · rintro ⟨g,hg⟩
    have hb : b ∈ B := ⟨Multiplicative.ofAdd 1,rfl⟩
    rw [← hg] at hb
    obtain ⟨q,hq,he⟩ := hb
    have fix2 : q 2 = 2 := by rcases (casesA q).mp hq with rfl|rfl <;> decide
    have none : ∀ i, b i ≠ i := by decide
    apply none (g 2)
    change g*q*g⁻¹ = b at he
    rw [← he,Perm.mul_apply,Perm.inv_def,g.symm_apply_apply,Perm.mul_apply,fix2]
  · rintro ⟨iso⟩
    have h : Nat.card (N A) = 2 := by
      rw [Nat.card_congr iso.toEquiv,holomorphCard,← Nat.card_congr e.toEquiv]
      let aut : MulAut A ≃ MulAut C := {
        toFun m := (e.trans m).trans e.symm
        invFun m := (e.symm.trans m).trans e
        left_inv m := MulEquiv.ext fun _ => by simp
        right_inv m := MulEquiv.ext fun _ => by simp }
      rw [Nat.card_congr aut, ← holomorphCard]
      exact holNamedC2Card
    have i : A ≤ N A := Subgroup.le_normalizer
    have eq := Subgroup.eq_of_le_of_card_ge i (by
      rw [h,← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
      decide)
    have hb : b ∈ N A := by
      rw [N,Subgroup.mem_normalizer_iff]
      intro q
      rw [casesA,casesA]
      exact (by decide : ∀ q : S, q=1 ∨ q=a ↔ b*q*b⁻¹=1 ∨ b*q*b⁻¹=a) q
    rw [← eq,casesA] at hb
    exact (by decide : ¬ (b=1 ∨ b=a)) hb

end Counterexample

theorem normalizer :
    (Nonempty (A ≃* B) ∧
    B ∉ Set.range (fun γ : S => A.map (MulAut.conj γ).toMonoidHom) ∧
    ¬ Nonempty (N A ≃* HolomorphGroup A)) ∧
    (∀ y : X, Function.Bijective (fun t : T => t.val y)) ∧
    (∀ t : T, holRegularPermTransport T x r t.val = holLeftTranslation T t) ∧
    T.map (holRegularPermTransport T x r).toMonoidHom = HolLeftTranslations T ∧
    Nonempty (N T ≃* HolomorphGroup T) ∧
    Nonempty (fix T x ≃* MulAut T) ∧ T ⊓ fix T x = ⊥ ∧
    (↑T : Set (Equiv.Perm X)) * (↑(fix T x) : Set (Equiv.Perm X)) = ↑(N T) ∧
    Nonempty (Subgroup.centralizer (T : Set (Equiv.Perm X)) ≃* T) ∧
    (∀ U : Subgroup (Equiv.Perm X),
      U ∈ Set.range (fun γ : Equiv.Perm X => T.map (MulAut.conj γ).toMonoidHom) ↔
        Function.Bijective (fun u : U => u.val x) ∧ Nonempty (T ≃* U)) ∧
    (Finite X → Nat.card (N T) = Nat.card X * Nat.card (MulAut T) ∧
      (holExercise12RegularCopies T X x).ncard =
        (Nat.card X).factorial / (Nat.card X * Nat.card (MulAut T)) ∧
      (holExercise12RegularCopies T X x).ncard =
        (Nat.card X - 1).factorial / Nat.card (MulAut T)) :=
  ⟨failure, regular T x r⟩

end Arche.Lessons.Astra.ProductsHolomorph1.Regular
