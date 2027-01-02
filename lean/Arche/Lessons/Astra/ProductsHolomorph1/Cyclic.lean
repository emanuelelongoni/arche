import Arche.Lessons.Products.Holomorph

namespace Arche.Lessons.Astra.ProductsHolomorph1.Cyclic
open Arche.Lessons.Products.Holomorph Arche.Lessons.Products.SemidirectProducts
open Equiv Subgroup
open scoped Fin.CommRing
noncomputable section

abbrev Hol (n : ℕ) := HolomorphGroup (Multiplicative (ZMod n))
abbrev Aff (n : ℕ) := SemiNamedAffineMaps (ZMod n)

variable {n : ℕ}

def f (a : (ZMod n)ˣ) (b : ZMod n) := semiNamedAffinePerm (ZMod n) b a

def theta (n : ℕ) : Hol n ≃* Aff n :=
  (holCyclicAsAffinePairs n).symm.trans (semiNamedAffineGroupByComposition _)

lemma image (a : (ZMod n)ˣ) (b : ZMod n) :
    (theta n ⟨Multiplicative.ofAdd b,holCyclicMultiplier n a⟩).val = f a b := by
  change (semiNamedAffineGroupByComposition _
    ((holCyclicAsAffinePairs n).symm
      (holCyclicAsAffinePairs n (semiNamedAffinePair _ b a)))).val = _
  rw [MulEquiv.symm_apply_apply]
  rfl

lemma maps (g : Perm (ZMod n)) :
    g ∈ Aff n ↔ ∃ (a : (ZMod n)ˣ) (b : ZMod n), g = f a b := by
  constructor
  · rintro ⟨⟨b,a⟩,rfl⟩
    exact ⟨a,b.toAdd,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨semiNamedAffinePair _ b a,rfl⟩

lemma product (a c : (ZMod n)ˣ) (b d : ZMod n) :
    f a b * f c d = f (a*c) (a.val*d+b) := by
  rw [add_comm]
  exact (map_mul (semiNamedToAffinePerm _) (semiNamedAffinePair _ b a)
    (semiNamedAffinePair _ d c)).symm

def label (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight 1)

lemma rotation [NeZero n] : (label n).permCongrHom (finRotate n) = f 1 1 := by
  apply Perm.ext
  intro z
  obtain ⟨i,rfl⟩ := (label n).surjective z
  change label n (finRotate n ((label n).symm (label n i))) = _
  rw [Equiv.symm_apply_apply,finRotate_apply]
  change ZMod.finEquiv n (i+1) + 1 = (1 : ZMod n) * (ZMod.finEquiv n i + 1) + 1
  rw [map_add,map_one,one_mul]

def N (n : ℕ) : Subgroup (Perm (Fin n)) :=
  normalizer (zpowers (finRotate n) : Set (Perm (Fin n)))

lemma normal [NeZero n] :
    (N n).map (label n).permCongrHom.toMonoidHom = Aff n := by
  rw [N, holMapNormalizer, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom,rotation]
  exact holExercise04NormalizerIsAffine n


/-- In zero-based Fin n the original letter is i.val + 1. -/
lemma label_val [NeZero n] (i : Fin n) : label n i = ((i.val+1 : ℕ) : ZMod n) := by
  change ZMod.finEquiv n i + 1 = _
  have h := map_natCast (ZMod.finEquiv n) i.val
  rw [Fin.cast_val_eq_self] at h
  rw [h,Nat.cast_add,Nat.cast_one]

def normEquiv (n : ℕ) [NeZero n] : N n ≃* Hol n :=
  ((N n).equivMapOfInjective _ (label n).permCongrHom.injective).trans
    ((MulEquiv.subgroupCongr normal).trans (theta n).symm)

lemma prime (hp : n.Prime) :
    Nat.card (Hol n) = n*(n-1) ∧ Nat.card (Aff n) = n*(n-1) ∧
    ∀ g : Perm (ZMod n), g ∈ Aff n ↔
      ∃ a b : ZMod n, a ≠ 0 ∧ ∀ x, g x = a*x+b := by
  let : Fact n.Prime := ⟨hp⟩
  have card := (holCyclicOrder n).trans (congrArg (n * ·) (Nat.totient_prime hp))
  refine ⟨card,(Nat.card_congr (theta n).toEquiv).symm.trans card,fun g => ?_⟩
  rw [maps]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,a.ne_zero,fun _ => rfl⟩
  · rintro ⟨a,b,ha,h⟩
    exact ⟨Units.mk0 a ha,b,Perm.ext h⟩

lemma not_field [NeZero n] (hn : ¬n.Prime) : ¬ IsField (ZMod n) := by
  intro h
  let := h.toField
  exact hn (CharP.char_is_prime (ZMod n) n)

/-- Over Z/4 the maps -x and 1-x have the same multiplier, but only the former
has fixed points, so they cannot be conjugate even as permutations. -/
lemma composite :
    let a := (-1 : (ZMod 4)ˣ)
    a ≠ 1 ∧ f a 0 ∈ Aff 4 ∧ f a 1 ∈ Aff 4 ∧
    (∀ x, f a 0 x = x ↔ x = 0 ∨ x = 2) ∧ (∀ x, f a 1 x ≠ x) ∧
    ¬ IsConj (f a 0) (f a 1) := by
  intro a
  have none : ∀ x, f a 1 x ≠ x := by decide +kernel
  refine ⟨by decide +kernel,(maps _).mpr ⟨a,0,rfl⟩,(maps _).mpr ⟨a,1,rfl⟩,
    by decide +kernel,none,?_⟩
  rintro h
  obtain ⟨c,e⟩ := isConj_iff.mp h
  apply none (c 0)
  rw [← e,Perm.mul_apply,Perm.inv_def,c.symm_apply_apply,Perm.mul_apply]
  rfl

theorem certificate (n : ℕ) [NeZero n] :
    (∀ g : Perm (ZMod n), g ∈ Aff n ↔ ∃ a b, g = f a b) ∧
    (∀ (a : (ZMod n)ˣ) (b x : ZMod n), f a b x = a.val*x+b) ∧
    (∀ (a c : (ZMod n)ˣ) (b d : ZMod n), f a b * f c d = f (a*c) (a.val*d+b)) ∧
    (∃ Θ : Hol n ≃* Aff n, ∀ (a : (ZMod n)ˣ) (b : ZMod n),
      (Θ ⟨Multiplicative.ofAdd b,holCyclicMultiplier n a⟩).val = f a b) ∧
    Nat.card (Hol n) = n * n.totient ∧ Nat.card (Aff n) = n * n.totient ∧
    (n.Prime → Nat.card (Hol n) = n*(n-1) ∧ Nat.card (Aff n) = n*(n-1) ∧
      ∀ g : Perm (ZMod n), g ∈ Aff n ↔ ∃ a b : ZMod n, a ≠ 0 ∧ ∀ x, g x = a*x+b) ∧
    (∀ i : Fin n, label n i = ((i.val+1 : ℕ) : ZMod n)) ∧
    (label n).permCongrHom (finRotate n) = f 1 1 ∧
    (N n).map (label n).permCongrHom.toMonoidHom = Aff n ∧
    Nat.card (N n) = n*n.totient ∧ Nonempty (N n ≃* Hol n) ∧
    (¬n.Prime → ¬ IsField (ZMod n)) ∧
    (∃ a : (ZMod 4)ˣ, a ≠ 1 ∧ f a 0 ∈ Aff 4 ∧ f a 1 ∈ Aff 4 ∧
      (∀ x, f a 0 x = x ↔ x = 0 ∨ x = 2) ∧ (∀ x, f a 1 x ≠ x) ∧
      ¬ IsConj (f a 0) (f a 1)) :=
  ⟨maps,fun _ _ _ => rfl,product,⟨theta n,image⟩,holCyclicOrder n,
   (Nat.card_congr (theta n).toEquiv).symm.trans (holCyclicOrder n),prime,
   label_val,rotation,normal,(Nat.card_congr (normEquiv n).toEquiv).trans (holCyclicOrder n),
   ⟨normEquiv n⟩,not_field,⟨-1,composite⟩⟩

end
end Arche.Lessons.Astra.ProductsHolomorph1.Cyclic
