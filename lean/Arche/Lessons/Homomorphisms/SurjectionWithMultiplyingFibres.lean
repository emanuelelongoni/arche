import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false
namespace Arche.Lessons.Homomorphisms.SurjectionWithMultiplyingFibres

open scoped Pointwise
open MulOpposite
variable {G X : Type*} [Group G] (f : G → X)

def Compatible : Prop :=
  ∀ a a' b b', f a = f a' → f b = f b' → f (a*b) = f (a'*b')

def Respects (m : X → X → X) : Prop := ∀ a b, f (a*b) = m (f a) (f b)

def Cosets : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = {x | f x = f 1} ∧
    ∀ a : G, {x | f x = f a} = a • (N : Set G) ∧
      {x | f x = f a} = op a • (N : Set G)

lemma step1 {m} (h : Respects f m) : Compatible f := by
  intro a a' b b' u v
  rw [h, h, u, v]

lemma step2 (onto : Function.Surjective f) (h : Compatible f) : ∃ m, Respects f m := by
  choose r hr using onto
  exact ⟨fun x y => f (r x * r y), fun a b => h _ _ _ _ (hr _).symm (hr _).symm⟩

lemma step3 (onto : Function.Surjective f) {m n} (u : Respects f m) (v : Respects f n) :
    m = n := by
  funext x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact (u a b).symm.trans (v a b)

lemma cosetRel (N : Subgroup G) [N.Normal] (a b : G) :
    QuotientGroup.con N a b ↔ a⁻¹*b ∈ (N : Set G) := by
  rw [QuotientGroup.con, Con.rel_mk, QuotientGroup.leftRel_apply]
  rfl

/-- The compatible partition theorem in congruence form. -/
lemma step4 (h : Compatible f) : Cosets f := by
  let c : Con G := { toSetoid := Setoid.ker f, mul' := fun {a b x y} => h a b x y }
  refine ⟨c.subgroup, inferInstance, rfl, fun a => ?_⟩
  have l : {x | f x = f a} = a • (c.subgroup : Set G) := by
    ext x
    rw [mem_leftCoset_iff]
    rw [← cosetRel c.subgroup a x]
    rw [QuotientGroup.con_subgroup]
    exact eq_comm (a := f x) (b := f a)
  exact ⟨l, l.trans ((normal_iff_eq_cosets _).mp inferInstance a)⟩

lemma step5 (h : Cosets f) : Compatible f := by
  obtain ⟨N,hn,_,cos⟩ := h
  have rel (a b : G) : f a = f b ↔ QuotientGroup.con N a b := by
    rw [cosetRel]
    rw [← mem_leftCoset_iff, ← (cos a).1]
    exact eq_comm (a := f a) (b := f b)
  intro a a' b b' u v
  exact (rel _ _).mpr ((QuotientGroup.con N).mul ((rel _ _).mp u) ((rel _ _).mp v))

def Realized (m : X → X → X) : Prop :=
  ∃ _ : Group X, (∀ x y : X, x*y = m x y) ∧ f 1 = 1 ∧
    (∀ a, (f a)⁻¹ = f a⁻¹) ∧
    ∃ F : G →* X, (⇑F = f) ∧ Function.Surjective F ∧ (F.ker : Set G) = {a | f a = f 1}

lemma steps6and7 (onto : Function.Surjective f) {m} (h : Respects f m) : Realized f m := by
  have surj := onto
  choose r hr using surj
  -- Step 6. Check all laws on representatives.
  let _ : Group X := {
    mul := m
    one := f 1
    inv := fun x => f (r x)⁻¹
    mul_assoc := by
      intro x y z
      obtain ⟨a,rfl⟩ := onto x
      obtain ⟨b,rfl⟩ := onto y
      obtain ⟨c,rfl⟩ := onto z
      change m (m (f a) (f b)) (f c) = m (f a) (m (f b) (f c))
      rw [← h, ← h, ← h, ← h, mul_assoc]
    one_mul := by
      intro x
      obtain ⟨a,rfl⟩ := onto x
      exact (h 1 a).symm.trans (congrArg f (one_mul a))
    mul_one := by
      intro x
      obtain ⟨a,rfl⟩ := onto x
      exact (h a 1).symm.trans (congrArg f (mul_one a))
    inv_mul_cancel := by
      intro x
      change m (f (r x)⁻¹) x = f 1
      exact (congrArg (m (f (r x)⁻¹)) (hr x).symm).trans
        ((h _ _).symm.trans (congrArg f (inv_mul_cancel _))) }
  have inv (a : G) : (f a)⁻¹ = f a⁻¹ := by
    have _right : f a * f a⁻¹ = 1 := (h _ _).symm.trans (congrArg f (mul_inv_cancel _))
    have left : f a⁻¹ * f a = 1 := (h _ _).symm.trans (congrArg f (inv_mul_cancel _))
    exact (eq_inv_of_mul_eq_one_left left).symm
  -- Step 7. Bundle the product rule and read off the identity fibre.
  let F : G →* X := { toFun := f, map_one' := rfl, map_mul' := h }
  exact ⟨inferInstance, fun _ _ => rfl, rfl, inv, F, rfl, onto, rfl⟩

theorem certificate (onto : Function.Surjective f) :
    (Compatible f ↔ ∃ m, Respects f m) ∧ (Compatible f ↔ Cosets f) ∧
    (Compatible f → ∃! m, Respects f m) ∧ (∀ m, Respects f m → Realized f m) := by
  refine ⟨⟨step2 f onto, fun ⟨_,h⟩ => step1 f h⟩, ⟨step4 f, step5 f⟩, ?_,
    fun _ => steps6and7 f onto⟩
  intro h
  obtain ⟨m,hm⟩ := step2 f onto h
  exact ⟨m, hm, fun _ hn => step3 f onto hn hm⟩

#print axioms certificate
end Arche.Lessons.Homomorphisms.SurjectionWithMultiplyingFibres
