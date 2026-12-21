import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.GroupAction.Defs

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check08

open Equiv
abbrev Q := QuaternionGroup 2
abbrev D := DihedralGroup 4
abbrev P := Perm (Fin 4)

def embeds {G : Type} [Group G] (N : Subgroup G) [N.Normal] :=
  ∃ f : (G ⧸ N) →* G, Function.Injective f

def embedsAdd {G : Type} [AddCommGroup G] (N : AddSubgroup G) :=
  ∃ f : (G ⧸ N) →+ G, Function.Injective f

def doubleMap : ZMod 4 →+ ZMod 4 where
  toFun x := x+x
  map_zero' := by decide
  map_add' := by decide

-- Send a quarter turn to the half turn and retain the reflection.
def foldD : D → D
  | .r i => .r (2*i)
  | .sr i => .sr (2*i)

def dMap : D →* D where
  toFun := foldD
  map_one' := by decide
  map_mul' := by decide

open QuaternionGroup

def centreQ : Subgroup Q where
  carrier := {x | x = 1 ∨ x = a 2}
  one_mem' := Or.inl rfl
  mul_mem' := by decide
  inv_mem' := by decide

instance : centreQ.Normal where
  conj_mem := by
    change ∀ x : Q, x = 1 ∨ x = a 2 → ∀ g : Q, g*x*g⁻¹ = 1 ∨ g*x*g⁻¹ = a 2
    decide

private theorem quaternion : ¬ embeds centreQ := by
  rintro ⟨f, hf⟩
  let p := QuotientGroup.mk' centreQ
  have force (x : Q) (hx : x ∉ centreQ) : f (p x) = a 2 := by
    have sq : ∀ y : Q, y*y = 1 ∨ y*y = a 2 := by decide
    have only : ∀ y : Q, y*y = 1 → y ≠ 1 → y = a 2 := by decide
    apply only
    · rw [← map_mul, ← map_mul]
      have e : p (x*x) = 1 := (QuotientGroup.eq_one_iff _).mpr (sq x)
      rw [e, map_one]
    · intro h
      rw [← map_one f] at h
      exact hx ((QuotientGroup.eq_one_iff _).mp (hf h))
  have ne : ∀ x : Q, x ≠ 1 → x ≠ a 2 → x ∉ centreQ :=
    fun _ h k => fun t => Or.elim t h k
  have e := (force (a 1) (ne _ (by decide) (by decide))).trans
    (force (xa 0) (ne _ (by decide) (by decide))).symm
  exact ne _ (by decide) (by decide) (QuotientGroup.eq.mp (hf e))

private theorem integers : ¬ embedsAdd (AddSubgroup.zmultiples (2 : ℤ)) := by
  rintro ⟨f, hf⟩
  let N := AddSubgroup.zmultiples (2 : ℤ)
  let p := QuotientAddGroup.mk' N
  have e : p (1+1) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    (Int.mem_zmultiples_iff.mpr (by decide))
  rw [map_add] at e
  have h := congrArg f e
  rw [map_add, map_zero] at h
  have z : f (p 1) = f 0 := by rw [map_zero]; omega
  have t : (1 : ℤ) ∈ N := (QuotientAddGroup.eq_zero_iff _).mp (hf z)
  exact (by decide : ¬ (2 : ℤ) ∣ 1) (Int.mem_zmultiples_iff.mp t)

def four : Finset P := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

def fourGroup : Subgroup P where
  carrier := {x | x ∈ four}
  one_mem' := by decide
  mul_mem' := by
    have h : ∀ a ∈ four, ∀ b ∈ four, a * b ∈ four := by decide
    exact fun {a b} ha hb => h a ha b hb
  inv_mem' := by
    have h : ∀ a ∈ four, a⁻¹ ∈ four := by decide
    exact fun {a} ha => h a ha

instance : fourGroup.Normal where
  conj_mem := by
    have h : ∀ a ∈ four, ∀ g : P, g * a * g⁻¹ ∈ four := by decide
    exact h

-- The normal four-group acts regularly on the four points.
private theorem symmetric (V : Subgroup P) [V.Normal]
    (hv : ∀ x, x ∈ V ↔ x ∈ four) : embeds V := by
  let H := MulAction.stabilizer P (0 : Fin 4)
  let f := (QuotientGroup.mk' V).comp H.subtype
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have h : (x.val⁻¹ * y.val) ∈ four := (hv _).mp (QuotientGroup.eq.mp he)
      have uniq : ∀ v ∈ four, v 0 = 0 → v = 1 := by decide
      have hx : x.val 0 = 0 := x.property
      have hy : y.val 0 = 0 := y.property
      apply Subtype.ext
      apply inv_mul_eq_one.mp
      apply uniq _ h
      change x.val.symm (y.val 0) = 0
      rw [hy, ← hx, Equiv.symm_apply_apply, hx]
    · intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V y
      have covers : ∀ i : Fin 4, ∃ v ∈ four, v 0 = i := by decide
      obtain ⟨v,hv',e⟩ := covers (g.symm 0)
      have fixed : g*v ∈ H := by
        change g (v 0) = 0
        rw [e, Equiv.apply_symm_apply]
      refine ⟨⟨g*v,fixed⟩, ?_⟩
      change QuotientGroup.mk' V (g*v) = QuotientGroup.mk' V g
      have t : QuotientGroup.mk' V v = 1 := (QuotientGroup.eq_one_iff _).mpr ((hv v).mpr hv')
      rw [map_mul, t, mul_one]
  let e := (MulEquiv.ofBijective f bij).symm
  exact ⟨H.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

theorem certificate :
    (∀ x, x ∈ doubleMap.ker ↔ x = 0 ∨ x = 2) ∧ embedsAdd doubleMap.ker ∧
    ¬ embeds centreQ ∧ ¬ embedsAdd (AddSubgroup.zmultiples (2 : ℤ)) ∧
    (∀ x, x ∈ dMap.ker ↔ x = 1 ∨ x = .r 2) ∧ embeds dMap.ker ∧
    (∀ x, x ∈ fourGroup ↔ x ∈ four) ∧ four.card = 4 ∧ embeds fourGroup := by
  refine ⟨?_, ?_, quaternion, integers, ?_, ?_,
    fun _ => Iff.rfl, by decide, symmetric fourGroup fun _ => Iff.rfl⟩
  · simp only [AddMonoidHom.mem_ker]; decide
  · let e := QuotientAddGroup.quotientKerEquivRange doubleMap
    exact ⟨doubleMap.range.subtype.comp e.toAddMonoidHom, Subtype.val_injective.comp e.injective⟩
  · simp only [MonoidHom.mem_ker]; decide
  · let e := QuotientGroup.quotientKerEquivRange dMap
    exact ⟨dMap.range.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check08
