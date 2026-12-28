import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Counting
abbrev I := Fin 2 × Fin 2
abbrev P := Equiv.Perm I
def same (x y : P) := ∃ k, ∀ i, x i = y (k + i)

def shifts : Subgroup P where
  carrier := Set.range (fun k : I => Equiv.addLeft k)
  one_mem' := ⟨0,Equiv.ext fun i => zero_add i⟩
  mul_mem' := by
    rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
    exact ⟨k+l,Equiv.ext fun i => add_assoc k l i⟩
  inv_mem' := by
    rintro _ ⟨k,rfl⟩
    exact ⟨-k,by apply Equiv.ext; intro i; simp [Equiv.addLeft]⟩

def Claim := Nat.card shifts = 4 ∧ Nat.card (P ⧸ shifts) = 6 ∧
    ∀ x y : P, same x y ↔ (y : P ⧸ shifts) = x

lemma count : Claim := by
  let f : I → shifts := fun k => ⟨Equiv.addLeft k,k,rfl⟩
  have b : Function.Bijective f := by
    constructor
    · intro k l e
      have h : k + 0 = l + 0 := DFunLike.congr_fun (congrArg Subtype.val e) 0
      simpa using h
    · rintro ⟨_,k,rfl⟩
      exact ⟨k,rfl⟩
  have size : Nat.card shifts = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective f b)]
    simp [I]
  have all : Nat.card P = 24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    simp [I,Nat.factorial]
  have c := shifts.card_eq_card_quotient_mul_card_subgroup
  rw [size,all] at c
  refine ⟨size,by omega,fun x y => ?_⟩
  rw [QuotientGroup.eq]
  change _ ↔ ∃ k, Equiv.addLeft k = y⁻¹ * x
  apply exists_congr
  intro k
  rw [eq_comm,inv_mul_eq_iff_eq_mul]
  exact ⟨fun h => Equiv.ext h,fun h i => DFunLike.congr_fun h i⟩
end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane2.Counting
