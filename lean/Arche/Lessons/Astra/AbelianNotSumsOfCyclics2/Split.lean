import Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Sum
import Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Quotient
import Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Properties

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Split

open Arche.Lessons.Astra.AbelianNotSumsOfCyclics1 Torsion Cardinal
open scoped DirectSum

universe u

theorem obstruction (x : P) (p : Nat.Primes) (h : x p ≠ 0) :
    ¬ ∃ y : P, p.val • y = x := by
  rintro ⟨y,rfl⟩
  apply h
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma vanish (x : P) (h : ∀ p : Nat.Primes, ∃ y : P, p.val • y = x) : x = 0 := by
  funext p
  exact by_contra fun hp => obstruction x p hp (h p)

theorem nonsplit : ¬ ∃ C : AddSubgroup P, IsCompl T C := by
  rintro ⟨C,h⟩
  let e : (P ⧸ T) ≃+ C := (Submodule.quotientEquivOfIsCompl _ _
    (AddSubgroup.toIntSubmodule.isCompl h)).toAddEquiv
  obtain ⟨_,hnt,div⟩ := Quotient.quotient
  obtain ⟨z,hz⟩ := exists_ne (0 : P ⧸ T)
  refine hz (e.injective ?_)
  rw [map_zero]
  apply Subtype.ext
  apply vanish
  intro p
  obtain ⟨y,hy⟩ := div z p.val p.property.pos
  exact ⟨(e y).val,congrArg Subtype.val ((map_nsmul e _ _).symm.trans (congrArg e hy))⟩

theorem noniso : ¬ Nonempty ((T × (P ⧸ T)) ≃+ P) := by
  rintro ⟨e⟩
  obtain ⟨_,hnt,div⟩ := Quotient.quotient
  obtain ⟨z,hz⟩ := exists_ne (0 : P ⧸ T)
  apply hz
  suffices h : ((0,z) : T × (P ⧸ T)) = 0 from congrArg Prod.snd h
  apply e.injective
  rw [map_zero]
  apply vanish
  intro p
  obtain ⟨y,hy⟩ := div z p.val p.property.pos
  exact ⟨e (0,y),by rw [← map_nsmul,Prod.smul_mk,smul_zero,hy]⟩

lemma not_fg : ¬ AddGroup.FG P := by
  classical
  intro h
  have : Module.Finite ℤ P := Module.Finite.iff_addGroup_fg.mpr h
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ P
  let enc : Set Nat.Primes → P := fun A p => if p ∈ A then 1 else 0
  have hi : Function.Injective enc := by
    intro A B e
    ext p
    have : Fact p.val.Prime := ⟨p.property⟩
    have eq := congrFun e p
    by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [enc,a,b] at eq ⊢
  have : Countable P := Function.Surjective.countable hf
  have hle : #(Set Nat.Primes) ≤ #Nat.Primes :=
    (mk_le_of_injective hi).trans (mk_le_aleph0.trans (aleph0_le_mk _))
  rw [mk_set] at hle
  exact (cantor _).not_ge hle

theorem not_cyclic_sum {ι : Type u} (x : ι → P) : ¬ Properties.BasisC x := by
  intro h
  have hc := (Properties.certificate x h).2.1
  exact nonsplit ⟨_,AddSubgroup.toIntSubmodule.symm.isCompl hc⟩

theorem certificate :
    (∀ x : P, x ∈ T ↔ {p | x p ≠ 0}.Finite) ∧
    (Nonempty (T ≃+ ⨁ p : Nat.Primes, ZMod p.val) ∧
      ∀ p : Nat.Primes, IsAddCyclic (ZMod p.val)) ∧
    (∀ (x : P) (p : Nat.Primes), x p ≠ 0 → ¬ ∃ y : P, p.val • y = x) ∧
    (∀ x : P, (∀ p : Nat.Primes, ∃ y : P, p.val • y = x) → x = 0) ∧
    ((∀ x : P ⧸ T, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) ∧
      Nontrivial (P ⧸ T) ∧ ∀ x : P ⧸ T, ∀ n : ℕ, 0 < n → ∃ y : P ⧸ T, n • y = x) ∧
    (¬ ∃ C : AddSubgroup P, IsCompl T C) ∧
    ((∃ C : AddSubgroup P, IsCompl T C) ↔ ∃ r : P →+ T, ∀ t : T, r t.val = t) ∧
    (¬ ∃ r : P →+ T, ∀ t : T, r t.val = t) ∧
    (¬ Nonempty ((T × (P ⧸ T)) ≃+ P)) ∧
    (∀ {ι : Type u} (x : ι → P), ¬ Properties.BasisC x) ∧
    ¬ AddGroup.FG P ∧ ¬ (∀ x : P, ∀ n : ℕ, 0 < n → ∃ y : P, n • y = x) := by
  refine ⟨finite_support,Sum.sum,obstruction,vanish,Quotient.quotient,nonsplit,
    complement_iff T,fun h => nonsplit ((complement_iff T).mpr h),noniso,
    fun {_} => not_cyclic_sum,not_fg,?_⟩
  intro h
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact obstruction (fun _ => 1) p (one_ne_zero : (1 : ZMod 2) ≠ 0) (h _ _ p.property.pos)

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Split
