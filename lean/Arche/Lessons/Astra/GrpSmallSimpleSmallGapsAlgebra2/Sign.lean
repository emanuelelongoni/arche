import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

/-! Step 1. A nontrivial sign and the four elements taking an involution to any prescribed conjugate. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sign

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


abbrev B := Multiplicative (ZMod 2)

def sign : B →* ℂˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    by_cases h : x = 1
    · simp [h]
    by_cases k : y = 1
    · simp [k]
    have eq : ∀ a b : B, a ≠ 1 → b ≠ 1 → a*b = 1 := by decide
    simp [h,k,eq x y h k]

variable {G : Type*} [Group G]

theorem exists_sign (iso : Nonempty (G ≃* Klein)) :
    ∃ μ : G →* ℂˣ, (∀ x, μ x = 1 ∨ μ x = -1) ∧ ∃ x, μ x = -1 := by
  obtain ⟨e⟩ := iso
  let μ := sign.comp ((MonoidHom.fst B B).comp e.toMonoidHom)
  refine ⟨μ,?_,e.symm (Multiplicative.ofAdd 1,1),?_⟩
  · intro x
    change (if (e x).1 = 1 then (1 : ℂˣ) else -1) = 1 ∨
      (if (e x).1 = 1 then (1 : ℂˣ) else -1) = -1
    split <;> simp
  · change sign (e (e.symm (Multiplicative.ofAdd 1,1))).1 = -1
    rw [MulEquiv.apply_symm_apply]
    simp [sign, show (Multiplicative.ofAdd 1 : B) ≠ 1 by decide]

variable [Fintype G]

theorem values (μ : G →* ℂˣ) (sg : ∀ x, μ x = 1 ∨ μ x = -1)
    (ex : ∃ x, μ x = -1) (sz : Nat.card G = 4) :
    (∑ x, (1 - (μ x : ℂ))) = 4 ∧ (univ.filter fun x => μ x = -1).card = 2 := by
  obtain ⟨a,ha⟩ := ex
  have van : (∑ x, (μ x : ℂ)) = 0 := by
    have e := Equiv.sum_comp (Equiv.mulLeft a) (fun x => (μ x : ℂ))
    simp [ha] at e
    linear_combination -e / 2
  have sum : (∑ x, (1 - (μ x : ℂ))) = 4 := by
    rw [sum_sub_distrib,van,sum_const,card_univ,Fintype.card_eq_nat_card,sz]
    norm_num
  refine ⟨sum,?_⟩
  have f (x : G) : 1 - (μ x : ℂ) = if μ x = -1 then 2 else 0 := by
    have n : (1 : ℂˣ) ≠ -1 := fun h => by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) h
      norm_num at this
    rcases sg x with h|h <;> norm_num [h,n]
  simp_rw [f] at sum
  rw [← sum_filter,sum_const,nsmul_eq_mul] at sum
  have e : ((univ.filter fun x => μ x = -1).card : ℂ) = 2 := by linear_combination sum / 2
  exact_mod_cast e

theorem fiber {x y : G} (c : IsConj x y) :
    (univ.filter fun g => g*x*g⁻¹ = y).card = Nat.card (C x) := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp c
  let F := univ.filter fun g => g*x*g⁻¹ = u*x*u⁻¹
  let f : C x → F := fun a => ⟨u*a.val,mem_filter.mpr ⟨mem_univ _,by
    have h := (mem_centralizer_singleton_iff.mp a.property).eq
    rw [mul_inv_rev, mul_assoc u a.val x,h]; group⟩⟩
  have inj : Injective f := fun _ _ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  have sur : Surjective f := by
    rintro ⟨g,hg⟩
    have eq := (mem_filter.mp hg).2
    have h : u⁻¹*g ∈ C x := by
      apply mem_centralizer_singleton_iff.mpr
      change u⁻¹*g*x = x*(u⁻¹*g)
      calc
        _ = u⁻¹*(g*x*g⁻¹)*g := by group
        _ = _ := by rw [eq]; group
    exact ⟨⟨u⁻¹*g,h⟩,Subtype.ext (mul_inv_cancel_left u g)⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using e

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sign
