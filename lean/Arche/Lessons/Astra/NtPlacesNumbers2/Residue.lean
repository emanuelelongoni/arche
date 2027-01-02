import Arche.Lessons.Astra.NtPlacesNumbers2.Basis
import Arche.Lessons.Astra.NtPlacesNumbers2.Primitive
import Arche.Lessons.Astra.NtPlacesNumbers2.Delta
import Arche.Lessons.Astra.NtPlacesNumbers2.IdealCube

/-! A prime ideal containing a primitive linear factor has prime norm, and its membership test depends only on that prime. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Residue

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Ideal Delta
variable {K : Type*} [Field K] [NumberField K] (m : Model K)

variable {x y : ℤ}

theorem finite_field {F : Type*} [Field F] [Finite F] (q : 𝓞 K →+* F)
    (sur : Surjective q) (cop : Primitive.cop x y) (zero : q (lin m x y) = 0) :
    (Nat.card F).Prime ∧ ∀ a b c : ℤ, q (elem m a b c) = 0 ↔
      (Nat.card F : ℤ) ∣ a*y^2 - b*x*y + c*x^2 := by
  let p := ringChar F
  have pr : p.Prime := CharP.char_is_prime F _
  let : Fact p.Prime := ⟨pr⟩
  have z : (x : F) + (y : F)*q m.t = 0 := by
    simpa only [lin,map_add,map_intCast,map_mul] using zero
  have ne : (y : F) ≠ 0 := by
    intro h
    have e : (x:F) = 0 := by simpa [h] using z
    exact cop p pr ⟨(CharP.intCast_eq_zero_iff F p _).mp e,
      (CharP.intCast_eq_zero_iff F p _).mp h⟩
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have image : f (-(x:ZMod p) / (y:ZMod p)) = q m.t := by
    rw [map_div₀,map_neg,map_intCast,map_intCast,div_eq_iff ne]
    linear_combination -z
  have onto : Surjective f := by
    intro u
    obtain ⟨v,rfl⟩ := sur u
    obtain ⟨a,b,c,rfl⟩ := Basis.spanZ m v
    let r := -(x:ZMod p) / (y:ZMod p)
    refine ⟨a + b*r + c*r^2,?_⟩
    simp only [elem,r,map_add,map_mul,map_intCast,map_pow,image]
  have size : Nat.card F = p := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨ZMod.castHom_injective F,onto⟩),
      Nat.card_eq_fintype_card,ZMod.card]
  rw [size]
  refine ⟨pr,fun a b c => ?_⟩
  rw [← CharP.intCast_eq_zero_iff F p]
  have e : (y:F)*q m.t = -(x:F) := by linear_combination z
  have eq : (y:F)^2 * q (elem m a b c) = ((a*y^2 - b*x*y + c*x^2:ℤ):F) := by
    simp only [elem,map_add,map_mul,map_intCast,map_pow]
    push_cast
    linear_combination ((b:F)*y + (c:F)*((y:F)*q m.t - x)) * e
  rw [← eq, mul_eq_zero, or_iff_right (pow_ne_zero _ ne)]

theorem prime_data (cop : Primitive.cop x y) (P : Ideal (𝓞 K)) (pr : Prime P)
    (dvd : P ∣ Ideal.span {lin m x y}) :
    (absNorm P).Prime ∧ ∀ a b c : ℤ, elem m a b c ∈ P ↔
      (absNorm P : ℤ) ∣ a*y^2 - b*x*y + c*x^2 := by
  have nz : P ≠ ⊥ := pr.ne_zero
  have : P.IsMaximal := (isPrime_of_prime pr).isMaximal nz
  let : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  have : Finite ((𝓞 K) ⧸ P) := finiteQuotientOfFreeOfNeBot _ nz
  have z := (span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp dvd)
  have data := finite_field m (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective cop
    (Ideal.Quotient.eq_zero_iff_mem.mpr z)
  simpa only [absNorm_eq_natCard,Ideal.Quotient.eq_zero_iff_mem] using data

theorem regular (cop : Primitive.cop x y) : IdealCube.regular (Ideal.span {lin m x y}) := by
  intro P hp dp
  obtain ⟨prime,mem⟩ := prime_data m cop P hp dp
  refine ⟨prime,fun Q hq dq e => ?_⟩
  obtain ⟨_,mem'⟩ := prime_data m cop Q hq dq
  ext u
  obtain ⟨a,b,c,rfl⟩ := Basis.spanZ m u
  rw [mem',mem,e]

end Arche.Lessons.Astra.NtPlacesNumbers2.Residue
