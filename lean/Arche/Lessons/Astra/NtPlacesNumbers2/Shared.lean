import Mathlib

/-! The cubic field needed for the third equation, with its power basis over the rationals. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Shared

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2


open Polynomial

structure Model (K : Type*) [Field K] [NumberField K] where
  t : 𝓞 K
  cube : t^3 = 6
  B : Basis (Fin 3) ℚ K
  powers : ∀ i, B i = (t : K)^i.val

theorem no_root (x : ℚ) : x^3 ≠ 6 := by
  intro h
  have int : IsIntegral ℤ x := IsIntegral.of_pow (n := 3) (by decide)
    (by rw [h]; exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℚ) 6))
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  have eq : a^3 = 6 := by
    rw [eq_intCast] at h
    exact_mod_cast h
  have bad : (a : ZMod 9)^3 = 6 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 9)) eq
  exact (by decide : ∀ x : ZMod 9, x^3 ≠ 6) a bad

theorem exists_model : ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (Model K) := by
  let f : ℚ[X] := X^3 - C 6
  have ir : Irreducible f := irreducible_X_pow_sub_C_of_prime (by decide) no_root
  let : Fact (Irreducible f) := ⟨ir⟩
  let L := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis ir.ne_zero
  have : FiniteDimensional ℚ L := Module.Finite.of_basis pb.basis
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let : NumberField L := NumberField.mk
  have h : (AdjoinRoot.root f)^3 = 6 := (root_X_pow_sub_C_pow 3 (6:ℚ)).trans (map_ofNat _ _)
  let t : 𝓞 L := ⟨AdjoinRoot.root f,IsIntegral.of_pow (n := 3) (by decide)
    (by rw [h]; exact_mod_cast (isIntegral_natCast (R := ℤ) (B := L) 6))⟩
  have dim : pb.dim = 3 := natDegree_X_pow_sub_C (6:ℚ)
  let e := (Fin.castOrderIso dim).toEquiv
  refine ⟨L,_,_,⟨⟨t,?_,pb.basis.reindex e,?_⟩⟩⟩
  · apply RingOfIntegers.ext; push_cast; exact h
  · intro i
    rw [Basis.reindex_apply,PowerBasis.basis_eq_pow]
    rfl

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

abbrev elem (a b c : ℤ) : 𝓞 K := a + b*m.t + c*m.t^2
abbrev rat (a b c : ℚ) : K := a + b*(m.t:K) + c*(m.t:K)^2

include m in
theorem degree : finrank ℚ K = 3 := by
  rw [finrank_eq_card_basis m.B,Fintype.card_fin]

theorem cube : (m.t:K)^3 = 6 := by
  simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) m.cube

theorem coe_elem (a b c : ℤ) : (elem m a b c : K) = rat m a b c := by
  unfold elem rat
  push_cast
  rfl

theorem spanQ (x : K) : ∃ a b c : ℚ, x = rat m a b c := by
  refine ⟨m.B.repr x 0,m.B.repr x 1,m.B.repr x 2,?_⟩
  simpa [Fin.sum_univ_succ,m.powers,Algebra.smul_def,rat,add_assoc] using (m.B.sum_repr x).symm

theorem repr (a b c : ℚ) (i : Fin 3) : m.B.repr (rat m a b c) i = ![a,b,c] i := by
  have v : rat m a b c = a • m.B 0 + b • m.B 1 + c • m.B 2 := by
    simp [rat,Algebra.smul_def,m.powers]
  rw [v]
  fin_cases i <;> simp

theorem coeffs {a b c d e f : ℤ} (h : elem m a b c = elem m d e f) :
    a = d ∧ b = e ∧ c = f := by
  have hr := congrArg (fun x : 𝓞 K => (x:K)) h
  change (elem m a b c : K) = (elem m d e f : K) at hr
  rw [coe_elem,coe_elem] at hr
  have aux (i) := congrArg (fun x => m.B.repr x i) hr
  simp only [repr] at aux
  exact ⟨Int.cast_injective (α := ℚ) (aux 0),Int.cast_injective (α := ℚ) (aux 1),
    Int.cast_injective (α := ℚ) (aux 2)⟩

end Arche.Lessons.Astra.NtPlacesNumbers2.Shared
