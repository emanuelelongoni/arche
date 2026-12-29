import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Induction
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Pairs

/-! Steps 1–2. The inner product with an irreducible character is its value at the involution. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Expansion

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

open Arche.Lessons.Characters.Shared (cl same coeff expand conjugate size_ne deg_ne)

open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Induction (theta evaluation integral)
variable {G : Type*} [Group G] [Fintype G] {t : G}

private theorem signs (s : Multiset ℂ) (h : ∀ a ∈ s, a = 1 ∨ a = -1) :
    ∃ n : ℤ, (n : ℂ) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨n,hn⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rcases h a (Multiset.mem_cons_self _ _) with rfl|rfl
    · exact ⟨1+n,by simp [hn]⟩
    · exact ⟨-1+n,by simp [hn]⟩

omit [Fintype G] in
theorem trace_integer {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (ht : orderOf t = 2) :
    ∃ n : ℤ, (n : ℂ) = ρ.character t := by
  rw [character,Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply signs
  intro a ha
  obtain ⟨v,hv⟩ := Module.End.hasEigenvalue_iff_isRoot_charpoly .. |>.2
    (Polynomial.isRoot_of_mem_roots ha) |>.exists_hasEigenvector
  apply sq_eq_one_iff.mp
  apply smul_left_injective (R := ℂ) hv.2
  change a^2 • v = (1:ℂ) • v
  rw [← hv.pow_apply,← map_pow,← ht,pow_orderOf_eq_one,map_one,one_smul]
  rfl

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, Representation.IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

omit [∀ i, Representation.IsIrreducible (R i)] in
theorem coefficient (ht : orderOf t = 2) (sz : Nat.card (C t) = 4) (f : G → ℂ)
    (val : ∀ x, f x = if ConjClasses.mk x = ConjClasses.mk t then 4 else 0)
    (i : ConjClasses G) : coeff R f i = (R i).character t := by
  unfold coeff
  simp only [val,ite_mul,zero_mul,← sum_filter]
  rw [sum_congr rfl (g := fun _ => 4 * (R i).character t) (fun x hx => by
    rw [← conjugate,same (R i) x t (mem_filter.mp hx).2,conjugate,inv_self ht])]
  rw [sum_const,nsmul_eq_mul]
  change (Nat.card G : ℂ)⁻¹ * (((cl (ConjClasses.mk t)).card : ℂ) * (4 * (R i).character t)) = _
  rw [← mul_assoc ((cl (ConjClasses.mk t)).card : ℂ)]
  have c : ((cl (ConjClasses.mk t)).card : ℂ) * 4 = Nat.card G := by
    exact_mod_cast Pairs.size sz
  rw [c,inv_mul_cancel_left₀ size_ne]

include sep in
theorem integral_expansion (S : Subgroup G) (μ : S →* ℂˣ) :
    ∃ z : ConjClasses G → ℤ, (∀ i, (z i : ℂ) = coeff R (theta S μ) i) ∧
      ∀ x, theta S μ x = ∑ i, (z i : ℂ) * (R i).character x := by
  choose z hz using fun i => integral S μ (R i)
  refine ⟨z,hz,fun x => ?_⟩
  have invariant : ∀ a b, ConjClasses.mk a = ConjClasses.mk b → theta S μ a = theta S μ b :=
    fun a b h => congrArg₂ (· - ·) (same _ a b h) (same _ a b h)
  exact (expand R sep _ invariant x).trans
    (sum_congr rfl fun i _ => congrArg (· * (R i).character x) (hz i).symm)

include sep in
theorem coefficients (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (iso : Nonempty (C t ≃* Klein)) (all : ∀ x : G, orderOf x = 2 → IsConj t x) :
    ∃ z : ConjClasses G → ℤ, (∀ i, (z i : ℂ) = (R i).character t) ∧
      (∀ x, (if ConjClasses.mk x = ConjClasses.mk t then (4:ℂ) else 0) =
        ∑ i, (z i : ℂ) * (R i).character x) ∧
      ∑ i, (z i)^2 = 4 ∧ ∑ i, z i * (finrank ℂ (W i) : ℤ) = 0 := by
  obtain ⟨μ,sg,ex⟩ := Sign.exists_sign iso
  have val := evaluation sz iso all μ sg ex
  obtain ⟨a,ha,exp⟩ := integral_expansion R sep _ μ
  choose z hz using fun i => trace_integer (R i) ht
  have eq : a = z := funext fun i => Int.cast_injective (α := ℂ)
    ((ha i).trans ((coefficient R ht sz _ val i).trans (hz i).symm))
  subst a
  have f (x) := (val x).symm.trans (exp x)
  refine ⟨z,hz,f,?_,?_⟩
  · have h := (f t).symm
    simp only [ite_true,← hz,← sq] at h
    exact_mod_cast h
  · have ne : ConjClasses.mk (1:G) ≠ ConjClasses.mk t :=
      fun h => (orderOf_eq_prime_iff.mp ht).2
        (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
    have h := (f 1).symm
    simp only [ite_eq_right ne,char_one] at h
    exact_mod_cast h

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Expansion
