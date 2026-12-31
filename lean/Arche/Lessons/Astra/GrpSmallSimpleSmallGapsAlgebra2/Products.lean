import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Expansion
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Degrees
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Support

/-! Steps 2 and 4. Reduce both character formulas to the same three nontrivial indices. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Products

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

open Arche.Lessons.Characters.Shared (cl same coeff expand conjugate size_ne deg_ne)

open Support
variable {G : Type*} [Group G] [Fintype G] {t : G}
variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, Representation.IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

variable {z : ConjClasses G → ℤ} {j : ConjClasses G}

omit [∀ i, FiniteDimensional ℂ (W i)] [∀ i, Representation.IsIrreducible (R i)] in
/-- The four-term expression for the induced difference, as a function on all of G. -/
theorem four_terms (s : Three z j) (triv : ∀ x, (R j).character x = 1) (hj : z j = 1)
    (x : G) : (∑ i, (z i : ℂ) * (R i).character x) =
      1 + (z s.a : ℂ) * (R s.a).character x + (z s.b : ℂ) * (R s.b).character x +
        (z s.c : ℂ) * (R s.c).character x := by
  rw [s.reduce _ (by intro i h; simp [h]),hj,triv]
  simp [add_assoc]

include sep in
theorem products (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (iso : Nonempty (C t ≃* Klein)) (all : ∀ x : G, orderOf x = 2 → IsConj t x)
    (hz : ∀ i, (z i : ℂ) = (R i).character t) :
    (Nat.card G : ℂ) *
      (∑ i, (z i : ℂ) * z i * z i / (finrank ℂ (W i) : ℂ)) = 32 := by
  have e := CountProducts.countProducts R sep t t t
  dsimp only at e
  rw [Pairs.two ht sz iso all] at e
  simp only [← hz,map_intCast,char_one] at e
  have c : ((cl (ConjClasses.mk t)).card : ℂ) * 4 = Nat.card G := by
    exact_mod_cast Pairs.size sz
  have p : ((cl (ConjClasses.mk t)).card : ℂ) * (cl (ConjClasses.mk t)).card /
      (Nat.card G : ℂ) = (Nat.card G : ℂ) / 16 := by
    apply (div_eq_iff size_ne).mpr
    rw [← c]
    ring
  rw [p] at e
  linear_combination -16 * e

theorem signed {ι : Type*} [Fintype ι] {z : ι → ℤ} {j : ι} (s : Three z j)
    (d : ι → ℕ) {N : ℕ} (hj : z j = 1) (dj : d j = 1)
    (prod : (N : ℂ) * (∑ i, (z i : ℂ) * z i * z i / (d i : ℂ)) = 32) :
    let e := fun i => z i * (d i : ℤ)
    (N : ℝ) * (1 + 1/(e s.a : ℝ) + 1/(e s.b : ℝ) + 1/(e s.c : ℝ)) = 32 := by
  intro e
  have f (i) (hi : i ∈ support z j) :
      (z i : ℂ) * z i * z i / (d i : ℂ) = 1/(e i : ℂ) := by
    rcases s.sign i hi with h|h <;> simp [e,h,div_neg,neg_div]
  obtain ⟨ha,hb,hc⟩ := s.members
  rw [s.reduce _ (by intro i h; simp [h]),f s.a ha,f s.b hb,f s.c hc,hj,dj] at prod
  norm_num only [Int.cast_one,Nat.cast_one,one_mul,div_one] at prod
  apply Complex.ofReal_injective
  push_cast
  rw [add_assoc,add_assoc]
  simpa only [add_assoc] using prod

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Products
