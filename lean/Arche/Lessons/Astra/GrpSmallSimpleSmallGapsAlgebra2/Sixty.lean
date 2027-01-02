import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Family
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Products
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Numbers

/-! The order of the simple group, computed from the four terms of the induced character. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sixty

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


open Support Numbers
variable {G : Type*} [Group G] [Fintype G] {t : G}
variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, Representation.IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

theorem signed_degree {N d : ℕ} {u : ℤ} (pos : 0 < d) (sq : d ^ 2 ≤ N)
    (ne : d ≠ 1) (sg : u = 1 ∨ u = -1) (m : (4:ℤ) ∣ d + 3*u) :
    Allowed N (u*d) := by
  have b : (d:ℤ)^2 ≤ N := by exact_mod_cast sq
  rcases sg with rfl|rfl
  · rw [one_mul]; exact ⟨by omega,by omega,b⟩
  · rw [neg_one_mul]; exact ⟨by omega,by omega,by rwa [neg_sq]⟩

set_option maxHeartbeats 600000 in
include sep in
theorem order_with_characters [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (iso : Nonempty (C t ≃* Klein)) (all : ∀ x : G, orderOf x = 2 → IsConj t x)
    {r : ℕ} (ord : Nat.card G = 12*r) (odd : ¬2 ∣ r) (gt : 1 < r) : Nat.card G = 60 := by
  let d := fun i => finrank ℂ (W i)
  obtain ⟨j,triv,dj⟩ := Degrees.trivial_index R sep
  obtain ⟨z,hz,exp,norm,_⟩ := Expansion.coefficients R sep ht sz iso all
  have hj : z j = 1 := by exact_mod_cast (hz j).trans (triv t)
  obtain ⟨s⟩ := three hj norm
  let e := fun i => z i * (d i : ℤ)
  have allow (i) (hi : i ∈ support z j) : Allowed (Nat.card G) (e i) := by
    obtain ⟨pos,sq⟩ := Degrees.bound R sep i
    have ne : d i ≠ 1 := by
      intro h
      have ij : i = j := Degrees.unique R sep na h dj
      subst i
      simp [Support.support] at hi
    exact signed_degree pos sq ne (s.sign _ hi) (Degrees.restriction (R i) sz iso all (hz i))
  have four (x) := (exp x).trans (Products.four_terms R s triv hj x)
  have sum : e s.a + e s.b + e s.c = -1 := by
    have h := four 1
    have ne : ConjClasses.mk (1:G) ≠ ConjClasses.mk t :=
      fun h => (orderOf_eq_prime_iff.mp ht).2
        (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
    simp only [ite_eq_right ne,char_one] at h
    have h' : (0:ℤ) = 1 + e s.a + e s.b + e s.c := by
      unfold e d
      exact_mod_cast h
    omega
  have eq := Products.signed s d hj dj (Products.products R sep ht sz iso all hz)
  obtain ⟨a,b,c⟩ := s.members
  exact solve ord odd gt (allow _ a) (allow _ b) (allow _ c) sum eq

theorem order {H : Type*} [Group H] [Finite H] [IsSimpleGroup H]
    {x : H} (ht : orderOf x = 2) (sz : Nat.card (C x) = 4) : Nat.card H = 60 := by
  let := Fintype.ofFinite H
  have na := Orders.nonabelian ht sz
  obtain ⟨syl,iso,all,_,num⟩ := Four.certificate na ht sz
  obtain ⟨r,ord,odd,gt⟩ := Orders.size sz syl num
  obtain ⟨V,add,m,fd,Q,irr,distinct⟩ := Family.system H
  exact order_with_characters Q distinct na ht sz iso (fun y hy => all _ _ ht hy) ord odd gt

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sixty
