import Arche.Lessons.Sylow.FrattiniFiniteNormal
import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Nat.Prime.Factorial

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Actions
open Subgroup MulAction Equiv Equiv.Perm
open scoped Pointwise
open Arche.Lessons.Sylow

variable {G : Type*} [Group G]

theorem fixed_coset (S T : Subgroup G) (g : G) :
    (∀ t ∈ T, (↑(t*g) : G ⧸ S) = ↑g) ↔ T ≤ MulAut.conj g • S := by
  change _ ↔ ∀ ⦃t : G⦄, t ∈ T → t ∈ MulAut.conj g • S
  simp only [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv, mul_assoc]
  exact ⟨fun h t ht => QuotientGroup.eq.mp (h t ht).symm,
    fun h t ht => (QuotientGroup.eq.mpr (h ht)).symm⟩

variable [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem correct (K : Subgroup G) [K.Normal] (S : Sylow p K) (g : G) :
    ∃ k ∈ K, ∃ h : G, (fun x => h*x*h⁻¹) '' (S.toSubgroup.map K.subtype : Set G) =
      (S.toSubgroup.map K.subtype : Set G) ∧ g = k*h :=
  (FrattiniFiniteNormal.frattini hp.out K S).2 g

theorem every_p_subgroup (S : Sylow p G) (T : Subgroup G) (k : ℕ)
    (ht : Nat.card T = p^k) : ∃ g : G, T ≤ MulAut.conj g • S.toSubgroup :=
  ConjugateAndCounted.containment S T (IsPGroup.of_card ht)

theorem show_it_for_one (S : Sylow p G) :
    (IsCyclic S → ∀ T : Sylow p G, IsCyclic T) ∧
    ((∀ x y : S, x*y = y*x) → ∀ T : Sylow p G, ∀ x y : T, x*y = y*x) ∧
    (∀ K : Subgroup G, K.Normal → S.toSubgroup ≤ K → ∀ T : Sylow p G, T.toSubgroup ≤ K) ∧
    (S.Normal ↔ ∀ T : Sylow p G, T = S) := by
  refine ⟨fun _ T => isCyclic_of_surjective (S.equiv T) (S.equiv T).surjective,
    ?_,?_,⟨?_,?_⟩⟩
  · intro h T x y
    apply (S.equiv T).symm.injective
    rw [map_mul,map_mul,h]
  · intro K h sub T
    obtain ⟨g,rfl⟩ := ConjugateAndCounted.conjugacy S T
    rintro _ ⟨y,hy,rfl⟩
    exact h.conj_mem y (sub hy) g
  · intro h T
    let := S.unique_of_normal h
    exact Subsingleton.elim _ _
  · intro h
    let : Subsingleton (Sylow p G) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact S.normal_of_subsingleton

theorem moving_the_conjugates (S T : Sylow p G) :
    let X := orbit G S
    (∀ R : X, R ∈ fixedPoints S.toSubgroup X ↔ R.val = S) ∧
    Nat.card X ≡ 1 [MOD p] ∧
    (∃ R : X, R ∈ fixedPoints T.toSubgroup X) ∧
    ∀ R : X, R ∈ fixedPoints T.toSubgroup X → R.val = T := by
  intro X
  have test (P : Sylow p G) (R : X) : R ∈ fixedPoints P.toSubgroup X ↔ R.val = P := by
    have e : R ∈ fixedPoints P.toSubgroup X ↔ R.val ∈ fixedPoints P.toSubgroup (Sylow p G) :=
      forall_congr' fun _ => Subtype.ext_iff
    rw [e, P.toSubgroup.sylow_mem_fixedPoints_iff, ← inf_eq_left,
      P.isPGroup.inf_normalizer_sylow R.val, inf_eq_left]
    exact ⟨fun h => Sylow.ext (P.maximal_isPGroup.eq_of_ge R.val.isPGroup h),
      fun h => by rw [h]⟩
  have one := S.isPGroup.card_modEq_card_fixedPoints X
  have single : fixedPoints S.toSubgroup X = {⟨S,mem_orbit_self S⟩} := by
    ext R
    rw [test,Set.mem_singleton_iff,Subtype.ext_iff]
  rw [single,Nat.card_unique (α := ({⟨S,mem_orbit_self S⟩} : Set X))] at one
  refine ⟨test S,one,?_,fun R => (test T R).mp⟩
  have mod := (T.isPGroup.card_modEq_card_fixedPoints X).symm.trans one
  have ne : Nat.card (fixedPoints T.toSubgroup X) ≠ 0 := by
    intro h
    rw [h] at mod
    exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp mod.symm)
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ne)).1

theorem p_things (P : Subgroup (Perm (Fin p))) :
    (∃ S : Sylow p (Perm (Fin p)), S.toSubgroup = P) ↔
      ∃ σ : Perm (Fin p), σ.IsCycle ∧ σ.supportFinset.card = p ∧ P = zpowers σ := by
  have pos := hp.out.pos
  have size : Nat.card (Perm (Fin p)) = p^1 * (p-1).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,pow_one]
    exact (congrArg Nat.factorial (Nat.sub_add_cancel pos)).symm.trans
      ((Nat.factorial_succ _).trans (by rw [Nat.sub_add_cancel pos]))
  rw [(ConjugateAndCounted.fullOrder size (by rw [hp.out.dvd_factorial]; omega)).2 P]
  rw [pow_one]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [h])
    have o : orderOf x.val = p := by rw [Subgroup.orderOf_coe,hx]
    have cy := isCycle_of_prime_order'' (σ := x.val) (by simpa using hp.out) (by simpa using o)
    refine ⟨x.val,cy,cy.orderOf.symm.trans o,?_⟩
    exact (eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers,h,o])).symm
  · rintro ⟨σ,c,h,rfl⟩
    rw [Nat.card_zpowers,c.orderOf,h]

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy2.Actions
