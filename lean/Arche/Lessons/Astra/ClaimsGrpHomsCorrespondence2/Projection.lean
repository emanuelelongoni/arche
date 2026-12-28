import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Projection
noncomputable section
open QuotientGroup
open scoped Pointwise
variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

theorem element (H K : Subgroup G) (h : N ≤ H) (k : N ≤ K) :
    (∀ x : G, x ∈ H ↔ mk' N x ∈ H.map (mk' N)) ∧
    (H ⊓ K).map (mk' N) = H.map (mk' N) ⊓ K.map (mk' N) := by
  constructor
  · intro x
    rw [← Subgroup.mem_comap,comap_map_mk',sup_eq_right.mpr h]
  apply Subgroup.comap_injective (mk'_surjective N)
  rw [Subgroup.comap_inf,comap_map_mk',comap_map_mk',comap_map_mk',
    sup_eq_right.mpr h,sup_eq_right.mpr k,sup_eq_right.mpr (le_inf h k)]

theorem roundTrip (H : Subgroup G) :
    ((H.map (mk' N)).comap (mk' N) : Set G) = (H : Set G) * (N : Set G) ∧
    ((H.map (mk' N)).comap (mk' N) = H ↔ N ≤ H) := by
  rw [comap_map_mk',sup_eq_right]
  exact ⟨by rw [sup_comm]; exact Set.ext fun _ => Subgroup.mem_sup_of_normal_right,Iff.rfl⟩

open Matrix
theorem determinant (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Subgroup ℝˣ ≃o Set.Ici
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) ℝ →* GeneralLinearGroup (Fin n) ℝ).range,
      (∀ K, (e K).val = K.comap GeneralLinearGroup.det) ∧
      ∀ H, e.symm H = H.val.map GeneralLinearGroup.det := by
  have : NeZero n := ⟨by omega⟩
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  let f : GeneralLinearGroup (Fin n) ℝ →* ℝˣ := GeneralLinearGroup.det
  have surj : Function.Surjective f := GeneralLinearGroup.det_surjective
  let e : Subgroup ℝˣ ≃o Set.Ici f.ker := {
    toFun K := ⟨K.comap f,fun x hx => by
      rw [Subgroup.mem_comap,MonoidHom.mem_ker.mp hx]; exact K.one_mem⟩
    invFun H := H.val.map f
    left_inv := Subgroup.map_comap_eq_self_of_surjective surj
    right_inv H := Subtype.ext (by
      change (H.val.map f).comap f = H.val
      rw [Subgroup.comap_map_eq,sup_eq_left.mpr H.property])
    map_rel_iff' := Subgroup.comap_le_comap_of_surjective surj }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩


def Abelian (X : Type*) [Group X] := ∀ x y : X, x*y = y*x

open Equiv
abbrev S := Perm (Fin 3)
abbrev A := alternatingGroup (Fin 3)

theorem inside (H : Subgroup G) (_ : N ≤ H) :
    (Abelian H → Abelian (H ⧸ N.subgroupOf H)) ∧
    (IsCyclic H → IsCyclic (H ⧸ N.subgroupOf H)) ∧
    IsCyclic A ∧ IsCyclic (S ⧸ A) ∧ ¬ Abelian S := by
  have a : Nat.card A = 3 := by rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have s : Nat.card S = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
  have d := Subgroup.card_eq_card_quotient_mul_card_subgroup A
  rw [a,s] at d
  change 6 = Nat.card (S ⧸ A) * 3 at d
  have c : Nat.card (S ⧸ A) = 2 := by omega
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨?_,?_,isCyclic_of_prime_card a,isCyclic_of_prime_card c,?_⟩
  · rintro comm x y
    obtain ⟨u,rfl⟩ := mk'_surjective (N.subgroupOf H) x
    obtain ⟨v,rfl⟩ := mk'_surjective (N.subgroupOf H) y
    rw [← map_mul,comm, map_mul]
  · intro cyc
    exact isCyclic_of_surjective _ (mk'_surjective (N.subgroupOf H))
  intro comm
  exact (by decide : (swap 0 1 : S)*swap 1 2 ≠ swap 1 2 * swap 0 1) (comm _ _)
end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Projection
