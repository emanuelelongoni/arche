import Arche.Lessons.CertFour.PermCycles.Regular
namespace Arche.Lessons.Astra.PermutationsCayley1.Shared
open Equiv Equiv.Perm
open Arche.Lessons.CertFour.PermCycles.Regular
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Partition includes length-one cycles even for the identity. -/
def Data (g : G) (f : Perm G) : Prop :=
  (∀ x, f x = x ↔ g = 1) ∧
  f.partition.parts = Multiset.replicate (Fintype.card G / orderOf g) (orderOf g) ∧
  sign f = (-1 : ℤˣ) ^ ((orderOf g - 1) * (Fintype.card G / orderOf g)) ∧
  (sign f = -1 ↔ Even (orderOf g) ∧ Odd (Fintype.card G / orderOf g))

theorem uniform (g : G) (f : Perm G) (fix : ∀ x, f x = x ↔ g = 1)
    (sizes : ∀ x, Nat.card {y : G // f.SameCycle x y} = orderOf g) : Data g f := by
  have pos := orderOf_pos g
  have par : Odd (orderOf g - 1) ↔ Even (orderOf g) := by
    rw [Nat.odd_iff,Nat.even_iff]; omega
  suffices h : f.partition.parts = Multiset.replicate (Fintype.card G / orderOf g) (orderOf g) ∧
      sign f = (-1 : ℤˣ) ^ ((orderOf g - 1) * (Fintype.card G / orderOf g)) by
    refine ⟨fix,h.1,h.2,?_⟩
    rw [h.2,neg_one_pow_eq_neg_one_iff_odd (by decide),Nat.odd_mul,par]
  by_cases h : g = 1
  · have e : f = 1 := Equiv.ext fun x => (fix x).mpr h
    simp [h,e,parts_partition]
  have moved (x : G) : f x ≠ x := mt (fix x).mp h
  have full : f.supportFinset = Finset.univ := by ext x; simp [moved x]
  have ct : f.cycleType = Multiset.replicate f.cycleType.card (orderOf g) := by
    refine Multiset.eq_replicate.mpr ⟨rfl, fun k hk => ?_⟩
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hk
    have hc' : c ∈ f.cycleFactorsFinset := hc
    obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_supportFinset
    change c.supportFinset.card = _
    rw [cycle_is_cycleOf hx hc']
    have e : {y : G | f.SameCycle x y} = ↑(f.cycleOf x).supportFinset := by
      ext y
      exact (mem_supportFinset_cycleOf_iff' (moved x)).symm
    have a := sizes x
    change Nat.card ↥{y : G | f.SameCycle x y} = _ at a
    rw [e] at a
    simpa only [Nat.card_eq_fintype_card, Finset.coe_sort_coe, Fintype.card_coe] using a
  have n := f.sum_cycleType
  rw [ct, Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,full,Finset.card_univ] at n
  have cnt : Fintype.card G / orderOf g = f.cycleType.card := by
    rw [← n, Nat.mul_div_cancel _ pos]
  constructor
  · rw [parts_partition,full,Finset.card_univ,Nat.sub_self,Multiset.replicate_zero,add_zero,cnt,ct,Multiset.card_replicate]
  · rw [sign_of_cycleType',ct,Multiset.map_replicate,Multiset.prod_replicate,cnt,pow_mul]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel pos, pow_succ]
    simp
end Arche.Lessons.Astra.PermutationsCayley1.Shared
