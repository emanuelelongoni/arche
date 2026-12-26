import Arche.Lessons.Astra.PermutationsClassSplitting1.Shared


namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Witness

open Equiv Equiv.Perm Equiv.Perm.OnCycleFactors
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Permutations.ClassSplitting
variable {n : ℕ}

-- A repeated nontrivial length gives two disjoint cycles. Exchange
-- corresponding entries, relative to any choices of starting points.
lemma exchangeCycles (x : Perm (Fin n)) (c d : x.cycleFactorsFinset)
    (ne : c ≠ d) (eq : c.val.supportFinset.card = d.val.supportFinset.card)
    (ho : Odd c.val.supportFinset.card) :
    ∃ w : Subgroup.centralizer {x}, sign w.val = -1 ∧
      w.val.cycleType = Multiset.replicate c.val.supportFinset.card 2 ∧
      toPermHom x w = swap c d := by
  obtain ⟨a⟩ := Equiv.Perm.Basis.nonempty x
  have preserve : swap c d ∈ range_toPermHom' x := by
    intro b
    by_cases h : b = c
    · rw [h,swap_apply_left]; exact eq.symm
    by_cases k : b = d
    · rw [k,swap_apply_right]; exact eq
    rw [swap_apply_of_ne_of_ne h k]
  let t : range_toPermHom' x := ⟨swap c d,preserve⟩
  let w := a.toCentralizer t
  have order : t ^ 2 = 1 := by
    apply Subtype.ext
    change (swap c d)^2 = 1
    rw [sq,swap_mul_self]
  have twos : w.val.cycleType = Multiset.replicate w.val.cycleType.card 2 := by
    rw [Multiset.eq_replicate_card,← pow_prime_eq_one_iff,← Subgroup.coe_pow,
      ← Subgroup.coe_one,Subtype.coe_inj]
    exact (map_pow a.toCentralizer t 2).symm.trans (by rw [order,map_one])
  have len : w.val.supportFinset.card = c.val.supportFinset.card * 2 := by
    change (a.ofPermHom t).supportFinset.card = _
    rw [a.card_ofPermHom_supportFinset]
    change (∑ b ∈ (swap c d).supportFinset, b.val.supportFinset.card) = _
    rw [supportFinset_swap ne,Finset.sum_insert (by simpa using ne),
      Finset.sum_singleton,eq,mul_two]
  have k := sum_cycleType w.val
  rw [twos,Multiset.sum_replicate,smul_eq_mul,len] at k
  have ct : w.val.cycleType = Multiset.replicate c.val.supportFinset.card 2 :=
    twos.trans (by rw [show w.val.cycleType.card = c.val.supportFinset.card by omega])
  refine ⟨w,?_,ct,a.toPermHom_apply_toCentralizer t⟩
  rw [sign_of_cycleType,ct,Multiset.sum_replicate,smul_eq_mul,Multiset.card_replicate,
    pow_add,Even.neg_one_pow (even_two.mul_left _),one_mul,ho.neg_one_pow]

def Exhibits (x : Perm (Fin n)) : Prop :=
  (∀ c ∈ x.cycleFactorsFinset, Even c.supportFinset.card → sign c = -1 ∧ Commute c x) ∧
  (∀ i j : Fin n, i ≠ j → x i = i → x j = j →
    sign (swap i j) = -1 ∧ Commute (swap i j) x) ∧
  (∀ c d : x.cycleFactorsFinset, c ≠ d →
    c.val.supportFinset.card = d.val.supportFinset.card → Odd c.val.supportFinset.card →
    ∃ w : Subgroup.centralizer {x}, sign w.val = -1 ∧
      w.val.cycleType = Multiset.replicate c.val.supportFinset.card 2 ∧ toPermHom x w = swap c d)

lemma exhibits (x : Perm (Fin n)) : Exhibits x := by
  refine ⟨fun c hc he => ⟨?_,self_mem_cycle_factors_commute hc⟩,
    fun i j ne hi hj => ⟨sign_swap ne,?_⟩,exchangeCycles x⟩
  · rw [(mem_cycleFactorsFinset_iff.mp hc).1.sign,he.neg_one_pow]
  · change swap i j * x = x * swap i j
    rw [mul_swap_eq_swap_mul,hi,hj]

end Arche.Lessons.Astra.PermutationsClassSplitting1.Witness
