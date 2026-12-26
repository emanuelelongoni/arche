import Mathlib
namespace Arche.Lessons.Astra.AbelianGenerators1.Climb

open Subgroup
variable {G : Type*} [CommGroup G]

/-- Adjoining g multiplies the cardinality by the order of its coset,
and that same order bounds the exponent needed to descend a step. -/
theorem step (H K : Subgroup G) (g : G) (hg : IsOfFinOrder g)
    (h : H ≤ K) (hk : g ∈ K) (gen : ∀ M : Subgroup G, H ≤ M → g ∈ M → K ≤ M) :
    ∃ t : ℕ, t ∣ orderOf g ∧ Nat.card K = Nat.card H * t ∧
      ∀ x ∈ K, ∃ r : ℕ, r < t ∧ x / g ^ r ∈ H := by
  classical
  let L := H.subgroupOf K
  let q := QuotientGroup.mk' L
  let u : K := ⟨g,hk⟩
  let c := q u
  let M := (zpowers c).comap q
  have covers : K ≤ M.map K.subtype := by
    apply gen
    · intro a ha
      refine ⟨⟨a,h ha⟩, ?_, rfl⟩
      change q ⟨a,h ha⟩ ∈ zpowers c
      have eq : q ⟨a,h ha⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr ha
      rw [eq]
      exact one_mem _
    · exact ⟨u,mem_zpowers c,rfl⟩
  have cyc : ∀ y, y ∈ zpowers c := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L y
    obtain ⟨a,ha,ea⟩ := covers x.property
    have e : a = x := Subtype.ext ea
    subst a
    exact ha
  have divides : orderOf c ∣ orderOf g := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have eq : u ^ orderOf g = 1 := Subtype.ext (pow_orderOf_eq_one g)
    change q u ^ orderOf g = 1
    rw [← map_pow,eq,map_one]
  refine ⟨orderOf c,divides,?_,?_⟩
  · have cardL : Nat.card L = Nat.card H :=
      Nat.card_congr (subgroupOfEquivOfLe h).toEquiv
    rw [card_eq_card_quotient_mul_card_subgroup L, cardL,
      orderOf_eq_card_of_forall_mem_zpowers cyc, mul_comm]
  · have hc : IsOfFinOrder c :=
      isOfFinOrder_iff_orderOf_pos.mpr (Nat.pos_of_dvd_of_pos divides hg.orderOf_pos)
    intro x hx
    let a : K := ⟨x,hx⟩
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp
      (hc.mem_zpowers_iff_mem_range_orderOf.mp (cyc (q a)))
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    change a / u ^ r ∈ L
    apply (QuotientGroup.eq_one_iff _).mp
    change q (a / u ^ r) = 1
    rw [map_div,map_pow,div_eq_one]
    exact er.symm

end Arche.Lessons.Astra.AbelianGenerators1.Climb
