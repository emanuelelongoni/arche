import Arche.Lessons.PGroups.AbelianOrderPCubed
import Arche.Lessons.PGroups.ElementsOfOrderP
import Arche.Lessons.PGroups.MaximalSubgroupCount

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Counts

open PGroups PGroups.AbelianOrderPCubed Subgroup

/-- The three element orders include the remaining elements in the cyclic case. -/
structure Row (G : Type) [Group G] (p exp z e₁ e₂ e₃ s₁ s₂ : ℕ) : Prop where
  exponent : Monoid.exponent G = exp
  centre : Nat.card (center G) = z
  elements₁ : Nat.card {x : G // orderOf x = p} = e₁
  elements₂ : Nat.card {x : G // orderOf x = p ^ 2} = e₂
  elements₃ : Nat.card {x : G // orderOf x = p ^ 3} = e₃
  subgroups₁ : Nat.card {H : Subgroup G // Nat.card H = p} = s₁
  subgroups₂ : Nat.card {H : Subgroup G // Nat.card H = p ^ 2} = s₂

variable {p : ℕ}

/-- The subgroups of order p² are the maximal subgroups, counted in the Frattini quotient. -/
theorem maximalCount (hp : p.Prime) {G : Type} [Group G] [Finite G] {d : ℕ}
    (card : Nat.card G = p^3) (index : (frattini G).index = p^d) :
    Nat.card {H : Subgroup G // Nat.card H = p^2} = ∑ i ∈ Finset.range d, p^i := by
  have := Fact.mk hp
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [card]; exact one_lt_pow₀ hp.one_lt (by decide))
  have hg := IsPGroup.of_card card
  have hr : Group.rank G = d := by
    apply Nat.pow_right_injective hp.two_le
    change p ^ Group.rank G = p ^ d
    rw [← MaximalSubgroupCount.card_quotient hg, ← index_eq_card, index]
  have iff' (M : Subgroup G) : Nat.card M = p ^ 2 ↔ IsCoatom M := by
    rw [(MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup hg).2.1 M]
    have hc := M.card_mul_index
    rw [card, pow_succ p 2] at hc
    constructor
    · intro hM
      rw [hM] at hc
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hc
    · intro hM
      rw [hM] at hc
      exact Nat.eq_of_mul_eq_mul_right hp.pos hc
  rw [Nat.card_congr (Equiv.subtypeEquivRight iff'), ← hr]
  exact (MaximalSubgroupCount.hyperplanes_of_the_frattini_quotient hg).2.2.1.2

/-- The p-torsion counts both the order-p subgroups and the maximal subgroups:
the p-power map has kernel and cokernel of the same size. -/
theorem row (hp : p.Prime) {G : Type} [CommGroup G] [Finite G]
    {d exp e₂ e₃ : ℕ} (card : Nat.card G = p ^ 3)
    (hexp : Monoid.exponent G = exp) (hsol : solutions p G = p ^ d)
    (h₂ : Nat.card {x : G // orderOf x = p ^ 2} = e₂)
    (h₃ : Nat.card {x : G // orderOf x = p ^ 3} = e₃) :
    Row G p exp (p^3) (p^d - 1) e₂ e₃ (∑ i ∈ Finset.range d, p^i)
      (∑ i ∈ Finset.range d, p^i) := by
  have := Fact.mk hp
  have hg := IsPGroup.of_card card
  have h := hsol
  rw [solutions, ElementsOfOrderP.card_solutions hp] at h
  refine ⟨hexp, by rw [center_eq_top, card_top, card], by omega, h₂, h₃, ?_, ?_⟩
  · rw [ElementsOfOrderP.card_order_p hp] at h
    exact (MaximalSubgroupCount.forms_of_count hp h).2.1
  let f : G →* G := powMonoidHom p
  have hf : frattini G = f.range := by
    refine le_antisymm (FrattiniQuotient.frattini_le (p := p) _ (fun x => ⟨x, rfl⟩)
      (by rw [commutator_eq_bot]; exact bot_le)) ?_
    rintro _ ⟨x, rfl⟩
    exact FrattiniQuotient.pow_mem_frattini hg x
  apply maximalCount hp card
  rw [hf, index_range]
  exact hsol

theorem absent {G : Type} [Group G] [Finite G] {n : ℕ} (h : Monoid.exponent G < n) :
    Nat.card {x : G // orderOf x = n} = 0 := by
  have : IsEmpty {x : G // orderOf x = n} := ⟨fun x => by
    have := Monoid.order_dvd_exponent x.val
    rw [x.property] at this
    exact (not_le_of_gt h) (Nat.le_of_dvd (Monoid.ExponentExists.of_finite (G := G) |>.exponent_pos) this)⟩
  simp

private theorem cyclicOrders (hp : p.Prime) {n : ℕ} (hn : n < 3) :
    Nat.card {x : C (p^3) // orderOf x = p^(n+1)} = p^(n+1) - p^n := by
  classical
  have := Fact.mk hp
  have hd : p^(n+1) ∣ Fintype.card (C (p^3)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact pow_dvd_pow p (by omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient hd,
    Nat.totient_prime_pow_succ hp, Nat.mul_sub, mul_one, pow_succ]

/-- For exponent p², the complement of the p-torsion consists of elements of order p². -/
theorem mixedOrders (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (card : Nat.card G = p ^ 3) (hexp : Monoid.exponent G = p ^ 2)
    {s : ℕ} (hs : solutions p G = s) :
    Nat.card {x : G // orderOf x = p^2} = p^3 - s := by
  let S : Set G := {x | x^p = 1}
  have eq : Sᶜ = {x : G | orderOf x = p^2} := by
    ext x
    change ¬ x^p = 1 ↔ orderOf x = p^2
    rw [← orderOf_dvd_iff_pow_eq_one]
    have h := Monoid.order_dvd_exponent x
    rw [hexp] at h
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp h
    rw [he]
    have lt : p < p^2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
    interval_cases k
    · simp [(hp.one_lt.trans lt).ne]
    · simp [lt.ne]
    · simp [Nat.not_dvd_of_pos_of_lt hp.pos lt]
  have h := Set.ncard_add_ncard_compl S
  rw [card, eq] at h
  change solutions p G + Nat.card {x : G // orderOf x = p^2} = p^3 at h
  omega

def Rows (p : ℕ) : Prop :=
  Row (C (p^3)) p (p^3) (p^3) (p-1) (p^2-p) (p^3-p^2) 1 1 ∧
  Row (C (p^2) × C p) p (p^2) (p^3) (p^2-1) (p^3-p^2) 0 (p+1) (p+1) ∧
  Row (Fin 3 → C p) p p (p^3) (p^3-1) 0 0 (p^2+p+1) (p^2+p+1)

theorem rows (hp : p.Prime) : Rows p := by
  have := Fact.mk hp
  have lt : p < p^2 := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
  have lt' : p^2 < p^3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have s : solutions p (C (p ^ 3)) = p ^ 1 := by
      rw [← solutions_congr p (e3 p (a := ![3]) rfl)]
      exact solutions_prod hp _ (by decide)
    have card : Nat.card (C (p^3)) = p^3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    simpa using row hp card (exponent_C _) s (cyclicOrders hp (n := 1) (by decide))
      (cyclicOrders hp (n := 2) (by decide))
  · have s : solutions p (C (p ^ 2) × C p) = p ^ 2 := by
      rw [← solutions_congr p (e21 p (a := ![2, 1]) rfl rfl)]
      exact solutions_prod hp _ (by decide)
    have card : Nat.card (C (p^2) × C p) = p^3 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_succ p 2]
    have sum : ∑ i ∈ Finset.range 2, p^i = p+1 := by
      simp [Finset.sum_range_succ, add_comm]
    simpa only [sum] using row hp card (exponent_two p) s (mixedOrders hp card (exponent_two p) s)
      (absent (n := p^3) (by rw [exponent_two]; exact lt'))
  · have s : solutions p (Fin 3 → C p) = p ^ 3 := by
      rw [← solutions_congr p (e111 p (a := fun _ => 1) fun _ => rfl)]
      exact solutions_prod hp _ (by decide)
    have card : Nat.card (Fin 3 → C p) = p^3 := by
      rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
    have sum : ∑ i ∈ Finset.range 3, p^i = p^2+p+1 := by
      simp [Finset.sum_range_succ]
      ring
    simpa only [sum] using row hp card (exponent_three p) s
      (absent (n := p^2) (by rw [exponent_three]; exact lt))
      (absent (n := p^3) (by rw [exponent_three]; exact lt.trans lt'))

theorem certificate :
    (∀ p : ℕ, p.Prime → Rows p) ∧
    Row (C 8) 2 8 8 1 2 4 1 1 ∧
    Row (C 4 × C 2) 2 4 8 3 4 0 3 3 ∧
    Row (Fin 3 → C 2) 2 2 8 7 0 0 7 7 :=
  ⟨fun _ hp => rows hp, rows Nat.prime_two⟩

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Counts
