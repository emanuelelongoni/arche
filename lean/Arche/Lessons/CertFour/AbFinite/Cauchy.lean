import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.Cauchy

open Subgroup Shared

universe u

/-- An element of order `p` gives the subgroup of order `p` that it generates. -/
theorem with_subgroup {G : Type u} [Group G] {p : ℕ} (h : ∃ x : G, orderOf x = p) :
    (∃ x : G, orderOf x = p) ∧ ∃ H : Subgroup G, Nat.card H = p := by
  obtain ⟨x, hx⟩ := h
  exact ⟨⟨x, hx⟩, zpowers x, by rw [Nat.card_zpowers, hx]⟩

/-- The induction of Proof A, on the order of the group. -/
theorem induct {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = n → p ∣ Nat.card G →
      ∃ x : G, orderOf x = p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn hd
    have big : 1 < Nat.card G := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hd)
    have nt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp big
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    have hm : 1 < orderOf a := by
      have h0 := orderOf_pos a
      have h1 : orderOf a ≠ 1 := fun h => ha (orderOf_eq_one_iff.mp h)
      omega
    by_cases hpm : p ∣ orderOf a
    · -- Case 1
      exact ⟨_, order_power_eq a (orderOf_pos a).ne' hpm⟩
    · -- Case 2: divide by `N = ⟨a⟩`
      have lagrange : Nat.card (zpowers a) * Nat.card (G ⧸ zpowers a) = Nat.card G := by
        rw [← Subgroup.card_mul_index (zpowers a)]; rfl
      rw [Nat.card_zpowers] at lagrange
      have pq : p ∣ Nat.card (G ⧸ zpowers a) :=
        (hp.dvd_mul.mp (lagrange ▸ hd)).resolve_left hpm
      have qpos : 0 < Nat.card (G ⧸ zpowers a) := Nat.card_pos
      have small : Nat.card (G ⧸ zpowers a) < n := by
        rw [← hn, ← lagrange]
        exact lt_mul_of_one_lt_left qpos hm
      obtain ⟨y, hy⟩ := ih _ small (G ⧸ zpowers a) rfl pq
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      have pk : p ∣ orderOf b := by
        rw [← hy]
        apply orderOf_dvd_of_pow_eq_one
        rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
      exact ⟨_, order_power_eq b (orderOf_pos b).ne' pk⟩

/-- grp.abelian.cauchy-abelian.proof-induct-through-a-quotient. -/
theorem by_quotient (G : Type u) [CommGroup G] [Finite G] (p : ℕ) (hp : p.Prime)
    (h : p ∣ Nat.card G) :
    (∃ x : G, orderOf x = p) ∧ ∃ H : Subgroup G, Nat.card H = p :=
  with_subgroup (induct hp _ G rfl h)

/-- grp.abelian.cauchy-abelian.proof-product-of-orders. -/
theorem by_product_of_orders (G : Type u) [CommGroup G] [Finite G] (p : ℕ) (hp : p.Prime)
    (h : p ∣ Nat.card G) :
    (∃ x : G, orderOf x = p) ∧ ∃ H : Subgroup G, Nat.card H = p := by
  have := Fintype.ofFinite G
  have onto : closure (Set.range (id : G → G)) = ⊤ := by simp
  -- the homomorphism `f` from `∏ C_{|g|}` onto `G`
  have sur : Function.Surjective (fromCyclics (id : G → G)) := fromCyclics_surjective _ onto
  have size : Nat.card (fromCyclics (id : G → G)).ker * Nat.card G = ∏ g : G, orderOf g := by
    rw [Subgroup.card_ker_mul_card_of_surjective sur, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => Nat.card_zmod _
  have dvd : p ∣ ∏ g : G, orderOf g := size ▸ h.mul_left _
  obtain ⟨g, _, hg⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp dvd
  exact with_subgroup ⟨_, order_power_eq g (orderOf_pos g).ne' hg⟩

end Arche.Lessons.CertFour.AbFinite.Cauchy
