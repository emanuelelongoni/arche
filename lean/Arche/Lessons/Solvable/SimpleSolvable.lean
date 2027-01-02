import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Arche.Lessons.GroupSeries.Tools

/-!
# Simple solvable groups

A simple group is solvable exactly when it is cyclic of prime order. Two proofs: the derived
subgroup is normal, and an abelian series of a simple group has one step.
-/

namespace Arche.Lessons.Solvable.SimpleSolvable

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

section ProofA

/-- If `G' = G`, the derived series never moves. -/
theorem derivedSeries_eq_top (h : commutator G = ⊤) (i : ℕ) : Subgroup.derivedSeries G i = ⊤ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Subgroup.derivedSeries_succ, ih]; exact h

theorem not_isSolvable_of_perfect [Nontrivial G] (h : commutator G = ⊤) : ¬ Group.IsSolvable G := by
  rintro ⟨n, hn⟩
  rw [derivedSeries_eq_top h] at hn
  exact top_ne_bot hn

theorem perfect_of_not_commute [IsSimpleGroup G] (h : ¬ ∀ a b : G, a * b = b * a) :
    commutator G = ⊤ := by
  have hn : (commutator G).Normal := inferInstance
  refine hn.eq_bot_or_eq_top.resolve_left fun h1 => h fun a b => ?_
  have : ⁅a, b⁆ ∈ commutator G := commutator_mem_commutator (mem_top a) (mem_top b)
  rw [h1, mem_bot] at this
  exact commutatorElement_eq_one_iff_mul_comm.1 this

/-- A simple group with commuting elements is cyclic of prime order: `⟨g⟩` is all of `G`, and
otherwise `⟨g²⟩` or a subgroup of order `r` would be normal. -/
theorem prime_order_of_commute [IsSimpleGroup G] (h : ∀ a b : G, a * b = b * a) :
    IsCyclic G ∧ (Nat.card G).Prime := by
  have normal : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := fun H => by
    have : H.Normal := ⟨fun x hx g => by rwa [h g x, mul_inv_cancel_right]⟩
    exact this.eq_bot_or_eq_top
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have top_of_mem : ∀ {x : G}, x ≠ 1 → zpowers x = ⊤ := fun {x} hx =>
    (normal _).resolve_left (mt zpowers_eq_bot.1 hx)
  have hgt := top_of_mem hg
  have hcard : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, hgt, card_top]
  refine ⟨⟨g, fun x => (hgt ▸ mem_top x : x ∈ zpowers g)⟩, ?_⟩
  -- the infinite case
  have h0 : orderOf g ≠ 0 := by
    intro h0
    have hinj := injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h0)
    have hg2 : g ^ (2 : ℤ) ≠ 1 := fun e => by
      have := hinj (a₁ := 2) (a₂ := 0) (by simpa using e)
      omega
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (top_of_mem hg2 ▸ mem_top g)
    have := hinj (a₁ := 2 * k) (a₂ := 1) (by simpa [zpow_mul] using hk)
    omega
  -- the composite case
  rw [← hcard]
  have h1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.1 hg
  by_contra hp
  obtain ⟨s, hs, hs1, hsm⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  obtain ⟨r, hr⟩ := hs
  have hs0 : s ≠ 0 := by omega
  have hord : orderOf (g ^ s) = r := by
    rw [orderOf_pow_of_dvd hs0 ⟨r, hr⟩, hr, Nat.mul_div_cancel_left _ (by omega)]
  have hne : g ^ s ≠ 1 := fun e => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e)
    omega
  have : r = orderOf g := by rw [← hord, ← Nat.card_zpowers, top_of_mem hne, card_top, hcard]
  rw [this] at hr
  have : orderOf g * 1 < orderOf g * s := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [mul_comm s] at hr
  omega

/-- `grp.solvable.solvable-simple-is-prime-order.proof-derived-subgroup-is-normal`, with both
sentences of the theorem. -/
theorem simple_solvable_by_derived_subgroup :
    (∀ (G : Type u) [Group G], IsSimpleGroup G →
      (Group.IsSolvable G ↔ IsCyclic G ∧ (Nat.card G).Prime)) ∧
    ∀ (G : Type u) [Group G], IsSimpleGroup G → (¬ ∀ a b : G, a * b = b * a) →
      commutator G = ⊤ ∧ ¬ Group.IsSolvable G := by
  have second : ∀ (G : Type u) [Group G], IsSimpleGroup G → (¬ ∀ a b : G, a * b = b * a) →
      commutator G = ⊤ ∧ ¬ Group.IsSolvable G := fun G _ _ h =>
    ⟨perfect_of_not_commute h, not_isSolvable_of_perfect (perfect_of_not_commute h)⟩
  refine ⟨fun G _ hG => ⟨fun hs => ?_, fun ⟨hc, _⟩ => ?_⟩, second⟩
  · exact prime_order_of_commute (not_not.1 fun h => (second G hG h).2 hs)
  · have hbot : commutator G = ⊥ := by
      refine (commutator_le.2 fun a _ b _ => ?_ : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ⊥) |> le_bot_iff.1
      exact mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (hc.commGroup.mul_comm a b))
    exact ⟨1, (Subgroup.derivedSeries_one G).trans hbot⟩

/-- The converse direction of the theorem, with the simplicity of a group of prime order, by
Lagrange's theorem. -/
theorem simple_and_solvable_of_prime_order (h : (Nat.card G).Prime) :
    IsSimpleGroup G ∧ Group.IsSolvable G := by
  have hf : Fact (Nat.card G).Prime := ⟨h⟩
  have hs : IsSimpleGroup G := isSimpleGroup_of_prime_card rfl
  exact ⟨hs, (simple_solvable_by_derived_subgroup.1 G hs).2 ⟨isCyclic_of_prime_card rfl, h⟩⟩

end ProofA

section ProofB

/-- A solvable group has an abelian series, here its derived series. -/
theorem exists_abelian_series (h : Group.IsSolvable G) :
    ∃ S : Series G, S.FactorsHave fun Q _ => ∀ x y : Q, x * y = y * x := by
  obtain ⟨n, hn⟩ := h
  let S : Series G := mkSeries n (Subgroup.derivedSeries G) rfl hn
    fun i _ => Subgroup.derivedSeries_antitone G i.le_succ
  refine ⟨S, factorsHave_iff.2 fun i (hi : i < n) => ?_⟩
  rw [show tm S i = Subgroup.derivedSeries G i from tm_mkSeries hi.le,
    show tm S (i + 1) = Subgroup.derivedSeries G (i + 1) from tm_mkSeries hi]
  have hN : ((Subgroup.derivedSeries G (i + 1)).subgroupOf (Subgroup.derivedSeries G i)).Normal :=
    normal_of_normal inferInstance
  refine ⟨hN, fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (mem_subgroupOf.2 (commutator_mem_commutator a.2 b.2))

/-- In a simple group, a series without repeated terms whose first step is normal has the first
term `1` below `G`. -/
theorem first_term_eq_bot [IsSimpleGroup G] {S : Series G} (hS : S.IsSubnormal) (hs : S.Strict) :
    0 < S.length ∧ tm S 1 = ⊥ := by
  have hl : 0 < S.length := Nat.pos_of_ne_zero fun h0 => by
    have := tm_of_le S h0.le
    rw [tm_zero] at this
    exact top_ne_bot this
  have hn : (tm S 1).Normal := by
    have := isSubnormal_iff.1 hS 0 hl
    rw [zero_add, tm_zero, normalIn_iff] at this
    exact ⟨fun x hx g => this g (mem_top g) x hx (mem_top x)⟩
  refine ⟨hl, hn.eq_bot_or_eq_top.resolve_right fun h => ?_⟩
  exact strict_iff.1 hs 0 hl (by rw [zero_add, h, tm_zero])

/-- `grp.solvable.solvable-simple-is-prime-order.proof-shortest-abelian-series`, a proof of
`grp.solvable.simple-solvable-iff-cyclic-prime-order`. -/
theorem simple_solvable_by_series (G : Type u) [Group G] (hG : IsSimpleGroup G) :
    Group.IsSolvable G ↔ IsCyclic G ∧ (Nat.card G).Prime := by
  constructor
  · intro hs
    obtain ⟨S, hS⟩ := exists_abelian_series hs
    have hR := reduced_factorsHave hS
    obtain ⟨hl, h1⟩ := first_term_eq_bot (isSubnormal_of_factorsHave hR) (reduced_strict S)
    -- `G ≅ G / 1` is the single factor
    have hF := factorsHave_iff.1 hR 0 hl
    rw [zero_add, h1, tm_zero] at hF
    obtain ⟨_, hab⟩ := hF
    obtain ⟨e⟩ := factor_top_equiv (⊥ : Subgroup G)
    have e' := e.trans QuotientGroup.quotientBot
    have comm : ∀ a b : G, a * b = b * a := fun a b => e'.symm.injective (by
      rw [map_mul, map_mul]; exact hab _ _)
    let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
    exact ⟨IsSimpleGroup.isCyclic, IsSimpleGroup.prime_card⟩
  · rintro ⟨hc, _⟩
    let _ : CommGroup G := hc.commGroup
    exact ⟨1, (Subgroup.derivedSeries_one G).trans ((commutator_eq_bot_iff_center_eq_top G).2
      CommGroup.center_eq_top)⟩

end ProofB

end Arche.Lessons.Solvable.SimpleSolvable
