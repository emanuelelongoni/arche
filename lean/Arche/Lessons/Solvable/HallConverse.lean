import Arche.Lessons.Solvable.HallInduction
import Arche.Lessons.Solvable.HallFromComplements
import Arche.Lessons.Characters.Paqb
import Mathlib.Tactic

/-!
# Hall's converse

`grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside`: a finite group with a
`p`-complement for every prime `p` is solvable.
-/

namespace Arche.Lessons.Solvable.HallConverse

open Subgroup ClimbAChiefSeries HallInduction
open HallSubgroupsInherited (card_mul_relIndex isHall_inherited)
open HallFromComplements (IsComplementAt index_complement index_inf_of_coprime)

universe u

/-- The hypothesis: `G` has a `p`-complement for every prime `p`. -/
def HasComplements (G : Type u) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsComplementAt p H

/-- The groups of smaller order that satisfy the hypothesis are solvable. -/
def SmallerSolvable (G : Type u) : Prop :=
  ∀ (L : Type u) [Group L] [Finite L], Nat.card L < Nat.card G → HasComplements L →
    Group.IsSolvable L

variable {G : Type u} [Group G] [Finite G]

/-- Step 1. A minimal counterexample has no proper non-trivial normal subgroup. -/
lemma simple (hG : HasComplements G) (ih : SmallerSolvable G) (ns : ¬ Group.IsSolvable G)
    (N : Subgroup G) (hN : N.Normal) : N = ⊥ ∨ N = ⊤ := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have s1 : Group.IsSolvable N := by
    refine ih N (lt_of_le_of_ne (Nat.card_le_card_of_injective _ N.subtype_injective)
      (mt (card_eq_iff_eq_top N).mp h2)) fun p hp => ?_
    obtain ⟨H, hH⟩ := hG p hp
    exact ⟨_, (isHall_inherited hH N).1⟩
  have s2 : Group.IsSolvable (G ⧸ N) := by
    refine ih (G ⧸ N) ?_ fun p hp => ?_
    · rw [← N.card_mul_index]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
        (N.one_lt_card_iff_ne_bot.mpr h1)
    · obtain ⟨H, hH⟩ := hG p hp
      exact ⟨_, (isHall_inherited hH N).2⟩
  exact ns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by simp))

/-- Step 2, by Burnside's theorem. The order of a group that is not solvable has at least three
prime divisors: besides any two primes there is a third. -/
lemma third_prime (ns : ¬ Group.IsSolvable G) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ r, r.Prime ∧ r ∣ Nat.card G ∧ r ≠ p ∧ r ≠ q := by
  by_contra! h
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' p hp.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have em : m = q ^ m.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun {r} hr hd =>
      h r hr (e ▸ hd.mul_left _) fun h' => hm (h' ▸ hd)
  exact ns (Characters.Paqb.paqb hp hq G (e.trans (congrArg (p ^ a * ·) em)))

/-- Step 3, the index: `[H₁ : H₁ ∩ H_q] = [G : H_q]` for complements at different primes. -/
lemma relIndex_complement {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    {A B : Subgroup G} (hA : IsComplementAt p A) (hB : IsComplementAt q B) :
    B.relIndex A = B.index := by
  have co : B.index.Coprime A.index := by
    rw [index_complement hp hA, index_complement hq hB]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr hqp)
  have h1 := index_inf_of_coprime B A co
  have h2 := relIndex_mul_index (inf_le_right : B ⊓ A ≤ A)
  rw [inf_relIndex_right, h1] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero) h2

/-- Step 3: the intersection with `H_q` is a `q`-complement of `H₁`. -/
lemma inherited {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    {A B : Subgroup G} (hA : IsComplementAt p A) (hB : IsComplementAt q B) :
    IsComplementAt q (B.subgroupOf A) := by
  refine ⟨fun r hr hd => hB.1 r hr (hd.trans ?_), fun r hr hd => hB.2 r hr ?_⟩
  · rw [← card_map_of_injective A.subtype_injective, subgroupOf_map_subtype]
    exact card_dvd_of_le inf_le_left
  · rwa [← relIndex_complement hp hq hqp hA hB]

/-- Step 4. A normal `r`-subgroup `N` lies in a subgroup `D` of index prime to `r`: a Sylow
`r`-subgroup of `D` is one of the whole group, and so it contains `N`. -/
lemma le_of_index {r : ℕ} (hr : r.Prime) {N D : Subgroup G} [N.Normal] (hN : IsPGroup r N)
    (hD : ¬ r ∣ D.index) : N ≤ D := by
  have : Fact r.Prime := ⟨hr⟩
  let S : Sylow r D := default
  have h1 : IsHall {r} (S : Subgroup D) := by
    refine ⟨fun q hq hd => prime_of_dvd hr S.isPGroup hq hd, ?_⟩
    rintro q - hd rfl
    exact S.not_dvd_index hd
  have h2 : IsHall {r} ((S : Subgroup D).map D.subtype) :=
    IsHall.of_subgroup (by rintro q - hd rfl; exact hD hd) h1
  exact (le_of_isHall (fun q hq hd => prime_of_dvd hr hN hq hd) h2).trans (map_subtype_le _)

/-- Step 5, the product formula: `G = BA` if `[A : A ∩ B] = [G : B]`. The cosets `aB` with `a ∈ A`
are `[A : A ∩ B]` in number, so they are all the cosets of `B`. -/
lemma factorisation {A B : Subgroup G} (h : B.relIndex A = B.index) (g : G) :
    ∃ y ∈ B, ∃ x ∈ A, g = y * x := by
  let f : A ⧸ B.subgroupOf A → G ⧸ B := Quotient.lift (fun a : A => ((a : G) : G ⧸ B))
    fun a b hab => QuotientGroup.eq.mpr
      (mem_subgroupOf.mp ((QuotientGroup.leftRel_apply (s := B.subgroupOf A)).mp hab))
  have hf : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact QuotientGroup.eq.mpr (mem_subgroupOf.mpr (QuotientGroup.eq.mp hab))
  have hs : Function.Surjective f := (hf.bijective_of_nat_card_le h.ge).2
  obtain ⟨⟨a⟩, ha⟩ := hs ((g⁻¹ : G) : G ⧸ B)
  have h1 : (a : G)⁻¹ * g⁻¹ ∈ B := QuotientGroup.eq.mp ha
  exact ⟨g * a, by simpa using B.inv_mem h1, (a : G)⁻¹, A.inv_mem a.2, by simp⟩

/-- Certificate for `grp.solvable.hall-converse.proof-minimal-counterexample-from-burnside`: strong
induction on the order, which is the choice of a minimal counterexample. -/
theorem hall_converse (G : Type u) [Group G] [Finite G]
    (hG : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHall {p}ᶜ H) : Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  by_contra ns
  have ih : SmallerSolvable G := fun L _ _ h hL => ih _ h L hL rfl
  -- Step 3: the complement `H₁` for a prime `p₁` that divides the order
  obtain ⟨p₁, hp₁, hd₁, -, -⟩ := third_prime ns Nat.prime_two Nat.prime_two
  obtain ⟨H₁, hH₁⟩ := hG p₁ hp₁
  have hc₁ : ¬ p₁ ∣ Nat.card H₁ := fun hd => hH₁.1 p₁ hp₁ hd rfl
  have solvable : Group.IsSolvable H₁ := by
    refine ih H₁ (lt_of_le_of_ne (Nat.card_le_card_of_injective _ H₁.subtype_injective)
      fun e => hc₁ (e ▸ hd₁)) fun q hq => ?_
    by_cases hqp : q = p₁
    · -- `H₁` is its own `p₁`-complement
      subst hqp
      refine ⟨⊤, fun r _ hd hr => ?_, fun r hr hd => ?_⟩
      · rw [card_top] at hd
        exact hc₁ (Set.mem_singleton_iff.mp hr ▸ hd)
      · rw [index_top] at hd
        exact (hr.one_lt.ne' (Nat.dvd_one.mp hd)).elim
    · obtain ⟨B, hB⟩ := hG q hq
      exact ⟨_, inherited hp₁ hq hqp hH₁ hB⟩
  -- Step 4: a minimal normal subgroup `N` of `H₁`, an `r`-group
  have nontrivial : Nontrivial H₁ := by
    obtain ⟨q, hq, hd, hqp, -⟩ := third_prime ns hp₁ hp₁
    rw [← H₁.card_mul_index] at hd
    have hd' : q ∣ Nat.card H₁ :=
      (hq.dvd_mul.mp hd).resolve_right fun h => hH₁.2 q hq h hqp
    exact Finite.one_lt_card_iff_nontrivial.mp
      (hq.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hd'))
  obtain ⟨N, -, hn, hne, hmin⟩ := Nilpotent.FittingSolvable.minimalNormalBelow
    (⊤ : Subgroup H₁) inferInstance top_ne_bot
  obtain ⟨-, r, a, hr, hc, -⟩ := Nilpotent.FittingSolvable.minimalNormalOfSolvable N hn hne hmin
  -- a third prime `q`, whose complement `B` contains `N`
  obtain ⟨q, hq, hdq, hqp, hqr⟩ := third_prime ns hp₁ hr
  obtain ⟨B, hB⟩ := hG q hq
  have hNB : N ≤ B.subgroupOf H₁ :=
    le_of_index hr (IsPGroup.of_card hc) fun hd =>
      (inherited hp₁ hq hqp hH₁ hB).2 r hr hd fun e => hqr (Set.mem_singleton_iff.mp e).symm
  -- Step 5: the subgroup generated by the conjugates of `N` lies in `B`
  have hR : normalClosure ((N.map H₁.subtype : Subgroup G) : Set G) ≤ B := by
    rw [normalClosure, closure_le]
    intro z hz
    obtain ⟨_, ⟨t, ht, rfl⟩, hz⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g, rfl⟩ := isConj_iff.mp hz
    obtain ⟨y, hy, x, hx, rfl⟩ := factorisation (relIndex_complement hp₁ hq hqp hH₁ hB) g
    have h1 : x * (t : G) * x⁻¹ ∈ B :=
      mem_subgroupOf.mp (hNB (hn.conj_mem t ht ⟨x, hx⟩))
    have h2 := B.mul_mem (B.mul_mem hy h1) (B.inv_mem hy)
    simpa [mul_assoc] using h2
  rcases simple hG ih ns _ normalClosure_normal with h | h
  · -- it is not trivial, since it contains `N`
    refine hne ((N.map_eq_bot_iff_of_injective H₁.subtype_injective).mp (eq_bot_iff.mpr ?_))
    exact h ▸ le_normalClosure
  · -- and it is proper, since `q` divides the order of `G` but not that of `B`
    have e : B = ⊤ := top_le_iff.mp (h ▸ hR)
    refine hB.1 q hq ?_ rfl
    rwa [e, card_top]

end Arche.Lessons.Solvable.HallConverse
