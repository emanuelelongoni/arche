import Mathlib.GroupTheory.Sylow

/-! The Frattini argument for a finite normal subgroup of a group that may be infinite.
A Sylow subgroup `P` of `N` is seen in `G` as `P.map N.subtype`. -/

set_option autoImplicit false

namespace Arche.Lessons.Sylow.FrattiniFiniteNormal

open Subgroup
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

/-- grp.sylow.frattini-finite-normal-subgroup.proof-correct-by-an-element-of-the-normal-subgroup,
for one element `g`. -/
theorem factor {p : ℕ} (hp : p.Prime) (N : Subgroup G) [N.Normal] [Finite N] (P : Sylow p N)
    (g : G) :
    ∃ n ∈ N, ∃ u ∈ normalizer ((P.toSubgroup.map N.subtype : Subgroup G) : Set G),
      g = n * u := by
  have : Fact p.Prime := ⟨hp⟩
  -- moved: conjugation by g is an automorphism of N, so gPg⁻¹ is a Sylow subgroup Q of N.
  let conjugation : MulAut N := MulAut.conjNormal g
  have moved : ∃ Q : Sylow p N, ∀ x : N, x ∈ Q ↔ ∃ y ∈ P, (x : G) = g * y * g⁻¹ := by
    refine ⟨conjugation • P, fun x => ?_⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, MulAut.conjNormal_apply g y⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨y, hy, Subtype.ext ((MulAut.conjNormal_apply g y).trans e.symm)⟩
  obtain ⟨Q, hQ⟩ := moved
  -- same-move: an element n of N carries P to the same Q.
  have same_move : ∃ n : N, ∀ x : N, x ∈ Q ↔ ∃ y ∈ P, x = n * y * n⁻¹ := by
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N P Q
    refine ⟨n, fun x => ?_⟩
    rw [← hn]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  obtain ⟨n, hn⟩ := same_move
  -- rest: u = n⁻¹g normalises P, and g = nu. (The haves into and onto are the two inclusions.)
  refine ⟨n, n.2, (n : G)⁻¹ * g, ?_, by group⟩
  have into (y : N) (hy : y ∈ P) : ∃ z ∈ P, (z : G) = (n : G)⁻¹ * g * y * ((n : G)⁻¹ * g)⁻¹ := by
    have hx : conjugation y ∈ Q := (hQ _).mpr ⟨y, hy, MulAut.conjNormal_apply g y⟩
    obtain ⟨z, hz, e⟩ := (hn _).mp hx
    refine ⟨z, hz, ?_⟩
    have e' : g * y * g⁻¹ = n * z * (n : G)⁻¹ :=
      (MulAut.conjNormal_apply g y).symm.trans (congrArg Subtype.val e)
    calc (z : G) = (n : G)⁻¹ * (n * z * (n : G)⁻¹) * n := by group
      _ = (n : G)⁻¹ * (g * y * g⁻¹) * n := by rw [e']
      _ = _ := by group
  have onto (z : N) (hz : z ∈ P) : ∃ y ∈ P, (z : G) = (n : G)⁻¹ * g * y * ((n : G)⁻¹ * g)⁻¹ := by
    have hx : n * z * n⁻¹ ∈ Q := (hn _).mpr ⟨z, hz, rfl⟩
    obtain ⟨y, hy, e⟩ := (hQ _).mp hx
    refine ⟨y, hy, ?_⟩
    have e' : (n : G) * z * (n : G)⁻¹ = g * y * g⁻¹ := e
    calc (z : G) = (n : G)⁻¹ * (n * z * (n : G)⁻¹) * n := by group
      _ = (n : G)⁻¹ * (g * y * g⁻¹) * n := by rw [e']
      _ = _ := by group
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, e⟩ := into y hy
    exact ⟨z, hz, e⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨y, hy, e'⟩ := onto z hz
    have : (n : G)⁻¹ * g * y * ((n : G)⁻¹ * g)⁻¹ = (n : G)⁻¹ * g * x * ((n : G)⁻¹ * g)⁻¹ :=
      e'.symm.trans e
    exact ⟨y, hy, mul_left_cancel (mul_right_cancel this)⟩

/-- Membership in the normaliser is the equality `uPu⁻¹ = P` of the statement. -/
theorem mem_normalizer_iff_conjugate (K : Subgroup G) (u : G) :
    u ∈ normalizer (K : Set G) ↔ (fun x => u * x * u⁻¹) '' (K : Set G) = K := by
  constructor
  · intro hu
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (hu k).mp hk
    · intro hx
      refine ⟨u⁻¹ * x * u, (hu _).mpr ?_, by group⟩
      rwa [show u * (u⁻¹ * x * u) * u⁻¹ = x by group]
  · intro e x
    constructor
    · intro hx
      rw [← e]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← e] at hx
      obtain ⟨k, hk, h⟩ := hx
      rwa [← mul_left_cancel (mul_right_cancel h)]

/-- grp.sylow.frattini-finite-normal-subgroup.proof-correct-by-an-element-of-the-normal-subgroup:
`G = N N_G(P)` as sets, and every `g` is `nu` with `n ∈ N` and `uPu⁻¹ = P`. -/
theorem frattini {p : ℕ} (hp : p.Prime) (N : Subgroup G) [N.Normal] [Finite N] (P : Sylow p N) :
    (N : Set G) * (normalizer ((P.toSubgroup.map N.subtype : Subgroup G) : Set G) : Set G) =
        Set.univ ∧
      ∀ g : G, ∃ n ∈ N, ∃ u : G,
        (fun x => u * x * u⁻¹) '' ((P.toSubgroup.map N.subtype : Subgroup G) : Set G) =
          (P.toSubgroup.map N.subtype : Subgroup G) ∧ g = n * u := by
  constructor
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨n, hn, u, hu, e⟩ := factor hp N P g
    exact ⟨n, hn, u, hu, e.symm⟩
  · intro g
    obtain ⟨n, hn, u, hu, e⟩ := factor hp N P g
    exact ⟨n, hn, u, (mem_normalizer_iff_conjugate _ u).mp hu, e⟩

/-- The remark of grp.sylow.frattini-finite-normal-subgroup: if `p` does not divide `|N|`, then `P`
is trivial and its normaliser is `G`. -/
theorem coprime_case {p : ℕ} (hp : p.Prime) (N : Subgroup G) [Finite N] (P : Sylow p N)
    (h : ¬ p ∣ Nat.card N) :
    P.toSubgroup.map N.subtype = ⊥ ∧
      normalizer ((P.toSubgroup.map N.subtype : Subgroup G) : Set G) = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have trivial : P.toSubgroup = ⊥ := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
    have divides : p ^ n ∣ Nat.card N := hn ▸ P.toSubgroup.card_subgroup_dvd_card
    have zero : n = 0 := by
      by_contra nonzero
      exact h ((dvd_pow_self p nonzero).trans divides)
    rw [zero, pow_zero] at hn
    exact Subgroup.card_eq_one.mp hn
  have seen : P.toSubgroup.map N.subtype = ⊥ := by rw [trivial, Subgroup.map_bot]
  refine ⟨seen, ?_⟩
  rw [seen]
  refine eq_top_iff.mpr fun g _ x => ?_
  simp

/-- x.grp.sylow.frattini-finite-normal-subgroup.solution: here `p ^ n` is the largest power of `p`
that divides `|H|`, and `K` is any subgroup of `H` of that order. -/
theorem problem {p n : ℕ} (hp : p.Prime) (H : Subgroup G) [H.Normal] [Finite H]
    (divides : p ^ n ∣ Nat.card H) (largest : ¬ p ^ (n + 1) ∣ Nat.card H)
    (K : Subgroup G) (inside : K ≤ H) (order : Nat.card K = p ^ n) :
    (H : Set G) * (normalizer (K : Set G) : Set G) = Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  -- sylow: a subgroup of the full order p^n is a Sylow subgroup of H.
  have sylow : ∃ P : Sylow p H, P.toSubgroup = K.subgroupOf H := by
    have card : Nat.card (K.subgroupOf H) = p ^ (Nat.card H).factorization p := by
      rw [Nat.card_congr (subgroupOfEquivOfLe inside).toEquiv, order]
      congr 1
      exact le_antisymm
        ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp divides)
        (Nat.lt_succ_iff.mp (not_le.mp fun le =>
          largest ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr le)))
    exact ⟨Sylow.ofCard (K.subgroupOf H) card, rfl⟩
  -- factor: apply the theorem to N = H and P = K.
  obtain ⟨P, hP⟩ := sylow
  have result := (frattini hp H P).1
  have seen : P.toSubgroup.map H.subtype = K := by
    rw [hP, subgroupOf_map_subtype, inf_eq_left.mpr inside]
  rwa [seen] at result

end Arche.Lessons.Sylow.FrattiniFiniteNormal
