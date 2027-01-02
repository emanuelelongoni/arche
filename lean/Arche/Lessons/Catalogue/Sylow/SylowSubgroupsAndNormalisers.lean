import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! A normal Sylow subgroup of a normal subgroup is normal in the whole group (two proofs), and one
Sylow normaliser inside another. A subgroup `P` of `N ≤ G` is seen in `G` as `P.map N.subtype`. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.SylowSubgroupsAndNormalisers

open Subgroup

universe u
variable {G : Type u} [Group G] [Finite G]

/-- Atom: `grp.sylow.normal-sylow-of-normal-subgroup.proof-characteristic`. -/
theorem normal_by_characteristic {p : ℕ} (hp : p.Prime) (N : Subgroup G) (hN : N.Normal)
    (P : Sylow p N) (hP : (P : Subgroup N).Normal) :
    ((P : Subgroup N).map N.subtype).Normal ∧
      ∀ φ : N ≃* N, (P : Subgroup N).map φ.toMonoidHom = P := by
  have := Fact.mk hp
  -- P is the only Sylow p-subgroup of N
  have only : ∀ Q : Sylow p N, Q = P := by
    have := P.unique_of_normal hP
    exact fun Q => Subsingleton.elim Q P
  -- an automorphism carries P to a Sylow p-subgroup
  have char : ∀ φ : N ≃* N, (P : Subgroup N).map φ.toMonoidHom = P := by
    intro φ
    let Q : Sylow p N := P.mapSurjective (f := φ.toMonoidHom) φ.surjective
    exact congrArg Sylow.toSubgroup (only Q)
  refine ⟨⟨?_⟩, char⟩
  -- conjugation by g restricts to an automorphism of N
  rintro _ ⟨x, hx, rfl⟩ g
  have moved : MulAut.conjNormal g x ∈ (P : Subgroup N).map
      (MulAut.conjNormal (H := N) g).toMonoidHom := ⟨x, hx, rfl⟩
  rw [char] at moved
  exact ⟨_, moved, MulAut.conjNormal_apply g x⟩

/-- Atom: `grp.sylow.normal-sylow-of-normal-subgroup.proof-frattini`. -/
theorem normal_by_frattini {p : ℕ} (hp : p.Prime) (N : Subgroup G) (hN : N.Normal)
    (P : Sylow p N) (hP : (P : Subgroup N).Normal) :
    ((P : Subgroup N).map N.subtype).Normal := by
  have := Fact.mk hp
  have frattini : normalizer (((P : Subgroup N).map N.subtype : Subgroup G) : Set G) ⊔ N = ⊤ :=
    P.normalizer_sup_eq_top
  have le : N ≤ normalizer (((P : Subgroup N).map N.subtype : Subgroup G) : Set G) := by
    intro n hn x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨n, hn⟩ * y * ⟨n, hn⟩⁻¹, hP.conj_mem y hy _, rfl⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨⟨n, hn⟩⁻¹ * y * ⟨n, hn⟩, by
        have := hP.conj_mem y hy ⟨n, hn⟩⁻¹
        rwa [inv_inv] at this, ?_⟩
      have e' : (y : G) = n * x * n⁻¹ := e
      change n⁻¹ * (y : G) * n = x
      rw [e']
      group
  rw [sup_eq_left.2 le] at frattini
  exact normalizer_eq_top_iff.mp frattini

/-- The lemma, for a subgroup `N` that is the normaliser of `P`. -/
theorem inside_aux {p q b m : ℕ} (hp : p.Prime) (hq : q.Prime) (P : Sylow p G)
    (N : Subgroup G) (hNP : N = normalizer ((P : Subgroup G) : Set G))
    (hG : Nat.card G = q ^ b * m) (hm : ¬ q ∣ m) (hN : q ^ b ∣ Nat.card N)
    (Q : Sylow q N) (only : ∀ Q', Q' = Q) :
    ∃ S : Sylow q G, (S : Subgroup G) = (Q : Subgroup N).map N.subtype ∧
      N ≤ normalizer ((S : Subgroup G) : Set G) ∧
      Nat.card (Sylow q G) ∣ Nat.card (Sylow p G) ∧
      ((∀ d, d ∣ m → d ≡ 1 [MOD q] → d ∣ Nat.card (Sylow p G) → d = 1) →
        Nat.card (Sylow q G) = 1) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero q)
  have full : (Nat.card G).factorization q = b := by
    rw [hG, Nat.factorization_mul (pow_ne_zero b hq.ne_zero) m0]
    simp [hq.factorization, Nat.factorization_eq_zero_of_not_dvd hm]
  -- the full power of q dividing |N| is q ^ b
  have fullN : (Nat.card N).factorization q = b := by
    apply le_antisymm
    · rw [← full]
      exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2
        N.card_subgroup_dvd_card q
    · exact (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hN
  have cQ : Nat.card (Q : Subgroup N) = q ^ b := by rw [Q.card_eq_multiplicity, fullN]
  let S : Sylow q G := Sylow.ofCard ((Q : Subgroup N).map N.subtype) (by
    rw [Subgroup.card_map_of_injective N.subtype_injective, cQ, full])
  have hS : (S : Subgroup G) = (Q : Subgroup N).map N.subtype := rfl
  -- conjugation by g in N carries Q to a Sylow q-subgroup of N, hence to Q
  have conj : ∀ (g x : N), x ∈ Q → g * x * g⁻¹ ∈ Q := by
    intro g x hx
    have h : g * x * g⁻¹ ∈ g • Q := ⟨x, hx, rfl⟩
    rwa [only (g • Q)] at h
  have le : N ≤ normalizer ((S : Subgroup G) : Set G) := by
    intro n hn x
    rw [hS]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨n, hn⟩ * y * ⟨n, hn⟩⁻¹, conj _ y hy, rfl⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨⟨n, hn⟩⁻¹ * y * ⟨n, hn⟩, by simpa using conj ⟨n, hn⟩⁻¹ y hy, ?_⟩
      have e' : (y : G) = n * x * n⁻¹ := e
      change n⁻¹ * (y : G) * n = x
      rw [e']
      group
  -- [G : N] = [G : N_G(Q)] [N_G(Q) : N]
  have dvd : Nat.card (Sylow q G) ∣ Nat.card (Sylow p G) := by
    rw [S.card_eq_index_normalizer, P.card_eq_index_normalizer,
      show normalizer (P : Set G) = N from hNP.symm]
    exact ⟨_, ((mul_comm _ _).trans (relIndex_mul_index le)).symm⟩
  refine ⟨S, hS, le, dvd, fun allowed => allowed _ ?_ (card_sylow_modEq_one q G) dvd⟩
  -- n_q divides m
  have cS : Nat.card (S : Subgroup G) = q ^ b := by rw [S.card_eq_multiplicity, full]
  have mul := (S : Subgroup G).card_mul_index
  rw [cS, hG] at mul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos b) mul ▸ S.card_dvd_index

/-- Atom: `grp.sylow.normaliser-inside-normaliser.proof-unique-sylow-is-normalised`. The full power
`q ^ b` of `q` in `|G| = q ^ b * m` divides `|N_G(P)|`, and `Q` is the only Sylow `q`-subgroup of
`N_G(P)`. -/
theorem normaliser_inside_normaliser {p q b m : ℕ} (hp : p.Prime) (hq : q.Prime) (P : Sylow p G)
    (hG : Nat.card G = q ^ b * m) (hm : ¬ q ∣ m)
    (hN : q ^ b ∣ Nat.card (normalizer ((P : Subgroup G) : Set G)))
    (Q : Sylow q (normalizer ((P : Subgroup G) : Set G))) (only : ∀ Q', Q' = Q) :
    ∃ S : Sylow q G,
      (S : Subgroup G) = (Q : Subgroup (normalizer ((P : Subgroup G) : Set G))).map
        (normalizer ((P : Subgroup G) : Set G)).subtype ∧
      normalizer ((P : Subgroup G) : Set G) ≤ normalizer ((S : Subgroup G) : Set G) ∧
      Nat.card (Sylow q G) ∣ Nat.card (Sylow p G) ∧
      ((∀ d, d ∣ m → d ≡ 1 [MOD q] → d ∣ Nat.card (Sylow p G) → d = 1) →
        Nat.card (Sylow q G) = 1) :=
  inside_aux hp hq P _ rfl hG hm hN Q only

end Arche.Lessons.Catalogue.Sylow.SylowSubgroupsAndNormalisers
