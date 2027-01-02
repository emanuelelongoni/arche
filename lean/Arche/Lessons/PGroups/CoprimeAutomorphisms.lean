import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Mathlib.Tactic

/-!
# Automorphisms of order prime to `p` are seen on the Frattini quotient

`ρ : Aut(G) → Aut(G/Φ(G))` is the homomorphism of the imported file.
-/

namespace Arche.Lessons.PGroups.CoprimeAutomorphisms

open Subgroup Arche.Lessons.PGroups.AutOnFrattiniQuotient

/-- The statement `grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient`. -/
structure Claim (p : ℕ) (G : Type*) [Group G] [Finite G] : Prop where
  /-- An automorphism of order prime to `p` with `α(x) ∈ xΦ(G)` for every `x` is the identity. -/
  trivial (α : MulAut G) (co : (orderOf α).Coprime p)
    (h : ∀ x, ∃ u ∈ frattini G, α x = x * u) : α = 1
  /-- `ρ` is injective on each subgroup of `Aut(G)` of order prime to `p`, -/
  injective (A : Subgroup (MulAut G)) (co : (Nat.card A).Coprime p) : Set.InjOn (ρ G) A
  /-- which is so isomorphic to a subgroup of `GL_d(𝔽_p)`, with `d = d(G)`. -/
  linear (A : Subgroup (MulAut G)) (co : (Nat.card A).Coprime p) :
    ∃ H : Subgroup (GL (Fin (Group.rank G)) (ZMod p)), Nonempty (A ≃* H)

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- An injective restriction of `ρ` embeds the subgroup in `GL_d(𝔽_p)`. -/
theorem embeds (hG : IsPGroup p G) (A : Subgroup (MulAut G)) (h : Set.InjOn (ρ G) A) :
    ∃ H : Subgroup (GL (Fin (Group.rank G)) (ZMod p)), Nonempty (A ≃* H) := by
  obtain ⟨c⟩ := exists_basis hG
  obtain ⟨e, -⟩ := AutOnFrattiniQuotient.linear c
  let f : A →* GL (Fin (Group.rank G)) (ZMod p) := (e.toMonoidHom.comp (ρ G)).comp A.subtype
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (h a.2 b.2 (e.injective hab))
  exact ⟨f.range, ⟨MonoidHom.ofInjective hf⟩⟩

/-- `grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient.proof-kernel-is-a-p-group`. -/
theorem kernel_is_a_p_group {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) : Claim p G := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  -- `|K|` is a power of `p`
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (free_action_on_generating_tuples hp hn).isPGroup
  have inj (A : Subgroup (MulAut G)) (co : (Nat.card A).Coprime p) : Set.InjOn (ρ G) A := by
    -- `|A ∩ K|` divides `|A|` and `|K|`
    have h1 : Nat.card (A ⊓ (ρ G).ker : Subgroup _) ∣ Nat.card A := card_dvd_of_le inf_le_left
    have h2 : Nat.card (A ⊓ (ρ G).ker : Subgroup _) ∣ p ^ k := hk ▸ card_dvd_of_le inf_le_right
    have h3 : A ⊓ (ρ G).ker = ⊥ :=
      card_eq_one.1 (Nat.eq_one_of_dvd_coprimes (co.pow_right k) h1 h2)
    intro a ha b hb hab
    have : a⁻¹ * b ∈ A ⊓ (ρ G).ker :=
      ⟨A.mul_mem (A.inv_mem ha) hb, MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, hab]; group)⟩
    rw [h3, mem_bot] at this
    exact inv_mul_eq_one.1 this
  refine ⟨fun α co h => ?_, inj, fun A co => embeds hG A (inj A co)⟩
  -- the order of `α ∈ K` divides `|K|`
  have h1 : orderOf α ∣ p ^ k := hk ▸ orderOf_dvd_natCard _ ((mem_ker_induced _).2 h)
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (co.pow_right k) h1)

/-- `grp.pgroups.coprime-automorphism-faithful-on-frattini-quotient.proof-fixed-point-in-each-coset`. -/
theorem fixed_point_in_each_coset {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) : Claim p G := by
  have first (α : MulAut G) (co : (orderOf α).Coprime p) (hα : α ∈ (ρ G).ker) : α = 1 := by
    by_contra ne
    -- a prime `q` dividing the order `m` of `α`, and `β = α ^ (m / q)`
    obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd fun e => ne (orderOf_eq_one_iff.1 e)
    have := Fact.mk hq
    have hqp : q ≠ p := by
      rintro rfl
      exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes co hdvd dvd_rfl)
    let β := α ^ (orderOf α / q)
    have oβ : orderOf β = q := orderOf_pow_orderOf_div (orderOf_pos α).ne' hdvd
    have hβ : β ∈ (ρ G).ker := pow_mem hα _
    have hz (b : zpowers β) (x : G) : ((b.1 x : G) : G ⧸ frattini G) = x := by
      obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 (zpowers_le.2 hβ b.2) x
      rw [e, QuotientGroup.mk_mul_of_mem _ hu]
    have fixed (x : G) : ∃ y : G, β y = y ∧ (y : G ⧸ frattini G) = x := by
      -- `⟨β⟩` acts on the coset `xΦ`
      let X := {y : G // (y : G ⧸ frattini G) = x}
      let _ : MulAction (zpowers β) X :=
        { smul := fun b y => ⟨b.1 y, (hz b _).trans y.2⟩
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl }
      let e : X ≃ frattini G :=
        { toFun := fun y => ⟨x⁻¹ * y.1, QuotientGroup.eq.1 y.2.symm⟩
          invFun := fun u => ⟨x * u, QuotientGroup.mk_mul_of_mem _ u.2⟩
          left_inv := fun y => Subtype.ext (mul_inv_cancel_left _ _)
          right_inv := fun u => Subtype.ext (inv_mul_cancel_left _ _) }
      -- the number of fixed points is a power of `p` modulo `q`
      have cong := (IsPGroup.of_card (p := q) (n := 1)
        (by rw [Nat.card_zpowers, oβ, pow_one])).card_modEq_card_fixedPoints (G := zpowers β) X
      have := Fact.mk hp
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hG.to_subgroup (frattini G))
      have nd : ¬ q ∣ Nat.card X := by
        rw [Nat.card_congr e, hk]
        exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))
      have : Nat.card (MulAction.fixedPoints (zpowers β) X) ≠ 0 := fun h0 =>
        nd (Nat.modEq_zero_iff_dvd.1 (h0 ▸ cong))
      obtain ⟨⟨y, hy⟩⟩ := (Nat.card_ne_zero.1 this).1
      exact ⟨y.1, congrArg Subtype.val (hy ⟨β, mem_zpowers β⟩), y.2⟩
    -- the fixed points form a subgroup that meets every coset
    let F : Subgroup G := (β : G ≃* G).toMonoidHom.eqLocus (MonoidHom.id G)
    have top : F = ⊤ := by
      refine frattini_nongenerating (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨y, hy, e⟩ := fixed x
      rw [← mul_inv_cancel_left y x]
      exact mul_mem (mem_sup_left hy) (mem_sup_right (QuotientGroup.eq.1 e))
    have : β = 1 := MulEquiv.ext fun g => (top ▸ mem_top g : g ∈ F)
    rw [this, orderOf_one] at oβ
    exact hq.one_lt.ne oβ
  have := Fact.mk hp
  have inj (A : Subgroup (MulAut G)) (co : (Nat.card A).Coprime p) : Set.InjOn (ρ G) A := by
    intro a ha b hb hab
    have hA : a⁻¹ * b ∈ A := A.mul_mem (A.inv_mem ha) hb
    exact inv_mul_eq_one.1 (first _ (co.coprime_dvd_left (orderOf_dvd_natCard _ hA))
      (MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, hab]; group)))
  exact ⟨fun α co h => first α co ((mem_ker_induced _).2 h), inj,
    fun A co => embeds hG A (inj A co)⟩

end Arche.Lessons.PGroups.CoprimeAutomorphisms
