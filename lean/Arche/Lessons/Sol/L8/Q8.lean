import Mathlib

/-!
The quaternion group of order 8 is not a semidirect product of two proper subgroups.
-/

namespace Arche.Lessons.Sol.L8.Q8

open QuaternionGroup

/-- The only element of order 2 of `Q₈` is `a 2` (that is, `-I`). -/
theorem orderOf_eq_two_iff_eq (g : QuaternionGroup 2) : orderOf g = 2 ↔ g = a 2 := by
  have h : ∀ g : QuaternionGroup 2, (g * g = 1 ∧ g ≠ 1) ↔ g = a 2 := by decide
  rw [orderOf_eq_prime_iff, pow_two]
  exact h g

/-- Every non-trivial subgroup of `Q₈` contains `a 2`. -/
theorem neg_one_mem (K : Subgroup (QuaternionGroup 2)) (hK : K ≠ ⊥) :
    (a 2 : QuaternionGroup 2) ∈ K := by
  have h : ∀ g : QuaternionGroup 2, g ≠ 1 → g = a 2 ∨ g * g = a 2 := by decide
  obtain ⟨⟨g, hg⟩, hne⟩ := K.ne_bot_iff_exists_ne_one.1 hK
  have hg1 : g ≠ 1 := fun e => hne (Subtype.ext e)
  rcases h _ hg1 with e | e
  · exact e ▸ hg
  · exact e ▸ K.mul_mem hg hg

theorem no_complement (N H : Subgroup (QuaternionGroup 2)) (hN : N ≠ ⊥) (hH : H ≠ ⊥) :
    ¬ N.IsComplement' H := by
  intro h
  have h1 : (a 2 : QuaternionGroup 2) ∈ N ⊓ H := ⟨neg_one_mem N hN, neg_one_mem H hH⟩
  rw [h.isCompl.inf_eq_bot, Subgroup.mem_bot] at h1
  exact absurd h1 (by decide)

theorem no_complement_of_proper (N H : Subgroup (QuaternionGroup 2)) (hN : N ≠ ⊤) (hH : H ≠ ⊤) :
    ¬ N.IsComplement' H := by
  intro h
  refine no_complement N H ?_ ?_ h
  · rintro rfl
    exact hH (Subgroup.isComplement'_bot_left.1 h)
  · rintro rfl
    exact hN (Subgroup.isComplement'_bot_right.1 h)

/-- `Q₈` is not isomorphic to a direct product of two of its proper subgroups. -/
theorem not_direct_product (N H : Subgroup (QuaternionGroup 2)) (hN : N ≠ ⊤) (hH : H ≠ ⊤) :
    ¬ Nonempty (N × H ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  let f : N →* QuaternionGroup 2 := e.toMonoidHom.comp (MonoidHom.inl N H)
  let g : H →* QuaternionGroup 2 := e.toMonoidHom.comp (MonoidHom.inr N H)
  have hf : Function.Injective f := e.injective.comp fun x y h => (Prod.ext_iff.1 h).1
  have hg : Function.Injective g := e.injective.comp fun x y h => (Prod.ext_iff.1 h).2
  have cf : Nat.card f.range = Nat.card N :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have cg : Nat.card g.range = Nat.card H :=
    (Nat.card_congr (MonoidHom.ofInjective hg).toEquiv).symm
  have hc : Nat.card N * Nat.card H = Nat.card (QuaternionGroup 2) := by
    rw [← Nat.card_prod]; exact Nat.card_congr e.toEquiv
  have key : ∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊤ → Nat.card K ≠ Nat.card (QuaternionGroup 2) :=
    fun K hK h => hK (K.eq_top_of_card_eq h)
  refine no_complement_of_proper f.range g.range ?_ ?_ ?_
  · intro h
    exact key N hN (by rw [← cf, h, Subgroup.card_top])
  · intro h
    exact key H hH (by rw [← cg, h, Subgroup.card_top])
  · refine Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cf, cg, hc]) ?_
    rw [Subgroup.disjoint_def]
    rintro x ⟨n, rfl⟩ ⟨m, hm⟩
    have := e.injective hm
    have hn : n = 1 := ((Prod.ext_iff.1 this).1).symm
    rw [hn, map_one]

/-- grp.zoo.false-nonabelian-group-is-a-semidirect-product.witness -/
theorem witness :
    (∃ x y : QuaternionGroup 2, x * y ≠ y * x) ∧
    (∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g = a 2) ∧
    (∀ K : Subgroup (QuaternionGroup 2), K ≠ ⊥ → (a 2 : QuaternionGroup 2) ∈ K) ∧
    (∀ K L : Subgroup (QuaternionGroup 2), K ≠ ⊥ → L ≠ ⊥ → (a 2 : QuaternionGroup 2) ∈ K ⊓ L) ∧
    (∀ N H : Subgroup (QuaternionGroup 2), N ≠ ⊥ → N ≠ ⊤ → ¬ N.IsComplement' H) ∧
    (∀ N H : Subgroup (QuaternionGroup 2), N ≠ ⊤ → H ≠ ⊤ → ¬ Nonempty (N × H ≃* QuaternionGroup 2)) ∧
    ¬ (∀ (G : Type) [Group G], (∃ x y : G, x * y ≠ y * x) →
      ∃ N H : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ H ≠ ⊤ ∧ N.IsComplement' H) := by
  have nonab : ∃ x y : QuaternionGroup 2, x * y ≠ y * x := ⟨a 1, xa 0, by decide⟩
  refine ⟨nonab, orderOf_eq_two_iff_eq, neg_one_mem,
    fun K L hK hL => ⟨neg_one_mem K hK, neg_one_mem L hL⟩, ?_, not_direct_product, ?_⟩
  · intro N H hN hN' h
    refine no_complement N H hN ?_ h
    rintro rfl
    exact hN' (Subgroup.isComplement'_bot_right.1 h)
  · intro claim
    obtain ⟨N, H, _, hN, hH, h⟩ := claim (QuaternionGroup 2) nonab
    exact no_complement_of_proper N H hN hH h

end Arche.Lessons.Sol.L8.Q8
