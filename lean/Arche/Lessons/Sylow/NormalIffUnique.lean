import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Sylow.NormalIffUnique

open scoped Pointwise

universe u
variable {G : Type u} [Group G] {p : ℕ}

/-- grp.sylow.normal-iff-unique uses formulation A of grp.sylow.sylow-subgroup. -/
theorem sylow_iff_maximal_of_prime_power_order [Finite G] [Fact p.Prime] (S : Subgroup G) :
    (∃ P : Sylow p G, (P : Subgroup G) = S) ↔
      (∃ k, Nat.card S = p ^ k) ∧
      ∀ Q : Subgroup G, (∃ k, Nat.card Q = p ^ k) → S ≤ Q → Q = S := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨IsPGroup.iff_card.mp P.maximal_isPGroup.prop, fun _ h le =>
      P.maximal_isPGroup.eq_of_ge (IsPGroup.iff_card.mpr h) le⟩
  · rintro ⟨h, m⟩
    exact ⟨⟨S, IsPGroup.iff_card.mpr h, fun Q hQ le =>
      (m Q (IsPGroup.iff_card.mp hQ) le).le⟩, rfl⟩

/-- grp.sylow.normal-iff-unique.proof-conjugacy, class. -/
theorem normal_iff_class (S : Subgroup G) :
    S.Normal ↔ {H : Subgroup G | ∃ g : G, H = S.map (MulAut.conj g).toMonoidHom} = {S} := by
  rw [Subgroup.normal_iff_map_conj_eq]
  constructor
  · intro h
    ext H : 1
    constructor
    · rintro ⟨g, rfl⟩
      exact h g
    · rintro (rfl : H = S)
      exact ⟨1, (h 1).symm⟩
  · intro h g
    exact Set.mem_singleton_iff.mp (h ▸
      (show S.map (MulAut.conj g).toMonoidHom ∈
        {H : Subgroup G | ∃ a : G, H = S.map (MulAut.conj a).toMonoidHom} from ⟨g, rfl⟩))

/-- grp.sylow.normal-iff-unique.proof-conjugacy, conjugates-are-sylow. -/
theorem conjugates_are_sylow {p : ℕ} (S : Sylow p G) :
    {H : Subgroup G | ∃ g : G, H = (S : Subgroup G).map (MulAut.conj g).toMonoidHom} ⊆
      Set.range (fun P : Sylow p G => (P : Subgroup G)) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨g • S, rfl⟩

/-- grp.sylow.normal-iff-unique.proof-conjugacy, unique-to-normal, also used in absorption. -/
theorem normal_of_unique {p : ℕ} (S : Sylow p G) (unique : ∀ Q : Sylow p G, Q = S) :
    (S : Subgroup G).Normal := by
  apply (normal_iff_class _).mpr
  apply Set.Subset.antisymm
  · intro H h
    obtain ⟨Q, rfl⟩ := conjugates_are_sylow S h
    rw [unique Q]
    exact Set.mem_singleton _
  · apply Set.singleton_subset_iff.mpr
    exact ⟨1, congrArg Sylow.toSubgroup (one_smul G S).symm⟩

/-- grp.sylow.normal-iff-unique.proof-conjugacy, sylow-are-conjugates. Only here is transitivity used. -/
theorem sylow_are_conjugates [Finite G] [Fact p.Prime] (S : Sylow p G) :
    Set.range (fun P : Sylow p G => (P : Subgroup G)) ⊆
      {H : Subgroup G | ∃ g : G, H = (S : Subgroup G).map (MulAut.conj g).toMonoidHom} := by
  rintro _ ⟨Q, rfl⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
  exact ⟨g, congrArg Sylow.toSubgroup hg.symm⟩

/-- grp.sylow.normal-iff-unique.proof-conjugacy, normal-to-unique. -/
theorem unique_of_normal_by_conjugacy [Finite G] [Fact p.Prime] (S : Sylow p G)
    (normal : (S : Subgroup G).Normal) : ∀ Q : Sylow p G, Q = S := by
  intro Q
  have h := sylow_are_conjugates S (show (Q : Subgroup G) ∈
    Set.range (fun P : Sylow p G => (P : Subgroup G)) from ⟨Q, rfl⟩)
  rw [(normal_iff_class _).mp normal] at h
  exact Sylow.ext (Set.mem_singleton_iff.mp h)

/-- grp.sylow.normal-iff-unique.proof-conjugacy, including contents and the count. -/
theorem by_conjugacy [Finite G] [Fact p.Prime] (S : Sylow p G) :
    ((S : Subgroup G).Normal ↔ Nat.card (Sylow p G) = 1) ∧
    (Nat.card (Sylow p G) = 1 ↔ ∀ Q : Sylow p G, Q = S) ∧
    ((S : Subgroup G).Normal →
      (∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S) ∧
      ∀ x : G, x ∈ S ↔ ∃ k, orderOf x = p ^ k) := by
  have unique_to_normal := normal_of_unique S
  have normal_to_unique := unique_of_normal_by_conjugacy S
  have contents (hn : (S : Subgroup G).Normal) :
      (∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S) ∧
      ∀ x : G, x ∈ S ↔ ∃ k, orderOf x = p ^ k := by
    have incl : ∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S := by
      intro T hT
      obtain ⟨Q, le⟩ := (IsPGroup.iff_card.mpr hT).exists_le_sylow
      rw [normal_to_unique hn Q] at le
      exact le
    refine ⟨incl, ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.maximal_isPGroup.prop
      have hd := (S : Subgroup G).orderOf_dvd_natCard (x := x) hx
      rw [hn] at hd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact incl (Subgroup.zpowers x) ⟨k, (Nat.card_zpowers x).trans hk⟩
        (Subgroup.mem_zpowers x)
  have count : Nat.card (Sylow p G) = 1 ↔ ∀ Q : Sylow p G, Q = S := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨fun ⟨_, h⟩ Q => (h Q).trans (h S).symm, fun h => ⟨S, h⟩⟩
  exact ⟨Iff.trans ⟨normal_to_unique, unique_to_normal⟩ count.symm, count, contents⟩

/-- grp.sylow.normal-iff-unique.proof-absorb-into-the-normal-one, absorb. -/
theorem absorb [Finite G] [Fact p.Prime] (S : Sylow p G)
    (normal : (S : Subgroup G).Normal) (T : Subgroup G) (hT : ∃ k, Nat.card T = p ^ k) :
    T ≤ (S : Subgroup G) := by
  have product : IsPGroup p ((S : Subgroup G) ⊔ T : Subgroup G) :=
    S.maximal_isPGroup.prop.to_sup_of_normal_left (IsPGroup.iff_card.mpr hT)
  have as_set : (↑((S : Subgroup G) ⊔ T) : Set G) = (S : Set G) * (T : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ Subgroup.le_normalizer_of_normal
  have equal : (S : Subgroup G) ⊔ T = S :=
    S.maximal_isPGroup.eq_of_ge product le_sup_left
  rw [equal] at as_set
  intro x hx
  change x ∈ ((S : Subgroup G) : Set G)
  rw [as_set]
  exact ⟨1, S.one_mem, x, hx, one_mul x⟩

/-- grp.sylow.normal-iff-unique.proof-absorb-into-the-normal-one, including the reverse implication from containment. -/
theorem by_absorption [Finite G] [Fact p.Prime] (S : Sylow p G) :
    ((S : Subgroup G).Normal ↔ Nat.card (Sylow p G) = 1) ∧
    (Nat.card (Sylow p G) = 1 ↔ ∀ Q : Sylow p G, Q = S) ∧
    ((S : Subgroup G).Normal →
      (∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S) ∧
      ∀ x : G, x ∈ S ↔ ∃ k, orderOf x = p ^ k) ∧
    ((S : Subgroup G).Normal ↔ ∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S) := by
  have absorb := absorb S
  have unique (incl : ∀ T : Subgroup G, (∃ k, Nat.card T = p ^ k) → T ≤ S) :
      ∀ Q : Sylow p G, Q = S := by
    intro Q
    exact Sylow.ext (Q.maximal_isPGroup.eq_of_ge S.maximal_isPGroup.prop
      (incl Q (IsPGroup.iff_card.mp Q.maximal_isPGroup.prop))).symm
  have normal := normal_of_unique S
  have p_elements (hn : (S : Subgroup G).Normal) :
      ∀ x : G, x ∈ S ↔ ∃ k, orderOf x = p ^ k := by
    have incl := absorb hn
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.maximal_isPGroup.prop
      have hd := (S : Subgroup G).orderOf_dvd_natCard (x := x) hx
      rw [hn] at hd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact incl (Subgroup.zpowers x) ⟨k, (Nat.card_zpowers x).trans hk⟩
        (Subgroup.mem_zpowers x)
  have count : Nat.card (Sylow p G) = 1 ↔ ∀ Q : Sylow p G, Q = S := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨fun ⟨_, h⟩ Q => (h Q).trans (h S).symm, fun h => ⟨S, h⟩⟩
  exact ⟨Iff.trans ⟨fun hn => unique (absorb hn), normal⟩ count.symm, count,
    fun hn => ⟨absorb hn, p_elements hn⟩, ⟨absorb, fun h => normal (unique h)⟩⟩

end Arche.Lessons.Sylow.NormalIffUnique
