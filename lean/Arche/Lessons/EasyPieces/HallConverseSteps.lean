import Mathlib

/-! Certificate of `x.grp.solvable.hall-theorems.12.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.HallConverseSteps

open scoped Pointwise

universe u

namespace Exercise05

def r4 : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
def s4 : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
def c4 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

def P2set : Finset (Equiv.Perm (Fin 4)) :=
  {1, r4, r4 ^ 2, r4 ^ 3, s4, r4 * s4, r4 ^ 2 * s4, r4 ^ 3 * s4}

def P3set : Finset (Equiv.Perm (Fin 4)) := {1, c4, c4 ^ 2}

def P2 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := ↑P2set
  one_mem' := by
    change (1 : Equiv.Perm (Fin 4)) ∈ P2set
    decide
  mul_mem' := by
    intro a b ha hb
    change a ∈ P2set at ha
    change b ∈ P2set at hb
    change a * b ∈ P2set
    exact (by decide : ∀ a ∈ P2set, ∀ b ∈ P2set, a * b ∈ P2set) a ha b hb
  inv_mem' := by
    intro a ha
    change a ∈ P2set at ha
    change a⁻¹ ∈ P2set
    exact (by decide : ∀ a ∈ P2set, a⁻¹ ∈ P2set) a ha

def P3 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := ↑P3set
  one_mem' := by
    change (1 : Equiv.Perm (Fin 4)) ∈ P3set
    decide
  mul_mem' := by
    intro a b ha hb
    change a ∈ P3set at ha
    change b ∈ P3set at hb
    change a * b ∈ P3set
    exact (by decide : ∀ a ∈ P3set, ∀ b ∈ P3set, a * b ∈ P3set) a ha b hb
  inv_mem' := by
    intro a ha
    change a ∈ P3set at ha
    change a⁻¹ ∈ P3set
    exact (by decide : ∀ a ∈ P3set, a⁻¹ ∈ P3set) a ha

lemma card_P2 : Nat.card P2 = 8 := by
  change Nat.card (P2set : Set (Equiv.Perm (Fin 4))) = 8
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

lemma card_P3 : Nat.card P3 = 3 := by
  change Nat.card (P3set : Set (Equiv.Perm (Fin 4))) = 3
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

lemma card_perm4 : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
  rw [Nat.card_perm, Nat.card_fin]
  norm_num [Nat.factorial]

lemma not_normal_P2 : ¬ P2.Normal := by
  intro h
  have hmem : Equiv.swap (2 : Fin 4) 3 * r4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P2 :=
    h.conj_mem r4 (by change r4 ∈ P2set; decide) (Equiv.swap (2 : Fin 4) 3)
  change Equiv.swap (2 : Fin 4) 3 * r4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P2set at hmem
  exact (by
    decide : ¬ (Equiv.swap (2 : Fin 4) 3 * r4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P2set)) hmem

lemma not_normal_P3 : ¬ P3.Normal := by
  intro h
  have hmem : Equiv.swap (2 : Fin 4) 3 * c4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P3 :=
    h.conj_mem c4 (by change c4 ∈ P3set; decide) (Equiv.swap (2 : Fin 4) 3)
  change Equiv.swap (2 : Fin 4) 3 * c4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P3set at hmem
  exact (by
    decide : ¬ (Equiv.swap (2 : Fin 4) 3 * c4 * (Equiv.swap (2 : Fin 4) 3)⁻¹ ∈ P3set)) hmem

noncomputable def P2sylow : Sylow 2 (Equiv.Perm (Fin 4)) :=
  (IsPGroup.of_card (by rw [card_P2]; norm_num : Nat.card P2 = 2 ^ 3)).toSylow (by
    have h := P2.card_mul_index
    rw [card_perm4, card_P2] at h
    norm_num at h
    have hindex : P2.index = 3 := by omega
    rw [hindex]
    norm_num)

noncomputable def P3sylow : Sylow 3 (Equiv.Perm (Fin 4)) :=
  (IsPGroup.of_card (by rw [card_P3]; norm_num : Nat.card P3 = 3 ^ 1)).toSylow (by
    have h := P3.card_mul_index
    rw [card_perm4, card_P3] at h
    norm_num at h
    have hindex : P3.index = 8 := by omega
    rw [hindex]
    norm_num)

lemma coe_P2sylow : (P2sylow : Subgroup (Equiv.Perm (Fin 4))) = P2 := rfl

lemma coe_P3sylow : (P3sylow : Subgroup (Equiv.Perm (Fin 4))) = P3 := rfl

lemma index_P2sylow : ((P2sylow : Subgroup (Equiv.Perm (Fin 4)))).index = 3 := by
  change P2.index = 3
  have h := P2.card_mul_index
  rw [card_perm4, card_P2] at h
  norm_num at h
  omega

lemma index_P3sylow : ((P3sylow : Subgroup (Equiv.Perm (Fin 4)))).index = 8 := by
  change P3.index = 8
  have h := P3.card_mul_index
  rw [card_perm4, card_P3] at h
  norm_num at h
  omega

lemma card_sylow2 : Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3 := by
  haveI : Finite (Sylow 2 (Equiv.Perm (Fin 4))) := Sylow.finite_of_finiteIndex P2sylow
  have hidx : P2sylow.index = 3 := index_P2sylow
  have hdvd : Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) ∣ 3 := by
    have h := Sylow.card_dvd_index P2sylow
    rwa [hidx] at h
  have hne1 : Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (Sylow 2 (Equiv.Perm (Fin 4))) :=
      (Nat.card_eq_one_iff_unique.mp h1).1
    have hnorm : (P2sylow : Subgroup (Equiv.Perm (Fin 4))).Normal :=
      Sylow.normal_of_subsingleton P2sylow
    rw [coe_P2sylow] at hnorm
    exact not_normal_P2 hnorm
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact absurd h1 hne1
  · exact h3

lemma eq_four_of_dvd_eight_mod_three {n : ℕ} (hdvd : n ∣ 8)
    (hmod : n ≡ 1 [MOD 3]) (hne : n ≠ 1) : n = 4 := by
  have h0 : 0 < n := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : n ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hmod' : n % 3 = 1 := by
    rw [Nat.ModEq] at hmod
    simpa using hmod
  rcases hdvd with ⟨k, hk⟩
  interval_cases n <;> omega

lemma card_sylow3 : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 := by
  haveI : Finite (Sylow 3 (Equiv.Perm (Fin 4))) := Sylow.finite_of_finiteIndex P3sylow
  have hidx : P3sylow.index = 8 := index_P3sylow
  have hdvd : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) ∣ 8 := by
    have h := Sylow.card_dvd_index P3sylow
    rwa [hidx] at h
  have hne1 : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (Sylow 3 (Equiv.Perm (Fin 4))) :=
      (Nat.card_eq_one_iff_unique.mp h1).1
    have hnorm : (P3sylow : Subgroup (Equiv.Perm (Fin 4))).Normal :=
      Sylow.normal_of_subsingleton P3sylow
    rw [coe_P3sylow] at hnorm
    exact not_normal_P3 hnorm
  have hmod : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) ≡ 1 [MOD 3] :=
    card_sylow_modEq_one (p := 3) (G := Equiv.Perm (Fin 4))
  exact eq_four_of_dvd_eight_mod_three hdvd hmod hne1

lemma no_normal_sylow2 : ∀ P : Sylow 2 (Equiv.Perm (Fin 4)), ¬ P.Normal := by
  haveI : Finite (Sylow 2 (Equiv.Perm (Fin 4))) := Sylow.finite_of_finiteIndex P2sylow
  intro P hP
  haveI : Unique (Sylow 2 (Equiv.Perm (Fin 4))) := Sylow.unique_of_normal P hP
  have hcard1 : Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have h3 := card_sylow2
  omega

lemma no_normal_sylow3 : ∀ Q : Sylow 3 (Equiv.Perm (Fin 4)), ¬ Q.Normal := by
  haveI : Finite (Sylow 3 (Equiv.Perm (Fin 4))) := Sylow.finite_of_finiteIndex P3sylow
  intro Q hQ
  haveI : Unique (Sylow 3 (Equiv.Perm (Fin 4))) := Sylow.unique_of_normal Q hQ
  have hcard1 : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have h4 := card_sylow3
  omega

lemma counterexample_lemma :
    ∃ p q a b : ℕ,
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Nat.card (Equiv.Perm (Fin 4)) = p ^ a * q ^ b ∧
      (∀ P : Sylow p (Equiv.Perm (Fin 4)), ¬ P.Normal) ∧
      (∀ Q : Sylow q (Equiv.Perm (Fin 4)), ¬ Q.Normal) := by
  refine ⟨2, 3, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, no_normal_sylow2, no_normal_sylow3⟩
  rw [card_perm4]
  norm_num

lemma exists_minimal_normal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ (∀ M : Subgroup G, M.Normal → M < N → M = ⊥) := by
  have h : ∀ n : ℕ, ∀ N : Subgroup G, Nat.card N = n → N.Normal → N ≠ ⊥ →
      ∃ M : Subgroup G, M ≤ N ∧ M.Normal ∧ M ≠ ⊥ ∧
        ∀ L : Subgroup G, L.Normal → L < M → L = ⊥ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro N hcardN hNnorm hNne
      by_cases hmin : ∀ L : Subgroup G, L.Normal → L < N → L = ⊥
      · exact ⟨N, le_rfl, hNnorm, hNne, hmin⟩
      · push_neg at hmin
        obtain ⟨L, hLnorm, hLlt, hLne⟩ := hmin
        have hlt : Nat.card L < n := by
          rw [← hcardN]
          exact Subgroup.card_lt_of_lt hLlt
        obtain ⟨M, hML, hMnorm, hMne, hMmin⟩ :=
          ih (Nat.card L) hlt L rfl hLnorm hLne
        exact ⟨M, hML.trans hLlt.le, hMnorm, hMne, hMmin⟩
  have htopne : (⊤ : Subgroup G) ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hmem : x * y⁻¹ ∈ (⊤ : Subgroup G) := trivial
    rw [hbot] at hmem
    have h1 : x * y⁻¹ = 1 := Subgroup.mem_bot.mp hmem
    apply hxy
    calc x = (x * y⁻¹) * y := by group
      _ = 1 * y := by rw [h1]
      _ = y := one_mul y
  obtain ⟨M, -, hMnorm, hMne, hMmin⟩ :=
    h (Nat.card (⊤ : Subgroup G)) ⊤ rfl inferInstance htopne
  exact ⟨M, hMnorm, hMne, hMmin⟩

lemma minimal_normal_prime_power {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} (hNnorm : N.Normal) (hNne : N ≠ ⊥)
    (hNmin : ∀ M : Subgroup G, M.Normal → M < N → M = ⊥) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  haveI : N.Normal := hNnorm
  have hcommlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hNne
  haveI : (⁅N, N⁆ : Subgroup G).Normal := inferInstance
  have hcommbot : (⁅N, N⁆ : Subgroup G) = ⊥ := hNmin ⁅N, N⁆ inferInstance hcommlt
  haveI : IsMulCommutative ↥N := (Subgroup.commutator_self_eq_bot_iff (H := N)).mp hcommbot
  haveI : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have hcardne1 : Nat.card ↥N ≠ 1 := by
    intro h1
    have hsub : Subsingleton ↥N := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥N
    exact hxy (hsub.elim x y)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcardne1
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p ↥N))
  haveI : Finite (Sylow p ↥N) := Sylow.finite_of_finiteIndex P
  have hPnormal : (P : Subgroup ↥N).Normal :=
    Subgroup.normal_of_isMulCommutative (P : Subgroup ↥N)
  haveI hPchar : (P : Subgroup ↥N).Characteristic :=
    Sylow.characteristic_of_normal P hPnormal
  have hmapnormal : (Subgroup.map N.subtype (P : Subgroup ↥N)).Normal := inferInstance
  have hmaple : Subgroup.map N.subtype (P : Subgroup ↥N) ≤ N :=
    Subgroup.map_subtype_le (P : Subgroup ↥N)
  have hPne : (P : Subgroup ↥N) ≠ ⊥ := Sylow.ne_bot_of_dvd_card P hpdvd
  have hmapne : Subgroup.map N.subtype (P : Subgroup ↥N) ≠ ⊥ := by
    intro hmapbot
    apply hPne
    have hle : (P : Subgroup ↥N) ≤ N.subtype.ker :=
      (Subgroup.map_eq_bot_iff (P : Subgroup ↥N)).mp hmapbot
    have hker : N.subtype.ker = ⊥ := Subgroup.ker_subtype N
    rw [hker] at hle
    exact le_bot_iff.mp hle
  have hmapeq : Subgroup.map N.subtype (P : Subgroup ↥N) = N := by
    rcases lt_or_eq_of_le hmaple with hlt | heq
    · exact absurd (hNmin _ hmapnormal hlt) hmapne
    · exact heq
  have hmapcard :
      Nat.card (Subgroup.map N.subtype (P : Subgroup ↥N)) =
        Nat.card (P : Subgroup ↥N) :=
    Subgroup.card_map_of_injective (K := (P : Subgroup ↥N)) N.subtype_injective
  have hNcard : Nat.card ↥N = p ^ (Nat.card ↥N).factorization p := by
    have hPcard := Sylow.card_eq_multiplicity P
    calc Nat.card ↥N
        = Nat.card (Subgroup.map N.subtype (P : Subgroup ↥N)) := by rw [hmapeq]
      _ = Nat.card (P : Subgroup ↥N) := hmapcard
      _ = p ^ (Nat.card ↥N).factorization p := hPcard
  exact ⟨p, hp, IsPGroup.of_card hNcard⟩

lemma solvable_normal_prime_power {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p N := by
  obtain ⟨N, hNnorm, hNne, hNmin⟩ := exists_minimal_normal (G := G)
  obtain ⟨p, hp, hP⟩ := minimal_normal_prime_power (G := G) hNnorm hNne hNmin
  exact ⟨N, hNnorm, hNne, p, hp, hP⟩

/-- A `p`-complement of a group `G`: a subgroup `H` of order coprime to `p` and of
index a power of `p`. -/
def IsPComplement (p : ℕ) (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  Nat.Coprime p (Nat.card H) ∧ ∃ a : ℕ, H.index = p ^ a

/-- `G` has a `p`-complement for every prime `p`. -/
def HasAllPComplements (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsPComplement p G H

lemma prime_pow_of_dvd_prime_pow {p d a : ℕ} (hp : p.Prime) (h : d ∣ p ^ a) :
    ∃ b : ℕ, d = p ^ b := by
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp h
  exact ⟨b, hb⟩

lemma relIndex_dvd_index_of_normal_right {G : Type*} [Group G] [Finite G]
    {H N : Subgroup G} (hN : N.Normal) :
    H.relIndex N ∣ H.index := by
  haveI : N.Normal := hN
  have h1 : (H ⊓ N).relIndex H * H.relIndex (H ⊔ N) = (H ⊓ N).relIndex (H ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (H ⊓ N) H (H ⊔ N) inf_le_left le_sup_left
  have h2 : (H ⊓ N).relIndex N * N.relIndex (H ⊔ N) = (H ⊓ N).relIndex (H ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (H ⊓ N) N (H ⊔ N) inf_le_right le_sup_right
  rw [Subgroup.inf_relIndex_left] at h1
  rw [Subgroup.inf_relIndex_right] at h2
  rw [Subgroup.relIndex_sup_right] at h2
  have hpos : 0 < N.relIndex H := by
    have hmul := Subgroup.relIndex_mul_card (H := N) (K := H)
    have hcard : 0 < Nat.card (H : Type _) := Nat.card_pos
    have hpos : 0 < N.relIndex H * Nat.card (N ⊓ H : Subgroup G) := by
      rw [hmul]; exact hcard
    exact Nat.pos_of_mul_pos_right hpos
  have heq : H.relIndex N = H.relIndex (H ⊔ N) := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc N.relIndex H * H.relIndex N = H.relIndex N * N.relIndex H := by ring
      _ = (H ⊓ N).relIndex (H ⊔ N) := h2
      _ = N.relIndex H * H.relIndex (H ⊔ N) := h1.symm
  rw [heq]
  exact Subgroup.relIndex_dvd_index_of_le le_sup_left

lemma isPComplement_of_normalSubgroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {H N : Subgroup G} (hH : IsPComplement p G H) (hN : N.Normal) :
    ∃ K : Subgroup N, IsPComplement p N K := by
  refine ⟨H.subgroupOf N, ?_, ?_⟩
  · obtain ⟨hcop, -⟩ := hH
    have hdiv : Nat.card (H.subgroupOf N) ∣ Nat.card H := by
      have h := Subgroup.card_comap_dvd_of_injective H N.subtype N.subtype_injective
      simpa [Subgroup.subgroupOf, Subgroup.comap] using h
    exact hcop.coprime_dvd_right hdiv
  · obtain ⟨-, a, ha⟩ := hH
    have hdvd : (H.subgroupOf N).index ∣ p ^ a := by
      rw [← ha]
      exact relIndex_dvd_index_of_normal_right (H := H) (N := N) hN
    obtain ⟨b, hb⟩ := prime_pow_of_dvd_prime_pow (a := a) hp hdvd
    exact ⟨b, hb⟩

lemma isPComplement_of_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {H N : Subgroup G} (hN : N.Normal) (hH : IsPComplement p G H) :
    ∃ K : Subgroup (G ⧸ N), IsPComplement p (G ⧸ N) K := by
  haveI : N.Normal := hN
  refine ⟨H.map (QuotientGroup.mk' N), ?_, ?_⟩
  · obtain ⟨hcop, -⟩ := hH
    have hdiv : Nat.card (H.map (QuotientGroup.mk' N)) ∣ Nat.card H :=
      Subgroup.card_map_dvd (H := H) (f := QuotientGroup.mk' N)
    exact hcop.coprime_dvd_right hdiv
  · obtain ⟨-, a, ha⟩ := hH
    have hdvd : (H.map (QuotientGroup.mk' N)).index ∣ p ^ a := by
      rw [← ha]
      exact Subgroup.index_map_dvd (H := H) (f := QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N)
    obtain ⟨b, hb⟩ := prime_pow_of_dvd_prime_pow (a := a) hp hdvd
    exact ⟨b, hb⟩

lemma hasAllPComplements_of_normalSubgroup {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N.Normal) (hG : HasAllPComplements G) :
    HasAllPComplements N := by
  intro p hp
  obtain ⟨H, hH⟩ := hG p hp
  exact isPComplement_of_normalSubgroup hp hH hN

lemma hasAllPComplements_quotient {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N.Normal) (hG : HasAllPComplements G) :
    HasAllPComplements (G ⧸ N) := by
  intro p hp
  obtain ⟨H, hH⟩ := hG p hp
  exact isPComplement_of_quotient hp hN hH

lemma card_subgroup_lt_of_ne_top {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (h : N ≠ ⊤) : Nat.card N < Nat.card G := by
  have hlt : N < ⊤ := lt_top_iff_ne_top.mpr h
  simpa using Subgroup.card_lt_of_lt (H := N) (K := ⊤) hlt

lemma card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (h : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [← Subgroup.index_eq_card]
  haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr h
  have hcardN : 1 < Nat.card N := Finite.one_lt_card
  have hpos : 0 < N.index := by
    rw [Subgroup.index_eq_card]; exact Nat.card_pos
  calc N.index < N.index * Nat.card N := by
        simpa using Nat.mul_lt_mul_of_pos_left hcardN hpos
    _ = Nat.card G := N.index_mul_card

lemma minimal_counterexample_simple
    {G : Type u} [Group G] [Finite G]
    (hG : HasAllPComplements G) (hns : ¬ Group.IsSolvable G)
    (hmin : ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H) :
    IsSimpleGroup G ∧ ¬ IsMulCommutative G := by
  have hnt : Nontrivial G := by
    by_contra h
    haveI : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    exact hns inferInstance
  have hsimple : IsSimpleGroup G := by
    rw [isSimpleGroup_iff]
    refine ⟨hnt, ?_⟩
    intro N hNnorm
    haveI : N.Normal := hNnorm
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      by_contra htop
      have hsolN : Group.IsSolvable N :=
        hmin N (card_subgroup_lt_of_ne_top htop)
          (hasAllPComplements_of_normalSubgroup hNnorm hG)
      have hsolQ : Group.IsSolvable (G ⧸ N) :=
        hmin (G ⧸ N) (card_quotient_lt_of_ne_bot hbot)
          (hasAllPComplements_quotient hNnorm hG)
      exact hns (Group.isSolvable_of_subgroup_quotient N)
  refine ⟨hsimple, ?_⟩
  intro hcomm
  haveI : IsMulCommutative G := hcomm
  exact hns inferInstance


lemma conjugate_not_mem_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    {N H : Subgroup G} (hN : N ≠ ⊥) (hH : H ≠ ⊤) :
    ∃ g : G, ∃ n ∈ N, g * n * g⁻¹ ∉ H := by
  by_contra h
  push_neg at h
  have hconjsub : Group.conjugatesOfSet (N : Set G) ⊆ (H : Set G) := by
    intro x hx
    rw [Group.mem_conjugatesOfSet_iff] at hx
    obtain ⟨a, ha, hconj⟩ := hx
    rw [isConj_iff] at hconj
    obtain ⟨c, rfl⟩ := hconj
    exact h c a ha
  have hle : Subgroup.normalClosure (N : Set G) ≤ H := by
    rw [Subgroup.normalClosure]
    exact (Subgroup.closure_le (K := H)).mpr hconjsub
  have hncne : Subgroup.normalClosure (N : Set G) ≠ ⊥ := by
    intro hbot
    apply hN
    have hle' := Subgroup.le_normalClosure (H := N)
    rw [hbot] at hle'
    exact le_bot_iff.mp hle'
  haveI : (Subgroup.normalClosure (N : Set G)).Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure (N : Set G)) with hb | ht
  · exact hncne hb
  · exact hH (top_le_iff.mp (ht ▸ hle))

lemma min_normal_prime_power_ne_of_not_dvd
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N : Subgroup G} (hNnorm : N.Normal) (hNne : N ≠ ⊥)
    (hNmin : ∀ M : Subgroup G, M.Normal → M < N → M = ⊥)
    {p1 : ℕ} (hp1 : ¬ p1 ∣ Nat.card G) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p N ∧ p ≠ p1 := by
  obtain ⟨p, hp, hP⟩ := minimal_normal_prime_power (G := G) hNnorm hNne hNmin
  refine ⟨p, hp, hP, ?_⟩
  intro hpeq
  subst hpeq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have hcardne1 : Nat.card N ≠ 1 := by
    intro h1
    have hsub : Subsingleton N := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨x, y, hxy⟩ := exists_pair_ne N
    exact hxy (hsub.elim x y)
  have hdiv : p ∣ Nat.card N := (hP.card_eq_or_dvd).resolve_left hcardne1
  exact hp1 (dvd_trans hdiv (Subgroup.card_subgroup_dvd_card N))

lemma isPComplement_inf {G : Type*} [Group G] [Finite G]
    {p p1 : ℕ} (hp : p.Prime) (hp1 : p1.Prime) (hpne : p ≠ p1)
    {H K : Subgroup G} (hH : IsPComplement p1 G H) (hK : IsPComplement p G K) :
    IsPComplement p H (K.subgroupOf H) := by
  constructor
  · obtain ⟨hKcop, -⟩ := hK
    have hdiv : Nat.card (K.subgroupOf H) ∣ Nat.card K := by
      have h := Subgroup.card_comap_dvd_of_injective K H.subtype H.subtype_injective
      simpa [Subgroup.subgroupOf, Subgroup.comap] using h
    exact hKcop.coprime_dvd_right hdiv
  · obtain ⟨hHcop, b, hb⟩ := hH
    obtain ⟨-, a, ha⟩ := hK
    refine ⟨a, ?_⟩
    change K.relIndex H = p ^ a
    have hKindex : K.index = p ^ a := ha
    have hHindex : H.index = p1 ^ b := hb
    have hE : p ^ a * Nat.card K = p1 ^ b * Nat.card H := by
      have h1 : K.index * Nat.card K = Nat.card G := K.index_mul_card
      have h2 : H.index * Nat.card H = Nat.card G := H.index_mul_card
      rw [hKindex] at h1
      rw [hHindex] at h2
      rw [h1, h2]
    have hcop : Nat.Coprime (p ^ a) (p1 ^ b) :=
      Nat.coprime_pow_primes a b hp hp1 hpne
    have hdivH : p ^ a ∣ p1 ^ b * Nat.card H := by
      rw [← hE]
      exact ⟨Nat.card K, rfl⟩
    have hdvdH : p ^ a ∣ Nat.card H :=
      hcop.dvd_of_dvd_mul_left hdivH
    obtain ⟨m, hm⟩ := hdvdH
    have hpapos : 0 < p ^ a := pow_pos hp.pos a
    have hKcard : Nat.card K = p1 ^ b * m := by
      have h1 : p ^ a * Nat.card K = p ^ a * (p1 ^ b * m) := by
        rw [hE, hm]
        ring
      exact Nat.eq_of_mul_eq_mul_left hpapos h1
    have heH : Nat.card (K ⊓ H : Subgroup G) ∣ Nat.card H :=
      Subgroup.card_dvd_of_le (H := K ⊓ H) (K := H) inf_le_right
    have hcop_p1_e : Nat.Coprime p1 (Nat.card (K ⊓ H : Subgroup G)) :=
      hHcop.coprime_dvd_right heH
    have hcop_e_p1pow : Nat.Coprime (Nat.card (K ⊓ H : Subgroup G)) (p1 ^ b) :=
      hcop_p1_e.symm.pow_right b
    have hdivK : Nat.card (K ⊓ H : Subgroup G) ∣ p1 ^ b * m := by
      have heK : Nat.card (K ⊓ H : Subgroup G) ∣ Nat.card K :=
        Subgroup.card_dvd_of_le (H := K ⊓ H) (K := K) inf_le_left
      rw [hKcard] at heK
      exact heK
    have hem : Nat.card (K ⊓ H : Subgroup G) ∣ m :=
      hcop_e_p1pow.dvd_of_dvd_mul_left hdivK
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, mul_zero] at hm
        have hc : 0 < Nat.card H := Nat.card_pos
        omega
      · exact hpos
    have hemle : Nat.card (K ⊓ H : Subgroup G) ≤ m := Nat.le_of_dvd hmpos hem
    have hepos : 0 < Nat.card (K ⊓ H : Subgroup G) := Nat.card_pos
    have hrel : K.relIndex H * Nat.card (K ⊓ H : Subgroup G) = Nat.card H :=
      Subgroup.relIndex_mul_card (H := K) (K := H)
    have hlower : p ^ a ≤ K.relIndex H := by
      have hle : p ^ a * Nat.card (K ⊓ H : Subgroup G) ≤ K.relIndex H * Nat.card (K ⊓ H : Subgroup G) := by
        calc p ^ a * Nat.card (K ⊓ H : Subgroup G)
            ≤ p ^ a * m := Nat.mul_le_mul_left _ hemle
          _ = Nat.card H := hm.symm
          _ = K.relIndex H * Nat.card (K ⊓ H : Subgroup G) := hrel.symm
      exact Nat.le_of_mul_le_mul_right hle hepos
    have hupper : K.relIndex H ≤ K.index := by
      have hle := Subgroup.index_inf_le (H := K) (K := H)
      have heq := Subgroup.index_inf (H := K) (K := H)
      rw [heq] at hle
      have hHidxpos : 0 < H.index := by
        have hcard := H.index_mul_card
        rcases Nat.eq_zero_or_pos H.index with h0 | hpos
        · rw [h0, zero_mul] at hcard
          have hc : 0 < Nat.card G := Nat.card_pos
          omega
        · exact hpos
      exact Nat.le_of_mul_le_mul_right hle hHidxpos
    rw [hKindex] at hupper
    exact le_antisymm hupper hlower

lemma hasAllPComplements_of_isPComplement {G : Type*} [Group G] [Finite G]
    {p1 : ℕ} (hp1 : p1.Prime) (hG : HasAllPComplements G)
    {H : Subgroup G} (hH : IsPComplement p1 G H) :
    HasAllPComplements H := by
  intro p hp
  by_cases hpeq : p = p1
  · subst hpeq
    refine ⟨⊤, ?_, ?_⟩
    · simpa [Subgroup.card_top] using hH.1
    · exact ⟨0, by simp [Subgroup.index_top]⟩
  · obtain ⟨K, hK⟩ := hG p hp
    exact ⟨K.subgroupOf H, isPComplement_inf hp hp1 hpeq hH hK⟩

lemma proper_subgroup_solvable_of_minimal_counterexample
    {G : Type u} [Group G] [Finite G]
    (hG : HasAllPComplements G) (hns : ¬ Group.IsSolvable G)
    (hmin : ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H)
    {H : Subgroup G} (hHtop : H ≠ ⊤) (hH : HasAllPComplements H) :
    Group.IsSolvable H :=
  hmin H (card_subgroup_lt_of_ne_top hHtop) hH

lemma minimal_counterexample_pComplement_solvable
    {G : Type u} [Group G] [Finite G]
    (hG : HasAllPComplements G) (hns : ¬ Group.IsSolvable G)
    (hmin : ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H)
    {p1 : ℕ} (hp1 : p1.Prime) (hdvd : p1 ∣ Nat.card G)
    {H : Subgroup G} (hH : IsPComplement p1 G H) :
    H ≠ ⊤ ∧ Group.IsSolvable H := by
  have hHtop : H ≠ ⊤ := by
    intro htop
    have hcard : Nat.card H = Nat.card G := by
      rw [htop]
      exact Subgroup.card_top
    have hcop : Nat.Coprime p1 (Nat.card G) := by
      rw [← hcard]
      exact hH.1
    exact (hp1.coprime_iff_not_dvd.mp hcop) hdvd
  have hHas : HasAllPComplements H :=
    hasAllPComplements_of_isPComplement hp1 hG hH
  exact ⟨hHtop,
    proper_subgroup_solvable_of_minimal_counterexample hG hns hmin hHtop hHas⟩


end Exercise05

namespace Exercise05

lemma isPComplement_conj {G : Type*} [Group G] {p : ℕ} {H : Subgroup G} (g : G)
    (hH : IsPComplement p G H) :
    IsPComplement p G (H.map (MulAut.conj g)) := by
  obtain ⟨hcop, a, ha⟩ := hH
  refine ⟨?_, a, ?_⟩
  · rw [Subgroup.card_map_of_injective (K := H) (f := (MulAut.conj g : G →* G)) (MulAut.conj g).injective]
    exact hcop
  · rw [Subgroup.index_map_equiv, ha]

lemma exists_conj_le_of_isPGroup {G : Type*} [Group G] [Finite G]
    {pi pj : ℕ} (hpi : pi.Prime) (hpj : pj.Prime) (hne : pi ≠ pj)
    {N Hj : Subgroup G} (hN : IsPGroup pi N) (hHj : IsPComplement pj G Hj) :
    ∃ g : G, N ≤ Hj.map (MulAut.conj g) := by
  obtain ⟨-, a, ha⟩ := hHj
  have hcard : Nat.card (G ⧸ Hj) = pj ^ a := by
    rw [← Subgroup.index_eq_card, ha]
  have hnotdvd : ¬ pi ∣ Nat.card (G ⧸ Hj) := by
    rw [hcard]
    intro hdvd
    have hdvd' : pi ∣ pj := Nat.Prime.dvd_of_dvd_pow hpi hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hpi hpj).mp hdvd')
  haveI : Fact pi.Prime := ⟨hpi⟩
  obtain ⟨c, hc⟩ := IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card hN (G ⧸ Hj) hnotdvd
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c
  refine ⟨g, ?_⟩
  intro n hn
  have hfix : (⟨n, hn⟩ : N) • c = c := (MulAction.mem_fixedPoints.mp hc) ⟨n, hn⟩
  rw [← hg] at hfix
  have hfix' : ((n : G) • (g : G ⧸ Hj)) = (g : G ⧸ Hj) := by
    simpa [Subgroup.smul_def] using hfix
  rw [MulAction.Quotient.smul_coe] at hfix'
  rw [smul_eq_mul] at hfix'
  have hmem : ((n : G) * g)⁻¹ * g ∈ Hj := QuotientGroup.eq.mp hfix'
  have hmem' : g⁻¹ * n * g ∈ Hj := by
    have hinv := Hj.inv_mem hmem
    convert hinv using 1
    group
  rw [Subgroup.mem_map]
  refine ⟨g⁻¹ * n * g, hmem', ?_⟩
  change g * (g⁻¹ * n * g) * g⁻¹ = n
  group

lemma sup_eq_top_of_isPComplement {G : Type*} [Group G] [Finite G]
    {p1 pj : ℕ} (hp1 : p1.Prime) (hpj : pj.Prime) (hne : p1 ≠ pj)
    {H1 Hj : Subgroup G} (hH1 : IsPComplement p1 G H1) (hHj : IsPComplement pj G Hj) :
    Hj ⊔ H1 = ⊤ := by
  obtain ⟨-, b, hb⟩ := hH1
  obtain ⟨-, a, ha⟩ := hHj
  have hdvdj : (Hj ⊔ H1).index ∣ pj ^ a := by
    rw [← ha]
    exact Subgroup.index_dvd_of_le le_sup_left
  have hdvd1 : (Hj ⊔ H1).index ∣ p1 ^ b := by
    rw [← hb]
    exact Subgroup.index_dvd_of_le le_sup_right
  have hcop : Nat.Coprime (pj ^ a) (p1 ^ b) :=
    Nat.coprime_pow_primes a b hpj hp1 (Ne.symm hne)
  have hdvd_gcd : (Hj ⊔ H1).index ∣ Nat.gcd (pj ^ a) (p1 ^ b) :=
    Nat.dvd_gcd hdvdj hdvd1
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hdvd_gcd
  have hidx : (Hj ⊔ H1).index = 1 := Nat.dvd_one.mp hdvd_gcd
  exact Subgroup.index_eq_one.mp hidx

lemma relIndex_eq_index_of_isPComplement {G : Type*} [Group G] [Finite G]
    {p1 pj : ℕ} (hp1 : p1.Prime) (hpj : pj.Prime) (hne : p1 ≠ pj)
    {H1 Hj : Subgroup G} (hH1 : IsPComplement p1 G H1) (hHj : IsPComplement pj G Hj) :
    Hj.relIndex H1 = Hj.index ∧ H1.relIndex Hj = H1.index := by
  have aux : ∀ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
      {A B : Subgroup G} (hA : IsPComplement p G A) (hB : IsPComplement q G B),
      A.relIndex B = A.index := by
    intro p q hp hq hpq A B hA hB
    obtain ⟨-, c, hc⟩ := isPComplement_inf (p := p) (p1 := q) (hp := hp) (hp1 := hq)
      (hpne := hpq) (H := B) (K := A) hB hA
    obtain ⟨-, a, ha⟩ := hA
    obtain ⟨-, b, hb⟩ := hB
    have hrelc : A.relIndex B = p ^ c := by
      change (A.subgroupOf B).index = p ^ c
      exact hc
    have hupper : A.relIndex B ≤ A.index := by
      have h1 : (A ⊓ B).index = A.relIndex B * B.index := by
        rw [Subgroup.index_inf]
      have hle : (A ⊓ B).index ≤ A.index * B.index := Subgroup.index_inf_le
      rw [h1] at hle
      have hBpos : 0 < B.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
      exact Nat.le_of_mul_le_mul_right hle hBpos
    have hcard : A.index * Nat.card A = Nat.card G := A.index_mul_card
    have hcardB : B.index * Nat.card B = Nat.card G := B.index_mul_card
    have hcardrel : A.relIndex B * Nat.card (A ⊓ B : Subgroup G) = Nat.card B :=
      Subgroup.relIndex_mul_card (H := A) (K := B)
    have hd : Nat.card (A ⊓ B : Subgroup G) ∣ Nat.card A :=
      Subgroup.card_dvd_of_le (H := A ⊓ B) (K := A) inf_le_left
    obtain ⟨m, hm⟩ := hd
    have hAd : Nat.card A = Nat.card (A ⊓ B : Subgroup G) * m := by
      rw [hm, mul_comm]
    have hdpos : 0 < Nat.card (A ⊓ B : Subgroup G) := Nat.card_pos
    have hEq : p ^ a * (Nat.card (A ⊓ B : Subgroup G) * m) =
        q ^ b * (p ^ c * Nat.card (A ⊓ B : Subgroup G)) := by
      calc p ^ a * (Nat.card (A ⊓ B : Subgroup G) * m)
          = p ^ a * Nat.card A := by rw [← hAd]
        _ = Nat.card G := by rw [← ha, A.index_mul_card]
        _ = q ^ b * Nat.card B := by rw [← hb, B.index_mul_card]
        _ = q ^ b * (p ^ c * Nat.card (A ⊓ B : Subgroup G)) := by
            rw [← hrelc, hcardrel]
    have hEq' : p ^ a * m = q ^ b * p ^ c := by
      have hEq2 : (p ^ a * m) * Nat.card (A ⊓ B : Subgroup G) =
          (q ^ b * p ^ c) * Nat.card (A ⊓ B : Subgroup G) := by
        calc (p ^ a * m) * Nat.card (A ⊓ B : Subgroup G)
            = p ^ a * (Nat.card (A ⊓ B : Subgroup G) * m) := by ring
          _ = q ^ b * (p ^ c * Nat.card (A ⊓ B : Subgroup G)) := hEq
          _ = (q ^ b * p ^ c) * Nat.card (A ⊓ B : Subgroup G) := by ring
      exact Nat.eq_of_mul_eq_mul_right hdpos hEq2
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      Nat.coprime_pow_primes a b hp hq hpq
    have hdvd : p ^ a ∣ p ^ c := by
      have hdiv : p ^ a ∣ q ^ b * p ^ c := by
        rw [← hEq']
        exact dvd_mul_right _ _
      exact hcop.dvd_of_dvd_mul_left hdiv
    have hlower : p ^ a ≤ p ^ c := Nat.le_of_dvd (pow_pos hp.pos c) hdvd
    have hle : p ^ c ≤ p ^ a := by
      rw [← hrelc, ← ha]
      exact hupper
    have heq : p ^ c = p ^ a := le_antisymm hle hlower
    rw [hrelc, heq, ha]
  constructor
  · exact aux hpj hp1 (Ne.symm hne) hHj hH1
  · exact aux hp1 hpj hne hH1 hHj

lemma mul_eq_univ_of_isPComplement {G : Type*} [Group G] [Finite G]
    {p1 pj : ℕ} (hp1 : p1.Prime) (hpj : pj.Prime) (hne : p1 ≠ pj)
    {H1 Hj : Subgroup G} (hH1 : IsPComplement p1 G H1) (hHj : IsPComplement pj G Hj) :
    (Hj : Set G) * (H1 : Set G) = Set.univ := by
  obtain ⟨hrelj, hrel1⟩ := relIndex_eq_index_of_isPComplement hp1 hpj hne hH1 hHj
  -- image of Hj in G ⧸ H1 has cardinal H1.index
  let ψ : Hj ⧸ (H1.subgroupOf Hj) → (G ⧸ H1) :=
    Quotient.map' (fun x : Hj => (x : G)) (by
      intro a b hab
      have hab' : ((a : G)⁻¹ * (b : G)) ∈ H1 := by
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.leftRel_apply.mpr hab')
  have hψ_inj : Function.Injective ψ := by
    intro q1 q2 hq
    induction q1 using Quotient.inductionOn with
    | h a =>
      induction q2 using Quotient.inductionOn with
      | h b =>
        have hmem : ((a : G)⁻¹ * (b : G)) ∈ H1 := QuotientGroup.eq.mp hq
        apply QuotientGroup.eq.mpr
        simpa [Subgroup.mem_subgroupOf] using hmem
  have hrange : Set.range ψ = ((Hj : Set G).image (QuotientGroup.mk : G → G ⧸ H1)) := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Quotient.inductionOn with
      | h a =>
        exact ⟨(a : G), a.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨QuotientGroup.mk (⟨x, hx⟩ : Hj), ?_⟩
      rfl
  have hdomain : Nat.card (Hj ⧸ (H1.subgroupOf Hj)) = H1.index := by
    rw [← Subgroup.index_eq_card]
    change H1.relIndex Hj = H1.index
    exact hrel1
  have himagecard : Nat.card (((Hj : Set G).image (QuotientGroup.mk : G → G ⧸ H1))) = H1.index := by
    rw [← hrange, Nat.card_range_of_injective hψ_inj, hdomain]
  have hmulcard : Nat.card (((Hj : Set G) * (H1 : Set G))) = Nat.card G := by
    rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient (s := H1) (t := (Hj : Set G))]
    rw [himagecard]
    rw [Nat.mul_comm, Subgroup.index_mul_card]
  rw [Set.eq_univ_iff_ncard]
  rw [← Nat.card_coe_set_eq]
  exact hmulcard

lemma conj_le_of_normal_of_le {G : Type*} [Group G] [Finite G]
    {p1 pj : ℕ} (hp1 : p1.Prime) (hpj : pj.Prime) (hne : p1 ≠ pj)
    {N H1 Hj : Subgroup G} (hH1 : IsPComplement p1 G H1) (hHj : IsPComplement pj G Hj)
    (hNle1 : N ≤ H1) (hNnorm : (N.subgroupOf H1).Normal) (hNlej : N ≤ Hj) :
    ∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ Hj := by
  intro g n hn
  have hprod := mul_eq_univ_of_isPComplement hp1 hpj hne hH1 hHj
  have hg : g ∈ (Hj : Set G) * (H1 : Set G) := by
    rw [hprod]
    trivial
  rw [Set.mem_mul] at hg
  obtain ⟨y, hy, z, hz, rfl⟩ := hg
  have hzn : z * n * z⁻¹ ∈ N :=
    (Subgroup.normal_subgroupOf_iff hNle1).mp hNnorm n z hn hz
  have hznj : z * n * z⁻¹ ∈ Hj := hNlej hzn
  rw [show y * z * n * (y * z)⁻¹ = y * (z * n * z⁻¹) * y⁻¹ by group]
  exact Hj.mul_mem (Hj.mul_mem hy hznj) (Hj.inv_mem hy)

lemma mul_eq_univ_and_map_conj_le_of_normal_of_le {G : Type*} [Group G] [Finite G]
    {p1 pj : ℕ} (hp1 : p1.Prime) (hpj : pj.Prime) (hne : p1 ≠ pj)
    {N H1 Hj : Subgroup G} (hH1 : IsPComplement p1 G H1) (hHj : IsPComplement pj G Hj)
    (hNle1 : N ≤ H1) (hNnorm : (N.subgroupOf H1).Normal) (hNlej : N ≤ Hj) :
    (Hj : Set G) * (H1 : Set G) = Set.univ ∧
      ∀ g : G, N.map (MulAut.conj g : G →* G) ≤ Hj := by
  refine ⟨mul_eq_univ_of_isPComplement hp1 hpj hne hH1 hHj, ?_⟩
  intro g x hx
  rw [Subgroup.mem_map] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  simpa [MulAut.conj_apply] using
    conj_le_of_normal_of_le hp1 hpj hne hH1 hHj hNle1 hNnorm hNlej g n hn

lemma solvable_of_three_distinct_primes {G : Type u} [Group G] [Finite G]
    (hG : HasAllPComplements G)
    (hmin : ∀ (H : Type u) [Group H] [Finite H],
      Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H)
    {p1 p2 p3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    (hd1 : p1 ∣ Nat.card G) (hd2 : p2 ∣ Nat.card G) (hd3 : p3 ∣ Nat.card G) :
    Group.IsSolvable G := by
  by_contra hns
  haveI : IsSimpleGroup G := (minimal_counterexample_simple hG hns hmin).1
  obtain ⟨H1, hH1⟩ := hG p1 hp1
  obtain ⟨-, hH1sol⟩ := minimal_counterexample_pComplement_solvable hG hns hmin hp1 hd1 hH1
  haveI : Group.IsSolvable H1 := hH1sol
  have hdvdH1 : p2 ∣ Nat.card H1 := by
    have hcard : Nat.card G = H1.index * Nat.card H1 := H1.index_mul_card.symm
    have hdvd : p2 ∣ H1.index * Nat.card H1 := by
      rw [← hcard]
      exact hd2
    obtain ⟨a1, ha1⟩ := hH1.2
    have hnot : ¬ p2 ∣ H1.index := by
      rw [ha1]
      intro h
      have h21 : p2 = p1 := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp
        (Nat.Prime.dvd_of_dvd_pow hp2 h)
      exact hp12 h21.symm
    exact ((Nat.Prime.dvd_mul hp2).mp hdvd).resolve_left hnot
  have hH1ne : H1 ≠ ⊥ := by
    intro hbot
    have hcard1 : Nat.card H1 = 1 := by
      rw [hbot]
      exact Subgroup.card_bot
    have hle : p2 ≤ 1 := by
      rw [← hcard1]
      exact Nat.le_of_dvd Nat.card_pos hdvdH1
    have hp2ge : 2 ≤ p2 := hp2.two_le
    omega
  haveI : Nontrivial H1 := (Subgroup.nontrivial_iff_ne_bot H1).mpr hH1ne
  obtain ⟨N, hNnorm, hNne, hNmin⟩ := exists_minimal_normal (G := H1)
  have hp1notH1 : ¬ p1 ∣ Nat.card H1 := (hp1.coprime_iff_not_dvd).mp hH1.1
  obtain ⟨pi, hpi, hPi, hpine⟩ :=
    min_normal_prime_power_ne_of_not_dvd (G := H1) hNnorm hNne hNmin hp1notH1
  have hpi_dvd : pi ∣ Nat.card G := by
    haveI : Fact pi.Prime := ⟨hpi⟩
    haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
    have hcardne1 : Nat.card N ≠ 1 := by
      intro h1
      have hsub : Subsingleton N := (Nat.card_eq_one_iff_unique.mp h1).1
      obtain ⟨x, y, hxy⟩ := exists_pair_ne N
      exact hxy (hsub.elim x y)
    have hdivN : pi ∣ Nat.card N := (hPi.card_eq_or_dvd).resolve_left hcardne1
    exact dvd_trans hdivN (dvd_trans (Subgroup.card_subgroup_dvd_card N)
      (Subgroup.card_subgroup_dvd_card H1))
  have h_ex : ∃ pj : ℕ, pj.Prime ∧ pj ∣ Nat.card G ∧ pj ≠ p1 ∧ pj ≠ pi := by
    by_cases h2 : p2 = pi
    · refine ⟨p3, hp3, hd3, Ne.symm hp13, ?_⟩
      intro h3
      exact hp23 (h2.trans h3.symm)
    · exact ⟨p2, hp2, hd2, Ne.symm hp12, h2⟩
  obtain ⟨pj, hpj, hpj_dvd, hpj_ne1, hpj_nepi⟩ := h_ex
  obtain ⟨Hj, hHj⟩ := hG pj hpj
  let N' : Subgroup G := N.map H1.subtype
  have hP'N : IsPGroup pi N' := by
    dsimp [N']
    exact hPi.map H1.subtype
  have hN'le1 : N' ≤ H1 := by
    dsimp [N']
    exact Subgroup.map_subtype_le N
  have hN'ne : N' ≠ ⊥ := by
    intro hbot
    change N.map H1.subtype = ⊥ at hbot
    have hNbot : N = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective (H := N) (f := H1.subtype)
        H1.subtype_injective).mp hbot
    exact hNne hNbot
  have hN'norm : (N'.subgroupOf H1).Normal := by
    rw [Subgroup.normal_subgroupOf_iff hN'le1]
    intro h k hh hk
    change h ∈ N.map H1.subtype at hh
    rw [Subgroup.mem_map] at hh
    obtain ⟨x, hx, rfl⟩ := hh
    rw [Subgroup.mem_map]
    refine ⟨(⟨k, hk⟩ : H1) * x * (⟨k, hk⟩ : H1)⁻¹, ?_, ?_⟩
    · exact hNnorm.conj_mem x hx ⟨k, hk⟩
    · simp
  obtain ⟨g, hg⟩ :=
    exists_conj_le_of_isPGroup (G := G) hpi hpj (Ne.symm hpj_nepi) hP'N hHj
  have hHj' : IsPComplement pj G (Hj.map (MulAut.conj g : G →* G)) :=
    isPComplement_conj (p := pj) (H := Hj) g hHj
  have hHj'top : Hj.map (MulAut.conj g : G →* G) ≠ ⊤ := by
    intro htop
    have hcard : Nat.card (Hj.map (MulAut.conj g : G →* G)) = Nat.card G := by
      rw [htop]
      exact Subgroup.card_top
    have hcop : Nat.Coprime pj (Nat.card G) := by
      rw [← hcard]
      exact hHj'.1
    exact (hpj.coprime_iff_not_dvd.mp hcop) hpj_dvd
  obtain ⟨g0, n, hn, hnot⟩ :=
    conjugate_not_mem_of_simple (G := G) (N := N')
      (H := Hj.map (MulAut.conj g : G →* G)) hN'ne hHj'top
  exact hnot (conj_le_of_normal_of_le (G := G) (p1 := p1) (pj := pj) hp1 hpj
    (Ne.symm hpj_ne1) hH1 hHj' hN'le1 hN'norm hg g0 n hn)

end Exercise05

open Exercise05 in
theorem main :
    -- S4 has order 2^3 * 3
    Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 ∧
    -- S4 has three Sylow 2-subgroups and four Sylow 3-subgroups
    Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3 ∧
    Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 ∧
    -- so neither Sylow 2-subgroups nor Sylow 3-subgroups are normal
    (∀ P : Sylow 2 (Equiv.Perm (Fin 4)), ¬ P.Normal) ∧
    (∀ Q : Sylow 3 (Equiv.Perm (Fin 4)), ¬ Q.Normal) ∧
    -- there is a group of order p^a * q^b (p, q distinct primes, a, b >= 1)
    -- with no normal Sylow subgroup (witnessed by S4)
    (∃ p q a b : ℕ,
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Nat.card (Equiv.Perm (Fin 4)) = p ^ a * q ^ b ∧
      (∀ P : Sylow p (Equiv.Perm (Fin 4)), ¬ P.Normal) ∧
      (∀ Q : Sylow q (Equiv.Perm (Fin 4)), ¬ Q.Normal)) ∧
    -- every finite solvable non-trivial group has a minimal non-trivial normal
    -- subgroup, and every such subgroup has prime-power order
    (∀ (G : Type u) [Group G] [Finite G], Group.IsSolvable G → Nontrivial G →
      ∃ N : Subgroup G,
        N.Normal ∧ N ≠ ⊥ ∧
        (∀ M : Subgroup G, M.Normal → M < N → M = ⊥) ∧
        ∃ p : ℕ, p.Prime ∧ IsPGroup p N) ∧
    (∀ (G : Type u) [Group G] [Finite G], Group.IsSolvable G → Nontrivial G →
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ →
        (∀ M : Subgroup G, M.Normal → M < N → M = ⊥) →
        ∃ p : ℕ, p.Prime ∧ IsPGroup p N) ∧
    -- hence a finite solvable non-trivial group has a non-trivial normal
    -- subgroup of prime-power order
    (∀ (G : Type u) [Group G] [Finite G], Group.IsSolvable G → Nontrivial G →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p N) ∧
    -- p-complements pass to normal subgroups
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ (H N : Subgroup G), N.Normal → IsPComplement p G H →
        ∃ K : Subgroup N, IsPComplement p N K) ∧
    -- p-complements pass to quotients
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime →
      ∀ (H : Subgroup G) (N : Subgroup G) [N.Normal], IsPComplement p G H →
        ∃ K : Subgroup (G ⧸ N), IsPComplement p (G ⧸ N) K) ∧
    -- hence a group with a p-complement for every prime p has them in every
    -- normal subgroup
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G), N.Normal →
      HasAllPComplements G → HasAllPComplements N) ∧
    -- and in every quotient
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      HasAllPComplements G → HasAllPComplements (G ⧸ N)) ∧
    -- step 1: a minimal counterexample (smallest non-solvable group with a
    -- p-complement for every prime) is non-abelian simple
    (∀ (G : Type u) [Group G] [Finite G],
      HasAllPComplements G → ¬ Group.IsSolvable G →
      (∀ (H : Type u) [Group H] [Finite H],
        Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H) →
      IsSimpleGroup G ∧ ¬ IsMulCommutative G) ∧
    -- conjugating a p-complement gives a p-complement
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) (H : Subgroup G) (g : G),
      IsPComplement p G H →
        IsPComplement p G (H.map (MulAut.conj g : G →* G))) ∧
    -- step 3: in a simple group, a non-trivial subgroup cannot have all its
    -- conjugates inside a proper subgroup
    (∀ (G : Type u) [Group G] [IsSimpleGroup G] (N H : Subgroup G),
      N ≠ ⊥ → H ≠ ⊤ →
      ∃ g : G, ∃ n ∈ N, g * n * g⁻¹ ∉ H) ∧
    -- step 3: a minimal normal subgroup of a solvable group of order not
    -- divisible by p1 is a p-group for some prime p ≠ p1
    (∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
      (N : Subgroup G), N.Normal → N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M < N → M = ⊥) →
      ∀ p1 : ℕ, ¬ p1 ∣ Nat.card G →
      ∃ p : ℕ, p.Prime ∧ IsPGroup p N ∧ p ≠ p1) ∧
    -- step 3, conditional piece A1: a p_i-subgroup is contained in a conjugate
    -- of any p_j-complement for i ≠ j
    (∀ (G : Type u) [Group G] [Finite G] (pi pj : ℕ),
      pi.Prime → pj.Prime → pi ≠ pj →
      ∀ (N Hj : Subgroup G), IsPGroup pi N → IsPComplement pj G Hj →
        ∃ g : G, N ≤ Hj.map (MulAut.conj g : G →* G)) ∧
    -- step 3, conditional piece A2: distinct p-complements generate the group
    (∀ (G : Type u) [Group G] [Finite G] (p1 pj : ℕ),
      p1.Prime → pj.Prime → p1 ≠ pj →
      ∀ (H1 Hj : Subgroup G), IsPComplement p1 G H1 → IsPComplement pj G Hj →
        Hj ⊔ H1 = ⊤) ∧
    -- step 3, conditional piece A3: if N is normal in H1 and N ≤ Hj then
    -- G = Hj H1 and every conjugate g N g⁻¹ lies in Hj
    (∀ (G : Type u) [Group G] [Finite G] (p1 pj : ℕ),
      p1.Prime → pj.Prime → p1 ≠ pj →
      ∀ (N H1 Hj : Subgroup G), IsPComplement p1 G H1 → IsPComplement pj G Hj →
        N ≤ H1 → (N.subgroupOf H1).Normal → N ≤ Hj →
        (Hj : Set G) * (H1 : Set G) = Set.univ ∧
          ∀ g : G, N.map (MulAut.conj g : G →* G) ≤ Hj) ∧
    -- step 3: a p1-complement H of a group with all p-complements inherits
    -- p-complements (intersecting with the other p-complements)
    (∀ (G : Type u) [Group G] [Finite G] (p1 : ℕ), p1.Prime →
      HasAllPComplements G →
      ∀ H : Subgroup G, IsPComplement p1 G H → HasAllPComplements H) ∧
    -- step 3: every proper subgroup of a minimal counterexample that inherits
    -- p-complements is solvable
    (∀ (G : Type u) [Group G] [Finite G],
      HasAllPComplements G → ¬ Group.IsSolvable G →
      (∀ (H : Type u) [Group H] [Finite H],
        Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H) →
      ∀ H : Subgroup G, H ≠ ⊤ → HasAllPComplements H → Group.IsSolvable H) ∧
    -- step 3: hence a p1-complement of a minimal counterexample (p1 dividing
    -- the order) is proper and solvable
    (∀ (G : Type u) [Group G] [Finite G],
      HasAllPComplements G → ¬ Group.IsSolvable G →
      (∀ (H : Type u) [Group H] [Finite H],
        Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H) →
      ∀ (p1 : ℕ), p1.Prime → p1 ∣ Nat.card G →
      ∀ H : Subgroup G, IsPComplement p1 G H → H ≠ ⊤ ∧ Group.IsSolvable H) ∧
    -- conditional Hall converse (conditional piece B): if a finite group with
    -- all p-complements has at least three prime divisors and every smaller group
    -- (in particular every proper subgroup) with all p-complements is solvable,
    -- then it is solvable; together with Burnside's p^a q^b theorem this gives
    -- the full Hall converse (Q1)
    (∀ (G : Type u) [Group G] [Finite G],
      HasAllPComplements G →
      (∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
        p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
        p1 ∣ Nat.card G ∧ p2 ∣ Nat.card G ∧ p3 ∣ Nat.card G) →
      (∀ (H : Type u) [Group H] [Finite H],
        Nat.card H < Nat.card G → HasAllPComplements H → Group.IsSolvable H) →
      Group.IsSolvable G) := by
  refine ⟨card_perm4, card_sylow2, card_sylow3, no_normal_sylow2, no_normal_sylow3,
    counterexample_lemma, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro G instG instFin hsol hnt
    haveI := hsol
    haveI := hnt
    obtain ⟨N, hNnorm, hNne, hNmin⟩ := exists_minimal_normal (G := G)
    obtain ⟨p, hp, hP⟩ := minimal_normal_prime_power (G := G) hNnorm hNne hNmin
    exact ⟨N, hNnorm, hNne, hNmin, p, hp, hP⟩
  · intro G instG instFin hsol hnt N hNnorm hNne hNmin
    haveI := hsol
    exact minimal_normal_prime_power (G := G) hNnorm hNne hNmin
  · intro G instG instFin hsol hnt
    haveI := hsol
    haveI := hnt
    exact solvable_normal_prime_power (G := G)
  · intro G instG instFin p hp H N hN hH
    exact isPComplement_of_normalSubgroup hp hH hN
  · intro G instG instFin p hp H N hN hH
    exact isPComplement_of_quotient hp hN hH
  · intro G instG instFin N hN hG
    exact hasAllPComplements_of_normalSubgroup hN hG
  · intro G instG instFin N hN hG
    exact hasAllPComplements_quotient hN hG
  · intro G instG instFin hG hns hmin
    exact minimal_counterexample_simple hG hns hmin
  · intro G instG instFin p H g hH
    exact isPComplement_conj (G := G) (p := p) (H := H) g hH
  · intro G instG instS N H hN hH
    exact conjugate_not_mem_of_simple hN hH
  · intro G instG instFin instSol N hNnorm hNne hNmin p1 hp1
    exact min_normal_prime_power_ne_of_not_dvd hNnorm hNne hNmin hp1
  · intro G instG instFin pi pj hpi hpj hne N Hj hN hHj
    exact exists_conj_le_of_isPGroup hpi hpj hne hN hHj
  · intro G instG instFin p1 pj hp1 hpj hne H1 Hj hH1 hHj
    exact sup_eq_top_of_isPComplement hp1 hpj hne hH1 hHj
  · intro G instG instFin p1 pj hp1 hpj hne N H1 Hj hH1 hHj hNle1 hNnorm hNlej
    exact mul_eq_univ_and_map_conj_le_of_normal_of_le hp1 hpj hne hH1 hHj hNle1 hNnorm hNlej
  · intro G instG instFin p1 hp hG H hH
    exact hasAllPComplements_of_isPComplement hp hG hH
  · intro G instG instFin hG hns hmin H hHtop hH
    exact proper_subgroup_solvable_of_minimal_counterexample hG hns hmin hHtop hH
  · intro G instG instFin hG hns hmin p1 hp hdvd H hH
    exact minimal_counterexample_pComplement_solvable hG hns hmin hp hdvd hH
  · intro G instG instFin hG h3 hmin
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23, hd1, hd2, hd3⟩ := h3
    exact solvable_of_three_distinct_primes (G := G) hG hmin hp1 hp2 hp3 h12 h13 h23 hd1 hd2 hd3

end Arche.Lessons.EasyPieces.HallConverseSteps
