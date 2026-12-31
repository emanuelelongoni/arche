import Mathlib

namespace Trial

open DihedralGroup QuaternionGroup Subgroup Equiv Equiv.Perm

abbrev D4 : Type := DihedralGroup 4
abbrev Q8 : Type := QuaternionGroup 2
abbrev S3 : Type := Perm (Fin 3)

lemma card_D4 : Nat.card D4 = 8 := DihedralGroup.nat_card

lemma card_Q8 : Nat.card Q8 = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma not_comm_D4 : ¬ IsMulCommutative D4 :=
  DihedralGroup.not_commutative (n := 4) (by decide) (by decide)

lemma not_comm_Q8 : ¬ IsMulCommutative Q8 := by
  intro h
  have hc := h.is_comm.comm (a 1 : Q8) (xa 0)
  rw [a_mul_xa, xa_mul_a] at hc
  have : (-1 : ZMod 4) = 1 := by
    simpa using (xa.inj hc)
  exact absurd this (by decide)

lemma not_comm_S3 : ¬ IsMulCommutative S3 := by
  intro h
  have : (c[0, 1] : S3) * c[0, 1, 2] = c[0, 1, 2] * c[0, 1] :=
    h.is_comm.comm _ _
  revert this
  decide

lemma D4_center : center D4 = zpowers (r (2 : ZMod 4)) :=
  DihedralGroup.center_eq_closure_of_even_ne_two (n := 4) (by decide) (by decide)

lemma D4_r2_mem_center : r (2 : ZMod 4) ∈ center D4 := by
  rw [D4_center]
  exact mem_zpowers _

lemma D4_center_card : Nat.card (center D4) = 2 := by
  rw [D4_center, Nat.card_zpowers, DihedralGroup.orderOf_r]
  decide

lemma Q8_a2_mem_center : (a (2 : ZMod 4) : Q8) ∈ center Q8 := by
  rw [mem_center_iff]
  intro g
  revert g
  decide

lemma Q8_center_card : Nat.card (center Q8) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma Q8_center : center Q8 = zpowers (a (2 : ZMod 4)) := by
  ext x
  revert x
  decide

lemma S3_center : center S3 = ⊥ := by
  rw [eq_bot_iff_forall]
  intro σ hσ
  revert σ hσ
  decide

lemma center_card_of_nonabelian_order_eight
    {G : Type*} [Group G] [Finite G] (hG : ¬ IsMulCommutative G) (hc : Nat.card G = 8) :
    IsPGroup 2 G ∧
      Nat.card (center G) = 2 ∧
        Nat.card (G ⧸ center G) = 4 ∧
          ¬ IsCyclic (G ⧸ center G) ∧
            IsKleinFour (G ⧸ center G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card (p := 2) (n := 3) (by rw [hc]; norm_num)
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]
    norm_num
  have hZ_lt_one : 1 < Nat.card (center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hP.center_nontrivial
  have hmul : Nat.card (center G) * Nat.card (G ⧸ center G) = Nat.card G := by
    rw [← (center G).index_eq_card]
    exact (center G).card_mul_index
  have hZ_ne_top : center G ≠ ⊤ := fun htop =>
    hG ((center_eq_top_iff (G := G)).mp htop)
  have hZ_lt : Nat.card (center G) < Nat.card G := by
    have hne : Nat.card (center G) ≠ Nat.card G := fun h =>
      hZ_ne_top ((card_eq_iff_eq_top (H := center G)).mp h)
    have hle : Nat.card (center G) ≤ Nat.card G := by
      have := hmul
      nlinarith [Nat.card_pos (α := G ⧸ center G)]
    omega
  have hZdvd : Nat.card (center G) ∣ 2 ^ 3 := by
    have : Nat.card (center G) ∣ Nat.card G :=
      ⟨Nat.card (G ⧸ center G), hmul.symm⟩
    simpa [hc] using this
  have hZ : Nat.card (center G) = 2 ∨ Nat.card (center G) = 4 := by
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hZdvd
    interval_cases k
    · simp [hk'] at hZ_lt_one
    · exact Or.inl hk'
    · exact Or.inr hk'
    · have : Nat.card (center G) = Nat.card G := by rw [hk', hc]; norm_num
      omega
  rcases hZ with hZ | hZ
  · have hQ : Nat.card (G ⧸ center G) = 4 := by
      have pos : 0 < Nat.card (center G) := Nat.card_pos
      apply Nat.mul_left_cancel pos
      calc
        Nat.card (center G) * Nat.card (G ⧸ center G) = Nat.card G := hmul
        _ = 8 := hc
        _ = Nat.card (center G) * 4 := by rw [hZ]
    have hnot : ¬ IsCyclic (G ⧸ center G) := fun hCyc =>
      hG (isMulCommutative_of_isCyclic_quotient_center_self (G := G))
    have hExp : Monoid.exponent (G ⧸ center G) = 2 :=
      (not_isCyclic_iff_exponent_eq_prime Nat.prime_two (by rw [hQ]; norm_num)).mp hnot
    exact ⟨hP, hZ, hQ, hnot, ⟨hQ, hExp⟩⟩
  · have hQ2 : Nat.card (G ⧸ center G) = 2 := by
      have pos : 0 < Nat.card (center G) := Nat.card_pos
      apply Nat.mul_left_cancel pos
      calc
        Nat.card (center G) * Nat.card (G ⧸ center G) = Nat.card G := hmul
        _ = 8 := hc
        _ = Nat.card (center G) * 2 := by rw [hZ]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := 2) hQ2
    exact (hG (isMulCommutative_of_isCyclic_quotient_center_self (G := G))).elim

theorem main :
    (∀ (G : Type) [Group G] [Finite G],
      ¬ IsMulCommutative G → Nat.card G = 8 →
        IsPGroup 2 G ∧
          Nat.card (center G) = 2 ∧
            Nat.card (G ⧸ center G) = 4 ∧
              ¬ IsCyclic (G ⧸ center G) ∧
                IsKleinFour (G ⧸ center G)) ∧
    Nat.card D4 = 8 ∧ ¬ IsMulCommutative D4 ∧ center D4 = zpowers (r (2 : ZMod 4)) ∧
      Nat.card (center D4) = 2 ∧ r (2 : ZMod 4) ∈ center D4 ∧
    Nat.card Q8 = 8 ∧ ¬ IsMulCommutative Q8 ∧ center Q8 = zpowers (a (2 : ZMod 4)) ∧
      Nat.card (center Q8) = 2 ∧ (a (2 : ZMod 4) : Q8) ∈ center Q8 ∧
    Nat.card S3 = 6 ∧ ¬ IsMulCommutative S3 ∧ center S3 = ⊥ := by
  refine ⟨?gen, card_D4, not_comm_D4, D4_center, D4_center_card, D4_r2_mem_center,
    card_Q8, not_comm_Q8, Q8_center, Q8_center_card, Q8_a2_mem_center,
    card_S3, not_comm_S3, S3_center⟩
  intro G _ _ hG hc
  exact center_card_of_nonabelian_order_eight hG hc

end Trial
