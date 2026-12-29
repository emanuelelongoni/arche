import Mathlib

/-! Worked solutions of the exercises `x.tech.lift-from-a-quotient.06` to `.13`. -/

namespace Arche.Lessons.Sol.L8.B76

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement Pointwise

set_option maxRecDepth 20000

/-! ### Shared lemmas -/

theorem coatom_of_prime_index {G : Type*} [Group G] (M : Subgroup G) (h : M.index.Prime) :
    IsCoatom M := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [index_top] at h
    exact Nat.not_prime_one h
  · intro L hL
    have hd : L.index ∣ M.index := index_dvd_of_le hL.le
    rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1
    · exact index_eq_one.mp h1
    · exfalso
      have := relIndex_mul_index hL.le
      rw [h1] at this
      have h2 : M.relIndex L = 1 :=
        Nat.eq_of_mul_eq_mul_right h.pos (by rw [this, one_mul])
      exact hL.not_ge (relIndex_eq_one.mp h2)

/-- A normal maximal subgroup has cyclic quotient of prime order. -/
theorem quotient_of_normal_coatom {G : Type*} [Group G] (M : Subgroup G) [M.Normal]
    (hM : IsCoatom M) : IsCyclic (G ⧸ M) ∧ M.index.Prime := by
  have key : ∀ H : Subgroup (G ⧸ M), H = ⊥ ∨ H = ⊤ := by
    intro H
    have hle : M ≤ H.comap (QuotientGroup.mk' M) := by
      intro x hx
      have : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [mem_comap, this]; exact H.one_mem
    have hs := QuotientGroup.mk'_surjective M
    rcases eq_or_lt_of_le hle with h | h
    · left
      apply comap_injective hs
      rw [← h, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    · right
      apply comap_injective hs
      rw [hM.2 _ h, comap_top]
  have : Nontrivial (G ⧸ M) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
      by_contra h
      push Not at h
      exact hM.1 (eq_top_iff.mpr fun x _ => h x)
    exact ⟨⟨(x : G ⧸ M), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  obtain ⟨y, hy⟩ := exists_ne (1 : G ⧸ M)
  have hz : zpowers y = ⊤ := (key _).resolve_left (fun h => hy (zpowers_eq_bot.mp h))
  have hc : IsCyclic (G ⧸ M) := ⟨⟨y, fun x => by
    have : x ∈ zpowers y := by rw [hz]; trivial
    exact this⟩⟩
  refine ⟨hc, ?_⟩
  have : IsSimpleGroup (G ⧸ M) := ⟨fun H _ => key H⟩
  letI : CommGroup (G ⧸ M) := IsCyclic.commGroup
  rw [index_eq_card]
  exact IsSimpleGroup.prime_card

theorem card_S3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem card_S4 : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem index_A (n : ℕ) [Nontrivial (Fin n)] : (alternatingGroup (Fin n)).index = 2 :=
  alternatingGroup.index_eq_two

theorem card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have := (alternatingGroup (Fin 3)).card_mul_index
  rw [index_A, card_S3] at this
  omega

theorem card_zpowers_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Nat.card (zpowers (swap a b)) = 2 := by
  rw [Nat.card_zpowers]
  exact (isSwap_iff_orderOf_swap a b h)
where
  isSwap_iff_orderOf_swap (a b : Fin n) (h : a ≠ b) : orderOf (swap a b) = 2 := by
    apply orderOf_eq_prime
    · rw [pow_two, swap_mul_self]
    · exact fun e => h (swap_eq_one_iff.mp e)

theorem index_zpowers_swap3 (a b : Fin 3) (h : a ≠ b) : (zpowers (swap a b)).index = 3 := by
  have := (zpowers (swap a b)).card_mul_index
  rw [card_zpowers_swap a b h, card_S3] at this
  omega

theorem mem_zpowers_swap {n : ℕ} (a b : Fin n) (x : Perm (Fin n)) :
    x ∈ zpowers (swap a b) ↔ x = 1 ∨ x = swap a b := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      show swap a b ^ (m + m) = 1
      rw [← two_mul, zpow_mul, zpow_two, swap_mul_self, one_zpow]
    · right
      show swap a b ^ (2 * m + 1) = swap a b
      rw [zpow_add_one, zpow_mul, zpow_two, swap_mul_self, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

theorem not_normal_swap3 (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (zpowers (swap a b)).Normal := by
  intro hn
  have := hn.conj_mem _ (mem_zpowers (swap a b)) (swap a c)
  rw [mem_zpowers_swap] at this
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      swap a c * swap a b * (swap a c)⁻¹ ≠ 1 ∧ swap a c * swap a b * (swap a c)⁻¹ ≠ swap a b := by
    decide
  rcases this with h | h
  exacts [(key a b c hab hbc hac).1 h, (key a b c hab hbc hac).2 h]

theorem S3_not_comm : ¬ ∀ x y : Perm (Fin 3), x * y = y * x := by decide

/-! ### Exercise 06 -/

theorem comm_of_card_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) :
    ∀ x y : G, x * y = y * x := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hc : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ x y : G, x * y = y * x := by
    intro p hp hG
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := isCyclic_of_prime_card hG
    letI : CommGroup G := IsCyclic.commGroup
    exact fun x y => mul_comm x y
  rcases hc with h1 | h2 | h3 | h4 | h5
  · have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact fun x y => Subsingleton.elim _ _
  · exact prime 2 Nat.prime_two h2
  · exact prime 3 Nat.prime_three h3
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h4]; norm_num)
    exact this.is_comm.comm
  · exact prime 5 Nat.prime_five h5

/-- `x.tech.lift-from-a-quotient.06.solution` -/
theorem ex06 :
    -- the witness: S3, A3, p = 2
    (Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
      (∀ P : Sylow 2 (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)),
        (P : Subgroup (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = ⊤ ∧
        (P : Subgroup (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))).Normal ∧
        (P : Subgroup (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))).comap
          (QuotientGroup.mk' _) = ⊤) ∧
      (∀ H : Subgroup (Perm (Fin 3)),
        (∃ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3))) = H) ↔
          H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨ H = zpowers (swap 1 2)) ∧
      (zpowers (swap (0 : Fin 3) 1) ≠ zpowers (swap 0 2) ∧
        zpowers (swap (0 : Fin 3) 1) ≠ zpowers (swap 1 2) ∧
        zpowers (swap (0 : Fin 3) 2) ≠ zpowers (swap 1 2)) ∧
      (∀ P : Sylow 2 (Perm (Fin 3)), ¬ (P : Subgroup (Perm (Fin 3))).Normal) ∧
      (∀ P : Sylow 2 (Perm (Fin 3)),
        (P : Subgroup (Perm (Fin 3))).map (QuotientGroup.mk' (alternatingGroup (Fin 3))) = ⊤)) ∧
    -- smallest witness
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 →
      (∀ x y : G, x * y = y * x) ∧ (∀ H : Subgroup G, H.Normal) ∧
      ∀ p : ℕ, p.Prime → ∃ P : Sylow p G, (P : Subgroup G).Normal) ∧
    -- what is true
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      (∀ P : Sylow p G, ∃ Q : Sylow p (G ⧸ N),
        (Q : Subgroup (G ⧸ N)) = (P : Subgroup G).map (QuotientGroup.mk' N)) ∧
      (∀ Q : Sylow p (G ⧸ N), ∃ P : Sylow p G,
        (P : Subgroup G).map (QuotientGroup.mk' N) = (Q : Subgroup (G ⧸ N))) ∧
      (IsPGroup p N → ∀ Q : Sylow p (G ⧸ N), (Q : Subgroup (G ⧸ N)).Normal →
        ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)).Normal ∧
        IsPGroup p ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)) ∧
        Nat.card ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N))
          = Nat.card (Q : Subgroup (G ⧸ N)) * Nat.card N ∧
        Nat.card ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N))
          = p ^ (Nat.card G).factorization p ∧
        ∃ P : Sylow p G, (P : Subgroup G).Normal)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← index_eq_card, index_A]
  have hsyl : ∀ P : Sylow 2 (Perm (Fin 3)), Nat.card (P : Subgroup (Perm (Fin 3))) = 2 := by
    intro P
    rw [P.card_eq_multiplicity, card_S3]
    have : Nat.factorization 6 2 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three]
    rw [this, pow_one]
  have hchar : ∀ H : Subgroup (Perm (Fin 3)),
      (∃ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3))) = H) ↔
        H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨ H = zpowers (swap 1 2) := by
    intro H
    constructor
    · rintro ⟨P, rfl⟩
      have h2 := hsyl P
      haveI : Nontrivial (P : Subgroup (Perm (Fin 3))) := by
        rw [← Finite.one_lt_card_iff_nontrivial, h2]; norm_num
      obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : (P : Subgroup (Perm (Fin 3))))
      have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
      have hsq : x * x = 1 := by
        have := pow_card_eq_one' (G := (P : Subgroup (Perm (Fin 3)))) (x := ⟨x, hx⟩)
        rw [h2, pow_two] at this
        exact congrArg Subtype.val this
      have hx3 : ∀ y : Perm (Fin 3), y ≠ 1 → y * y = 1 →
          y = swap 0 1 ∨ y = swap 0 2 ∨ y = swap 1 2 := by decide
      have hz : zpowers x = P := by
        apply eq_of_le_of_card_ge (zpowers_le.mpr hx)
        rw [h2, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two, hsq]) hx1']
      rcases hx3 x hx1' hsq with h | h | h <;> subst h <;> rw [← hz] <;> simp
    · intro h
      have : Nat.card H = 2 := by
        rcases h with rfl | rfl | rfl <;> exact card_zpowers_swap _ _ (by decide)
      have hp : IsPGroup 2 H := IsPGroup.of_card (n := 1) (by rw [this, pow_one])
      obtain ⟨P, hP⟩ := hp.exists_le_sylow
      exact ⟨P, (eq_of_le_of_card_ge hP (by rw [hsyl, this])).symm⟩
  have hnn : ∀ P : Sylow 2 (Perm (Fin 3)), ¬ (P : Subgroup (Perm (Fin 3))).Normal := by
    intro P
    rcases (hchar _).mp ⟨P, rfl⟩ with h | h | h <;> rw [h]
    · exact not_normal_swap3 0 1 2 (by decide) (by decide) (by decide)
    · exact not_normal_swap3 0 2 1 (by decide) (by decide) (by decide)
    · exact not_normal_swap3 1 2 0 (by decide) (by decide) (by decide)
  have hne : ∀ a b c d : Fin 3, swap c d ≠ 1 → swap c d ≠ swap a b →
      zpowers (swap a b) ≠ zpowers (swap c d) := by
    intro a b c d h1 h2 h
    have := mem_zpowers (swap c d)
    rw [← h, mem_zpowers_swap] at this
    rcases this with h' | h'
    exacts [h1 h', h2 h']
  have surj : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G)
      [N.Normal] (P : Sylow p G), ∃ Q : Sylow p (G ⧸ N),
        (Q : Subgroup (G ⧸ N)) = (P : Subgroup G).map (QuotientGroup.mk' N) := by
    intro G _ _ p _ N _ P
    exact ⟨P.mapSurjective (QuotientGroup.mk'_surjective N), P.coe_mapSurjective _⟩
  refine ⟨⟨hq, ?_, hchar, ?_, hnn, ?_⟩, ?_, ?_⟩
  · intro P
    have htop : (P : Subgroup (Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = ⊤ := by
      apply eq_top_of_card_eq
      rw [P.card_eq_multiplicity, hq, Nat.Prime.factorization_self Nat.prime_two, pow_one]
    refine ⟨htop, ?_, ?_⟩
    · rw [htop]; infer_instance
    · rw [htop, comap_top]
  · exact ⟨hne 0 1 0 2 (by decide) (by decide), hne 0 1 1 2 (by decide) (by decide),
      hne 0 2 1 2 (by decide) (by decide)⟩
  · intro P
    obtain ⟨Q, hQ⟩ := surj _ 2 (alternatingGroup (Fin 3)) P
    rw [← hQ]
    apply eq_top_of_card_eq
    rw [Q.card_eq_multiplicity, hq, Nat.Prime.factorization_self Nat.prime_two, pow_one]
  · intro G _ _ h
    have hc := comm_of_card_lt_six h
    have hn : ∀ H : Subgroup G, H.Normal := fun H => ⟨fun n hn g => by
      rw [hc g n, mul_inv_cancel_right]; exact hn⟩
    refine ⟨hc, hn, fun p hp => ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨P, hn _⟩
  · intro G _ _ p _ N _
    refine ⟨surj G p N, ?_, ?_⟩
    · intro Q
      obtain ⟨P, hP⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective N) p Q
      exact ⟨P, by rw [← hP]; rfl⟩
    · intro hN Q hQ
      have hpre : IsPGroup p ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)) :=
        Q.isPGroup.comap_of_ker_isPGroup _ (by rwa [QuotientGroup.ker_mk'])
      have hnorm : ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)).Normal := hQ.comap _
      have hcard : Nat.card ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N))
          = Nat.card (Q : Subgroup (G ⧸ N)) * Nat.card N := by
        have h1 := ((Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)).card_mul_index
        rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)] at h1
        have h2 := (Q : Subgroup (G ⧸ N)).card_mul_index
        have h3 := N.card_mul_index
        rw [index_eq_card N, ← h2] at h3
        have h4 : (Q : Subgroup (G ⧸ N)).index ≠ 0 := index_ne_zero_of_finite
        apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h4)
        rw [h1, ← h3]; ring
      obtain ⟨P, hP⟩ := hpre.exists_le_sylow
      -- the preimage is itself Sylow
      have hmax : (P : Subgroup G) = (Q : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) := by
        have hPm : (P : Subgroup G).map (QuotientGroup.mk' N) = Q := by
          refine Q.maximal_isPGroup.eq_of_ge (P.isPGroup.map _) ?_
          intro x hx
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
          exact ⟨y, hP hx, rfl⟩
        refine le_antisymm (fun y hy => ?_) hP
        rw [mem_comap, ← hPm]
        exact mem_map_of_mem _ hy
      refine ⟨hnorm, hpre, hcard, ?_, P, by rw [hmax]; exact hnorm⟩
      rw [← hmax, P.card_eq_multiplicity]

/-! ### Exercise 07 -/

def A : Subgroup (DihedralGroup 4) where
  carrier := {x | x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4))}
  mul_mem' := by
    have : ∀ x y : DihedralGroup 4, x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) →
        y ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) →
        x * y ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) := by decide
    exact fun {a b} => this a b
  one_mem' := show (1 : DihedralGroup 4) ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset _) by decide
  inv_mem' := by
    have : ∀ x : DihedralGroup 4, x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) →
        x⁻¹ ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) := by decide
    exact fun {a} => this a

def B : Subgroup (DihedralGroup 4) where
  carrier := {x | x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4))}
  mul_mem' := by
    have : ∀ x y : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) →
        y ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) →
        x * y ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) := by decide
    exact fun {a b} => this a b
  one_mem' := show (1 : DihedralGroup 4) ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset _) by decide
  inv_mem' := by
    have : ∀ x : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) →
        x⁻¹ ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) := by decide
    exact fun {a} => this a

def C : Subgroup (DihedralGroup 4) where
  carrier := {x | x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4))}
  mul_mem' := by
    have : ∀ x y : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) →
        y ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) →
        x * y ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) := by decide
    exact fun {a b} => this a b
  one_mem' := show (1 : DihedralGroup 4) ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset _) by decide
  inv_mem' := by
    have : ∀ x : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) →
        x⁻¹ ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) := by decide
    exact fun {a} => this a

theorem index_of_card4 (H : Subgroup (DihedralGroup 4)) (h : Nat.card H = 4) : H.index = 2 := by
  have := H.card_mul_index
  rw [h, DihedralGroup.nat_card] at this
  omega

theorem D4_maximal :
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    ∀ M : Subgroup (DihedralGroup 4), IsCoatom M ↔ M = A ∨ M = B ∨ M = C := by
  have mA : ∀ x, x ∈ A ↔ x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)) :=
    fun _ => Iff.rfl
  have mB : ∀ x, x ∈ B ↔ x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset (DihedralGroup 4)) :=
    fun _ => Iff.rfl
  have mC : ∀ x, x ∈ C ↔ x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset (DihedralGroup 4)) :=
    fun _ => Iff.rfl
  have card : ∀ (H : Subgroup (DihedralGroup 4)) (s : Finset (DihedralGroup 4)),
      (∀ x, x ∈ H ↔ x ∈ s) → Nat.card H = s.card := by
    intro H s h
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight h)
  have cA : IsCoatom A := coatom_of_prime_index _ (by
    rw [index_of_card4 A (by rw [card A _ mA]; rfl)]; exact Nat.prime_two)
  have cB : IsCoatom B := coatom_of_prime_index _ (by
    rw [index_of_card4 B (by rw [card B _ mB]; rfl)]; exact Nat.prime_two)
  have cC : IsCoatom C := coatom_of_prime_index _ (by
    rw [index_of_card4 C (by rw [card C _ mC]; rfl)]; exact Nat.prime_two)
  refine ⟨?_, ?_, ?_, fun M => ⟨fun hM => ?_, ?_⟩⟩
  · intro h
    have : (.r 1 : DihedralGroup 4) ∈ B := h ▸ (show (.r 1 : DihedralGroup 4) ∈ A by
      rw [mA]; decide)
    rw [mB] at this; revert this; decide
  · intro h
    have : (.r 1 : DihedralGroup 4) ∈ C := h ▸ (show (.r 1 : DihedralGroup 4) ∈ A by
      rw [mA]; decide)
    rw [mC] at this; revert this; decide
  · intro h
    have : (.sr 0 : DihedralGroup 4) ∈ C := h ▸ (show (.sr 0 : DihedralGroup 4) ∈ B by
      rw [mB]; decide)
    rw [mC] at this; revert this; decide
  · have eq : ∀ H, IsCoatom H → M ≤ H → M = H := by
      intro H hH hle
      rcases eq_or_lt_of_le hle with h | h
      · exact h
      · exact absurd (hM.2 _ h) hH.1
    have eq' : ∀ H, IsCoatom H → H ≤ M → H = M := by
      intro H hH hle
      rcases eq_or_lt_of_le hle with h | h
      · exact h
      · exact absurd (hH.2 _ h) hM.1
    have AM : (.r 1 : DihedralGroup 4) ∈ M → M = A := by
      intro h
      refine (eq' A cA fun x hx => ?_).symm
      have : ∀ x ∈ ({.r 0, .r 1, .r 2, .r 3} : Finset (DihedralGroup 4)),
          x = 1 ∨ x = .r 1 ∨ x = .r 1 * .r 1 ∨ x = .r 1 * .r 1 * .r 1 := by decide
      rcases this x hx with rfl | rfl | rfl | rfl
      exacts [one_mem _, h, mul_mem h h, mul_mem (mul_mem h h) h]
    by_cases h1 : (.r 1 : DihedralGroup 4) ∈ M
    · exact Or.inl (AM h1)
    have h3 : (.r 3 : DihedralGroup 4) ∉ M := by
      intro h
      have e : (.r 1 : DihedralGroup 4) = .r 3 * .r 3 * .r 3 := by decide
      exact h1 (e ▸ mul_mem (mul_mem h h) h)
    right
    by_cases h0 : (.sr 0 : DihedralGroup 4) ∈ M ∨ (.sr 2 : DihedralGroup 4) ∈ M
    · left
      have no : (.sr 1 : DihedralGroup 4) ∉ M ∧ (.sr 3 : DihedralGroup 4) ∉ M := by
        have e1 : (.r 1 : DihedralGroup 4) = .sr 0 * .sr 1 := by decide
        have e2 : (.r 1 : DihedralGroup 4) = .sr 2 * .sr 3 := by decide
        have e3 : (.r 3 : DihedralGroup 4) = .sr 0 * .sr 3 := by decide
        have e4 : (.r 3 : DihedralGroup 4) = .sr 2 * .sr 1 := by decide
        rcases h0 with h0 | h0
        · exact ⟨fun h => h1 (e1 ▸ mul_mem h0 h), fun h => h3 (e3 ▸ mul_mem h0 h)⟩
        · exact ⟨fun h => h3 (e4 ▸ mul_mem h0 h), fun h => h1 (e2 ▸ mul_mem h0 h)⟩
      refine eq B cB fun x hx => ?_
      have all : ∀ x : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 0, .sr 2} : Finset _) ∨
          x = .r 1 ∨ x = .r 3 ∨ x = .sr 1 ∨ x = .sr 3 := by decide
      rcases all x with h | rfl | rfl | rfl | rfl
      exacts [h, absurd hx h1, absurd hx h3, absurd hx no.1, absurd hx no.2]
    · right
      refine eq C cC fun x hx => ?_
      have all : ∀ x : DihedralGroup 4, x ∈ ({.r 0, .r 2, .sr 1, .sr 3} : Finset _) ∨
          x = .r 1 ∨ x = .r 3 ∨ x = .sr 0 ∨ x = .sr 2 := by decide
      rcases all x with h | rfl | rfl | rfl | rfl
      exacts [h, absurd hx h1, absurd hx h3, absurd (Or.inl hx) h0, absurd (Or.inr hx) h0]
  · rintro (rfl | rfl | rfl)
    exacts [cA, cB, cC]

/-- `x.tech.lift-from-a-quotient.07.solution` -/
theorem ex07 :
    (∀ (G : Type*) [Group G], (∀ M : Subgroup G, IsCoatom M → M.Normal) →
      ∀ M : Subgroup G, IsCoatom M → M.index.Prime) ∧
    (IsCoatom (zpowers (swap (0 : Fin 3) 1)) ∧ (zpowers (swap (0 : Fin 3) 1)).index = 3 ∧
      ¬ (zpowers (swap (0 : Fin 3) 1)).Normal) ∧
    (∃ X Y Z : Subgroup (DihedralGroup 4), X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      (∀ M : Subgroup (DihedralGroup 4), IsCoatom M ↔ M = X ∨ M = Y ∨ M = Z) ∧
      ∀ M : Subgroup (DihedralGroup 4), IsCoatom M → M.Normal ∧ M.index = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ h M hM
    haveI := h M hM
    exact (quotient_of_normal_coatom M hM).2
  · have h3 := index_zpowers_swap3 0 1 (by decide)
    refine ⟨coatom_of_prime_index _ (by rw [h3]; exact Nat.prime_three), h3,
      not_normal_swap3 0 1 2 (by decide) (by decide) (by decide)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := D4_maximal
    refine ⟨A, B, C, h1, h2, h3, h4, fun M hM => ?_⟩
    have hi : M.index = 2 := by
      have card : ∀ (H : Subgroup (DihedralGroup 4)) (s : Finset (DihedralGroup 4)),
          (∀ x, x ∈ H ↔ x ∈ s) → Nat.card H = s.card := by
        intro H s h
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_congr (Equiv.subtypeEquivRight h)
      apply index_of_card4
      rcases (h4 M).mp hM with rfl | rfl | rfl
      · rw [card A {.r 0, .r 1, .r 2, .r 3} fun _ => Iff.rfl]; rfl
      · rw [card B {.r 0, .r 2, .sr 0, .sr 2} fun _ => Iff.rfl]; rfl
      · rw [card C {.r 0, .r 2, .sr 1, .sr 3} fun _ => Iff.rfl]; rfl
    exact ⟨normal_of_index_eq_two hi, hi⟩

/-! ### Exercise 08 -/

/-- `x.tech.lift-from-a-quotient.08.solution` -/
theorem ex08 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N ≤ center G → IsCyclic (G ⧸ N) →
      ∀ x y : G, x * y = y * x) ∧
    -- the comparison of C6 and S3
    (∃ N : Subgroup (Multiplicative (ZMod 6)), Nat.card N = 3 ∧ N.index = 2 ∧
      (∀ L, N ≤ L → L = N ∨ L = ⊤) ∧ N ≤ center _ ∧
      IsCyclic (Multiplicative (ZMod 6) ⧸ N) ∧
      ∀ x y : Multiplicative (ZMod 6), x * y = y * x) ∧
    (Nat.card (alternatingGroup (Fin 3)) = 3 ∧ (alternatingGroup (Fin 3)).index = 2 ∧
      (∀ L, alternatingGroup (Fin 3) ≤ L → L = alternatingGroup (Fin 3) ∨ L = ⊤) ∧
      ¬ alternatingGroup (Fin 3) ≤ center (Perm (Fin 3)) ∧
      IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      ¬ ∀ x y : Perm (Fin 3), x * y = y * x) := by
  have above : ∀ (G : Type) [Group G] (N : Subgroup G), N.index = 2 →
      ∀ L, N ≤ L → L = N ∨ L = ⊤ := by
    intro G _ N h L hL
    have c : IsCoatom N := coatom_of_prime_index N (by rw [h]; exact Nat.prime_two)
    rcases eq_or_lt_of_le hL with h | h
    exacts [Or.inl h.symm, Or.inr (c.2 _ h)]
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N _ hN hc x y
    exact ((QuotientGroup.mk' N).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rwa [QuotientGroup.ker_mk'])).is_comm.comm x y
  · let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd 2
    have hg : orderOf g = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    have h1 : Nat.card (zpowers g) = 3 := by rw [Nat.card_zpowers, hg]
    have h2 : (zpowers g).index = 2 := by
      have := (zpowers g).card_mul_index
      rw [h1, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 6)),
        show Fintype.card (Multiplicative (ZMod 6)) = 6 from rfl] at this
      omega
    refine ⟨zpowers g, h1, h2, above _ _ h2, fun x _ => ?_, ?_, fun x y => mul_comm x y⟩
    · exact mem_center_iff.mpr fun y => mul_comm y x
    · exact isCyclic_of_surjective (QuotientGroup.mk' (zpowers g))
        (QuotientGroup.mk'_surjective _)
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨card_A3, index_A 3, above _ _ (index_A 3), ?_, ?_, S3_not_comm⟩
    · intro h
      have key : ∃ x y : Perm (Fin 3), sign x = 1 ∧ y * x ≠ x * y := by decide
      obtain ⟨x, y, hx, hxy⟩ := key
      exact hxy (mem_center_iff.mp (h (mem_alternatingGroup.mpr hx)) y)
    · exact isCyclic_of_prime_card (p := 2) (by rw [← index_eq_card, index_A])

/-! ### Normal subgroups of S4 (for exercises 09 and 13) -/

def V : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
    x = swap 0 3 * swap 1 2}
  mul_mem' := by
    have : ∀ x y : Perm (Fin 4),
        (x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2) →
        (y = 1 ∨ y = swap 0 1 * swap 2 3 ∨ y = swap 0 2 * swap 1 3 ∨ y = swap 0 3 * swap 1 2) →
        (x * y = 1 ∨ x * y = swap 0 1 * swap 2 3 ∨ x * y = swap 0 2 * swap 1 3 ∨
          x * y = swap 0 3 * swap 1 2) := by decide
    exact fun {a b} => this a b
  one_mem' := Or.inl rfl
  inv_mem' := by
    have : ∀ x : Perm (Fin 4),
        (x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2) →
        (x⁻¹ = 1 ∨ x⁻¹ = swap 0 1 * swap 2 3 ∨ x⁻¹ = swap 0 2 * swap 1 3 ∨
          x⁻¹ = swap 0 3 * swap 1 2) := by decide
    exact fun {a} => this a

theorem mem_V (x : Perm (Fin 4)) : x ∈ V ↔ x = 1 ∨ x = swap 0 1 * swap 2 3 ∨
    x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2 := Iff.rfl

instance : V.Normal := ⟨fun n hn g => by
  have : ∀ n g : Perm (Fin 4),
      (n = 1 ∨ n = swap 0 1 * swap 2 3 ∨ n = swap 0 2 * swap 1 3 ∨ n = swap 0 3 * swap 1 2) →
      (g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = swap 0 1 * swap 2 3 ∨
        g * n * g⁻¹ = swap 0 2 * swap 1 3 ∨ g * n * g⁻¹ = swap 0 3 * swap 1 2) := by decide
  exact this n g hn⟩

theorem card_V : Nat.card V = 4 := by
  let s : Finset (Perm (Fin 4)) :=
    {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
  have : Nat.card V = s.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [mem_V, s])
  rw [this]; rfl

theorem index_V : V.index = 6 := by
  have := V.card_mul_index
  rw [card_V, card_S4] at this
  omega

theorem A4_le_of_three (H : Subgroup (Perm (Fin 4))) [H.Normal] (g : Perm (Fin 4)) (hg : g ∈ H)
    (h3 : g ^ 3 = 1) (h1 : g ≠ 1) : alternatingGroup (Fin 4) ≤ H := by
  have conj : ∀ g h : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 → h ^ 3 = 1 → h ≠ 1 →
      ∃ a : Perm (Fin 4), a * g * a⁻¹ = h ∨ a * (g * g) * a⁻¹ = h := by decide
  rw [← closure_three_cycles_eq_alternating, closure_le]
  intro h hh
  have ho : orderOf h = 3 := IsThreeCycle.orderOf hh
  have h3' : h ^ 3 = 1 := by rw [← ho]; exact pow_orderOf_eq_one h
  have h1' : h ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at ho; omega
  obtain ⟨a, ha | ha⟩ := conj g h h3 h1 h3' h1'
  · rw [← ha]; exact (inferInstance : H.Normal).conj_mem _ hg a
  · rw [← ha]; exact (inferInstance : H.Normal).conj_mem _ (mul_mem hg hg) a

theorem normal_S4 (H : Subgroup (Perm (Fin 4))) [hH : H.Normal] :
    H = ⊥ ∨ H = V ∨ H = alternatingGroup (Fin 4) ∨ H = ⊤ := by
  by_cases h : ∃ g ∈ H, g ^ 3 = 1 ∧ g ≠ 1
  · obtain ⟨g, hg, h3, h1⟩ := h
    have hle := A4_le_of_three H g hg h3 h1
    have c : IsCoatom (alternatingGroup (Fin 4)) :=
      coatom_of_prime_index _ (by rw [index_A]; exact Nat.prime_two)
    rcases eq_or_lt_of_le hle with h | h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr (c.2 _ h)))
  · push Not at h
    have key : ∀ x : Perm (Fin 4), x ∈ V ∨
        ∃ a : Perm (Fin 4), (x * (a * x * a⁻¹)) ^ 3 = 1 ∧ x * (a * x * a⁻¹) ≠ 1 := by
      intro x
      rw [mem_V]; revert x; decide
    have hle : H ≤ V := by
      intro x hx
      rcases key x with hv | ⟨a, ha3, ha1⟩
      · exact hv
      · exact absurd (h _ (mul_mem hx (hH.conj_mem _ hx a)) ha3) ha1
    by_cases hb : H = ⊥
    · exact Or.inl hb
    · obtain ⟨x, hx, hx1⟩ := (bot_or_exists_ne_one H).resolve_left hb
      have conj : ∀ x y : Perm (Fin 4),
          (x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨ x = swap 0 3 * swap 1 2) →
          (y = swap 0 1 * swap 2 3 ∨ y = swap 0 2 * swap 1 3 ∨ y = swap 0 3 * swap 1 2) →
          ∃ a : Perm (Fin 4), a * x * a⁻¹ = y := by decide
      refine Or.inr (Or.inl (le_antisymm hle fun y hy => ?_))
      rcases (mem_V y).mp hy with rfl | hy'
      · exact one_mem _
      · obtain ⟨a, ha⟩ := conj x y (((mem_V x).mp (hle hx)).resolve_left hx1) hy'
        rw [← ha]; exact hH.conj_mem _ hx a

/-! ### Exercise 09 -/

theorem index_six_normal_two_and_three (G : Type*) [Group G] (K : Subgroup G) [K.Normal]
    (hK : K.index = 6) :
    (∃ H : Subgroup G, H.Normal ∧ H.index = 2) ∧ (∃ H : Subgroup G, H.index = 3) := by
  have hq : Nat.card (G ⧸ K) = 6 := by rw [← index_eq_card, hK]
  haveI : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (by omega)
  have hs := QuotientGroup.mk'_surjective K
  have mk : ∀ p : ℕ, [Fact p.Prime] → p ∣ 6 → ∃ X : Subgroup (G ⧸ K), Nat.card X = p := by
    intro p _ hp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ K) p (by rwa [hq])
    exact ⟨zpowers x, by rw [Nat.card_zpowers, hx]⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · obtain ⟨X, hX⟩ := mk 3 (by norm_num)
    have hi : X.index = 2 := by
      have := X.card_mul_index
      rw [hX, hq] at this; omega
    haveI := normal_of_index_eq_two hi
    exact ⟨X.comap (QuotientGroup.mk' K), inferInstance,
      by rw [index_comap_of_surjective _ hs, hi]⟩
  · obtain ⟨X, hX⟩ := mk 2 (by norm_num)
    have hi : X.index = 3 := by
      have := X.card_mul_index
      rw [hX, hq] at this; omega
    exact ⟨X.comap (QuotientGroup.mk' K), by rw [index_comap_of_surjective _ hs, hi]⟩

/-- `x.tech.lift-from-a-quotient.09.solution` -/
theorem ex09 :
    -- (a) and (b)
    (∀ (G : Type*) [Group G] (K : Subgroup G) [K.Normal], K.index = 6 →
      (∃ H : Subgroup G, H.Normal ∧ H.index = 2) ∧ (∃ H : Subgroup G, H.index = 3)) ∧
    -- (c): S3 with K trivial
    ((⊥ : Subgroup (Perm (Fin 3))).index = 6 ∧
      (∀ H : Subgroup (Perm (Fin 3)), H.index = 3 → Nat.card H = 2 ∧ ¬ H.Normal) ∧
      Nat.card {H : Subgroup (Perm (Fin 3)) // Nat.card H = 2} = 3 ∧
      (∀ H : Subgroup (Perm (Fin 3)), Nat.card H = 2 → ¬ H.Normal) ∧
      (¬ ∃ H : Subgroup (Perm (Fin 3) ⧸ (⊥ : Subgroup (Perm (Fin 3)))),
        H.Normal ∧ Nat.card H = 2) ∧
      swap (0 : Fin 3) 2 * swap 0 1 * (swap 0 2)⁻¹ = swap 1 2 ∧
      ¬ ∃ H : Subgroup (Perm (Fin 3)), H.Normal ∧ H.index = 3) ∧
    -- the second witness: S4 with V4
    (V.Normal ∧ V.index = 6 ∧
      (∀ H : Subgroup (Perm (Fin 4)), H.Normal ↔
        H = ⊥ ∨ H = V ∨ H = alternatingGroup (Fin 4) ∨ H = ⊤) ∧
      (⊥ : Subgroup (Perm (Fin 4))).index = 24 ∧ (alternatingGroup (Fin 4)).index = 2 ∧
      (⊤ : Subgroup (Perm (Fin 4))).index = 1 ∧
      ¬ ∃ H : Subgroup (Perm (Fin 4)), H.Normal ∧ H.index = 3) := by
  have h3 : ∀ H : Subgroup (Perm (Fin 3)), H.index = 3 → Nat.card H = 2 ∧ ¬ H.Normal := by
    intro H hH
    have hc : Nat.card H = 2 := by
      have := H.card_mul_index
      rw [hH, card_S3] at this; omega
    refine ⟨hc, fun hn => ?_⟩
    haveI : Nontrivial H := by
      rw [← Finite.one_lt_card_iff_nontrivial, hc]; norm_num
    obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : H)
    have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
    have hsq : x * x = 1 := by
      have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
      rw [hc, pow_two] at this
      exact congrArg Subtype.val this
    have key : ∀ x : Perm (Fin 3), x ≠ 1 → x * x = 1 →
        ∃ a : Perm (Fin 3), a * x * a⁻¹ ≠ 1 ∧ a * x * a⁻¹ ≠ x := by decide
    obtain ⟨a, ha1, ha2⟩ := key x hx1' hsq
    have hy := hn.conj_mem _ hx a
    have hz : zpowers x = H := by
      apply eq_of_le_of_card_ge (zpowers_le.mpr hx)
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [hc, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two, hsq]) hx1']
    rw [← hz] at hy
    obtain ⟨k, hk⟩ := hy
    have hxx : x ^ (2 : ℤ) = 1 := by rw [zpow_two, hsq]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · apply ha1
      rw [← hk]
      show x ^ (m + m) = 1
      rw [← two_mul, zpow_mul, hxx, one_zpow]
    · apply ha2
      rw [← hk]
      show x ^ (2 * m + 1) = x
      rw [zpow_add_one, zpow_mul, hxx, one_zpow, one_mul]
  have n2 : ∀ H : Subgroup (Perm (Fin 3)), Nat.card H = 2 → ¬ H.Normal := by
    intro H hc
    have := H.card_mul_index
    rw [hc, card_S3] at this
    exact (h3 H (by omega)).2
  have cnt : Nat.card {H : Subgroup (Perm (Fin 3)) // Nat.card H = 2} = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : {x : Perm (Fin 3) // x ≠ 1 ∧ x * x = 1} → {H : Subgroup (Perm (Fin 3)) // Nat.card H = 2} :=
      fun x => ⟨zpowers x.1, by
        rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two]; exact x.2.2) x.2.1]⟩
    have bij : Function.Bijective f := by
      constructor
      · intro x y h
        have h' : zpowers x.1 = zpowers y.1 := congrArg Subtype.val h
        have hx : x.1 ∈ zpowers y.1 := h' ▸ mem_zpowers _
        obtain ⟨k, hk⟩ := hx
        have hy : y.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact y.2.2
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine absurd ?_ x.2.1
          rw [← hk]
          change y.1 ^ (m + m) = 1
          rw [← two_mul, zpow_mul, hy, one_zpow]
        · apply Subtype.ext
          rw [← hk]
          change y.1 ^ (2 * m + 1) = y.1
          rw [zpow_add_one, zpow_mul, hy, one_zpow, one_mul]
      · rintro ⟨H, hc⟩
        haveI : Nontrivial H := by
          rw [← Finite.one_lt_card_iff_nontrivial, hc]; norm_num
        obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : H)
        have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
        have hsq : x * x = 1 := by
          have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
          rw [hc, pow_two] at this
          exact congrArg Subtype.val this
        refine ⟨⟨x, hx1', hsq⟩, Subtype.ext ?_⟩
        apply eq_of_le_of_card_ge (zpowers_le.mpr hx)
        rw [hc, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two, hsq]) hx1']
    rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card]
    decide
  have nq : ¬ ∃ H : Subgroup (Perm (Fin 3) ⧸ (⊥ : Subgroup (Perm (Fin 3)))),
      H.Normal ∧ Nat.card H = 2 := by
    rintro ⟨H, hn, hc⟩
    let e : Perm (Fin 3) ⧸ (⊥ : Subgroup (Perm (Fin 3))) ≃* Perm (Fin 3) := QuotientGroup.quotientBot
    refine n2 (H.map e.toMonoidHom) ?_ (hn.map _ e.surjective)
    rw [← hc]
    exact (Nat.card_congr (e.subgroupMap H).toEquiv).symm
  refine ⟨fun G _ K _ h => index_six_normal_two_and_three G K h,
    ⟨by rw [index_bot, card_S3], h3, cnt, n2, nq, by decide, fun ⟨H, hn, hi⟩ => (h3 H hi).2 hn⟩,
    inferInstance, index_V, ?_, by rw [index_bot, card_S4], index_A 4, index_top, ?_⟩
  · intro H
    constructor
    · intro h
      exact normal_S4 H
    · rintro (rfl | rfl | rfl | rfl) <;> infer_instance
  · rintro ⟨H, hn, hi⟩
    rcases normal_S4 H with rfl | rfl | rfl | rfl
    · rw [index_bot, card_S4] at hi; omega
    · rw [index_V] at hi; omega
    · rw [index_A] at hi; omega
    · rw [index_top] at hi; omega

/-! ### Exercise 10 -/

theorem order_of_coset_dvd {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (b : G) :
    orderOf (b : G ⧸ N) ∣ orderOf b :=
  orderOf_map_dvd (QuotientGroup.mk' N) b

/-- The argument, with step 5 repaired. -/
theorem cauchy_abelian (p : ℕ) (hp : p.Prime) :
    ∀ (n : ℕ) (A : Type) [CommGroup A] [Finite A], Nat.card A = n → p ∣ n →
      ∃ x : A, orderOf x = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ hn hd
    -- step 1
    have : Nontrivial A := by
      rw [← Finite.one_lt_card_iff_nontrivial, hn]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (hn ▸ Nat.card_pos) hd)
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    -- step 2
    have step2 : ∀ c : A, p ∣ orderOf c → orderOf (c ^ (orderOf c / p)) = p := fun c h =>
      orderOf_pow_orderOf_div (orderOf_pos c).ne' h
    by_cases h : p ∣ orderOf a
    · exact ⟨_, step2 a h⟩
    -- step 3
    have h3 := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, hn, index_eq_card] at h3
    have hdq : p ∣ Nat.card (A ⧸ zpowers a) :=
      (hp.dvd_mul.mp (h3 ▸ hd)).resolve_left h
    have hlt : Nat.card (A ⧸ zpowers a) < n := by
      have h1 : 1 < orderOf a := by
        have := orderOf_pos a
        have : orderOf a ≠ 1 := fun e => ha (orderOf_eq_one_iff.mp e)
        omega
      calc Nat.card (A ⧸ zpowers a) = 1 * Nat.card (A ⧸ zpowers a) := (one_mul _).symm
        _ < orderOf a * Nat.card (A ⧸ zpowers a) := Nat.mul_lt_mul_of_pos_right h1 Nat.card_pos
        _ = n := h3
    -- step 4
    obtain ⟨y, hy⟩ := ih _ hlt (A ⧸ zpowers a) rfl hdq
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    -- step 5, repaired, and step 6
    have : p ∣ orderOf b := hy ▸ order_of_coset_dvd (zpowers a) b
    exact ⟨_, step2 b this⟩

/-- `x.tech.lift-from-a-quotient.10.solution` -/
theorem ex10 :
    (∀ (A : Type) [CommGroup A] [Finite A] (p : ℕ), p.Prime → p ∣ Nat.card A →
      ∃ x : A, orderOf x = p) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (b : G),
      orderOf (b : G ⧸ N) ∣ orderOf b) ∧
    -- step 5 is false: C12, p = 2, a = 4, b = 2
    (addOrderOf (4 : ZMod 12) = 3 ∧ ¬ 2 ∣ addOrderOf (4 : ZMod 12) ∧
      (∀ x : ZMod 12, x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 0 ∨ x = 4 ∨ x = 8) ∧
      Nat.card (ZMod 12 ⧸ AddSubgroup.zmultiples (4 : ZMod 12)) = 4 ∧
      (∀ x : ZMod 12, x - 2 ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 2 ∨ x = 6 ∨ x = 10) ∧
      addOrderOf ((2 : ZMod 12) : ZMod 12 ⧸ AddSubgroup.zmultiples (4 : ZMod 12)) = 2 ∧
      addOrderOf (2 : ZMod 12) = 6 ∧
      (addOrderOf (2 : ZMod 12) / 2) • (2 : ZMod 12) = 6 ∧ addOrderOf (6 : ZMod 12) = 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o4 : addOrderOf (4 : ZMod 12) = 3 := addOrderOf_eq_prime (by decide) (by decide)
  have o6 : addOrderOf (6 : ZMod 12) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  have o2 : addOrderOf (2 : ZMod 12) = 6 := by
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  have mem : ∀ x : ZMod 12, x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 0 ∨ x = 4 ∨ x = 8 := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      have key : ∀ y : ZMod 12, 3 * y = 0 → y = 0 ∨ y = 4 ∨ y = 8 := by decide
      apply key
      show 3 * (k • (4 : ZMod 12)) = 0
      rw [zsmul_eq_mul, show (3 : ZMod 12) * ((k : ZMod 12) * 4) = (k : ZMod 12) * 12 by ring,
        show (12 : ZMod 12) = 0 by decide, mul_zero]
    · rintro (rfl | rfl | rfl)
      · exact zero_mem _
      · exact AddSubgroup.mem_zmultiples _
      · have : (8 : ZMod 12) = 4 + 4 := by decide
        rw [this]
        exact add_mem (AddSubgroup.mem_zmultiples _) (AddSubgroup.mem_zmultiples _)
  refine ⟨fun A _ _ p hp h => cauchy_abelian p hp _ A rfl h,
    fun G _ N _ b => order_of_coset_dvd N b, o4, by rw [o4]; decide, mem, ?_, ?_, ?_, o2,
    by rw [o2]; decide, o6⟩
  · have := (AddSubgroup.zmultiples (4 : ZMod 12)).card_mul_index
    rw [Nat.card_zmultiples, o4, Nat.card_zmod, AddSubgroup.index_eq_card] at this
    omega
  · intro x
    rw [mem]
    revert x; decide
  · apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem]; decide
    · rw [Ne, QuotientAddGroup.eq_zero_iff, mem]; decide

/-! ### Exercise 11 -/

structure Aff where
  a : (ZMod 5)ˣ
  b : ZMod 5

namespace Aff

instance : Mul Aff := ⟨fun f g => ⟨f.a * g.a, (f.a : ZMod 5) * g.b + f.b⟩⟩
instance : One Aff := ⟨⟨1, 0⟩⟩
instance : Inv Aff := ⟨fun f => ⟨f.a⁻¹, -((f.a⁻¹ : (ZMod 5)ˣ) : ZMod 5) * f.b⟩⟩

@[ext] theorem ext {f g : Aff} (h1 : f.a = g.a) (h2 : f.b = g.b) : f = g := by
  cases f; cases g; simp_all

@[simp] theorem mul_a (f g : Aff) : (f * g).a = f.a * g.a := rfl
@[simp] theorem mul_b (f g : Aff) : (f * g).b = (f.a : ZMod 5) * g.b + f.b := rfl
@[simp] theorem one_a : (1 : Aff).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff).b = 0 := rfl
@[simp] theorem inv_a (f : Aff) : f⁻¹.a = f.a⁻¹ := rfl
@[simp] theorem inv_b (f : Aff) : f⁻¹.b = -((f.a⁻¹ : (ZMod 5)ˣ) : ZMod 5) * f.b := rfl

instance : Group Aff := Group.ofLeftAxioms
  (fun f g h => by
    ext
    · simp [mul_assoc]
    · simp; ring)
  (fun f => by ext <;> simp)
  (fun f => by ext <;> simp)

def equivProd : Aff ≃ (ZMod 5)ˣ × ZMod 5 :=
  ⟨fun f => (f.a, f.b), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Finite Aff := Finite.of_equiv _ equivProd.symm

/-- the map `x ↦ a x + b` of the field with five elements -/
def act (f : Aff) (x : ZMod 5) : ZMod 5 := (f.a : ZMod 5) * x + f.b

theorem act_mul (f g : Aff) (x : ZMod 5) : act (f * g) x = act f (act g x) := by
  simp [act]; ring

def lin : Aff →* (ZMod 5)ˣ where
  toFun := Aff.a
  map_one' := rfl
  map_mul' _ _ := rfl

def stab (x : ZMod 5) : Subgroup Aff where
  carrier := {f | act f x = x}
  one_mem' := by simp [act]
  mul_mem' := by
    intro f g hf hg
    show act (f * g) x = x
    rw [act_mul, show act g x = x from hg]; exact hf
  inv_mem' := by
    intro f hf
    show act f⁻¹ x = x
    conv_lhs => rw [← show act f x = x from hf]
    rw [← act_mul, inv_mul_cancel]; simp [act]

end Aff

theorem card_units5 : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem card_Aff : Nat.card Aff = 20 := by
  rw [Nat.card_congr Aff.equivProd, Nat.card_prod, card_units5, Nat.card_zmod]

theorem card_stab (x : ZMod 5) : Nat.card (Aff.stab x) = 4 := by
  let e : Aff.stab x ≃ (ZMod 5)ˣ :=
    { toFun := fun f => f.1.a
      invFun := fun u => ⟨⟨u, x - (u : ZMod 5) * x⟩, show (u : ZMod 5) * x + _ = x by ring⟩
      left_inv := fun f => by
        have h : (f.1.a : ZMod 5) * x + f.1.b = x := f.2
        apply Subtype.ext
        refine Aff.ext rfl ?_
        show x - (f.1.a : ZMod 5) * x = f.1.b
        linear_combination -h
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_units5]

/-- In a cyclic group of order 4 the Frattini subgroup has order 2. -/
theorem frattini_cyclic4 {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (h : Nat.card Q = 4) :
    Nat.card (frattini Q) = 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have hg4 : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, h]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : orderOf (g ^ 2) = 2 := by
    rw [orderOf_pow, hg4]; decide
  have hc : Nat.card (zpowers (g ^ 2)) = 2 := by rw [Nat.card_zpowers, h2]
  have co : IsCoatom (zpowers (g ^ 2)) := coatom_of_prime_index _ (by
    have := (zpowers (g ^ 2)).card_mul_index
    rw [hc, h] at this
    have h' : (zpowers (g ^ 2)).index = 2 := by omega
    rw [h']; exact Nat.prime_two)
  have only : ∀ M : Subgroup Q, IsCoatom M → M = zpowers (g ^ 2) := by
    intro M hM
    have hle : M ≤ zpowers (g ^ 2) := by
      intro x hx
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, g ^ n = x := by
        have := hg x
        rwa [← mem_powers_iff_mem_zpowers] at this
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, pow_mul]; exact npow_mem_zpowers _ _
      · exfalso
        apply hM.1
        rw [eq_top_iff]
        intro y _
        have hgM : g ∈ M := by
          have h4 : g ^ 4 = 1 := by rw [← hg4]; exact pow_orderOf_eq_one g
          have : (g ^ (2 * m + 1)) ^ (2 * m + 1) = g := by
            rw [← pow_mul, show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring,
              pow_succ, pow_mul, h4, one_pow, one_mul]
          rw [← this]; exact pow_mem hx _
        exact (zpowers_le.mpr hgM) (hg y)
    rcases eq_or_lt_of_le hle with h | h
    · exact h
    · exact absurd (hM.2 _ h) co.1
  have : frattini Q = zpowers (g ^ 2) := by
    apply le_antisymm (frattini_le_coatom co)
    unfold frattini Order.radical
    exact le_iInf₂ fun M hM => (only M hM).symm ▸ le_rfl
  rw [this, hc]

theorem example11 :
    Nat.card Aff = 20 ∧ Nat.card Aff.lin.ker = 5 ∧
    (∀ f : Aff, f ∈ Aff.lin.ker ↔ ∀ x, Aff.act f x = x + f.b) ∧
    (∀ x, Nat.card (Aff.stab x) = 4 ∧ IsCoatom (Aff.stab x) ∧ ¬ Aff.lin.ker ≤ Aff.stab x) ∧
    frattini Aff = ⊥ ∧ IsCyclic (Aff ⧸ Aff.lin.ker) ∧ Nat.card (Aff ⧸ Aff.lin.ker) = 4 ∧
    Nat.card (frattini (Aff ⧸ Aff.lin.ker)) = 2 := by
  have hs : Function.Surjective Aff.lin := fun u => ⟨⟨u, 0⟩, rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective Aff.lin hs
  have hq : Nat.card (Aff ⧸ Aff.lin.ker) = 4 := by rw [Nat.card_congr e.toEquiv, card_units5]
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcyc : IsCyclic (Aff ⧸ Aff.lin.ker) :=
    isCyclic_of_surjective e.symm e.symm.surjective
  have hker : Nat.card Aff.lin.ker = 5 := by
    have := Aff.lin.ker.card_mul_index
    rw [index_eq_card, hq, card_Aff] at this
    omega
  have hst : ∀ x, IsCoatom (Aff.stab x) := fun x => coatom_of_prime_index _ (by
    have := (Aff.stab x).card_mul_index
    rw [card_stab, card_Aff] at this
    have h' : (Aff.stab x).index = 5 := by omega
    rw [h']; exact Nat.prime_five)
  refine ⟨card_Aff, hker, ?_, fun x => ⟨card_stab x, hst x, ?_⟩, ?_, hcyc, hq, frattini_cyclic4 hq⟩
  · intro f
    constructor
    · intro h x
      have h' : f.a = 1 := h
      simp [Aff.act, h']
    · intro h
      have := h 1
      rw [Aff.act, mul_one] at this
      have h1 : (f.a : ZMod 5) = 1 := add_right_cancel this
      exact Units.ext h1
  · intro h
    have : (⟨1, 1⟩ : Aff) ∈ Aff.stab x := h rfl
    have h' : (1 : ZMod 5) * x + 1 = x := this
    rw [one_mul] at h'
    exact one_ne_zero (add_eq_left.mp h')
  · rw [eq_bot_iff]
    intro f hf
    have h : ∀ x, Aff.act f x = x := fun x => frattini_le_coatom (hst x) hf
    have h0 := h 0
    have h1 := h 1
    simp [Aff.act] at h0 h1
    rw [h0, add_zero] at h1
    rw [mem_bot]
    exact Aff.ext (Units.ext h1) h0

/-- Lines 3, 8, 6, 1 and 5 for one maximal subgroup of the quotient. -/
theorem lines {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (Mb : Subgroup (G ⧸ N)) (h3 : IsCoatom Mb) :
    let M := Mb.comap (QuotientGroup.mk' N)
    N ≤ M ∧ IsCoatom M ∧ M.map (QuotientGroup.mk' N) = Mb ∧ frattini G ≤ M ∧
      frattini G ⊔ N ≤ M ∧ (frattini G ⊔ N).map (QuotientGroup.mk' N) ≤ Mb := by
  intro M
  have hs := QuotientGroup.mk'_surjective N
  have l8a : N ≤ M := by
    intro x hx
    show (QuotientGroup.mk' N) x ∈ Mb
    rw [show (QuotientGroup.mk' N) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  have l8b : IsCoatom M := isCoatom_comap_of_surjective hs h3
  have l8c : M.map (QuotientGroup.mk' N) = Mb := map_comap_eq_self_of_surjective hs _
  have l6 : frattini G ≤ M := frattini_le_coatom l8b
  have l1 : frattini G ⊔ N ≤ M := sup_le l6 l8a
  exact ⟨l8a, l8b, l8c, l6, l1, l8c ▸ map_mono l1⟩

theorem frattini_eq_sInf (G : Type*) [Group G] :
    frattini G = sInf {M : Subgroup G | IsCoatom M} := by
  rw [sInf_eq_iInf]; rfl

theorem frattini_quotient_eq (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    frattini (G ⧸ N) = (sInf {M : Subgroup G | IsCoatom M ∧ N ≤ M}).map
      (QuotientGroup.mk' N) := by
    have hs := QuotientGroup.mk'_surjective N
    have : sInf {M : Subgroup G | IsCoatom M ∧ N ≤ M}
        = (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) := by
      apply le_antisymm
      · intro x hx
        rw [mem_comap, frattini_eq_sInf, mem_sInf]
        intro Mb hMb
        have h := lines N Mb hMb
        exact mem_sInf.mp hx _ ⟨h.2.1, h.1⟩
      · apply le_sInf
        rintro M ⟨hM, hNM⟩
        have hc : (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M :=
          comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])
        have hco : IsCoatom (M.map (QuotientGroup.mk' N)) := by
          refine ⟨fun h => hM.1 ?_, fun L hL => ?_⟩
          · rw [← hc, h, comap_top]
          · have : M < L.comap (QuotientGroup.mk' N) := by
              rw [← hc]
              exact (comap_lt_comap_of_surjective hs).mpr hL
            apply comap_injective hs
            rw [hM.2 _ this, comap_top]
        rw [← hc]
        exact comap_mono (frattini_le_coatom hco)
    rw [this, map_comap_eq_self_of_surjective hs]

/-- which orders respect: 3 before 8 before 6 before 1 before 5, and 4 before 1 -/
def before (x y : ℕ) (l : List ℕ) : Bool := decide (l.idxOf x < l.idxOf y)

/-- `x.tech.lift-from-a-quotient.11.solution` -/
theorem ex11 :
    -- the statement proved by the kept lines
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      -- line 3
      (∃ Mb : Subgroup (G ⧸ N), IsCoatom Mb) ∧
      -- line 4
      (((frattini G ⊔ N : Subgroup G) : Set G) = (frattini G : Set G) * (N : Set G) ∧
        N ≤ frattini G ⊔ N) ∧
      -- lines 8, 6, 1
      (∀ Mb : Subgroup (G ⧸ N), IsCoatom Mb →
        N ≤ Mb.comap (QuotientGroup.mk' N) ∧ IsCoatom (Mb.comap (QuotientGroup.mk' N)) ∧
        (Mb.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = Mb ∧
        frattini G ≤ Mb.comap (QuotientGroup.mk' N) ∧
        frattini G ⊔ N ≤ Mb.comap (QuotientGroup.mk' N) ∧
        (frattini G ⊔ N).map (QuotientGroup.mk' N) ≤ Mb) ∧
      -- line 5, the conclusion
      (frattini G ⊔ N).map (QuotientGroup.mk' N) ≤ frattini (G ⧸ N) ∧
      -- what the image of line 2 really is
      frattini (G ⧸ N) = (sInf {M : Subgroup G | IsCoatom M ∧ N ≤ M}).map
        (QuotientGroup.mk' N)) ∧
    -- the four orders
    (([3, 4, 8, 6, 1, 5].permutations'.filter fun l =>
        before 3 8 l && before 8 6 l && before 6 1 l && before 1 5 l && before 4 1 l)
      |>.Perm [[4, 3, 8, 6, 1, 5], [3, 4, 8, 6, 1, 5], [3, 8, 4, 6, 1, 5],
        [3, 8, 6, 4, 1, 5]]) ∧
    -- lines 2 and 7 are false
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (_ : N.Normal), N ≠ ⊤ ∧
      Nat.card G = 20 ∧ Nat.card N = 5 ∧
      (∃ M : Subgroup G, IsCoatom M ∧ Nat.card M = 4 ∧ ¬ N ≤ M) ∧
      frattini G = ⊥ ∧ IsCyclic (G ⧸ N) ∧ Nat.card (G ⧸ N) = 4 ∧
      Nat.card (frattini (G ⧸ N)) = 2 ∧
      ¬ N ≤ frattini G ∧
      ¬ frattini (G ⧸ N) ≤ (frattini G ⊔ N).map (QuotientGroup.mk' N) ∧
      frattini G ⊔ N < sInf {M : Subgroup G | IsCoatom M ∧ N ≤ M}) ∧
    -- the named witness: the maps `x ↦ αx + β` of `𝔽₅`, the translations, the five stabilisers
    (Nat.card Aff = 20 ∧ Nat.card Aff.lin.ker = 5 ∧
      (∀ f g : Aff, ∀ x, Aff.act (f * g) x = Aff.act f (Aff.act g x)) ∧
      (∀ f : Aff, ∀ x, Aff.act f x = (f.a : ZMod 5) * x + f.b) ∧
      Function.Bijective (fun f : Aff => (f.a, f.b)) ∧
      (∀ f : Aff, f ∈ Aff.lin.ker ↔ ∀ x, Aff.act f x = x + f.b) ∧
      (∀ x : ZMod 5, (∀ f : Aff, f ∈ Aff.stab x ↔ Aff.act f x = x) ∧
        Nat.card (Aff.stab x) = 4 ∧ IsCoatom (Aff.stab x) ∧ ¬ Aff.lin.ker ≤ Aff.stab x)) := by
  have aff : Nat.card Aff = 20 ∧ Nat.card Aff.lin.ker = 5 ∧
      (∀ f g : Aff, ∀ x, Aff.act (f * g) x = Aff.act f (Aff.act g x)) ∧
      (∀ f : Aff, ∀ x, Aff.act f x = (f.a : ZMod 5) * x + f.b) ∧
      Function.Bijective (fun f : Aff => (f.a, f.b)) ∧
      (∀ f : Aff, f ∈ Aff.lin.ker ↔ ∀ x, Aff.act f x = x + f.b) ∧
      (∀ x : ZMod 5, (∀ f : Aff, f ∈ Aff.stab x ↔ Aff.act f x = x) ∧
        Nat.card (Aff.stab x) = 4 ∧ IsCoatom (Aff.stab x) ∧ ¬ Aff.lin.ker ≤ Aff.stab x) := by
    obtain ⟨h1, h2, h3, h4, -⟩ := example11
    exact ⟨h1, h2, Aff.act_mul, fun _ _ => rfl, Aff.equivProd.bijective, h3,
      fun x => ⟨fun _ => Iff.rfl, h4 x⟩⟩
  refine ⟨?_, by decide, ?_, aff⟩
  · intro G _ _ N _ hN
    have hnt : Nontrivial (G ⧸ N) := by
      obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
        by_contra h
        push Not at h
        exact hN (eq_top_iff.mpr fun x _ => h x)
      exact ⟨⟨(x : G ⧸ N), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
    have l3 : ∃ Mb : Subgroup (G ⧸ N), IsCoatom Mb :=
      (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup (G ⧸ N))).elim
        (fun h => absurd h bot_ne_top) fun ⟨M, hM, _⟩ => ⟨M, hM⟩
    refine ⟨l3, ⟨mul_normal _ _, le_sup_right⟩, fun Mb h => lines N Mb h, ?_, frattini_quotient_eq G N⟩
    rw [frattini_eq_sInf (G ⧸ N)]
    exact le_sInf fun Mb h => (lines N Mb h).2.2.2.2.2
  · obtain ⟨h1, h2, _, h4, h5, h6, h7, h8⟩ := example11
    have hs := QuotientGroup.mk'_surjective Aff.lin.ker
    have hmap : (frattini Aff ⊔ Aff.lin.ker).map (QuotientGroup.mk' Aff.lin.ker) = ⊥ := by
      rw [h5, bot_sup_eq]
      exact QuotientGroup.map_mk'_self _
    have hNne : Aff.lin.ker ≠ ⊤ := fun h => (h4 0).2.2 (h ▸ (by
      exfalso
      have := congrArg (fun H : Subgroup Aff => Nat.card H) h
      simp only [card_top] at this
      omega))
    have hN : ¬ Aff.lin.ker ≤ frattini Aff := by
      intro h
      exact (h4 0).2.2 (h.trans (by rw [h5]; exact bot_le))
    have hl2 : ¬ frattini (Aff ⧸ Aff.lin.ker) ≤
        (frattini Aff ⊔ Aff.lin.ker).map (QuotientGroup.mk' Aff.lin.ker) := by
      intro h
      rw [hmap, le_bot_iff] at h
      rw [h, card_bot] at h8
      omega
    refine ⟨Aff, inferInstance, inferInstance, Aff.lin.ker, inferInstance, hNne, h1, h2,
      ⟨Aff.stab 0, (h4 0).2.1, (h4 0).1, (h4 0).2.2⟩, h5, h6, h7, h8, hN, hl2, ?_⟩
    have hle : frattini Aff ⊔ Aff.lin.ker ≤ sInf {M : Subgroup Aff | IsCoatom M ∧ Aff.lin.ker ≤ M} :=
      le_sInf fun M hM => sup_le (frattini_le_coatom hM.1) hM.2
    refine lt_of_le_of_ne hle fun h => hl2 ?_
    rw [frattini_quotient_eq Aff Aff.lin.ker, ← h]

/-! ### Exercise 12 -/

theorem pgroup_extension {G : Type*} [Group G] (p : ℕ) (N : Subgroup G) [N.Normal]
    (hN : IsPGroup p N) (hQ : IsPGroup p (G ⧸ N)) : IsPGroup p G := by
  intro g
  obtain ⟨k, hk⟩ := hQ (g : G ⧸ N)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  obtain ⟨m, hm⟩ := hN ⟨_, hk⟩
  refine ⟨k + m, ?_⟩
  rw [pow_add, pow_mul]
  exact congrArg Subtype.val hm

theorem v4_sq : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide

/-- `x.tech.lift-from-a-quotient.12.solution` -/
theorem ex12 :
    -- (a)
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ (N : Subgroup G) [N.Normal],
      IsPGroup p N → IsPGroup p (G ⧸ N) → IsPGroup p G) ∧
    -- (b), and S3 also for (c)
    (IsCyclic (alternatingGroup (Fin 3)) ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
      (∀ x y : alternatingGroup (Fin 3), x * y = y * x) ∧
      (∀ x y : Perm (Fin 3) ⧸ alternatingGroup (Fin 3), x * y = y * x) ∧
      (¬ ∀ x y : Perm (Fin 3), x * y = y * x) ∧ ¬ IsCyclic (Perm (Fin 3))) ∧
    -- (c): V4
    (∃ N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      (∀ x, x ∈ N ↔ (Multiplicative.toAdd x).2 = 0) ∧
      Nat.card N = 2 ∧ Nat.card (Multiplicative (ZMod 2 × ZMod 2) ⧸ N) = 2 ∧
      IsCyclic N ∧ IsCyclic (Multiplicative (ZMod 2 × ZMod 2) ⧸ N) ∧
      (∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x ≠ 4) ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card card_A3
  have hqc : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← index_eq_card, index_A]
  have hq : IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card hqc
  refine ⟨fun G _ _ p _ N _ => pgroup_extension p N, ⟨ha, card_A3, hq, hqc, ?_, ?_, S3_not_comm,
    fun h => ?_⟩, ?_⟩
  · letI := ha.commGroup
    exact fun x y => mul_comm x y
  · letI := hq.commGroup
    exact fun x y => mul_comm x y
  · letI := h.commGroup
    exact S3_not_comm fun x y => mul_comm x y
  · let f : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
      (AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative
    have hs : Function.Surjective f := fun y =>
      ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd y), rfl⟩
    have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have hV : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have hQ : Nat.card (Multiplicative (ZMod 2 × ZMod 2) ⧸ f.ker) = 2 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv, h2]
    have hN : Nat.card f.ker = 2 := by
      have := f.ker.card_mul_index
      rw [index_eq_card, hQ, hV] at this; omega
    have no4 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x ≠ 4 := by
      intro x h
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (v4_sq x))
      omega
    refine ⟨f.ker, fun _ => Iff.rfl, hN, hQ, isCyclic_of_prime_card hN,
      isCyclic_of_prime_card hQ, no4, fun h => ?_⟩
    obtain ⟨g, hg⟩ := h.exists_generator
    exact no4 g (by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hV])

/-! ### Exercise 13 -/

/-- A finite abelian group has a subgroup of every prime index dividing its order. -/
theorem abelian_prime_index (p : ℕ) (hp : p.Prime) :
    ∀ (n : ℕ) (Q : Type*) [CommGroup Q] [Finite Q], Nat.card Q = n → p ∣ n →
      ∃ X : Subgroup Q, X.index = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ _ hn hd
    have : Nontrivial Q := by
      rw [← Finite.one_lt_card_iff_nontrivial, hn]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (hn ▸ Nat.card_pos) hd)
    obtain ⟨M, hM, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup Q)).resolve_left
      bot_ne_top
    have hq := (quotient_of_normal_coatom M hM).2
    by_cases hqp : M.index = p
    · exact ⟨M, hqp⟩
    have hmul := M.card_mul_index
    rw [hn] at hmul
    have hpM : p ∣ Nat.card M := by
      rcases hp.dvd_mul.mp (hmul ▸ hd) with h | h
      · exact h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm hqp
    have hlt : Nat.card M < n := by
      calc Nat.card M = Nat.card M * 1 := (mul_one _).symm
        _ < Nat.card M * M.index := Nat.mul_lt_mul_of_pos_left hq.one_lt Nat.card_pos
        _ = n := hmul
    obtain ⟨Y, hY⟩ := ih _ hlt M rfl hpM
    set Z := Y.map M.subtype with hZ
    have hZi : Z.index = p * M.index := by
      rw [hZ, index_map_subtype, hY]
    have hZq : Nat.card (Q ⧸ Z) = p * M.index := by rw [← index_eq_card, hZi]
    haveI : Fact M.index.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q ⧸ Z) M.index
      (by rw [hZq]; exact dvd_mul_left _ _)
    have hX : (zpowers x).index = p := by
      have := (zpowers x).card_mul_index
      rw [Nat.card_zpowers, hx, hZq, mul_comm p] at this
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    exact ⟨(zpowers x).comap (QuotientGroup.mk' Z),
      by rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z), hX]⟩

theorem commutator_S4 : commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  apply le_antisymm
  · have := Group.Abelianization.commutator_le_ker (sign : Perm (Fin 4) →* ℤˣ)
    rw [alternatingGroup_eq_sign_ker]; exact this
  · have key : ∃ a b : Perm (Fin 4), (a * b * a⁻¹ * b⁻¹) ^ 3 = 1 ∧ a * b * a⁻¹ * b⁻¹ ≠ 1 := by
      decide
    obtain ⟨a, b, h3, h1⟩ := key
    refine A4_le_of_three _ _ ?_ h3 h1
    have := commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤) (mem_top a) (mem_top b)
    rwa [commutatorElement_def] at this

theorem commutator_A4 :
    commutator (alternatingGroup (Fin 4)) = V.subgroupOf (alternatingGroup (Fin 4)) ∧
    (V.subgroupOf (alternatingGroup (Fin 4))).index = 3 := by
  have hVle : V ≤ alternatingGroup (Fin 4) := by
    intro x hx
    have : ∀ x : Perm (Fin 4), (x = 1 ∨ x = swap 0 1 * swap 2 3 ∨ x = swap 0 2 * swap 1 3 ∨
        x = swap 0 3 * swap 1 2) → sign x = 1 := by decide
    exact mem_alternatingGroup.mpr (this x hx)
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have := (alternatingGroup (Fin 4)).card_mul_index
    rw [index_A, card_S4] at this; omega
  have hi : (V.subgroupOf (alternatingGroup (Fin 4))).index = 3 := by
    have := (V.subgroupOf (alternatingGroup (Fin 4))).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hVle).toEquiv, card_V, hA] at this; omega
  refine ⟨le_antisymm ?_ ?_, hi⟩
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : IsCyclic (alternatingGroup (Fin 4) ⧸ V.subgroupOf (alternatingGroup (Fin 4))) :=
      isCyclic_of_prime_card (p := 3) (by rw [← index_eq_card, hi])
    letI : CommGroup (alternatingGroup (Fin 4) ⧸ V.subgroupOf (alternatingGroup (Fin 4))) :=
      IsCyclic.commGroup
    have := Group.Abelianization.commutator_le_ker
      (QuotientGroup.mk' (V.subgroupOf (alternatingGroup (Fin 4))))
    rwa [QuotientGroup.ker_mk'] at this
  · intro x hx
    have key : ∀ v : Perm (Fin 4), (v = 1 ∨ v = swap 0 1 * swap 2 3 ∨ v = swap 0 2 * swap 1 3 ∨
        v = swap 0 3 * swap 1 2) → ∃ a b : Perm (Fin 4), sign a = 1 ∧ sign b = 1 ∧
          a * b * a⁻¹ * b⁻¹ = v := by decide
    obtain ⟨a, b, ha, hb, h⟩ := key x.1 hx
    have := commutator_mem_commutator (H₁ := ⊤) (H₂ := ⊤)
      (mem_top (⟨a, mem_alternatingGroup.mpr ha⟩ : alternatingGroup (Fin 4)))
      (mem_top (⟨b, mem_alternatingGroup.mpr hb⟩ : alternatingGroup (Fin 4)))
    have e : x = ⁅(⟨a, mem_alternatingGroup.mpr ha⟩ : alternatingGroup (Fin 4)),
        ⟨b, mem_alternatingGroup.mpr hb⟩⁆ := Subtype.ext h.symm
    rw [e]; exact this

/-- `x.tech.lift-from-a-quotient.13.solution` -/
theorem ex13 :
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G],
      (∃ X : Subgroup G, X.Normal ∧ X.index.Prime) ∧
      commutator G < ⊤ ∧
      ∀ p : ℕ, p.Prime → p ∣ (commutator G).index →
        ∃ X : Subgroup G, commutator G ≤ X ∧ X.Normal ∧ X.index = p) ∧
    (commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) ∧
      (alternatingGroup (Fin 4)).index = 2 ∧
      commutator (alternatingGroup (Fin 4)) = V.subgroupOf (alternatingGroup (Fin 4)) ∧
      (V.subgroupOf (alternatingGroup (Fin 4))).index = 3) ∧
    (IsSimpleGroup (alternatingGroup (Fin 5)) ∧ ¬ (Nat.card (alternatingGroup (Fin 5))).Prime ∧
      ¬ ∃ X : Subgroup (alternatingGroup (Fin 5)), X.Normal ∧ X.index.Prime) := by
  refine ⟨?_, ⟨commutator_S4, index_A 4, commutator_A4⟩, ?_⟩
  · intro G _ _ _ _
    have hlt : commutator G < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
    have every : ∀ p : ℕ, p.Prime → p ∣ (commutator G).index →
        ∃ X : Subgroup G, commutator G ≤ X ∧ X.Normal ∧ X.index = p := by
      intro p hp hd
      have hd' : p ∣ Nat.card (Group.Abelianization G) := hd
      obtain ⟨Y, hY⟩ := abelian_prime_index p hp _ (Group.Abelianization G) rfl hd'
      have hs : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
        QuotientGroup.mk_surjective
      refine ⟨Y.comap Group.Abelianization.of, ?_, inferInstance, by
        rw [index_comap_of_surjective _ hs, hY]⟩
      rw [← Group.Abelianization.ker_of G]
      exact MonoidHom.ker_le_comap _ _
    have h1 : (commutator G).index ≠ 1 := fun h => hlt.ne (index_eq_one.mp h)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨X, -, hX, hi⟩ := every p hp hd
    exact ⟨⟨X, hX, hi ▸ hp⟩, hlt, every⟩
  · have hs : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    have h5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      have := (alternatingGroup (Fin 5)).card_mul_index
      rw [index_A, Nat.card_eq_fintype_card (α := Perm (Fin 5)),
        show Fintype.card (Perm (Fin 5)) = 120 from by rw [Fintype.card_perm]; rfl] at this
      omega
    refine ⟨hs, by rw [h5]; norm_num, ?_⟩
    rintro ⟨X, hX, hp⟩
    haveI := hs
    rcases hX.eq_bot_or_eq_top with rfl | rfl
    · rw [index_bot, h5] at hp; norm_num at hp
    · rw [index_top] at hp; exact Nat.not_prime_one hp

end Arche.Lessons.Sol.L8.B76
