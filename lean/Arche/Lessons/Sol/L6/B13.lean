import Mathlib

/-!
Witnesses for false claims about nilpotent groups (batch B13).
-/

namespace Arche.Lessons.Sol.L6.B13

open scoped commutatorElement

/-! ### Shared facts -/

instance : DecidablePred (· ∈ alternatingGroup (Fin 3)) :=
  fun _ => decidable_of_iff _ Equiv.Perm.mem_alternatingGroup.symm

theorem s3_not_nilpotent : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  have hz : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    rw [Subgroup.mem_bot]
    revert hx
    revert x
    decide
  exact Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) hz

theorem s3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem dih_lcs (m : ℕ) (n : ℕ) :
    (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1)
      = Subgroup.zpowers (DihedralGroup.r ((2 : ZMod m) ^ (n + 1))) := by
  have hz : ∀ (c : ZMod m) (g : DihedralGroup m),
      g ∈ Subgroup.zpowers (DihedralGroup.r c) ↔ ∃ k : ℤ, g = DihedralGroup.r (c * (k : ZMod m)) := by
    intro c g
    rw [Subgroup.mem_zpowers_iff]
    simp only [DihedralGroup.r_zpow, eq_comm]
  have gen : ∀ (K : Subgroup (DihedralGroup m)) (c : ZMod m), DihedralGroup.r c ∈ K →
      DihedralGroup.r (2 * c) ∈ ⁅K, (⊤ : Subgroup (DihedralGroup m))⁆ := by
    intro K c hc
    have h : ⁅DihedralGroup.r c, DihedralGroup.sr (0 : ZMod m)⁆ = DihedralGroup.r (2 * c) := by
      simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    rw [← h]
    exact Subgroup.commutator_mem_commutator hc (Subgroup.mem_top _)
  induction n with
  | zero =>
    apply le_antisymm
    · change ⁅(⊤ : Subgroup (DihedralGroup m)), ⊤⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [hz]
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
          DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
          DihedralGroup.r_mul_r, DihedralGroup.r.injEq]
      · exact ⟨0, by push_cast; ring⟩
      · obtain ⟨k, hk⟩ := ZMod.intCast_surjective a
        exact ⟨k, by rw [hk]; ring⟩
      · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-b)
        exact ⟨k, by rw [hk]; ring⟩
      · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (b - a)
        exact ⟨k, by rw [hk]; ring⟩
    · rw [Subgroup.zpowers_le]
      have := gen ⊤ 1 (Subgroup.mem_top _)
      simp only [mul_one] at this
      change _ ∈ ⁅(⊤ : Subgroup (DihedralGroup m)), ⊤⁆
      simpa only [zero_add, pow_one] using this
  | succ n ih =>
    change ⁅(⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1), ⊤⁆ = _
    rw [ih]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a ha b _
      rw [hz] at ha ⊢
      obtain ⟨k, rfl⟩ := ha
      rcases b with b | b <;>
        simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
          DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
          DihedralGroup.r_mul_r, DihedralGroup.r.injEq]
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨k, by ring⟩
    · rw [Subgroup.zpowers_le, pow_succ' (2 : ZMod m) (n + 1)]
      exact gen _ _ (Subgroup.mem_zpowers _)

/-! ### A4 -/

/-- grp.nilpotent.false-proper-subgroups-nilpotent-means-nilpotent-or-prime-order.witness -/
theorem a4_witness :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.card (alternatingGroup (Fin 4)) = p * q) ∧
    ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), H ≠ ⊤ →
      (∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k) ∧ Group.IsNilpotent H) ∧
    (∀ P : Sylow 2 (alternatingGroup (Fin 4)), (P : Subgroup (alternatingGroup (Fin 4))).Normal ∧
      Nat.card P = 4 ∧ ∀ x : P, x ^ 2 = 1) ∧
    (∀ P : Sylow 3 (alternatingGroup (Fin 4)), Nat.card P = 3 ∧ IsCyclic P) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], ¬ Group.IsNilpotent G →
        (∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H) →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.card G = p * q) := by
  have hc : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hpq : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.card (alternatingGroup (Fin 4)) = p * q := by
    rintro ⟨p, q, hp, hq, h⟩
    rw [hc] at h
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hp6 : p ≤ 6 := by nlinarith
    have hq6 : q ≤ 6 := by nlinarith
    interval_cases p <;> interval_cases q <;> first
      | omega
      | (revert hp hq; decide)
  have hz : Subgroup.center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    rw [Subgroup.mem_bot]
    revert hx
    revert x
    decide
  have hnn : ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
    intro h
    exact Group.IsNilpotent.center_ne_bot (alternatingGroup (Fin 4)) hz
  have no6 : ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6 := by
    intro H h6
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [h6, hc] at this
      omega
    have hsq : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ∈ H := by
      intro x hx
      have : x = (x ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hx, one_mul]
      rw [this]
      exact Subgroup.sq_mem_of_index_two hi _
    classical
    have hsub : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1)
        ⊆ Finset.univ.filter (fun x => x ∈ H) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hsq x hx
    have h9 : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1).card = 9 := by
      decide
    have hH : (Finset.univ.filter (fun x => x ∈ H)).card = 6 := by
      rw [← h6, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := Finset.card_le_card hsub
    omega
  have prop : ∀ H : Subgroup (alternatingGroup (Fin 4)), H ≠ ⊤ →
      (∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k) ∧ Group.IsNilpotent H := by
    intro H hH
    have hd : Nat.card H ∣ 12 := hc ▸ H.card_subgroup_dvd_card
    have h12 : Nat.card H ≠ 12 := fun h => hH (Subgroup.eq_top_of_card_eq H (h.trans hc.symm))
    have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    have key : ∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k := by
      have h6 := no6 H
      have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 := by
        generalize Nat.card H = n at *
        interval_cases n <;> omega
      rcases this with h | h | h | h
      · exact ⟨2, 0, Nat.prime_two, by simp [h]⟩
      · exact ⟨2, 1, Nat.prime_two, by simp [h]⟩
      · exact ⟨3, 1, Nat.prime_three, by simp [h]⟩
      · exact ⟨2, 2, Nat.prime_two, by simp [h]⟩
    refine ⟨key, ?_⟩
    obtain ⟨p, k, hp, hk⟩ := key
    have : Fact p.Prime := ⟨hp⟩
    exact (IsPGroup.of_card hk).isNilpotent
  refine ⟨hc, hpq, hnn, prop, ?_, ?_, ?_⟩
  · intro P
    have h4 : Nat.card P = 4 := by
      rw [P.card_eq_multiplicity, hc]
      have : (12 : ℕ).factorization 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
        simp
      rw [this]; norm_num
    have hsq : ∀ x : P, x ^ 2 = 1 := by
      intro x
      have hx4 : (x : alternatingGroup (Fin 4)) ^ 4 = 1 := by
        have : x ^ 4 = 1 := by
          have e : x ^ Nat.card P = 1 := pow_card_eq_one'
          rwa [h4] at e
        simpa using congrArg Subtype.val this
      have : ∀ y : alternatingGroup (Fin 4), y ^ 4 = 1 → y ^ 2 = 1 := by decide
      exact Subtype.ext (by simpa using this _ hx4)
    refine ⟨?_, h4, hsq⟩
    classical
    let S := Finset.univ.filter fun y : alternatingGroup (Fin 4) => y ^ 2 = 1
    have hS : S.card = 4 := by decide
    have hPS : Finset.univ.filter (fun y => y ∈ (P : Subgroup (alternatingGroup (Fin 4)))) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa using congrArg Subtype.val (hsq ⟨y, hy⟩)
      · rw [hS]
        exact le_of_eq (h4.symm.trans (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)))
    refine ⟨fun y hy g => ?_⟩
    have mem : ∀ z, z ∈ (P : Subgroup (alternatingGroup (Fin 4))) ↔ z ^ 2 = 1 := by
      intro z
      have := Finset.ext_iff.mp hPS z
      simpa [S] using this
    rw [mem] at hy ⊢
    rw [conj_pow, hy, mul_one, mul_inv_cancel]
  · intro P
    have h3 : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, hc]
      have : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 3 ^ 1 * 4 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization_pow Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
        simp
      rw [this]; norm_num
    exact ⟨h3, isCyclic_of_prime_card h3⟩
  · intro h
    exact hpq (h (alternatingGroup (Fin 4)) hnn fun H hH => (prop H hH).2)

/-! ### S3 and proper subgroups and quotients -/

/-- grp.nilpotent.false-proper-subgroups-nilpotent.witness -/
theorem s3_sections_witness :
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ →
      (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3) ∧ IsCyclic H ∧ Group.IsNilpotent H) ∧
    (∀ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal →
      N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
    Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 ∧
    (∀ (N : Subgroup (Equiv.Perm (Fin 3))) [N.Normal], N ≠ ⊥ →
      Group.IsNilpotent (Equiv.Perm (Fin 3) ⧸ N) ∧
      ∀ a b : Equiv.Perm (Fin 3) ⧸ N, a * b = b * a) ∧
    Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
    ¬ (∀ (G : Type) [Group G], (∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H) →
        (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsNilpotent (G ⧸ N)) →
        Group.IsNilpotent G) := by
  have prop : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ →
      (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3) ∧ IsCyclic H ∧ Group.IsNilpotent H := by
    intro H hH
    have hd : Nat.card H ∣ 6 := s3_card ▸ H.card_subgroup_dvd_card
    have h6 : Nat.card H ≠ 6 := fun h => hH (Subgroup.eq_top_of_card_eq H (h.trans s3_card.symm))
    have hle : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have key : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
      generalize Nat.card H = n at *
      interval_cases n <;> omega
    have hcyc : IsCyclic H := by
      rcases key with h | h | h
      · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1
        infer_instance
      · exact isCyclic_of_prime_card h
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isCyclic_of_prime_card h
    refine ⟨key, hcyc, ?_⟩
    let : CommGroup H := IsCyclic.commGroup
    infer_instance
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have normals : ∀ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal →
      N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
    intro N hN
    by_cases htop : N = ⊤
    · exact Or.inr (Or.inr htop)
    rcases (prop N htop).1 with h | h | h
    · exact Or.inl (Subgroup.eq_bot_of_card_eq N h)
    · exfalso
      obtain ⟨x, hx1, hx⟩ : ∃ x : N, x ≠ 1 ∧ ∀ y : N, y = 1 ∨ y = x := by
        obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.mp h
        have hm : ∀ z : N, z = x ∨ z = y := fun z => by
          have : z ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ z
          simpa using this
        rcases hm 1 with h1 | h1
        · exact ⟨y, fun e => hxy (h1.symm.trans e.symm), fun z => h1 ▸ hm z⟩
        · exact ⟨x, fun e => hxy (e.trans h1), fun z => h1 ▸ (hm z).symm⟩
      have hcen : (x : Equiv.Perm (Fin 3)) ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hc := hN.conj_mem x x.2 g
        rcases hx ⟨_, hc⟩ with e | e
        · exfalso
          have e' : g * x * g⁻¹ = 1 := by simpa using congrArg Subtype.val e
          exact hx1 (Subtype.ext (conj_eq_one_iff.mp e'))
        · have e' : g * x * g⁻¹ = x := by simpa using congrArg Subtype.val e
          exact mul_inv_eq_iff_eq_mul.mp e'
      have : ∀ z : Equiv.Perm (Fin 3), (∀ g, g * z = z * g) → z = 1 := by decide
      exact hx1 (Subtype.ext (this _ (Subgroup.mem_center_iff.mp hcen)))
    · refine Or.inr (Or.inl ?_)
      have h3 : ∀ z : Equiv.Perm (Fin 3), z ^ 3 = 1 → z ∈ alternatingGroup (Fin 3) := by decide
      apply Subgroup.eq_of_le_of_card_ge
      · intro z hz
        apply h3
        have : (⟨z, hz⟩ : N) ^ 3 = 1 := by
          have e : (⟨z, hz⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
          rwa [h] at e
        simpa using congrArg Subtype.val this
      · omega
  have hq : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (alternatingGroup (Fin 3))
    rw [s3_card, hA] at this
    omega
  have quo : ∀ (N : Subgroup (Equiv.Perm (Fin 3))) [N.Normal], N ≠ ⊥ →
      Group.IsNilpotent (Equiv.Perm (Fin 3) ⧸ N) ∧
      ∀ a b : Equiv.Perm (Fin 3) ⧸ N, a * b = b * a := by
    intro N _ hN
    have hle : alternatingGroup (Fin 3) ≤ N := by
      rcases normals N inferInstance with h | h | h
      · exact absurd h hN
      · exact h ▸ le_rfl
      · exact h ▸ le_top
    have comm : ∀ a b : Equiv.Perm (Fin 3) ⧸ N, a * b = b * a := by
      intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
          have : ∀ a b : Equiv.Perm (Fin 3),
              (a * b)⁻¹ * (b * a) ∈ alternatingGroup (Fin 3) := by decide
          exact hle (this a b)
    refine ⟨?_, comm⟩
    let : CommGroup (Equiv.Perm (Fin 3) ⧸ N) := { mul_comm := comm }
    infer_instance
  have hz : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    rw [Subgroup.mem_bot]
    revert hx
    revert x
    decide
  refine ⟨prop, normals, hq, quo, hz, s3_not_nilpotent, fun h => ?_⟩
  exact s3_not_nilpotent (h (Equiv.Perm (Fin 3)) (fun H hH => (prop H hH).2.2)
    (fun N _ hN => (quo N hN).1))

/-! ### The infinite dihedral group -/

/-- grp.nilpotent.false-residually-nilpotent-is-nilpotent.witness -/
theorem dinf_witness :
    orderOf (DihedralGroup.r 1 : DihedralGroup 0) = 0 ∧
    (DihedralGroup.sr 0 : DihedralGroup 0) ^ 2 = 1 ∧
    (DihedralGroup.sr 0 : DihedralGroup 0) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹
      = (DihedralGroup.r 1)⁻¹ ∧
    Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 0), DihedralGroup.sr 0} = ⊤ ∧
    (∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (n + 1)
        = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 0) ^ (2 ^ (n + 1)))) ∧
    (∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n ≠ ⊥) ∧
    (⨅ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n) = ⊥ ∧
    ¬ Group.IsNilpotent (DihedralGroup 0) ∧
    ¬ (∀ (G : Type) [Group G], (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ →
        Group.IsNilpotent G) := by
  have hser : ∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (n + 1)
      = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 0) ^ (2 ^ (n + 1))) := by
    intro n
    rw [dih_lcs, DihedralGroup.r_one_pow]
    norm_num
  have hne : ∀ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n ≠ ⊥ := by
    intro n hn
    have h1 : (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (n + 1) = ⊥ :=
      le_bot_iff.mp (hn ▸ Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ n))
    rw [hser, Subgroup.zpowers_eq_bot, ← orderOf_dvd_iff_pow_eq_one, DihedralGroup.orderOf_r_one,
      zero_dvd_iff] at h1
    exact absurd h1 (by positivity)
  have hinf : (⨅ n : ℕ, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    have key : ∀ n : ℕ, ∃ k : ℤ, g = DihedralGroup.r ((2 : ZMod 0) ^ (n + 1) * (show ZMod 0 from k)) := by
      intro n
      have := hg (n + 1)
      rw [dih_lcs, Subgroup.mem_zpowers_iff] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by rw [← hk, DihedralGroup.r_zpow]; rfl⟩
    obtain ⟨k, hk⟩ := key 0
    rw [Subgroup.mem_bot, hk, DihedralGroup.one_def]
    congr 1
    set a : ℤ := 2 ^ (0 + 1) * k with ha
    change (a : ℤ) = (0 : ℤ)
    by_contra h0
    obtain ⟨j, hj⟩ := key a.natAbs
    rw [hk] at hj
    have hj' : a = 2 ^ (a.natAbs + 1) * j := DihedralGroup.r.inj hj
    have hd : (2 : ℤ) ^ (a.natAbs + 1) ∣ a := ⟨j, hj'⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow] at h2
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h2
    have h4 : a.natAbs + 1 < 2 ^ (a.natAbs + 1) := Nat.lt_two_pow_self
    change 2 ^ (a.natAbs + 1) ≤ a.natAbs at h3
    omega
  have hnn : ¬ Group.IsNilpotent (DihedralGroup 0) := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp h
    exact hne n hn
  refine ⟨DihedralGroup.orderOf_r_one, ?_, ?_, ?_, hser, hne, hinf, hnn,
    fun h => hnn (h (DihedralGroup 0) hinf)⟩
  · rw [sq, DihedralGroup.sr_mul_self]
  · rw [DihedralGroup.inv_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1
  · rw [eq_top_iff]
    intro g _
    have hr : ∀ i : ZMod 0, DihedralGroup.r i ∈
        Subgroup.closure {(DihedralGroup.r 1 : DihedralGroup 0), DihedralGroup.sr 0} := by
      intro i
      have : (DihedralGroup.r 1 : DihedralGroup 0) ^ (show ℤ from i) = DihedralGroup.r i := by
        rw [DihedralGroup.r_one_zpow]; rfl
      rw [← this]
      exact zpow_mem (Subgroup.subset_closure (by simp)) _
    rcases g with i | i
    · exact hr i
    · have : (DihedralGroup.sr i : DihedralGroup 0) = DihedralGroup.sr 0 * DihedralGroup.r i := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [this]
      exact mul_mem (Subgroup.subset_closure (by simp)) (hr i)

/-! ### C3 × S3 -/

/-- grp.nilpotent.false-schmidt-shape-implies-minimal-non-nilpotent.witness -/
theorem c3s3_witness :
    let G := Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)
    let Q : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 3))).prod (alternatingGroup (Fin 3))
    let P : Subgroup G := Subgroup.zpowers ((1 : Multiplicative (ZMod 3)), Equiv.swap (0 : Fin 3) 1)
    let H : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 3))).prod
      (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    let B : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 3))).prod (alternatingGroup (Fin 3))
    Nat.card G = 2 * 3 ^ 2 ∧ Nat.card Q = 9 ∧ Q.index = 2 ∧ Q.Normal ∧
    Nat.card P = 2 ∧ IsCyclic P ∧ (∀ K < P, K = ⊥) ∧
    (∀ S : Sylow 2 G, Nat.card S = 2 ∧ IsCyclic S ∧
      ∀ K < (S : Subgroup G), K ≤ Subgroup.center G) ∧
    ¬ P.Normal ∧ ¬ Group.IsNilpotent G ∧
    H ≠ ⊤ ∧ Nat.card H = 6 ∧ ¬ Group.IsNilpotent H ∧
    B.Normal ∧ P ⊔ B = H ∧
    (∃ x ∈ P, ∃ y ∈ B, x * y ≠ y * x) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p q a b : ℕ), p.Prime → q.Prime → p ≠ q →
        Nat.card G = p ^ a * q ^ b → ¬ Group.IsNilpotent G →
        (∃ Q : Sylow q G, (Q : Subgroup G).Normal) →
        (∀ P : Sylow p G, IsCyclic P ∧ ∀ K < (P : Subgroup G), K ≤ Subgroup.center G) →
        ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H) := by
  intro G Q P H B
  have hG : Nat.card G = 2 * 3 ^ 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hQ : Nat.card Q = 9 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top, hA, hC]
  have hQi : Q.index = 2 := by
    have := Q.card_mul_index
    rw [hQ, hG] at this
    omega
  have hQn : Q.Normal := Subgroup.normal_of_index_eq_two hQi
  set t : G := ((1 : Multiplicative (ZMod 3)), Equiv.swap (0 : Fin 3) 1) with ht
  have hot : orderOf t = 2 := by
    apply orderOf_eq_prime
    · exact Prod.ext (one_pow 2) (show (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 by decide)
    · intro e
      have := congrArg Prod.snd e
      exact absurd this (show Equiv.swap (0 : Fin 3) 1 ≠ 1 by decide)
  have hP : Nat.card P = 2 := by rw [Nat.card_zpowers, hot]
  have small : ∀ S : Subgroup G, Nat.card S = 2 → ∀ K < S, K = ⊥ := by
    intro S hS K hK
    have hd : Nat.card K ∣ 2 := hS ▸ Subgroup.card_dvd_of_le hK.le
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact Subgroup.eq_bot_of_card_eq K h
    · exact absurd (Subgroup.eq_of_le_of_card_ge hK.le (by omega)) hK.ne
  have syl : ∀ S : Sylow 2 G, Nat.card S = 2 ∧ IsCyclic S ∧
      ∀ K < (S : Subgroup G), K ≤ Subgroup.center G := by
    intro S
    have h2 : Nat.card S = 2 := by
      rw [S.card_eq_multiplicity, hG]
      have : (2 * 3 ^ 2 : ℕ).factorization 2 = 1 := by
        rw [Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3 ^ 2)]
        simp
      rw [this]; norm_num
    refine ⟨h2, isCyclic_of_prime_card h2, fun K hK => ?_⟩
    rw [small _ h2 K hK]
    exact bot_le
  have hconj : ((1 : Multiplicative (ZMod 3)), finRotate 3) * t *
      ((1 : Multiplicative (ZMod 3)), finRotate 3)⁻¹ ∉ P := by
    intro h
    have htm : t ∈ P := Subgroup.mem_zpowers t
    have : ∀ z ∈ P, z = 1 ∨ z = t := by
      intro z hz
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      rw [← zpow_mod_orderOf, hot]
      rcases Int.emod_two_eq_zero_or_one k with e | e
      · left; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_zero]
      · right; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_one]
    rcases this _ h with e | e
    · have := congrArg Prod.snd e
      exact absurd this (show finRotate 3 * Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹ ≠ 1 by decide)
    · have := congrArg Prod.snd e
      exact absurd this (show finRotate 3 * Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹
        ≠ Equiv.swap (0 : Fin 3) 1 by decide)
  have hPn : ¬ P.Normal := fun hn => hconj (hn.conj_mem t (Subgroup.mem_zpowers t) _)
  have hGn : ¬ Group.IsNilpotent G := by
    intro h
    exact s3_not_nilpotent (Group.nilpotent_of_surjective
      (MonoidHom.snd (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))) Prod.snd_surjective)
  have hH6 : Nat.card H = 6 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top,
      Subgroup.card_bot, s3_card]
  have hHt : H ≠ ⊤ := by
    intro e
    rw [e, Subgroup.card_top, hG] at hH6
    omega
  have hHn : ¬ Group.IsNilpotent H := by
    intro h
    let φ : H →* Equiv.Perm (Fin 3) := (MonoidHom.snd _ _).comp H.subtype
    have : Function.Surjective φ := fun s =>
      ⟨⟨(1, s), ⟨one_mem _, Subgroup.mem_top _⟩⟩, rfl⟩
    exact s3_not_nilpotent (Group.nilpotent_of_surjective φ this)
  have hBn : B.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨h1, h2⟩ := Subgroup.mem_prod.mp hn
    refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
    · rw [Subgroup.mem_bot] at h1 ⊢
      change g.1 * n.1 * g.1⁻¹ = 1
      rw [h1, mul_one, mul_inv_cancel]
    · exact (inferInstance : (alternatingGroup (Fin 3)).Normal).conj_mem _ h2 g.2
  have hPB : P ⊔ B = H := by
    apply le_antisymm
    · refine sup_le ?_ (Subgroup.prod_mono le_rfl le_top)
      rw [Subgroup.zpowers_le]
      exact ⟨one_mem _, Subgroup.mem_top _⟩
    · rintro ⟨c, s⟩ hx
      obtain ⟨hc, -⟩ := Subgroup.mem_prod.mp hx
      rw [Subgroup.mem_bot] at hc
      change c = 1 at hc
      subst hc
      have : ∀ s : Equiv.Perm (Fin 3), s ∈ alternatingGroup (Fin 3) ∨
          s * Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := by decide
      have mB : ∀ u ∈ alternatingGroup (Fin 3), ((1 : Multiplicative (ZMod 3)), u) ∈ P ⊔ B :=
        fun u hu => Subgroup.mem_sup_right ⟨one_mem _, hu⟩
      rcases this s with h | h
      · exact mB s h
      · have e : ((1 : Multiplicative (ZMod 3)), s)
            = ((1 : Multiplicative (ZMod 3)), s * Equiv.swap (0 : Fin 3) 1) * t := by
          refine Prod.ext (one_mul (1 : Multiplicative (ZMod 3))).symm ?_
          change s = s * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1
          rw [mul_assoc, Equiv.swap_mul_self, mul_one]
        rw [e]
        exact mul_mem (mB _ h) (Subgroup.mem_sup_left (Subgroup.mem_zpowers t))
  have hcomm : ∃ x ∈ P, ∃ y ∈ B, x * y ≠ y * x := by
    refine ⟨t, Subgroup.mem_zpowers t, (1, finRotate 3),
      ⟨one_mem _, show finRotate 3 ∈ alternatingGroup (Fin 3) by decide⟩, fun e => ?_⟩
    have := congrArg Prod.snd e
    exact absurd this (show Equiv.swap (0 : Fin 3) 1 * finRotate 3
      ≠ finRotate 3 * Equiv.swap (0 : Fin 3) 1 by decide)
  refine ⟨hG, hQ, hQi, hQn, hP, isCyclic_of_prime_card hP, small P hP, syl, hPn, hGn, hHt, hH6,
    hHn, hBn, hPB, hcomm, fun h => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 2 ^ 1 * 3 ^ 2 := by rw [hG, pow_one]
  have hQ3 : IsPGroup 3 Q := IsPGroup.of_card (n := 2) (by rw [hQ]; norm_num)
  have hnd : ¬ 3 ∣ Q.index := by rw [hQi]; norm_num
  exact hHn (h G 2 3 1 2 Nat.prime_two Nat.prime_three (by norm_num) hG' hGn
    ⟨hQ3.toSylow hnd, hQn⟩ (fun S => ⟨(syl S).2.1, (syl S).2.2⟩) H hHt)

/-! ### Commutators of terms of the lower central series -/

/-- grp.nilpotent.false-series-commutator-equality.witness -/
theorem series_commutator_witness :
    (∀ n : ℕ, (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1)
      = alternatingGroup (Fin 3)) ∧
    alternatingGroup (Fin 3) ≠ ⊤ ∧
    ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1,
      (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1⁆ = ⊥ ∧
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 ≠ ⊥ ∧
    Nat.card (DihedralGroup 16) = 32 ∧
    Group.IsNilpotent (DihedralGroup 16) ∧
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1
      = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 16) ^ 2) ∧
    IsCyclic ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1) ∧
    ⁅(⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1,
      (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1⁆ = ⊥ ∧
    (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3
      = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 16) ^ 8) ∧
    Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3) = 2 ∧
    (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ ∧
    ¬ (∀ (G : Type) [Group G] (i j : ℕ), 1 ≤ i → 1 ≤ j →
        ⁅(⊤ : Subgroup G).lowerCentralSeries (i - 1), (⊤ : Subgroup G).lowerCentralSeries (j - 1)⁆
          = (⊤ : Subgroup G).lowerCentralSeries (i + j - 1)) := by
  have base : (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1
      = alternatingGroup (Fin 3) := by
    change ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), ⊤⁆ = _
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a _ b _
      have : ∀ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ ∈ alternatingGroup (Fin 3) := by decide
      exact this a b
    · intro x hx
      have : ∀ x ∈ alternatingGroup (Fin 3), ∃ a b : Equiv.Perm (Fin 3),
          a * b * a⁻¹ * b⁻¹ = x := by decide
      obtain ⟨a, b, rfl⟩ := this x hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hA : ∀ n : ℕ, (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1)
      = alternatingGroup (Fin 3) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      change ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1), ⊤⁆ = _
      rw [ih]
      apply le_antisymm
      · rw [Subgroup.commutator_le]
        intro a _ b _
        have : ∀ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ ∈ alternatingGroup (Fin 3) := by
          decide
        exact this a b
      · intro x hx
        have : ∀ x ∈ alternatingGroup (Fin 3), ∃ a ∈ alternatingGroup (Fin 3),
            ∃ b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ = x := by decide
        obtain ⟨a, ha, b, rfl⟩ := this x hx
        exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
  have hAne : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro e
    have : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := e ▸ Subgroup.mem_top _
    exact absurd this (by decide)
  have hAA : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1,
      (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1⁆ = ⊥ := by
    rw [hA 0, eq_bot_iff, Subgroup.commutator_le]
    intro a ha b hb
    have : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3),
        a * b * a⁻¹ * b⁻¹ = 1 := by decide
    exact this a ha b hb
  have h3 : (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 ≠ ⊥ := by
    rw [hA 2]
    intro e
    have : finRotate 3 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
      e ▸ (show finRotate 3 ∈ alternatingGroup (Fin 3) by decide)
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)
  have d1 : (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1
      = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 16) ^ 2) := by
    rw [dih_lcs 16 0, DihedralGroup.r_one_pow]; rfl
  have d3 : (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3
      = Subgroup.zpowers ((DihedralGroup.r 1 : DihedralGroup 16) ^ 8) := by
    rw [dih_lcs 16 2, DihedralGroup.r_one_pow]; rfl
  have dnil : Group.IsNilpotent (DihedralGroup 16) := by
    refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨5, ?_⟩
    rw [dih_lcs 16 4, Subgroup.zpowers_eq_bot]
    rfl
  have dcyc : IsCyclic ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1) := by
    rw [d1]; infer_instance
  have dAA : ⁅(⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1,
      (⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 1⁆ = ⊥ := by
    rw [d1, eq_bot_iff, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact ((Commute.refl _).zpow_zpow k l).eq
  have dc : Nat.card ((⊤ : Subgroup (DihedralGroup 16)).lowerCentralSeries 3) = 2 := by
    rw [d3, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have d8 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ := by
    rw [dih_lcs 8 2, Subgroup.zpowers_eq_bot]
    rfl
  refine ⟨hA, hAne, hAA, h3, by rw [DihedralGroup.nat_card], dnil, d1, dcyc, dAA, d3, dc, d8,
    fun h => ?_⟩
  have := h (Equiv.Perm (Fin 3)) 2 2 (by norm_num) (by norm_num)
  change ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1,
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 1⁆
      = (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 at this
  rw [hAA] at this
  exact h3 this.symm

/-! ### Automorphisms preserving a chain -/

abbrev C := Multiplicative (ZMod 2)

/-- grp.nilpotent.false-series-preserving-is-nilpotent.witness -/
theorem chain_preserving_witness :
    (∀ e : MulAut (C × C), (⊤ : Subgroup (C × C)).map e.toMonoidHom = ⊤ ∧
      (⊥ : Subgroup (C × C)).map e.toMonoidHom = ⊥) ∧
    Nonempty (MulAut (C × C) ≃* Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (MulAut (C × C)) ∧
    (∃ B : Subgroup (MulAut (C × C × C)),
      (∀ e, e ∈ B ↔ (Subgroup.zpowers ((Multiplicative.ofAdd 1, 1) : C × C × C)).map e.toMonoidHom
        = Subgroup.zpowers ((Multiplicative.ofAdd 1, 1) : C × C × C)) ∧
      Nat.card B = 24 ∧ ¬ Group.IsNilpotent B ∧
      (∃ ρ : B →* MulAut (C × C), Function.Surjective ρ ∧
        ∀ (e : B) (x : C × C × C), ρ e x.2 = ((e : MulAut (C × C × C)) x).2)) ∧
    ¬ (∀ (G : Type) [Group G] (chain : Set (Subgroup G)), IsChain (· ≤ ·) chain →
        ⊤ ∈ chain → ⊥ ∈ chain → ∀ B : Subgroup (MulAut G),
        (∀ e, e ∈ B ↔ ∀ H ∈ chain, H.map e.toMonoidHom = H) → Group.IsNilpotent B) := by
  have part1 : ∀ e : MulAut (C × C), (⊤ : Subgroup (C × C)).map e.toMonoidHom = ⊤ ∧
      (⊥ : Subgroup (C × C)).map e.toMonoidHom = ⊥ := by
    intro e
    refine ⟨Subgroup.map_top_of_surjective _ e.surjective, Subgroup.map_bot _⟩
  -- Aut (C × C) is S3
  have iso : Nonempty (MulAut (C × C) ≃* Equiv.Perm (Fin 3)) := by
    let T := {x : C × C // x ≠ 1}
    let φ : MulAut (C × C) →* Equiv.Perm T :=
      { toFun := fun e => e.toEquiv.subtypeEquiv (fun x => by
          change x ≠ 1 ↔ e x ≠ 1
          rw [Ne, Ne, EmbeddingLike.map_eq_one_iff])
        map_one' := by ext x <;> rfl
        map_mul' := fun a b => by ext x <;> rfl }
    have inj : Function.Injective φ := by
      intro a b h
      apply MulEquiv.ext
      intro x
      by_cases hx : x = 1
      · subst hx; rw [map_one, map_one]
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
    have surj : Function.Surjective φ := by
      intro σ
      let f : Equiv.Perm T → C × C → C × C := fun s x => if h : x = 1 then 1 else (s ⟨x, h⟩).1
      have hm : ∀ s : Equiv.Perm T, ∀ a b, f s (a * b) = f s a * f s b := by decide
      have hi : ∀ s : Equiv.Perm T, ∀ a, f s.symm (f s a) = a := by decide
      have hi' : ∀ s : Equiv.Perm T, ∀ a, f s (f s.symm a) = a := by decide
      refine ⟨{ toFun := f σ, invFun := f σ.symm, left_inv := hi σ, right_inv := hi' σ,
                map_mul' := hm σ }, ?_⟩
      apply Equiv.ext
      intro x
      apply Subtype.ext
      change f σ x.1 = (σ x).1
      simp only [f, dif_neg x.2]
      rfl
    have hT : Fintype.card T = 3 := by decide
    exact ⟨(MulEquiv.ofBijective φ ⟨inj, surj⟩).trans
      (Fintype.equivFinOfCardEq hT).permCongrHom⟩
  have hnn : ¬ Group.IsNilpotent (MulAut (C × C)) := by
    intro h
    obtain ⟨i⟩ := iso
    exact s3_not_nilpotent (Group.nilpotent_of_surjective i.toMonoidHom i.surjective)
  set g : C := Multiplicative.ofAdd 1 with hg
  set z : C × C × C := (g, 1) with hz
  have hC : ∀ c : C, c = 1 ∨ c = g := by
    rw [hg]; decide
  have hg1 : g ≠ 1 := by rw [hg]; decide
  have hz2 : ∀ y ∈ Subgroup.zpowers z, y = 1 ∨ y = z := by
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hoz : orderOf z = 2 := by
      apply orderOf_eq_prime
      · rw [hz, hg]; decide
      · rw [hz, hg]; decide
    rw [← zpow_mod_orderOf, hoz]
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · left; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_zero]
    · right; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_one]
  have memB : ∀ e : MulAut (C × C × C), e z = z ↔
      (Subgroup.zpowers z).map e.toMonoidHom = Subgroup.zpowers z := by
    intro e
    rw [MonoidHom.map_zpowers]
    constructor
    · intro h; change Subgroup.zpowers (e z) = _; rw [h]
    · intro h
      have : e z ∈ Subgroup.zpowers z := h ▸ Subgroup.mem_zpowers _
      rcases hz2 _ this with h1 | h1
      · rw [EmbeddingLike.map_eq_one_iff] at h1
        exact absurd (congrArg Prod.fst h1) hg1
      · exact h1
  let B : Subgroup (MulAut (C × C × C)) := MulAction.stabilizer (MulAut (C × C × C)) z
  have mB : ∀ e, e ∈ B ↔ e z = z := fun e => Iff.rfl
  have dec : ∀ x : C × C × C, x.1 = 1 → x = (1, x.2) := fun x h => Prod.ext h rfl
  have key : ∀ e ∈ B, ∀ x : C × C × C, (e x).2 = (e (1, x.2)).2 := by
    intro e he x
    have hx : x = (x.1, 1) * (1, x.2) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hx, map_mul]
    have : (e (x.1, 1)).2 = 1 := by
      rcases hC x.1 with h | h
      · rw [h, show ((1, 1) : C × C × C) = 1 from rfl, map_one]; rfl
      · rw [h, ← hz, (mB e).mp he]
    rw [Prod.snd_mul, this, one_mul]
  let ρf : B → MulAut (C × C) := fun e =>
    { toFun := fun v => ((e : MulAut (C × C × C)) (1, v)).2
      invFun := fun v => (((e⁻¹ : B) : MulAut (C × C × C)) (1, v)).2
      left_inv := fun v => by
        have h := key _ (e⁻¹).2 ((e : MulAut (C × C × C)) (1, v))
        refine h.symm.trans ?_
        change ((e : MulAut (C × C × C)).symm ((e : MulAut (C × C × C)) (1, v))).2 = v
        rw [MulEquiv.symm_apply_apply]
      right_inv := fun v => by
        have h := key _ e.2 (((e⁻¹ : B) : MulAut (C × C × C)) (1, v))
        refine h.symm.trans ?_
        change ((e : MulAut (C × C × C)) ((e : MulAut (C × C × C)).symm (1, v))).2 = v
        rw [MulEquiv.apply_symm_apply]
      map_mul' := fun v w => by
        have : ((1, v * w) : C × C × C) = (1, v) * (1, w) := by
          apply Prod.ext <;> simp
        rw [this, map_mul]; rfl }
  let ρ : B →* MulAut (C × C) :=
    { toFun := ρf
      map_one' := by apply MulEquiv.ext; intro v; rfl
      map_mul' := fun a b => by
        apply MulEquiv.ext
        intro v
        exact key _ a.2 ((b : MulAut (C × C × C)) (1, v)) }
  have ρsurj : Function.Surjective ρ := by
    intro f
    let e : MulAut (C × C × C) := MulEquiv.prodCongr (MulEquiv.refl C) f
    have he : e ∈ B := by
      rw [mB]
      exact Prod.ext rfl (map_one f)
    refine ⟨⟨e, he⟩, ?_⟩
    apply MulEquiv.ext
    intro v
    rfl
  have ρspec : ∀ (e : B) (x : C × C × C), ρ e x.2 = ((e : MulAut (C × C × C)) x).2 :=
    fun e x => (key _ e.2 x).symm
  have Bnn : ¬ Group.IsNilpotent B := by
    intro h
    exact hnn (Group.nilpotent_of_surjective ρ ρsurj)
  have hker : Nat.card ρ.ker = 4 := by
    have kmem : ∀ e : ρ.ker, ∀ v : C × C,
        ((e : B) : MulAut (C × C × C)) (1, v) = ((((e : B) : MulAut (C × C × C)) (1, v)).1, v) := by
      intro e v
      refine Prod.ext rfl ?_
      have := MulEquiv.congr_fun (MonoidHom.mem_ker.mp e.2) v
      exact this
    let κ : ρ.ker → C × C := fun e =>
      ((((e : B) : MulAut (C × C × C)) (1, (g, 1))).1,
        (((e : B) : MulAut (C × C × C)) (1, (1, g))).1)
    have gens : ∀ x : C × C × C, x ∈ Subgroup.closure
        ({z, (1, (g, 1)), (1, (1, g))} : Set (C × C × C)) := by
      intro x
      have hx : x = (x.1, 1) * (1, (x.2.1, 1)) * (1, (1, x.2.2)) := by
        obtain ⟨a, b, c⟩ := x
        simp
      rw [hx]
      refine mul_mem (mul_mem ?_ ?_) ?_
      · rcases hC x.1 with h | h <;> rw [h]
        · exact one_mem _
        · exact Subgroup.subset_closure (by simp [hz])
      · rcases hC x.2.1 with h | h <;> rw [h]
        · exact one_mem _
        · exact Subgroup.subset_closure (by simp)
      · rcases hC x.2.2 with h | h <;> rw [h]
        · exact one_mem _
        · exact Subgroup.subset_closure (by simp)
    have inj : Function.Injective κ := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      apply MulEquiv.toMonoidHom_injective
      refine MonoidHom.eq_of_eqOn_dense ((Subgroup.eq_top_iff' _).mpr gens) ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change ((a : B) : MulAut (C × C × C)) x = ((b : B) : MulAut (C × C × C)) x
      rcases hx with rfl | rfl | rfl
      · rw [(mB _).mp (a : B).2, (mB _).mp (b : B).2]
      · rw [kmem a, kmem b]
        have h1 := congrArg Prod.fst h
        exact Prod.ext h1 rfl
      · rw [kmem a, kmem b]
        have h2 := congrArg Prod.snd h
        exact Prod.ext h2 rfl
    have surj : Function.Surjective κ := by
      rintro ⟨a, b⟩
      let φ : C × C → C := fun v => (if v.1 = 1 then 1 else a) * (if v.2 = 1 then 1 else b)
      have hm : ∀ a b : C, ∀ x y : C × C × C,
          (((x * y).1 * ((if (x*y).2.1 = 1 then 1 else a) * (if (x*y).2.2 = 1 then 1 else b)),
            (x * y).2) : C × C × C)
          = (x.1 * ((if x.2.1 = 1 then 1 else a) * (if x.2.2 = 1 then 1 else b)), x.2)
            * (y.1 * ((if y.2.1 = 1 then 1 else a) * (if y.2.2 = 1 then 1 else b)), y.2) := by
        decide
      have hi : ∀ a b : C, ∀ x : C × C × C,
          ((x.1 * ((if x.2.1 = 1 then 1 else a) * (if x.2.2 = 1 then 1 else b))
              * ((if x.2.1 = 1 then 1 else a) * (if x.2.2 = 1 then 1 else b)), x.2)
            : C × C × C) = x := by
        decide
      let e : MulAut (C × C × C) :=
        { toFun := fun x => (x.1 * φ x.2, x.2)
          invFun := fun x => (x.1 * φ x.2, x.2)
          left_inv := hi a b
          right_inv := hi a b
          map_mul' := hm a b }
      have he : e ∈ B := by
        rw [mB]
        change ((g * φ 1, 1) : C × C × C) = (g, 1)
        simp [φ]
      have hk : (⟨e, he⟩ : B) ∈ ρ.ker := by
        rw [MonoidHom.mem_ker]
        apply MulEquiv.ext
        intro v
        rfl
      refine ⟨⟨⟨e, he⟩, hk⟩, ?_⟩
      change ((1 * φ (g, 1), 1 * φ (1, g)) : C × C) = (a, b)
      simp [φ, hg1]
    rw [Nat.card_congr (Equiv.ofBijective κ ⟨inj, surj⟩), Nat.card_eq_fintype_card]
    rfl
  have Bcard : Nat.card B = 24 := by
    have h6 : Nat.card (MulAut (C × C)) = 6 := by
      obtain ⟨i⟩ := iso
      rw [Nat.card_congr i.toEquiv, s3_card]
    have h1 := Subgroup.card_mul_index ρ.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ρsurj, Subgroup.card_top, hker, h6] at h1
    exact h1.symm
  refine ⟨part1, iso, hnn, ⟨B, fun e => (mB e).trans (memB e), Bcard, Bnn, ρ, ρsurj, ρspec⟩,
    fun h => ?_⟩
  have := h (C × C) {⊤, ⊥} (by
      intro a ha b hb _
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr bot_le
      · exact Or.inl bot_le
      · exact Or.inl le_rfl) (Or.inl rfl) (Or.inr rfl) ⊤ (by
      intro e
      refine ⟨fun _ H hH => ?_, fun _ => Subgroup.mem_top _⟩
      rcases hH with rfl | rfl
      · exact (part1 e).1
      · exact (part1 e).2)
  exact hnn (Group.nilpotent_of_surjective (⊤ : Subgroup (MulAut (C × C))).subtype
    fun x => ⟨⟨x, Subgroup.mem_top _⟩, rfl⟩)

/-! ### S3 is solvable and not nilpotent -/

/-- grp.nilpotent.false-solvable-implies-nilpotent.witness -/
theorem solvable_witness :
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
    Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 1 = alternatingGroup (Fin 3) ∧
    Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ ∧
    alternatingGroup (Fin 3) ≠ ⊤ ∧ alternatingGroup (Fin 3) ≠ ⊥ ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      (∀ a b : G, a * b = b * a) ∧ ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G ≤ 1) ∧
    ¬ (∀ (G : Type) [Group G], Group.IsSolvable G → Group.IsNilpotent G) := by
  have d1 : Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 1 = alternatingGroup (Fin 3) := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a _ b _
      have : ∀ a b : Equiv.Perm (Fin 3), a * b * a⁻¹ * b⁻¹ ∈ alternatingGroup (Fin 3) := by decide
      exact this a b
    · intro x hx
      have : ∀ x ∈ alternatingGroup (Fin 3), ∃ a b : Equiv.Perm (Fin 3),
          a * b * a⁻¹ * b⁻¹ = x := by decide
      obtain ⟨a, b, rfl⟩ := this x hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have d2 : Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, d1, eq_bot_iff, Subgroup.commutator_le]
    intro a ha b hb
    have : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3),
        a * b * a⁻¹ * b⁻¹ = 1 := by decide
    exact this a ha b hb
  have sol : Group.IsSolvable (Equiv.Perm (Fin 3)) := ⟨⟨2, d2⟩⟩
  refine ⟨sol, d1, d2, ?_, ?_, s3_not_nilpotent, s3_card, ?_,
    fun h => s3_not_nilpotent (h _ sol)⟩
  · intro e
    have : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := e ▸ Subgroup.mem_top _
    exact absurd this (by decide)
  · intro e
    have : finRotate 3 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
      e ▸ (show finRotate 3 ∈ alternatingGroup (Fin 3) by decide)
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)
  · intro G _ _ h
    have comm : ∀ a b : G, a * b = b * a := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      have cyc : IsCyclic G → ∀ a b : G, a * b = b * a := fun _ a b => by
        let : CommGroup G := IsCyclic.commGroup
        exact mul_comm a b
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      rcases this with h1 | h1 | h1 | h1 | h1
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
        intro a b; exact Subsingleton.elim _ _
      · exact cyc (isCyclic_of_prime_card h1)
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact cyc (isCyclic_of_prime_card h1)
      · have h4 : Nat.card G = 2 ^ 2 := by rw [h1]; norm_num
        exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4).is_comm.comm
      · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        exact cyc (isCyclic_of_prime_card h1)
    refine ⟨comm, ?_⟩
    let : CommGroup G := { ‹Group G› with mul_comm := comm }
    exact ⟨inferInstance, CommGroup.nilpotencyClass_le_one⟩

/-! ### The stability group of the flag in F₂³ -/

abbrev W := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- The unitriangular map with entries `a`, `c` in the first row and `b` in the second. -/
def uni (a b c : ZMod 2) : MulAut W where
  toFun x := Multiplicative.ofAdd
    (x.toAdd.1 + a * x.toAdd.2.1 + c * x.toAdd.2.2, x.toAdd.2.1 + b * x.toAdd.2.2, x.toAdd.2.2)
  invFun x := Multiplicative.ofAdd
    (x.toAdd.1 + a * x.toAdd.2.1 + (c + a * b) * x.toAdd.2.2, x.toAdd.2.1 + b * x.toAdd.2.2,
      x.toAdd.2.2)
  left_inv := by revert a b c; decide
  right_inv := by revert a b c; decide
  map_mul' := by revert a b c; decide

def rot : DihedralGroup 4 → MulAut W
  | .r i => uni 1 1 0 ^ i.val
  | .sr i => uni 1 0 0 * uni 1 1 0 ^ i.val

def fD : DihedralGroup 4 →* MulAut W :=
  MonoidHom.mk' rot (by
    intro g h
    apply MulEquiv.ext
    revert g h
    decide)

/-- grp.nilpotent.false-stability-group-abelian.witness -/
theorem stability_witness :
    (∃ S : Subgroup (MulAut W),
      (∀ e, e ∈ S ↔ (∀ x : W, (e x * x⁻¹).toAdd.2.2 = 0) ∧
        (∀ x : W, x.toAdd.2.2 = 0 → (e x * x⁻¹).toAdd.2.1 = 0 ∧ (e x * x⁻¹).toAdd.2.2 = 0) ∧
        (∀ x : W, x.toAdd.2.1 = 0 → x.toAdd.2.2 = 0 → e x * x⁻¹ = 1)) ∧
      (∀ e, e ∈ S ↔ ∃ a b c, e = uni a b c) ∧
      Nonempty (S ≃* DihedralGroup 4) ∧
      Nat.card S = 8 ∧
      (∃ a b : S, a * b ≠ b * a) ∧
      {a : S | orderOf a = 4}.ncard = 2 ∧
      {a : S | orderOf a = 2}.ncard = 5 ∧
      Nat.card (commutator S) = 2 ∧
      (∀ e : S, e ∈ commutator S ↔ ∃ c : ZMod 2, (e : MulAut W) = uni 0 0 c)) ∧
    ¬ (∀ (G : Type) [Group G] (n : ℕ) (H : ℕ → Subgroup G), (∀ i, (H i).Normal) → Antitone H →
        H 0 = ⊤ → H n = ⊥ → ∀ S : Subgroup (MulAut G),
        (∀ e, e ∈ S ↔ ∀ i < n, ∀ x ∈ H i, e x * x⁻¹ ∈ H (i + 1)) →
        ∀ a b : S, a * b = b * a) := by
  have finj : Function.Injective fD := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have : ∀ g : DihedralGroup 4, (∀ x : W, rot g x = x) → g = 1 := by decide
    exact this g (fun x => MulEquiv.congr_fun hg x)
  let cond : MulAut W → Prop := fun e => (∀ x : W, (e x * x⁻¹).toAdd.2.2 = 0) ∧
    (∀ x : W, x.toAdd.2.2 = 0 → (e x * x⁻¹).toAdd.2.1 = 0 ∧ (e x * x⁻¹).toAdd.2.2 = 0) ∧
    (∀ x : W, x.toAdd.2.1 = 0 → x.toAdd.2.2 = 0 → e x * x⁻¹ = 1)
  have cu : ∀ a b c : ZMod 2, cond (uni a b c) := by
    intro a b c
    have k1 : ∀ a b c : ZMod 2, ∀ x : W, (uni a b c x * x⁻¹).toAdd.2.2 = 0 := by decide
    have k2 : ∀ a b c : ZMod 2, ∀ x : W, x.toAdd.2.2 = 0 →
        (uni a b c x * x⁻¹).toAdd.2.1 = 0 ∧ (uni a b c x * x⁻¹).toAdd.2.2 = 0 := by decide
    have k3 : ∀ a b c : ZMod 2, ∀ x : W, x.toAdd.2.1 = 0 → x.toAdd.2.2 = 0 →
        uni a b c x * x⁻¹ = 1 := by decide
    exact ⟨k1 a b c, k2 a b c, k3 a b c⟩
  have rangeU : ∀ g : DihedralGroup 4, ∃ a b c : ZMod 2, ∀ x : W, rot g x = uni a b c x := by
    decide
  have Uran : ∀ a b c : ZMod 2, ∃ g : DihedralGroup 4, ∀ x : W, rot g x = uni a b c x := by
    decide
  have condU : ∀ e : MulAut W, cond e → ∃ a b c, e = uni a b c := by
    intro e he
    let g1 : W := Multiplicative.ofAdd (1, 0, 0)
    let g2 : W := Multiplicative.ofAdd (0, 1, 0)
    let g3 : W := Multiplicative.ofAdd (0, 0, 1)
    have h1 : e g1 = g1 := mul_inv_eq_one.mp (he.2.2 g1 rfl rfl)
    have h2 := he.2.1 g2 rfl
    have h3 := he.1 g3
    have aux2 : ∀ y : W, (y * g2⁻¹).toAdd.2.1 = 0 → (y * g2⁻¹).toAdd.2.2 = 0 →
        y = Multiplicative.ofAdd (y.toAdd.1, 1, 0) := by
      unfold g2; decide
    have aux3 : ∀ y : W, (y * g3⁻¹).toAdd.2.2 = 0 →
        y = Multiplicative.ofAdd (y.toAdd.1, y.toAdd.2.1, 1) := by
      unfold g3; decide
    have e2 := aux2 _ h2.1 h2.2
    have e3 := aux3 _ h3
    refine ⟨(e g2).toAdd.1, (e g3).toAdd.2.1, (e g3).toAdd.1, ?_⟩
    have dense : Subgroup.closure ({g1, g2, g3} : Set W) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      have hx : x = g1 ^ x.toAdd.1.val * g2 ^ x.toAdd.2.1.val * g3 ^ x.toAdd.2.2.val := by
        revert x; unfold g1 g2 g3; decide
      rw [hx]
      exact mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _))
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    apply MulEquiv.toMonoidHom_injective
    refine MonoidHom.eq_of_eqOn_dense dense ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    change e x = uni (e g2).toAdd.1 (e g3).toAdd.2.1 (e g3).toAdd.1 x
    rcases hx with rfl | rfl | rfl
    · rw [h1]
      have : ∀ a b c : ZMod 2, g1 = uni a b c g1 := by unfold g1; decide
      exact this _ _ _
    · have : ∀ a b c : ZMod 2, uni a b c g2 = Multiplicative.ofAdd (a, 1, 0) := by
        unfold g2; decide
      rw [this]
      exact e2
    · have : ∀ a b c : ZMod 2, uni a b c g3 = Multiplicative.ofAdd (c, b, 1) := by
        unfold g3; decide
      rw [this]
      exact e3
  have memS : ∀ e, e ∈ fD.range ↔ ∃ a b c, e = uni a b c := by
    intro e
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, b, c, h⟩ := rangeU g
      exact ⟨a, b, c, MulEquiv.ext h⟩
    · rintro ⟨a, b, c, rfl⟩
      obtain ⟨g, h⟩ := Uran a b c
      exact ⟨g, MulEquiv.ext h⟩
  have memC : ∀ e, e ∈ fD.range ↔ cond e := by
    intro e
    rw [memS]
    constructor
    · rintro ⟨a, b, c, rfl⟩; exact cu a b c
    · exact condU e
  let i : DihedralGroup 4 ≃* fD.range := MonoidHom.ofInjective finj
  have nab : ∃ a b : fD.range, a * b ≠ b * a := by
    refine ⟨i (.r 1), i (.sr 0), fun h => ?_⟩
    rw [← map_mul, ← map_mul] at h
    exact absurd (i.injective h) (by decide)
  have count : ∀ n : ℕ, {a : fD.range | orderOf a = n}.ncard
      = {g : DihedralGroup 4 | orderOf g = n}.ncard := by
    intro n
    have : {a : fD.range | orderOf a = n} = i '' {g : DihedralGroup 4 | orderOf g = n} := by
      ext a
      constructor
      · intro ha
        exact ⟨i.symm a, by simpa [MulEquiv.orderOf_eq] using ha, i.apply_symm_apply a⟩
      · rintro ⟨g, hg, rfl⟩
        simpa [MulEquiv.orderOf_eq] using hg
    rw [this, Set.ncard_image_of_injective _ i.injective]
  have c4 : {g : DihedralGroup 4 | orderOf g = 4}.ncard = 2 := by
    have : {g : DihedralGroup 4 | orderOf g = 4} = {g | g ^ 4 = 1 ∧ g ^ 2 ≠ 1} := by
      ext g
      change orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1
      constructor
      · intro h
        refine ⟨by
          have e := pow_orderOf_eq_one g
          rwa [h] at e, fun h2 => ?_⟩
        have := orderOf_dvd_of_pow_eq_one h2
        rw [h] at this
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
      · rintro ⟨h4, h2⟩
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
    rw [this, Set.ncard_eq_toFinset_card']
    rfl
  have c2 : {g : DihedralGroup 4 | orderOf g = 2}.ncard = 5 := by
    have : {g : DihedralGroup 4 | orderOf g = 2} = {g | g ^ 2 = 1 ∧ g ≠ 1} := by
      ext g
      exact orderOf_eq_prime_iff
    rw [this, Set.ncard_eq_toFinset_card']
    rfl
  have comD : commutator (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) := by
    rw [_root_.commutator_def]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a _ b _
      have : ∀ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = .r 2 := by
        decide
      rcases this a b with h | h
      · rw [commutatorElement_def, h]; exact one_mem _
      · rw [commutatorElement_def, h]; exact Subgroup.mem_zpowers _
    · rw [Subgroup.zpowers_le]
      have : (DihedralGroup.r 2 : DihedralGroup 4) = ⁅(DihedralGroup.r 1 : DihedralGroup 4), DihedralGroup.sr 0⁆ := by
        rw [commutatorElement_def]; decide
      rw [this]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have o2 : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have comS : commutator fD.range = (commutator (DihedralGroup 4)).map i.toMonoidHom := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective i.toMonoidHom i.surjective]
  have comcard : Nat.card (commutator fD.range) = 2 := by
    rw [comS, comD, MonoidHom.map_zpowers, Nat.card_zpowers,
      orderOf_injective i.toMonoidHom i.injective, o2]
  have comchar : ∀ e : fD.range, e ∈ commutator fD.range ↔
      ∃ c : ZMod 2, (e : MulAut W) = uni 0 0 c := by
    intro e
    have h2 : fD (.r 2) = uni 0 0 1 := by
      apply MulEquiv.ext
      change ∀ x : W, rot (.r 2) x = uni 0 0 1 x
      decide
    have h0 : uni 0 0 0 = 1 := by
      apply MulEquiv.ext
      change ∀ x : W, uni 0 0 0 x = x
      decide
    have i2 : ((i (.r 2) : fD.range) : MulAut W) = uni 0 0 1 := h2
    rw [comS, comD, MonoidHom.map_zpowers]
    constructor
    · intro he
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp he
      have ho : orderOf (i.toMonoidHom (.r 2)) = 2 := by
        rw [orderOf_injective i.toMonoidHom i.injective, o2]
      rw [← zpow_mod_orderOf, ho] at hk
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_zero] at hk
        exact ⟨0, by rw [h0, ← hk]; rfl⟩
      · rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_one] at hk
        exact ⟨1, by rw [← hk]; exact i2⟩
    · rintro ⟨c, hc⟩
      rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
      · have : e = 1 := Subtype.ext (hc.trans h0)
        rw [this]; exact one_mem _
      · have : e = i.toMonoidHom (.r 2) := Subtype.ext (hc.trans i2.symm)
        rw [this]; exact Subgroup.mem_zpowers _
  have hcard : Nat.card fD.range = 8 := by
    rw [Nat.card_congr i.symm.toEquiv, DihedralGroup.nat_card]
  refine ⟨⟨fD.range, memC, memS, ⟨i.symm⟩, hcard, nab, (count 4).trans c4, (count 2).trans c2,
    comcard, comchar⟩, fun h => ?_⟩
  let A : Subgroup W :=
    { carrier := {x | x.toAdd.2.2 = 0}
      one_mem' := rfl
      mul_mem' := fun {x y} (hx : x.toAdd.2.2 = 0) (hy : y.toAdd.2.2 = 0) => by
        change x.toAdd.2.2 + y.toAdd.2.2 = 0
        rw [hx, hy, add_zero]
      inv_mem' := fun {x} (hx : x.toAdd.2.2 = 0) => by
        change -x.toAdd.2.2 = 0
        rw [hx, neg_zero] }
  let A' : Subgroup W :=
    { carrier := {x | x.toAdd.2.1 = 0 ∧ x.toAdd.2.2 = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} hx hy => by
        refine ⟨?_, ?_⟩
        · change x.toAdd.2.1 + y.toAdd.2.1 = 0
          rw [hx.1, hy.1, add_zero]
        · change x.toAdd.2.2 + y.toAdd.2.2 = 0
          rw [hx.2, hy.2, add_zero]
      inv_mem' := fun {x} hx => by
        refine ⟨?_, ?_⟩
        · change -x.toAdd.2.1 = 0
          rw [hx.1, neg_zero]
        · change -x.toAdd.2.2 = 0
          rw [hx.2, neg_zero] }
  let H : ℕ → Subgroup W := fun n =>
    match n with
    | 0 => ⊤
    | 1 => A
    | 2 => A'
    | _ => ⊥
  have anti : Antitone H := by
    apply antitone_nat_of_succ_le
    intro n
    match n with
    | 0 => exact le_top
    | 1 => exact fun x (hx : x.toAdd.2.1 = 0 ∧ x.toAdd.2.2 = 0) => hx.2
    | 2 => exact bot_le
    | n + 3 => exact le_rfl
  have hS : ∀ e, e ∈ fD.range ↔ ∀ n < 3, ∀ x ∈ H n, e x * x⁻¹ ∈ H (n + 1) := by
    intro e
    rw [memC]
    constructor
    · intro he n hn x hx
      interval_cases n
      · exact he.1 x
      · exact he.2.1 x hx
      · exact Subgroup.mem_bot.mpr (he.2.2 x hx.1 hx.2)
    · intro he
      refine ⟨fun x => he 0 (by norm_num) x (Subgroup.mem_top _),
        fun x hx => he 1 (by norm_num) x hx, fun x h1 h2 => ?_⟩
      exact Subgroup.mem_bot.mp (he 2 (by norm_num) x ⟨h1, h2⟩)
  obtain ⟨a, b, hab⟩ := nab
  exact hab (h W 3 H (fun _ => inferInstance) anti rfl rfl fD.range hS a b)

end Arche.Lessons.Sol.L6.B13
