import Mathlib

/-! Worked solutions of the exercises `x.grp.pgroups.subgroups-of-every-order.09` to `16`. -/

namespace Arche.Lessons.Sol.L6.B05

open Subgroup

/-! ### Shared lemmas -/

/-- A non-trivial normal subgroup of a `p`-group contains a central element of order `p`. -/
theorem exists_central_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (K : Subgroup G) [K.Normal] (hK : K ≠ ⊥) :
    ∃ z ∈ K, z ∈ center G ∧ orderOf z = p := by
  have hp : p.Prime := Fact.out
  have hKp : IsPGroup p K := hG.to_subgroup K
  have hC : IsPGroup p (ConjAct G) := hG.of_equiv ConjAct.toConjAct
  have hdvd : p ∣ Nat.card K := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hKp
    rcases n with _ | n
    · exact absurd (K.eq_bot_of_card_eq (by simpa using hn)) hK
    · rw [hn]; exact dvd_pow_self p (Nat.succ_ne_zero n)
  have h1 : (1 : K) ∈ MulAction.fixedPoints (ConjAct G) K := by
    intro g; exact smul_one g
  obtain ⟨b, hb, hne⟩ := hC.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hdvd h1
  have hbc : (b : G) ∈ center G := by
    rw [mem_center_iff]
    intro g
    have := congrArg (fun k : K => (k : G)) (hb (ConjAct.toConjAct g))
    simp only [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  have hb1 : (b : G) ≠ 1 := fun h => hne (Subtype.ext h.symm)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG (b : G)
  rcases k with _ | k
  · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk)) hb1
  refine ⟨(b : G) ^ (p ^ k), pow_mem b.2 _, pow_mem hbc _, ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hk ▸ pow_dvd_pow p (Nat.le_succ k)), hk,
    pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]

/-- A normal subgroup of order `p` of a `p`-group is central. -/
theorem le_center_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (K : Subgroup G) [K.Normal] (hK : Nat.card K = p) : K ≤ center G := by
  have hp : p.Prime := Fact.out
  have hne : K ≠ ⊥ := by
    intro h
    rw [h, card_bot] at hK
    exact hp.ne_one hK.symm
  obtain ⟨z, hzK, hzc, hz⟩ := exists_central_of_normal hG K hne
  have : zpowers z = K :=
    eq_of_le_of_card_ge (zpowers_le.mpr hzK) (by rw [Nat.card_zpowers, hz, hK])
  rw [← this, zpowers_le]
  exact hzc

theorem card_comap_mk {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (H : Subgroup (G ⧸ N)) :
    Nat.card (H.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card H := by
  have h1 := (H.comap (QuotientGroup.mk' N)).card_mul_index
  rw [index_comap_of_surjective H (QuotientGroup.mk'_surjective N)] at h1
  have h2 := H.card_mul_index
  have h3 := N.card_mul_index
  have h4 : N.index = Nat.card (G ⧸ N) := rfl
  have hi : 0 < H.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hi
  rw [h1, mul_assoc, h2, ← h4, h3]

/-- Above a proper normal subgroup of a `p`-group there is a normal subgroup `p` times as large. -/
theorem normal_step {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (H : Subgroup G) [H.Normal] (hH : H ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ H ≤ K ∧ Nat.card K = p * Nat.card H := by
  have hQ : IsPGroup p (G ⧸ H) := hG.to_quotient H
  have htop : (⊤ : Subgroup (G ⧸ H)) ≠ ⊥ := by
    intro h
    apply hH
    rw [eq_top_iff]
    intro x _
    have : (x : G ⧸ H) ∈ (⊥ : Subgroup (G ⧸ H)) := h ▸ mem_top _
    exact (QuotientGroup.eq_one_iff x).mp (mem_bot.mp this)
  obtain ⟨z, -, hzc, hz⟩ := exists_central_of_normal hQ ⊤ htop
  have hn : (zpowers z).Normal := by
    constructor
    intro n hn g
    have : n ∈ center (G ⧸ H) := zpowers_le.mpr hzc hn
    rw [mem_center_iff.mp this g, mul_inv_cancel_right]
    exact hn
  refine ⟨(zpowers z).comap (QuotientGroup.mk' H), inferInstance, ?_, ?_⟩
  · intro x hx
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  · rw [card_comap_mk, Nat.card_zpowers, hz, mul_comm]

/-- A group of order `p ^ n` has a normal subgroup of each order `p ^ k`, `k ≤ n`. -/
theorem exists_normal_card {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) : ∀ k ≤ n, ∃ K : Subgroup G, K.Normal ∧ Nat.card K = p ^ k := by
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero => exact fun _ => ⟨⊥, inferInstance, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨H, hH, hc⟩ := ih (by omega)
    have hne : H ≠ ⊤ := by
      intro h
      rw [h, card_top, hG] at hc
      have := Nat.pow_right_injective hp.two_le hc
      omega
    obtain ⟨K, hK, -, hKc⟩ := normal_step (IsPGroup.of_card hG) H hne
    exact ⟨K, hK, by rw [hKc, hc, pow_succ']⟩

/-- Counting subgroups of prime order by their generators. -/
theorem card_subgroups_of_prime_order (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) = Nat.card {x : G // orderOf x = p} := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  have e : {x : G // orderOf x = p} ≃
      Σ H : {H : Subgroup G // Nat.card H = p}, {x : H.1 // x ≠ 1} :=
    { toFun := fun x => ⟨⟨zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩,
        ⟨⟨x.1, mem_zpowers _⟩, fun h => by
          have h' : x.1 = 1 := congrArg Subtype.val h
          have := x.2
          rw [h', orderOf_one] at this
          exact hp.ne_one this.symm⟩⟩
      invFun := fun y => ⟨(y.2.1 : G), by
        have h1 : orderOf (y.2.1 : G) ∣ p := by
          have := orderOf_dvd_natCard y.2.1
          rw [y.1.2] at this
          rwa [orderOf_coe]
        rcases (Nat.dvd_prime hp).mp h1 with h | h
        · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h)) y.2.2
        · exact h⟩
      left_inv := fun x => rfl
      right_inv := fun y => by
        obtain ⟨⟨H, hH⟩, ⟨⟨x, hx⟩, hx1⟩⟩ := y
        have hxp : orderOf x = p := by
          have h1 : orderOf x ∣ p := by
            have := orderOf_dvd_natCard (⟨x, hx⟩ : H)
            rwa [orderOf_mk, hH] at this
          rcases (Nat.dvd_prime hp).mp h1 with h | h
          · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h)) hx1
          · exact h
        have : zpowers x = H :=
          eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [Nat.card_zpowers, hxp, hH])
        subst this
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have : ∀ H : {H : Subgroup G // Nat.card H = p}, Nat.card {x : H.1 // x ≠ 1} = p - 1 := by
    intro H
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, H.2]
  rw [Finset.sum_congr rfl fun H _ => this H, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

/-- Counting normal subgroups of index `p` (with a property `P`) by the homomorphisms onto `C_p`. -/
theorem card_index_p {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Subgroup G → Prop) :
    Nat.card {K : Subgroup G // K.Normal ∧ K.index = p ∧ P K} * (p - 1)
      = Nat.card {f : G →* Multiplicative (ZMod p) // f ≠ 1 ∧ P f.ker} := by
  classical
  have hp : p.Prime := Fact.out
  have hC : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have := Fintype.ofFinite (Subgroup G)
  have : Finite (G →* Multiplicative (ZMod p)) := Finite.of_injective _ DFunLike.coe_injective
  have hker : ∀ f : G →* Multiplicative (ZMod p), f ≠ 1 →
      Function.Surjective f ∧ f.ker.index = p := by
    intro f hf
    have hr : f.range = ⊤ := by
      have h1 : Nat.card f.range ∣ p := by
        have := card_subgroup_dvd_card f.range
        rwa [hC] at this
      rcases (Nat.dvd_prime hp).mp h1 with h | h
      · exact absurd (MonoidHom.range_eq_bot_iff.mp (f.range.eq_bot_of_card_eq h)) hf
      · exact eq_top_of_card_eq _ (by rw [h, hC])
    refine ⟨MonoidHom.range_eq_top.mp hr, ?_⟩
    rw [index_ker, hr, card_top, hC]
  let φ : {f : G →* Multiplicative (ZMod p) // f ≠ 1 ∧ P f.ker} →
      {K : Subgroup G // K.Normal ∧ K.index = p ∧ P K} :=
    fun f => ⟨f.1.ker, inferInstance, (hker f.1 f.2.1).2, f.2.2⟩
  have fib : ∀ K, Nat.card {f // φ f = K} = p - 1 := by
    rintro ⟨K, hKn, hKi, hKP⟩
    have hQ : Nat.card (G ⧸ K) = p := hKi
    have e0 : G ⧸ K ≃* Multiplicative (ZMod p) := by
      have : IsCyclic (G ⧸ K) := isCyclic_of_prime_card hQ
      have : IsCyclic (Multiplicative (ZMod p)) := isCyclic_of_prime_card hC
      exact mulEquivOfCyclicCardEq (hQ.trans hC.symm)
    let f0 : G →* Multiplicative (ZMod p) := e0.toMonoidHom.comp (QuotientGroup.mk' K)
    have hf0 : f0.ker = K := by
      ext x
      simp [f0]
    have hf0s : Function.Surjective f0 := e0.surjective.comp (QuotientGroup.mk'_surjective K)
    have mk : ∀ a : MulAut (Multiplicative (ZMod p)),
        (a.toMonoidHom.comp f0).ker = K := by
      intro a
      rw [← hf0]
      ext x
      simp [MonoidHom.mem_ker]
    have ne1 : ∀ a : MulAut (Multiplicative (ZMod p)), a.toMonoidHom.comp f0 ≠ 1 := by
      intro a h
      have : K = ⊤ := by rw [← mk a, h, MonoidHom.ker_one]
      rw [this, index_top] at hKi
      exact hp.ne_one hKi.symm
    let ψ : MulAut (Multiplicative (ZMod p)) → {f // φ f = ⟨K, hKn, hKi, hKP⟩} :=
      fun a => ⟨⟨a.toMonoidHom.comp f0, ne1 a, (mk a).symm ▸ hKP⟩, Subtype.ext (mk a)⟩
    have hψ : Function.Bijective ψ := by
      constructor
      · intro a b h
        have h' : a.toMonoidHom.comp f0 = b.toMonoidHom.comp f0 :=
          congrArg (fun t => t.1.1) h
        ext y
        obtain ⟨x, rfl⟩ := hf0s y
        exact congrArg (fun t : G →* Multiplicative (ZMod p) => t x) h'
      · rintro ⟨⟨f, hf1, hfP⟩, hf⟩
        have hfk : f.ker = K := congrArg Subtype.val hf
        let g : G ⧸ K →* Multiplicative (ZMod p) := QuotientGroup.lift K f hfk.ge
        have hgs : Function.Surjective g := fun y => by
          obtain ⟨x, hx⟩ := (hker f hf1).1 y
          exact ⟨x, hx⟩
        have hgb : Function.Bijective (g.comp e0.symm.toMonoidHom) :=
          Finite.surjective_iff_bijective.mp (hgs.comp e0.symm.surjective)
        refine ⟨MulEquiv.ofBijective _ hgb, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        refine MonoidHom.ext fun x => ?_
        show g (e0.symm (e0 (x : G ⧸ K))) = f x
        rw [e0.symm_apply_apply]
        rfl
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ)]
    have : IsCyclic (Multiplicative (ZMod p)) := isCyclic_of_prime_card hC
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma,
    Finset.sum_congr rfl fun K _ => fib K, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

/-! ### Exercise 09 -/

/-- `x.grp.pgroups.subgroups-of-every-order.09.solution`. -/
theorem chain_is_central {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (N : ℕ → Subgroup G) [∀ i, (N i).Normal]
    (hlt : ∀ i < n, N i < N (i + 1)) (hcard : ∀ i ≤ n, Nat.card (N i) = p ^ i) :
    ∀ i < n, (N (i + 1)).map (QuotientGroup.mk' (N i)) ≤ center (G ⧸ N i) := by
  intro i hi
  have hp : p.Prime := Fact.out
  set M := (N (i + 1)).map (QuotientGroup.mk' (N i)) with hM
  have : M.Normal := Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have hQ : IsPGroup p (G ⧸ N i) := (IsPGroup.of_card hG).to_quotient _
  have hcM : Nat.card M = p := by
    have h1 : M.comap (QuotientGroup.mk' (N i)) = N (i + 1) := by
      rw [hM, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]
      exact (hlt i hi).le
    have h2 := card_comap_mk (N i) M
    rw [h1, hcard (i + 1) hi, hcard i hi.le, pow_succ] at h2
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h2).symm
  exact le_center_of_card hQ M hcM

/-! ### Exercise 10 -/

/-- `x.grp.pgroups.subgroups-of-every-order.10.solution`. -/
theorem order_p_cubed {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ 3) (hna : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧
    Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} = 1 ∧
    Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p ^ 2} = p + 1 ∧
    (∀ H : Subgroup G, Nat.card H = p ^ 2 → H.Normal ∧ center G ≤ H) := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hG]; exact Nat.one_lt_pow (by norm_num) hp.one_lt
  have hZne : center G ≠ ⊥ := by
    have := hP.center_nontrivial
    exact (nontrivial_iff_ne_bot _).mp this
  have hncyc : ∀ (_ : IsCyclic (G ⧸ center G)), False := fun h =>
    hna (by
      have := h
      exact ((QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk'])).is_comm.comm)
  have hZQ : Nat.card (center G) * Nat.card (G ⧸ center G) = p ^ 3 := by
    rw [← hG]; exact (center G).card_mul_index
  have hZ : Nat.card (center G) = p := by
    obtain ⟨a, ha, ha'⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ card_subgroup_dvd_card (center G))
    interval_cases a
    · exact absurd ((center G).eq_bot_of_card_eq (by simpa using ha')) hZne
    · simpa using ha'
    · exfalso
      rw [ha', pow_succ p 2] at hZQ
      exact hncyc (isCyclic_of_prime_card (p := p)
        (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hZQ))
    · exact absurd (fun a b => by
        have h : center G = ⊤ := eq_top_of_card_eq _ (by rw [ha', hG])
        exact (mem_center_iff.mp (h ▸ mem_top b : b ∈ center G) a)) hna
  have hQ : Nat.card (G ⧸ center G) = p ^ 2 := by
    rw [hZ, pow_succ' p 2] at hZQ
    exact Nat.eq_of_mul_eq_mul_left hp.pos hZQ
  have part1 : ∀ H : Subgroup G, H.Normal ∧ Nat.card H = p ↔ H = center G := by
    intro H
    constructor
    · rintro ⟨hn, hc⟩
      exact eq_of_le_of_card_ge (le_center_of_card hP H hc) (by rw [hc, hZ])
    · rintro rfl
      exact ⟨inferInstance, hZ⟩
  have part3 : ∀ H : Subgroup G, Nat.card H = p ^ 2 → H.Normal ∧ center G ≤ H := by
    intro H hH
    have hi : H.index = p := by
      have := H.card_mul_index
      rw [hH, hG, pow_succ p 2] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    have hn : H.Normal := by
      apply normal_of_index_eq_minFac_card
      rw [hi, hG, hp.pow_minFac (by norm_num)]
    refine ⟨hn, ?_⟩
    have hne : H ≠ ⊥ := by
      intro h
      rw [h, card_bot] at hH
      exact (Nat.one_lt_pow (by norm_num) hp.one_lt).ne hH
    obtain ⟨z, hzH, hzc, hz⟩ := exists_central_of_normal hP H hne
    have : zpowers z = center G :=
      eq_of_le_of_card_ge (zpowers_le.mpr hzc) (by rw [Nat.card_zpowers, hz, hZ])
    rw [← this, zpowers_le]
    exact hzH
  refine ⟨hZ, ?_, ?_, part3⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight part1)]
    exact Nat.card_unique
  · have hco : ∀ K : Subgroup (G ⧸ center G), Nat.card K = p →
        Nat.card (K.comap (QuotientGroup.mk' (center G))) = p ^ 2 := by
      intro K hK
      rw [card_comap_mk, hZ, hK, sq]
    let F : {K : Subgroup (G ⧸ center G) // Nat.card K = p} →
        {H : Subgroup G // H.Normal ∧ Nat.card H = p ^ 2} := fun K =>
      ⟨K.1.comap (QuotientGroup.mk' (center G)), (part3 _ (hco K.1 K.2)).1, hco K.1 K.2⟩
    have hF : Function.Bijective F := by
      constructor
      · intro a b h
        exact Subtype.ext (comap_injective (QuotientGroup.mk'_surjective _)
          (congrArg Subtype.val h))
      · rintro ⟨H, hn, hH⟩
        have hle := (part3 H hH).2
        have h1 : (H.map (QuotientGroup.mk' (center G))).comap (QuotientGroup.mk' (center G)) = H := by
          rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]
          exact hle
        refine ⟨⟨H.map (QuotientGroup.mk' (center G)), ?_⟩, Subtype.ext h1⟩
        have h2 := card_comap_mk (center G) (H.map (QuotientGroup.mk' (center G)))
        rw [h1, hH, hZ, sq] at h2
        exact (Nat.eq_of_mul_eq_mul_left hp.pos h2).symm
    have e := (Equiv.ofBijective F hF).symm
    rw [Nat.card_congr e]
    have h1 := card_subgroups_of_prime_order (G ⧸ center G) p
    have h2 : Nat.card {x : G ⧸ center G // orderOf x = p} = p ^ 2 - 1 := by
      classical
      have := Fintype.ofFinite (G ⧸ center G)
      have h3 : ∀ x : G ⧸ center G, orderOf x = p ↔ x ≠ 1 := by
        intro x
        constructor
        · intro h hx
          rw [hx, orderOf_one] at h
          exact hp.ne_one h.symm
        · intro hx
          obtain ⟨a, ha, ha'⟩ := (Nat.dvd_prime_pow hp).mp (hQ ▸ orderOf_dvd_natCard x)
          interval_cases a
          · exact absurd (orderOf_eq_one_iff.mp (by simpa using ha')) hx
          · simpa using ha'
          · exact (hncyc (isCyclic_of_orderOf_eq_card x (ha'.trans hQ.symm))).elim
      rw [Nat.card_congr (Equiv.subtypeEquivRight h3), Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hQ]
    rw [h2] at h1
    have h4 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      simpa using Nat.sq_sub_sq p 1
    rw [h4] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h1

/-! ### Exercise 12 -/

/-- `x.grp.pgroups.subgroups-of-every-order.12.solution`. -/
theorem abelian_every_order (A : Type*) [CommGroup A] [Finite A] (d : ℕ) (hd : d ∣ Nat.card A) :
    ∃ H : Subgroup A, Nat.card H = d := by
  suffices h : ∀ m, ∀ (A : Type _) [CommGroup A] [Finite A], Nat.card A = m → ∀ d, d ∣ m →
      ∃ H : Subgroup A, Nat.card H = d from h _ A rfl d hd
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A _ _ hA d hd
    by_cases hd1 : d = 1
    · exact ⟨⊥, by rw [hd1, card_bot]⟩
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have := Fact.mk hq
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := A) q (hA ▸ hqd.trans hd)
    have hQ : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
    have hmul : q * Nat.card (A ⧸ zpowers a) = m := by
      rw [← hA, ← hQ]; exact (zpowers a).card_mul_index
    have hlt : Nat.card (A ⧸ zpowers a) < m := by
      rw [← hmul]
      exact lt_mul_of_one_lt_left Nat.card_pos hq.one_lt
    obtain ⟨d', rfl⟩ := hqd
    obtain ⟨H, hH⟩ := ih _ hlt (A ⧸ zpowers a) rfl d'
      (Nat.dvd_of_mul_dvd_mul_left hq.pos (hmul.symm ▸ hd))
    exact ⟨H.comap (QuotientGroup.mk' (zpowers a)), by rw [card_comap_mk, hQ, hH]⟩

/-! ### Exercise 14 -/

theorem cyclic_of_unique_normal {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (G : Type*) [Group G] [Finite G], Nat.card G = p ^ n →
      (∀ H K : Subgroup G, H.Normal → K.Normal → Nat.card H = Nat.card K → H = K) →
      IsCyclic G := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hG huniq
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hG)).1
        infer_instance
      · exact isCyclic_of_prime_card (p := p) (by simpa using hG)
    have hP : IsPGroup p G := IsPGroup.of_card hG
    obtain ⟨N, hNn, hNc⟩ := exists_normal_card hG 1 (by omega)
    rw [pow_one] at hNc
    have step1 : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K := by
      intro K _ hK
      obtain ⟨z, hzK, hzc, hz⟩ := exists_central_of_normal hP K hK
      have : (zpowers z).Normal := by
        constructor
        intro x hx g
        have : x ∈ center G := zpowers_le.mpr hzc hx
        rw [mem_center_iff.mp this g, mul_inv_cancel_right]
        exact hx
      rw [huniq N (zpowers z) hNn this (by rw [hNc, Nat.card_zpowers, hz]), zpowers_le]
      exact hzK
    have hQ : Nat.card (G ⧸ N) = p ^ (n - 1) := by
      have h1 : Nat.card N * Nat.card (G ⧸ N) = p ^ n := by rw [← hG]; exact N.card_mul_index
      have h2 : p ^ n = p * p ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hNc, h2] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcyc : IsCyclic (G ⧸ N) := by
      refine ih (n - 1) (by omega) (G ⧸ N) hQ ?_
      intro H K hH hK hc
      apply comap_injective (QuotientGroup.mk'_surjective N)
      refine huniq _ _ (hH.comap _) (hK.comap _) ?_
      rw [card_comap_mk, card_comap_mk, hc]
    have hNZ : N ≤ center G := le_center_of_card hP N hNc
    have hcomm : ∀ a b : G, a * b = b * a :=
      have := hcyc
      ((QuotientGroup.mk' N).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rwa [QuotientGroup.ker_mk'])).is_comm.comm
    obtain ⟨y, hy⟩ := hcyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hg1 : g ≠ 1 := by
      intro h
      have : Nat.card (G ⧸ N) = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
        have : ∀ c : G ⧸ N, c = 1 := fun c => by
          obtain ⟨m, hm⟩ := hy c
          rw [← hm]; simp [h]
        rw [this a, this b]
      rw [hQ] at this
      exact (Nat.one_lt_pow (by omega) hp.one_lt).ne' this
    have hzn : (zpowers g).Normal := ⟨fun x hx h => by
      rw [hcomm h x, mul_inv_cancel_right]; exact hx⟩
    have hNg : N ≤ zpowers g := step1 _ hzn (by rwa [Ne, zpowers_eq_bot])
    refine ⟨g, fun x => ?_⟩
    obtain ⟨m, hm⟩ := hy (QuotientGroup.mk' N x)
    have h1 : (g ^ m)⁻¹ * x ∈ N := by
      apply QuotientGroup.eq.mp
      simpa using hm
    have h2 := mul_mem (zpow_mem (mem_zpowers g) m) (hNg h1)
    rwa [mul_inv_cancel_left] at h2

/-- `x.grp.pgroups.subgroups-of-every-order.14.solution`. -/
theorem exactly_n_add_one {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) :
    n + 1 ≤ Nat.card {H : Subgroup G // H.Normal} ∧
    (Nat.card {H : Subgroup G // H.Normal} = n + 1 ↔ IsCyclic G) ∧
    (IsCyclic G → Nat.card (Subgroup G) = n + 1 ∧ ∀ H : Subgroup G, H.Normal) := by
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite (Subgroup G)
  choose K hKn hKc using fun k : Fin (n + 1) => exists_normal_card hG k.1 (by omega)
  let f : Fin (n + 1) → {H : Subgroup G // H.Normal} := fun k => ⟨K k, hKn k⟩
  have finj : Function.Injective f := by
    intro a b h
    have h' : K a = K b := congrArg Subtype.val h
    have := hKc a
    rw [h', hKc b] at this
    exact Fin.ext (Nat.pow_right_injective hp.two_le this).symm
  have h1 : n + 1 ≤ Nat.card {H : Subgroup G // H.Normal} := by
    simpa using Nat.card_le_card_of_injective f finj
  have cyc : IsCyclic G → Nat.card (Subgroup G) = n + 1 ∧ ∀ H : Subgroup G, H.Normal := by
    intro hc
    have hnorm : ∀ H : Subgroup G, H.Normal := by
      intro H
      let := hc.commGroup
      infer_instance
    have huniq : ∀ H L : Subgroup G, Nat.card H = Nat.card L → H = L := by
      classical
      have := Fintype.ofFinite G
      have key : ∀ H : Subgroup G, (H : Set G).toFinset =
          Finset.univ.filter (fun a : G => a ^ Nat.card H = 1) := by
        intro H
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hx' : x ∈ H := by simpa using hx
          exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx')
        · have : (H : Set G).toFinset.card = Nat.card H := by
            rw [Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
          rw [this]
          exact IsCyclic.card_pow_eq_one_le Nat.card_pos
      intro H L h
      apply SetLike.coe_injective
      apply Set.toFinset_inj.mp
      rw [key H, key L, h]
    refine ⟨?_, hnorm⟩
    have fb : Function.Bijective K := by
      refine ⟨fun a b h => finj (Subtype.ext h), fun H => ?_⟩
      obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ card_subgroup_dvd_card H)
      exact ⟨⟨k, by omega⟩, huniq _ _ (by rw [hKc, hk'])⟩
    rw [← Nat.card_congr (Equiv.ofBijective K fb), Nat.card_fin]
  refine ⟨h1, ⟨fun h => ?_, fun hc => ?_⟩, cyc⟩
  · have fb : Function.Bijective f := finj.bijective_of_nat_card_le (by simp [h])
    refine cyclic_of_unique_normal n G hG ?_
    intro H L hH hL hc
    obtain ⟨a, ha⟩ := fb.2 ⟨H, hH⟩
    obtain ⟨b, hb⟩ := fb.2 ⟨L, hL⟩
    have ha' : K a = H := congrArg Subtype.val ha
    have hb' : K b = L := congrArg Subtype.val hb
    rw [← ha', ← hb', hKc, hKc] at hc
    have : a = b := Fin.ext (Nat.pow_right_injective hp.two_le hc)
    rw [← ha', ← hb', this]
  · obtain ⟨hc1, hc2⟩ := cyc hc
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hc2), hc1]

/-! ### Exercise 15 -/

theorem generate_le {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) :
    ∀ d, ∀ (S : Finset G) (a : ℕ), Nat.card (Subgroup.closure (S : Set G)) = p ^ a → n - a = d →
      ∃ T : Finset G, T.card ≤ S.card + (n - a) ∧ Subgroup.closure (T : Set G) = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S a hS had
    by_cases htop : Subgroup.closure (S : Set G) = ⊤
    · exact ⟨S, by omega, htop⟩
    obtain ⟨g, hg⟩ : ∃ g, g ∉ Subgroup.closure (S : Set G) := by
      by_contra h
      push Not at h
      exact htop ((eq_top_iff' _).mpr h)
    have hlt : Subgroup.closure (S : Set G) < Subgroup.closure ((insert g S : Finset G) : Set G) := by
      refine lt_of_le_of_ne (closure_mono (by simp)) fun h => hg ?_
      rw [h]
      exact subset_closure (by simp)
    obtain ⟨b, hb, hb'⟩ := (Nat.dvd_prime_pow hp).mp
      (hG ▸ card_subgroup_dvd_card (Subgroup.closure ((insert g S : Finset G) : Set G)))
    have hab : a < b := by
      by_contra h
      push Not at h
      refine hlt.ne (eq_of_le_of_card_ge hlt.le ?_)
      rw [hS, hb']
      exact Nat.pow_le_pow_right hp.pos h
    obtain ⟨T, hT, hT'⟩ := ih (n - b) (by omega) (insert g S) b hb' rfl
    have := Finset.card_insert_le g S
    exact ⟨T, by omega, hT'⟩

theorem card_closure_le {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (he : ∀ x : G, x ^ p = 1) (S : Finset G) : Nat.card (Subgroup.closure (S : Set G)) ≤ p ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have h1 : Subgroup.closure ((insert a S : Finset G) : Set G) = Subgroup.closure (S : Set G) ⊔ zpowers a := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, sup_comm, ← zpowers_eq_closure]
    have h2 : Nat.card (zpowers a) ≤ p := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one hp.pos (he a)
    have h3 : Nat.card (Subgroup.closure (S : Set G) ⊔ zpowers a : Subgroup G)
        ≤ Nat.card (Subgroup.closure (S : Set G)) * Nat.card (zpowers a) := by
      rw [← Nat.card_prod]
      refine Nat.card_le_card_of_surjective (fun t =>
        ⟨(t.1 : G) * (t.2 : G), mul_mem_sup t.1.2 t.2.2⟩) ?_
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    rw [h1, Finset.card_insert_of_notMem ha, pow_succ]
    exact h3.trans (Nat.mul_le_mul ih h2)

theorem not_generated {p n : ℕ} (hp : p.Prime) (G : Type*) [CommGroup G] [Finite G]
    (hG : Nat.card G = p ^ n) (he : ∀ x : G, x ^ p = 1) (S : Finset G) (hS : S.card < n) :
    Subgroup.closure (S : Set G) ≠ ⊤ := by
  intro h
  have := card_closure_le hp he S
  rw [h, card_top, hG] at this
  exact absurd this (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt hS))

/-- `x.grp.pgroups.subgroups-of-every-order.15.solution`. -/
theorem generators {p n : ℕ} [Fact p.Prime] :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = p ^ n → 1 ≤ n →
      ¬ ((∀ a b : G, a * b = b * a) ∧ ∀ x : G, x ^ p = 1) →
      ∃ S : Finset G, S.card ≤ n - 1 ∧ Subgroup.closure (S : Set G) = ⊤) ∧
    (∀ (G : Type*) [CommGroup G] [Finite G], Nat.card G = p ^ n → (∀ x : G, x ^ p = 1) →
      ∀ S : Finset G, S.card < n → Subgroup.closure (S : Set G) ≠ ⊤) ∧
    (∀ S : Finset (Multiplicative (Fin n → ZMod p)), S.card < n →
      Subgroup.closure (S : Set (Multiplicative (Fin n → ZMod p))) ≠ ⊤) := by
  classical
  have hp : p.Prime := Fact.out
  refine ⟨?_, fun G _ _ => not_generated hp G, ?_⟩
  swap
  · refine not_generated hp (Multiplicative (Fin n → ZMod p)) ?_ ?_
    · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    · intro x
      apply Multiplicative.toAdd.injective
      funext i
      simp [toAdd_pow]
  intro G _ _ hG hn hne
  by_cases h : ∃ x : G, x ^ p ≠ 1
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.mp (IsPGroup.of_card hG) x
    have ha2 : 2 ≤ a := by
      by_contra hc
      apply hx
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [ha]
      conv_rhs => rw [← pow_one p]
      exact pow_dvd_pow p (by omega)
    have hc : Nat.card (Subgroup.closure (({x} : Finset G) : Set G)) = p ^ a := by
      rw [Finset.coe_singleton, ← zpowers_eq_closure, Nat.card_zpowers, ha]
    obtain ⟨T, hT, hT'⟩ := generate_le hG _ {x} a hc rfl
    have han : a ≤ n := by
      have := card_subgroup_dvd_card (Subgroup.closure (({x} : Finset G) : Set G))
      rw [hc, hG] at this
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
    rw [Finset.card_singleton] at hT
    exact ⟨T, by omega, hT'⟩
  · push Not at h
    obtain ⟨x, y, hxy⟩ : ∃ x y : G, x * y ≠ y * x := by
      by_contra hc
      push Not at hc
      exact hne ⟨hc, h⟩
    obtain ⟨a, ha, ha'⟩ := (Nat.dvd_prime_pow hp).mp
      (hG ▸ card_subgroup_dvd_card (Subgroup.closure (({x, y} : Finset G) : Set G)))
    have ha3 : 3 ≤ a := by
      by_contra hc
      have hx : x ∈ Subgroup.closure (({x, y} : Finset G) : Set G) := subset_closure (by simp)
      have hy : y ∈ Subgroup.closure (({x, y} : Finset G) : Set G) := subset_closure (by simp)
      have habel : ∀ u v : Subgroup.closure (({x, y} : Finset G) : Set G), u * v = v * u := by
        interval_cases a
        · have : Subsingleton (Subgroup.closure (({x, y} : Finset G) : Set G)) :=
            (Nat.card_eq_one_iff_unique.mp (by simpa using ha')).1
          exact fun u v => Subsingleton.elim _ _
        · have : IsCyclic (Subgroup.closure (({x, y} : Finset G) : Set G)) :=
            isCyclic_of_prime_card (p := p) (by simpa using ha')
          let := this.commGroup
          exact fun u v => mul_comm u v
        · exact fun u v => (IsPGroup.isMulCommutative_of_card_eq_prime_sq ha').is_comm.comm u v
      exact hxy (congrArg Subtype.val (habel ⟨x, hx⟩ ⟨y, hy⟩))
    obtain ⟨T, hT, hT'⟩ := generate_le hG _ {x, y} a ha' rfl
    have := Finset.card_le_two (a := x) (b := y)
    exact ⟨T, by omega, hT'⟩

/-! ### Exercise 11 -/

/-- `x.grp.pgroups.subgroups-of-every-order.11.solution`. -/
theorem in_normal_false :
    (Nat.card (DihedralGroup 8) = 16 ∧ IsPGroup 2 (DihedralGroup 8) ∧
      Nat.card (zpowers (DihedralGroup.sr 0 : DihedralGroup 8)) = 2 ∧
      ¬ ∃ K : Subgroup (DihedralGroup 8), K.Normal ∧ Nat.card K = 4 ∧
        zpowers (DihedralGroup.sr 0) ≤ K) ∧
    (∃ K : Subgroup (DihedralGroup 8), Nat.card K = 4 ∧ DihedralGroup.sr 0 ∈ K ∧ ¬ K.Normal) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G → Nat.card G < 16 →
      ∀ (H : Subgroup G) (k : ℕ), Nat.card H = p ^ k → p ^ k < Nat.card G →
      ∃ K : Subgroup G, K.Normal ∧ Nat.card K = p ^ (k + 1) ∧ H ≤ K) := by
  have h16 : Nat.card (DihedralGroup 8) = 16 := by rw [DihedralGroup.nat_card]
  refine ⟨⟨h16, IsPGroup.of_card (n := 4) (by rw [h16]; norm_num), ?_, ?_⟩, ?_, ?_⟩
  · rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  · rintro ⟨K, hKn, hKc, hle⟩
    have hs : DihedralGroup.sr (0 : ZMod 8) ∈ K := hle (mem_zpowers _)
    have hsub : ({1, .sr 0, .sr 2, .sr 4, .sr 6} : Finset (DihedralGroup 8)).image id
        ⊆ (K : Set (DihedralGroup 8)).toFinite.toFinset := by
      intro x hx
      rw [Finset.image_id] at hx
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe]
      have conj : ∀ j : ZMod 8, DihedralGroup.r j * .sr 0 * (DihedralGroup.r j)⁻¹ ∈ K :=
        fun j => hKn.conj_mem _ hs _
      have e2 : (DihedralGroup.sr 2 : DihedralGroup 8)
          = .r 7 * .sr 0 * (DihedralGroup.r 7)⁻¹ := by decide
      have e4 : (DihedralGroup.sr 4 : DihedralGroup 8)
          = .r 6 * .sr 0 * (DihedralGroup.r 6)⁻¹ := by decide
      have e6 : (DihedralGroup.sr 6 : DihedralGroup 8)
          = .r 5 * .sr 0 * (DihedralGroup.r 5)⁻¹ := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hs
      · rw [e2]; exact conj 7
      · rw [e4]; exact conj 6
      · rw [e6]; exact conj 5
    have h5 := Finset.card_le_card hsub
    have h6 : (({1, .sr 0, .sr 2, .sr 4, .sr 6} : Finset (DihedralGroup 8)).image id).card = 5 := by
      decide
    rw [h6, ← Set.ncard_eq_toFinset_card _ (K : Set (DihedralGroup 8)).toFinite] at h5
    have h7 : (K : Set (DihedralGroup 8)).ncard = 4 := by
      rw [← Nat.card_coe_set_eq]; exact hKc
    omega
  · let K : Subgroup (DihedralGroup 8) :=
      { carrier := {x | x = .r 0 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 4}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have h : ∀ a b : DihedralGroup 8, (a = .r 0 ∨ a = .r 4 ∨ a = .sr 0 ∨ a = .sr 4) →
              (b = .r 0 ∨ b = .r 4 ∨ b = .sr 0 ∨ b = .sr 4) →
              (a * b = .r 0 ∨ a * b = .r 4 ∨ a * b = .sr 0 ∨ a * b = .sr 4) := by decide
          exact fun {a b} ha hb => h a b ha hb
        inv_mem' := by
          have h : ∀ a : DihedralGroup 8, (a = .r 0 ∨ a = .r 4 ∨ a = .sr 0 ∨ a = .sr 4) →
              (a⁻¹ = .r 0 ∨ a⁻¹ = .r 4 ∨ a⁻¹ = .sr 0 ∨ a⁻¹ = .sr 4) := by decide
          exact fun {a} ha => h a ha }
    have hs : DihedralGroup.sr (0 : ZMod 8) ∈ K := Or.inr (Or.inr (Or.inl rfl))
    refine ⟨K, ?_, hs, fun hn => ?_⟩
    · have : (K : Set (DihedralGroup 8)) =
          (({.r 0, .r 4, .sr 0, .sr 4} : Finset (DihedralGroup 8)) : Set (DihedralGroup 8)) := by
        ext x
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rfl
      change Nat.card (K : Set (DihedralGroup 8)) = 4
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    · have h := hn.conj_mem _ hs (DihedralGroup.r 1)
      change _ = _ ∨ _ = _ ∨ _ = _ ∨ _ = _ at h
      revert h
      decide
  · intro p _ G _ _ hP hlt H k hH hk
    have hp : p.Prime := Fact.out
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    have hkn : k < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hn ▸ hk)
    by_cases hnorm : H.Normal
    · have hne : H ≠ ⊤ := by
        intro h
        rw [h, card_top] at hH
        omega
      obtain ⟨K, hK, hle, hKc⟩ := normal_step hP H hne
      exact ⟨K, hK, by rw [hKc, hH, pow_succ'], hle⟩
    have hnab : ¬ ∀ a b : G, a * b = b * a := by
      intro h
      exact hnorm ⟨fun x hx g => by rw [h g x, mul_inv_cancel_right]; exact hx⟩
    have hn3 : 3 ≤ n := by
      by_contra hc
      apply hnab
      have : n ≤ 2 := by omega
      interval_cases n
      · omega
      · have : IsCyclic G := isCyclic_of_prime_card (p := p) (by simpa using hn)
        let := this.commGroup
        exact fun a b => mul_comm a b
      · exact fun a b => (IsPGroup.isMulCommutative_of_card_eq_prime_sq hn).is_comm.comm a b
    have hp2 : p = 2 := by
      by_contra h
      have h3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have : 3 ^ 3 ≤ p ^ n :=
        (Nat.pow_le_pow_left h3 3).trans (Nat.pow_le_pow_right hp.pos hn3)
      omega
    subst hp2
    have hn' : n = 3 := by
      by_contra h
      have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hn'
    have hk0 : k ≠ 0 := by
      intro h
      subst h
      apply hnorm
      rw [H.eq_bot_of_card_eq (by simpa using hH)]
      infer_instance
    have hk2 : k ≠ 2 := by
      intro h
      subst h
      apply hnorm
      apply normal_of_index_eq_two
      have := H.card_mul_index
      rw [hH, hn] at this
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    have hZne : center G ≠ ⊥ := by
      have : Nontrivial G := by
        rw [← Finite.one_lt_card_iff_nontrivial, hn]; norm_num
      exact (nontrivial_iff_ne_bot _).mp hP.center_nontrivial
    obtain ⟨z, -, hzc, hz⟩ := exists_central_of_normal hP (center G) hZne
    have hZn : (zpowers z).Normal := ⟨fun x hx g => by
      have : x ∈ center G := zpowers_le.mpr hzc hx
      rw [mem_center_iff.mp this g, mul_inv_cancel_right]; exact hx⟩
    have hzH : z ∉ H := by
      intro h
      have : zpowers z = H :=
        eq_of_le_of_card_ge (zpowers_le.mpr h) (by rw [Nat.card_zpowers, hz, hH, pow_one])
      exact hnorm (this ▸ hZn)
    have hlt' : H < H ⊔ zpowers z := by
      refine lt_of_le_of_ne le_sup_left fun h => hzH ?_
      rw [h]
      exact Subgroup.mem_sup_right (mem_zpowers z)
    have hcard : Nat.card (H ⊔ zpowers z : Subgroup G) = 4 := by
      have hle4 : Nat.card (H ⊔ zpowers z : Subgroup G) ≤ 4 := by
        have h1 : Nat.card (H ⊔ zpowers z : Subgroup G)
            ≤ Nat.card H * Nat.card (zpowers z) := by
          rw [← Nat.card_prod]
          refine Nat.card_le_card_of_surjective (fun t =>
            ⟨(t.1 : G) * (t.2 : G), mul_mem_sup t.1.2 t.2.2⟩) ?_
          rintro ⟨x, hx⟩
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hx
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        rwa [hH, Nat.card_zpowers, hz] at h1
      obtain ⟨b, hb, hb'⟩ := (Nat.dvd_prime_pow hp).mp
        (hn ▸ card_subgroup_dvd_card (H ⊔ zpowers z))
      have hb2 : 2 ≤ b := by
        by_contra hc
        refine hlt'.ne (eq_of_le_of_card_ge hlt'.le ?_)
        rw [hH, hb']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
      omega
    refine ⟨H ⊔ zpowers z, ?_, by rw [hcard]; norm_num, le_sup_left⟩
    apply normal_of_index_eq_two
    have := (H ⊔ zpowers z).card_mul_index
    rw [hcard, hn] at this
    omega

/-! ### Exercise 16 -/

abbrev C (p : ℕ) := Multiplicative (ZMod p)

/-- Homomorphisms to `C_p` are counted by their values on `m` generators which have coordinates. -/
theorem card_hom {G : Type*} [Group G] {p m : ℕ} [NeZero p] (π : G →* Multiplicative (Fin m → ZMod p))
    (g : Fin m → G) (hπ : ∀ i, π (g i) = .ofAdd (Pi.single i 1))
    (hg : Subgroup.closure (Set.range g) = ⊤) : Nat.card (G →* C p) = p ^ m := by
  let χ : (Fin m → ZMod p) → (G →* C p) := fun v =>
    (AddMonoidHom.toMultiplicative
      (∑ i, (AddMonoidHom.mulLeft (v i)).comp (Pi.evalAddMonoidHom (fun _ => ZMod p) i))).comp π
  have hχ : ∀ v i, χ v (g i) = .ofAdd (v i) := by
    intro v i
    simp [χ, hπ, Pi.single_apply]
  have hb : Function.Bijective χ := by
    constructor
    · intro v w h
      funext i
      have := congrArg (fun f : G →* C p => f (g i)) h
      simpa [hχ] using this
    · intro f
      refine ⟨fun i => (f (g i)).toAdd, ?_⟩
      apply MonoidHom.eq_of_eqOn_dense hg
      rintro x ⟨i, rfl⟩
      rw [hχ, ofAdd_toAdd]
  rw [← Nat.card_congr (Equiv.ofBijective χ hb), Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem card_ne_one {G : Type*} [Group G] [Finite G] {p : ℕ} [NeZero p] {N : ℕ}
    (h : Nat.card (G →* C p) = N) : Nat.card {f : G →* C p // f ≠ 1 ∧ True} = N - 1 := by
  classical
  have : Finite (G →* C p) := Finite.of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite (G →* C p)
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun f : G →* C p => f ≠ 1) (by simp)),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, h]

open DihedralGroup in
/-- `x.grp.pgroups.subgroups-of-every-order.16.solution`. -/
theorem c2_times_d4 :
    (∀ z : C 2 × DihedralGroup 4, z ∈ center (C 2 × DihedralGroup 4) ↔
      z = (1, r 0) ∨ z = (.ofAdd 1, r 0) ∨ z = (1, r 2) ∨ z = (.ofAdd 1, r 2)) ∧
    Nat.card {H : Subgroup (C 2 × DihedralGroup 4) //
      H.Normal ∧ Nat.card H = 8 ∧ center _ ≤ H} = 3 ∧
    Nat.card {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8} = 7 ∧
    (∀ H : Subgroup (C 2 × DihedralGroup 4), Nat.card H = 8 → H.Normal) ∧
    ((MonoidHom.fst (C 2) (DihedralGroup 4)).ker.Normal ∧
      (∀ z, z ∈ (MonoidHom.fst (C 2) (DihedralGroup 4)).ker ↔ z.1 = 1) ∧
      Nat.card (MonoidHom.fst (C 2) (DihedralGroup 4)).ker = 8 ∧
      (Multiplicative.ofAdd (1 : ZMod 2), (r 0 : DihedralGroup 4))
        ∉ (MonoidHom.fst (C 2) (DihedralGroup 4)).ker) ∧
    Nat.card {H : Subgroup (C 2 × DihedralGroup 4) //
      H.Normal ∧ Nat.card H = 8 ∧ ¬ center _ ≤ H} = 4 := by
  have hGc : Nat.card (C 2 × DihedralGroup 4) = 16 := by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hidx : ∀ H : Subgroup (C 2 × DihedralGroup 4), Nat.card H = 8 ↔ H.index = 2 := by
    intro H
    have := H.card_mul_index
    rw [hGc] at this
    constructor
    · intro h; rw [h] at this; omega
    · intro h; rw [h] at this; omega
  have hcenter : ∀ z : C 2 × DihedralGroup 4, z ∈ center (C 2 × DihedralGroup 4) ↔
      z = (1, r 0) ∨ z = (.ofAdd 1, r 0) ∨ z = (1, r 2) ∨ z = (.ofAdd 1, r 2) := by
    intro z
    rw [mem_center_iff]
    revert z
    decide
  let π : C 2 × DihedralGroup 4 →* Multiplicative (Fin 3 → ZMod 2) :=
    MonoidHom.mk' (fun z => .ofAdd ![z.1.toAdd,
      match z.2 with | .r i => ((i.val : ℕ) : ZMod 2) | .sr i => ((i.val : ℕ) : ZMod 2),
      match z.2 with | .r _ => 0 | .sr _ => 1]) (by decide)
  let g : Fin 3 → C 2 × DihedralGroup 4 := ![(.ofAdd 1, r 0), (1, r 1), (1, sr 0)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 2 × DihedralGroup 4, ∃ a : Fin 2, ∃ b : Fin 4, ∃ c : Fin 2,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) * g 2 ^ (c : ℕ) := by decide
    obtain ⟨a, b, c, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)) (pow_mem (hm 2) _)
  have hhom : Nat.card (C 2 × DihedralGroup 4 →* C 2) = 8 :=
    card_hom π g (by decide) hg
  have cnt : ∀ (P : Subgroup (C 2 × DihedralGroup 4) → Prop),
      Nat.card {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8 ∧ P H}
        = Nat.card {f : C 2 × DihedralGroup 4 →* C 2 // f ≠ 1 ∧ P f.ker} := by
    intro P
    have := card_index_p (G := C 2 × DihedralGroup 4) 2 P
    simp only [Nat.add_one_sub_one, mul_one] at this
    rw [← this]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun H => by rw [hidx])
  have h7 : Nat.card {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8} = 7 := by
    have h1 := cnt (fun _ => True)
    rw [card_ne_one hhom] at h1
    simpa using h1
  have h3 : Nat.card {H : Subgroup (C 2 × DihedralGroup 4) //
      H.Normal ∧ Nat.card H = 8 ∧ center _ ≤ H} = 3 := by
    rw [cnt (fun H => center _ ≤ H)]
    have : Finite (C 2 × DihedralGroup 4 →* C 2) := Finite.of_injective _ DFunLike.coe_injective
    have hiff : ∀ f : C 2 × DihedralGroup 4 →* C 2,
        center _ ≤ f.ker ↔ f (g 0) = 1 := by
      intro f
      constructor
      · intro h
        exact h ((hcenter _).mpr (Or.inr (Or.inl rfl)))
      · intro h z hz
        have hsq : ∀ y : C 2, y * y = 1 := by decide
        have hr2 : f (1, r 2) = 1 := by
          have : ((1, r 2) : C 2 × DihedralGroup 4) = g 1 * g 1 := by decide
          rw [this, map_mul]; exact hsq _
        have h0 : f (1, r 0) = 1 := by
          have : ((1, r 0) : C 2 × DihedralGroup 4) = 1 := by decide
          rw [this, map_one]
        have h02 : f (.ofAdd 1, r 2) = 1 := by
          have : ((.ofAdd 1, r 2) : C 2 × DihedralGroup 4) = g 0 * (1, r 2) := by decide
          rw [this, map_mul, h, hr2, mul_one]
        rw [MonoidHom.mem_ker]
        rcases (hcenter z).mp hz with rfl | rfl | rfl | rfl
        exacts [h0, h, hr2, h02]
    have e : {f : (C 2 × DihedralGroup 4) →* C 2 // f ≠ 1 ∧ center _ ≤ f.ker} ⊕ {f : (C 2 × DihedralGroup 4) →* C 2 // f = 1}
        ≃ {f : (C 2 × DihedralGroup 4) →* C 2 // f (g 0) = 1} := by
      classical
      refine
        { toFun := Sum.elim (fun f => ⟨f.1, (hiff _).mp f.2.2⟩)
            (fun f => ⟨f.1, by rw [f.2]; rfl⟩)
          invFun := fun f => if h : f.1 = 1 then .inr ⟨f.1, h⟩
            else .inl ⟨f.1, h, (hiff _).mpr f.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro (⟨f, hf, hf'⟩ | ⟨f, hf⟩)
        · simp [hf]
        · simp [hf]
      · rintro ⟨f, hf⟩
        by_cases h : f = 1 <;> simp [h]
    -- homomorphisms killing `t` are determined by their values on `r` and `s`
    have h4 : Nat.card {f : (C 2 × DihedralGroup 4) →* C 2 // f (g 0) = 1} = 4 := by
      let π2 : DihedralGroup 4 →* Multiplicative (Fin 2 → ZMod 2) :=
        MonoidHom.mk' (fun z => .ofAdd ![
          match z with | .r i => ((i.val : ℕ) : ZMod 2) | .sr i => ((i.val : ℕ) : ZMod 2),
          match z with | .r _ => 0 | .sr _ => 1]) (by decide)
      let g2 : Fin 2 → DihedralGroup 4 := ![r 1, sr 0]
      have hg2 : Subgroup.closure (Set.range g2) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have key : ∀ x : DihedralGroup 4, ∃ b : Fin 4, ∃ c : Fin 2,
            x = g2 0 ^ (b : ℕ) * g2 1 ^ (c : ℕ) := by decide
        obtain ⟨b, c, rfl⟩ := key x
        have hm : ∀ i, g2 i ∈ Subgroup.closure (Set.range g2) := fun i => subset_closure ⟨i, rfl⟩
        exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
      have hD : Nat.card (DihedralGroup 4 →* C 2) = 4 := card_hom π2 g2 (by decide) hg2
      refine Eq.trans ?_ hD
      refine Nat.card_congr
        { toFun := fun f => f.1.comp (MonoidHom.inr _ _)
          invFun := fun f => ⟨f.comp (MonoidHom.snd _ _), by
            show f (g 0).2 = 1
            have : (g 0).2 = 1 := by decide
            rw [this, map_one]⟩
          left_inv := ?_
          right_inv := fun f => rfl }
      rintro ⟨f, hf⟩
      apply Subtype.ext
      refine MonoidHom.ext fun ⟨a, d⟩ => ?_
      have ha : ∀ a : C 2, a = 1 ∨ a = .ofAdd 1 := by decide
      show f (1, d) = f (a, d)
      rcases ha a with rfl | rfl
      · rfl
      · have : ((.ofAdd 1, d) : (C 2 × DihedralGroup 4)) = g 0 * (1, d) := by
          refine Prod.ext ?_ ?_
          · show Multiplicative.ofAdd 1 = Multiplicative.ofAdd (1 : ZMod 2) * 1
            rw [mul_one]
          · show d = r 0 * d
            rw [r_zero, one_mul]
        rw [this, map_mul, hf, one_mul]
    have : Finite ((C 2 × DihedralGroup 4) →* C 2) := Finite.of_injective _ DFunLike.coe_injective
    have h5 := Nat.card_congr e
    rw [Nat.card_sum] at h5
    have h6 : Nat.card {f : (C 2 × DihedralGroup 4) →* C 2 // f = 1} = 1 := Nat.card_unique
    omega
  refine ⟨hcenter, h3, h7, ?_, ⟨inferInstance, fun z => Iff.rfl, ?_, ?_⟩, ?_⟩
  · intro H hH
    exact normal_of_index_eq_two ((hidx H).mp hH)
  · have e : (MonoidHom.fst (C 2) (DihedralGroup 4)).ker ≃ DihedralGroup 4 :=
      { toFun := fun z => z.1.2
        invFun := fun d => ⟨(1, d), rfl⟩
        left_inv := fun ⟨⟨a, d⟩, h⟩ => by
          have : a = 1 := h
          subst this; rfl
        right_inv := fun d => rfl }
    rw [Nat.card_congr e, DihedralGroup.nat_card]
  · rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1
    decide
  · classical
    have := Fintype.ofFinite (Subgroup (C 2 × DihedralGroup 4))
    have e : {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8 ∧ center _ ≤ H}
        ⊕ {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8 ∧ ¬ center _ ≤ H}
        ≃ {H : Subgroup (C 2 × DihedralGroup 4) // H.Normal ∧ Nat.card H = 8} := by
      refine
        { toFun := Sum.elim (fun H => ⟨H.1, H.2.1, H.2.2.1⟩) (fun H => ⟨H.1, H.2.1, H.2.2.1⟩)
          invFun := fun H => if h : center _ ≤ H.1 then .inl ⟨H.1, H.2.1, H.2.2, h⟩
            else .inr ⟨H.1, H.2.1, H.2.2, h⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro (⟨H, h1, h2, h⟩ | ⟨H, h1, h2, h⟩) <;> simp [h]
      · rintro ⟨H, h1, h2⟩
        by_cases h : center _ ≤ H <;> simp [h]
    have h5 := Nat.card_congr e
    rw [Nat.card_sum, h3, h7] at h5
    omega

/-! ### Exercise 13 -/

/-- Normal subgroups of order `p`, counted by the central elements of order `p`. -/
theorem card_normal_order_p {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} * (p - 1)
      = Nat.card {x : G // x ∈ center G ∧ x ^ p = 1 ∧ x ≠ 1} := by
  have h1 := card_subgroups_of_prime_order (center G) p
  have hcard : ∀ K : Subgroup (center G), Nat.card (K.map (center G).subtype) = Nat.card K :=
    fun K => card_map_of_injective (center G).subtype_injective
  have hn : ∀ K : Subgroup (center G), (K.map (center G).subtype).Normal := by
    intro K
    constructor
    intro x hx g
    have : x ∈ center G := map_subtype_le K hx
    rw [mem_center_iff.mp this g, mul_inv_cancel_right]
    exact hx
  have e1 : {K : Subgroup (center G) // Nat.card K = p}
      ≃ {H : Subgroup G // H.Normal ∧ Nat.card H = p} := by
    refine Equiv.ofBijective (fun K => ⟨K.1.map (center G).subtype, hn _, by rw [hcard, K.2]⟩)
      ⟨fun a b h => Subtype.ext (map_injective (center G).subtype_injective
        (congrArg Subtype.val h)), ?_⟩
    rintro ⟨H, hH, hc⟩
    have hle := le_center_of_card hG H hc
    have : (H.subgroupOf (center G)).map (center G).subtype = H := map_subgroupOf_eq_of_le hle
    refine ⟨⟨H.subgroupOf (center G), ?_⟩, Subtype.ext this⟩
    rw [← hcard, this, hc]
  have e2 : {x : center G // orderOf x = p} ≃ {x : G // x ∈ center G ∧ x ^ p = 1 ∧ x ≠ 1} := by
    have h : ∀ x : center G, orderOf x = p ↔ (x : G) ^ p = 1 ∧ (x : G) ≠ 1 := by
      intro x
      rw [← orderOf_coe, orderOf_eq_prime_iff]
    exact (Equiv.subtypeEquivRight h).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ center G) fun y : G => y ^ p = 1 ∧ y ≠ 1)
  rw [← Nat.card_congr e1, h1, Nat.card_congr e2]

/-- Part (c): the number of normal subgroups of order `p` is `1 + p + ... + p ^ (r - 1)`. -/
theorem normal_order_p_mod {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    ∃ r, 1 ≤ r ∧
      Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} = ∑ i ∈ Finset.range r, p ^ i ∧
      Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hG
  let E : Subgroup (center G) :=
    { carrier := {x | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} (ha : a ^ p = 1) (hb : b ^ p = 1) => by
        have hab : Commute a b := Subtype.ext (mem_center_iff.mp b.2 a)
        show (a * b) ^ p = 1
        rw [hab.mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} (ha : a ^ p = 1) => show a⁻¹ ^ p = 1 by rw [inv_pow, ha, inv_one] }
  have hE : IsPGroup p E := (hP.to_subgroup (center G)).to_subgroup E
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hE
  have hmem : ∀ x : center G, x ∈ E ↔ (x : G) ^ p = 1 := by
    intro x
    change x ^ p = 1 ↔ _
    rw [← SubmonoidClass.coe_pow, OneMemClass.coe_eq_one]
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hG]; exact Nat.one_lt_pow (by omega) hp.one_lt
  have htop : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  obtain ⟨z, -, hzc, hz⟩ := exists_central_of_normal hP ⊤ htop
  have hz' := orderOf_eq_prime_iff.mp hz
  have hr1 : 1 ≤ r := by
    by_contra h
    have h0 : r = 0 := by omega
    rw [h0, pow_zero] at hr
    have : (⟨z, hzc⟩ : center G) ∈ E := (hmem _).mpr hz'.1
    rw [E.eq_bot_of_card_eq hr, mem_bot] at this
    exact hz'.2 (congrArg Subtype.val this)
  have e : {x : G // x ∈ center G ∧ x ^ p = 1 ∧ x ≠ 1} ≃ {x : E // x ≠ 1} :=
    { toFun := fun x => ⟨⟨⟨x.1, x.2.1⟩, (hmem _).mpr x.2.2.1⟩,
        fun h => x.2.2.2 (congrArg (fun t : E => ((t : center G) : G)) h)⟩
      invFun := fun y => ⟨((y.1 : center G) : G), (y.1 : center G).2, (hmem _).mp y.1.2,
        fun h => y.2 (Subtype.ext (Subtype.ext h))⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have h1 := card_normal_order_p hP
  have h2 : Nat.card {x : E // x ≠ 1} = p ^ r - 1 := by
    classical
    have := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hr]
  rw [Nat.card_congr e, h2] at h1
  have h3 : Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p}
      = ∑ i ∈ Finset.range r, p ^ i := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
    rw [h1, geom_sum_mul_of_one_le hp.one_lt.le]
  refine ⟨r, hr1, h3, ?_⟩
  rw [h3]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr1
  rw [Finset.sum_range_succ']
  have : p ∣ ∑ i ∈ Finset.range s, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  simpa using ((Nat.modEq_zero_iff_dvd.mpr this).add_right 1)

/-- The numbers of normal subgroups of orders `1, p, p ^ 2, p ^ 3`. -/
def Counts (G : Type*) [Group G] (p a b : ℕ) : Prop :=
  Nat.card G = p ^ 3 ∧
  Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = 1} = 1 ∧
  Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} = a ∧
  Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p ^ 2} = b ∧
  Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p ^ 3} = 1

theorem counts_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p m a b : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ 3) (hom : Nat.card (G →* C p) = p ^ m)
    (ha : (Finset.univ.filter fun x : G => (∀ g, g * x = x * g) ∧ x ^ p = 1 ∧ x ≠ 1).card
      = a * (p - 1))
    (hb : p ^ m - 1 = b * (p - 1)) : Counts G p a b := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  refine ⟨hG, ?_, ?_, ?_, ?_⟩
  · have : ∀ H : Subgroup G, H.Normal ∧ Nat.card H = 1 ↔ H = ⊥ := by
      intro H
      refine ⟨fun h => H.eq_bot_of_card_eq h.2, ?_⟩
      rintro rfl
      exact ⟨inferInstance, card_bot⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    exact Nat.card_unique
  · apply Nat.eq_of_mul_eq_mul_right hpos
    rw [card_normal_order_p (IsPGroup.of_card hG), ← ha, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1
  · have hidx : ∀ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ 2 ↔
        H.Normal ∧ H.index = p ∧ True := by
      intro H
      have h := H.card_mul_index
      rw [hG, pow_succ p 2] at h
      refine and_congr_right fun _ => ⟨fun h2 => ?_, fun h2 => ?_⟩
      · rw [h2] at h
        exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h, trivial⟩
      · rw [h2.1] at h
        exact Nat.eq_of_mul_eq_mul_right hp.pos h
    rw [Nat.card_congr (Equiv.subtypeEquivRight hidx)]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [card_index_p p (fun _ => True), card_ne_one hom, hb]
  · have : ∀ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ 3 ↔ H = ⊤ := by
      intro H
      refine ⟨fun h => eq_top_of_card_eq _ (by rw [h.2, hG]), ?_⟩
      rintro rfl
      exact ⟨inferInstance, by rw [card_top, hG]⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    exact Nat.card_unique

/-- The Heisenberg group over `F_3`. -/
@[ext] structure Heisenberg where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

namespace Heisenberg
instance : Mul Heisenberg := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heisenberg := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩
instance : Group Heisenberg :=
  Group.ofLeftAxioms
    (fun x y z => by
      apply Heisenberg.ext
      · show x.a + y.a + z.a = x.a + (y.a + z.a)
        ring
      · show x.b + y.b + z.b = x.b + (y.b + z.b)
        ring
      · show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
          = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
        ring)
    (fun x => by
      apply Heisenberg.ext
      · exact zero_add _
      · exact zero_add _
      · show 0 + x.c + 0 * x.b = x.c
        ring)
    (fun x => by
      apply Heisenberg.ext
      · exact neg_add_cancel _
      · exact neg_add_cancel _
      · show -x.c + x.a * x.b + x.c + -x.a * x.b = 0
        ring)
def equiv : Heisenberg ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
  ⟨fun x => (x.a, x.b, x.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype Heisenberg := Fintype.ofEquiv _ equiv.symm
end Heisenberg

/-- `C_9 ⋊ C_3`, a generator of `C_3` acting by `x ↦ x ^ 4` (written additively, `x ↦ 4 x`). -/
@[ext] structure Semi where
  x : ZMod 9
  y : ZMod 3
  deriving DecidableEq

namespace Semi
def act (y : ZMod 3) : ZMod 9 := 4 ^ y.val
theorem act_add : ∀ y z : ZMod 3, act (y + z) = act y * act z := by decide
theorem act_zero : act 0 = 1 := by decide
instance : Mul Semi := ⟨fun s t => ⟨s.x + act s.y * t.x, s.y + t.y⟩⟩
instance : One Semi := ⟨⟨0, 0⟩⟩
instance : Inv Semi := ⟨fun s => ⟨-(act (-s.y) * s.x), -s.y⟩⟩
instance : Group Semi :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply Semi.ext
      · show a.x + act a.y * b.x + act (a.y + b.y) * c.x
          = a.x + act a.y * (b.x + act b.y * c.x)
        rw [act_add]; ring
      · show a.y + b.y + c.y = a.y + (b.y + c.y)
        ring)
    (fun a => by
      apply Semi.ext
      · show 0 + act 0 * a.x = a.x
        rw [act_zero]; ring
      · exact zero_add _)
    (fun a => by
      apply Semi.ext
      · show -(act (-a.y) * a.x) + act (-a.y) * a.x = 0
        ring
      · exact neg_add_cancel _)
def equiv : Semi ≃ ZMod 9 × ZMod 3 :=
  ⟨fun s => (s.x, s.y), fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype Semi := Fintype.ofEquiv _ equiv.symm
end Semi

set_option maxRecDepth 20000 in
theorem counts_C8 : Counts (C 8) 2 1 1 := by
  let π : C 8 →* Multiplicative (Fin 1 → ZMod 2) :=
    MonoidHom.mk' (fun x => .ofAdd ![((x.toAdd.val : ℕ) : ZMod 2)]) (by decide)
  let g : Fin 1 → C 8 := ![(.ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 8, ∃ a : Fin 8,
        x = g 0 ^ (a : ℕ) := by decide
    obtain ⟨a, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact pow_mem (hm 0) _
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine counts_of (m := 1) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i; fin_cases j; rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_C4C2 : Counts (C 4 × C 2) 2 3 3 := by
  let π : C 4 × C 2 →* Multiplicative (Fin 2 → ZMod 2) :=
    MonoidHom.mk' (fun x => .ofAdd ![((x.1.toAdd.val : ℕ) : ZMod 2), x.2.toAdd]) (by decide)
  let g : Fin 2 → C 4 × C 2 := ![(.ofAdd 1, 1), (1, .ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 4 × C 2, ∃ a : Fin 4, ∃ b : Fin 2,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) := by decide
    obtain ⟨a, b, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_C2C2C2 : Counts (C 2 × C 2 × C 2) 2 7 7 := by
  let π : C 2 × C 2 × C 2 →* Multiplicative (Fin 3 → ZMod 2) :=
    MonoidHom.mk' (fun x => .ofAdd ![x.1.toAdd, x.2.1.toAdd, x.2.2.toAdd]) (by decide)
  let g : Fin 3 → C 2 × C 2 × C 2 := ![(.ofAdd 1, 1, 1), (1, .ofAdd 1, 1), (1, 1, .ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 2 × C 2 × C 2, ∃ a : Fin 2, ∃ b : Fin 2, ∃ c : Fin 2,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) * g 2 ^ (c : ℕ) := by decide
    obtain ⟨a, b, c, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)) (pow_mem (hm 2) _)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine counts_of (m := 3) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_D4 : Counts (DihedralGroup 4) 2 1 3 := by
  let π : DihedralGroup 4 →* Multiplicative (Fin 2 → ZMod 2) :=
    MonoidHom.mk' (fun x => .ofAdd ![match x with | .r i => ((i.val : ℕ) : ZMod 2) | .sr i => ((i.val : ℕ) : ZMod 2),
      match x with | .r _ => 0 | .sr _ => 1]) (by decide)
  let g : Fin 2 → DihedralGroup 4 := ![(.r 1), (.sr 0)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : DihedralGroup 4, ∃ a : Fin 4, ∃ b : Fin 2,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) := by decide
    obtain ⟨a, b, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [DihedralGroup.nat_card]; norm_num) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_Q8 : Counts (QuaternionGroup 2) 2 1 3 := by
  let π : QuaternionGroup 2 →* Multiplicative (Fin 2 → ZMod 2) :=
    MonoidHom.mk' (fun x => .ofAdd ![match x with | .a i => ((i.val : ℕ) : ZMod 2) | .xa i => ((i.val : ℕ) : ZMod 2),
      match x with | .a _ => 0 | .xa _ => 1]) (by decide)
  let g : Fin 2 → QuaternionGroup 2 := ![(.a 1), (.xa 0)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : QuaternionGroup 2, ∃ a : Fin 4, ∃ b : Fin 2,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) := by decide
    obtain ⟨a, b, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_C27 : Counts (C 27) 3 1 1 := by
  let π : C 27 →* Multiplicative (Fin 1 → ZMod 3) :=
    MonoidHom.mk' (fun x => .ofAdd ![((x.toAdd.val : ℕ) : ZMod 3)]) (by decide)
  let g : Fin 1 → C 27 := ![(.ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 27, ∃ a : Fin 27,
        x = g 0 ^ (a : ℕ) := by decide
    obtain ⟨a, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact pow_mem (hm 0) _
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine counts_of (m := 1) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i; fin_cases j; rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_C9C3 : Counts (C 9 × C 3) 3 4 4 := by
  let π : C 9 × C 3 →* Multiplicative (Fin 2 → ZMod 3) :=
    MonoidHom.mk' (fun x => .ofAdd ![((x.1.toAdd.val : ℕ) : ZMod 3), x.2.toAdd]) (by decide)
  let g : Fin 2 → C 9 × C 3 := ![(.ofAdd 1, 1), (1, .ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 9 × C 3, ∃ a : Fin 9, ∃ b : Fin 3,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) := by decide
    obtain ⟨a, b, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_C3C3C3 : Counts (C 3 × C 3 × C 3) 3 13 13 := by
  let π : C 3 × C 3 × C 3 →* Multiplicative (Fin 3 → ZMod 3) :=
    MonoidHom.mk' (fun x => .ofAdd ![x.1.toAdd, x.2.1.toAdd, x.2.2.toAdd]) (by decide)
  let g : Fin 3 → C 3 × C 3 × C 3 := ![(.ofAdd 1, 1, 1), (1, .ofAdd 1, 1), (1, 1, .ofAdd 1)]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : C 3 × C 3 × C 3, ∃ a : Fin 3, ∃ b : Fin 3, ∃ c : Fin 3,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) * g 2 ^ (c : ℕ) := by decide
    obtain ⟨a, b, c, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)) (pow_mem (hm 2) _)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine counts_of (m := 3) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_Heis : Counts (Heisenberg) 3 1 4 := by
  let π : Heisenberg →* Multiplicative (Fin 2 → ZMod 3) :=
    MonoidHom.mk' (fun x => .ofAdd ![x.a, x.b]) (by decide)
  let g : Fin 2 → Heisenberg := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : Heisenberg, ∃ a : Fin 3, ∃ b : Fin 3, ∃ c : Fin 3,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) * (g 0 * g 1 * (g 0)⁻¹ * (g 1)⁻¹) ^ (c : ℕ) := by decide
    obtain ⟨a, b, c, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _))
      (pow_mem (mul_mem (mul_mem (mul_mem (hm 0) (hm 1)) (inv_mem (hm 0))) (inv_mem (hm 1))) _)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

set_option maxRecDepth 20000 in
theorem counts_Semi : Counts (Semi) 3 1 4 := by
  let π : Semi →* Multiplicative (Fin 2 → ZMod 3) :=
    MonoidHom.mk' (fun x => .ofAdd ![((x.x.val : ℕ) : ZMod 3), x.y]) (by decide)
  let g : Fin 2 → Semi := ![⟨1, 0⟩, ⟨0, 1⟩]
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : Semi, ∃ a : Fin 9, ∃ b : Fin 3,
        x = g 0 ^ (a : ℕ) * g 1 ^ (b : ℕ) := by decide
    obtain ⟨a, b, rfl⟩ := key x
    have hm : ∀ i, g i ∈ Subgroup.closure (Set.range g) := fun i => subset_closure ⟨i, rfl⟩
    exact mul_mem (pow_mem (hm 0) _) (pow_mem (hm 1) _)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine counts_of (m := 2) (by rw [Nat.card_eq_fintype_card]; rfl) (card_hom π g (fun i => congrArg Multiplicative.ofAdd (funext fun j => by
    fin_cases i <;> fin_cases j <;> rfl)) hg) ?_ (by norm_num)
  decide

/-- `x.grp.pgroups.subgroups-of-every-order.13.solution`. -/
theorem counting :
    (Counts (C 8) 2 1 1 ∧ Counts (C 4 × C 2) 2 3 3 ∧ Counts (C 2 × C 2 × C 2) 2 7 7 ∧
      Counts (DihedralGroup 4) 2 1 3 ∧ Counts (QuaternionGroup 2) 2 1 3) ∧
    (Counts (C 27) 3 1 1 ∧ Counts (C 9 × C 3) 3 4 4 ∧ Counts (C 3 × C 3 × C 3) 3 13 13 ∧
      (Counts Heisenberg 3 1 4 ∧ ¬ ∀ x y : Heisenberg, x * y = y * x) ∧
      (Counts Semi 3 1 4 ∧ ¬ ∀ x y : Semi, x * y = y * x)) ∧
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], Nat.card G = p ^ n → 1 ≤ n →
      ∃ r, 1 ≤ r ∧
        Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} = ∑ i ∈ Finset.range r, p ^ i ∧
        Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = p} ≡ 1 [MOD p]) := by
  refine ⟨⟨counts_C8, counts_C4C2, counts_C2C2C2, counts_D4, counts_Q8⟩,
    ⟨counts_C27, counts_C9C3, counts_C3C3C3, ⟨counts_Heis, ?_⟩, ⟨counts_Semi, ?_⟩⟩,
    fun p n _ G _ _ hG hn => normal_order_p_mod hG hn⟩
  · intro h
    exact absurd (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) (by decide)
  · intro h
    exact absurd (h ⟨1, 0⟩ ⟨0, 1⟩) (by decide)

end Arche.Lessons.Sol.L6.B05
