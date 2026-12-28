import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups

/-! Certificates for the solutions of the exercises on groups of order `p ^ 2`. -/

namespace Arche.Lessons.Sol.L6.B02

open Subgroup
open Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups

/-- A non-cyclic group of order `p ^ 2` is `C_p × C_p`; a cyclic one is `C_{p^2}`. -/
lemma classify {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  by_cases hc : IsCyclic G
  · exact Or.inl ⟨(hG ▸ zmodCyclicMulEquiv hc).symm⟩
  right
  let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hG
  have killed (x : G) : x ^ p = 1 := by
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ orderOf_dvd_natCard x)
    apply orderOf_dvd_iff_pow_eq_one.mp
    interval_cases k
    · rw [h, pow_zero]; exact one_dvd _
    · rw [h, pow_one]
    · exact absurd (isCyclic_of_orderOf_eq_card x (h.trans hG.symm)) hc
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hG]; exact Nat.one_lt_pow two_ne_zero hp.one_lt)
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have : ∃ b : G, b ∉ zpowers a := by
    by_contra! h
    exact hc ⟨a, h⟩
  obtain ⟨b, hb⟩ := this
  have hk (x : G) : (zmultiplesHom (Additive G) (Additive.ofMul x)) (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, killed, ofMul_one]
  let fa : ZMod p →+ Additive G := ZMod.lift p ⟨_, hk a⟩
  let fb : ZMod p →+ Additive G := ZMod.lift p ⟨_, hk b⟩
  have fa1 : fa 1 = Additive.ofMul a := by
    have := ZMod.lift_coe p ⟨_, hk a⟩ 1
    rw [Int.cast_one] at this
    exact this.trans (one_zsmul _)
  have fb1 : fb 1 = Additive.ofMul b := by
    have := ZMod.lift_coe p ⟨_, hk b⟩ 1
    rw [Int.cast_one] at this
    exact this.trans (one_zsmul _)
  let f : ZMod p × ZMod p →+ Additive G := fa.coprod fb
  have smul (c : ZMod p) (v : ZMod p × ZMod p) (h : f v = 0) : f (c • v) = 0 := by
    have : c • v = c.val • v := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [this, map_nsmul, h, smul_zero]
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨i, j⟩ h
    by_cases hj : j = 0
    · by_cases hi : i = 0
      · rw [hi, hj]; rfl
      have := smul i⁻¹ _ h
      rw [hj, Prod.smul_mk, smul_eq_mul, smul_zero, inv_mul_cancel₀ hi] at this
      have e : fa 1 = 0 := by simpa [f] using this
      rw [fa1] at e
      exact absurd (ofMul_eq_zero.mp e) ha
    · have := smul j⁻¹ _ h
      rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hj] at this
      generalize j⁻¹ * i = c at this
      have e : fa c + fb 1 = 0 := by simpa [f] using this
      have e1 : fa c = c.val • fa 1 := by
        rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
      rw [e1, fa1, fb1] at e
      have e2 : a ^ c.val * b = 1 := congrArg Additive.toMul e
      have e3 : b = (a ^ c.val)⁻¹ := eq_inv_of_mul_eq_one_right e2
      exact absurd (e3 ▸ inv_mem (pow_mem (mem_zpowers a) _)) hb
  have bij : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    rw [Nat.card_prod, Nat.card_zmod, ← sq]
    exact hG.symm
  exact ⟨(AddEquiv.toMultiplicativeLeft (AddEquiv.ofBijective f bij)).symm⟩

lemma not_iso {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod p × ZMod p)) := by
  rintro ⟨e⟩
  have h : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p = 1 := by
    apply e.injective
    rw [map_pow, map_one e]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext <;> simp
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_ofAdd, nsmul_one, toAdd_one, ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd hp.pos h'
  nlinarith [hp.one_lt]

lemma ord_zmod (n : ℕ) [NeZero n] (x : ZMod n) : addOrderOf x = n / Nat.gcd n x.val := by
  rw [← ZMod.addOrderOf_coe x.val (NeZero.ne n), ZMod.natCast_zmod_val]

lemma ord_prod (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) :
    addOrderOf x = Nat.lcm (n / Nat.gcd n x.1.val) (n / Nat.gcd n x.2.val) := by
  rw [Prod.addOrderOf, ord_zmod, ord_zmod]

/-- x.grp.pgroups.order-p-squared.01.solution -/
theorem sol01 :
    (Nat.card {x : ZMod 9 // addOrderOf x = 1} = 1 ∧
      Nat.card {x : ZMod 9 // addOrderOf x = 3} = 2 ∧
      Nat.card {x : ZMod 9 // addOrderOf x = 9} = 6) ∧
    (Nat.card {x : ZMod 3 × ZMod 3 // addOrderOf x = 1} = 1 ∧
      Nat.card {x : ZMod 3 × ZMod 3 // addOrderOf x = 3} = 8) ∧
    (Nat.card {x : ZMod 25 // addOrderOf x = 1} = 1 ∧
      Nat.card {x : ZMod 25 // addOrderOf x = 5} = 4 ∧
      Nat.card {x : ZMod 25 // addOrderOf x = 25} = 20) ∧
    (Nat.card {x : ZMod 5 × ZMod 5 // addOrderOf x = 1} = 1 ∧
      Nat.card {x : ZMod 5 × ZMod 5 // addOrderOf x = 5} = 24) ∧
    (∀ p : ℕ, p = 3 ∨ p = 5 →
      Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 ∧
      Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 ∧
      ¬ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod p × ZMod p)) ∧
      ∀ (G : Type*) [Group G], Nat.card G = p ^ 2 →
        Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
          Nonempty (G ≃* Multiplicative (ZMod p × ZMod p))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ord_zmod, Nat.card_eq_fintype_card]; decide
  · simp only [ord_prod, Nat.card_eq_fintype_card]; decide
  · simp only [ord_zmod, Nat.card_eq_fintype_card]; decide
  · simp only [ord_prod, Nat.card_eq_fintype_card]; decide
  · intro p hp
    have pr : p.Prime := by rcases hp with rfl | rfl <;> norm_num
    refine ⟨Nat.card_zmod _, ?_, not_iso pr, fun G _ hG => classify pr G hG⟩
    show Nat.card (ZMod p × ZMod p) = p ^ 2
    rw [Nat.card_prod, Nat.card_zmod, sq]

/-- x.grp.pgroups.order-p-squared.02.solution -/
theorem sol02 (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] (hG : Nat.card G = p ^ 2) :
    (∀ c : ConjClasses G, Nat.card c.carrier = 1 ∨ Nat.card c.carrier = p) ∧
    Nat.card {c : ConjClasses G // Nat.card c.carrier = 1} = Nat.card (center G) ∧
    p ^ 2 = Nat.card (center G) +
      Nat.card {c : ConjClasses G // Nat.card c.carrier = p} * p ∧
    (Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2) ∧
    Nat.card (center G) = p ^ 2 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have := Fintype.ofFinite (ConjClasses G)
  have mem (g h : G) : h ∈ (ConjClasses.mk g).carrier ↔ IsConj h g := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  have dvd (g : G) : Nat.card (ConjClasses.mk g).carrier ∣ p ^ 2 := by
    rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq,
      ← MulAction.index_stabilizer, ← hG]
    exact (index_dvd_card _).trans (dvd_of_eq (Nat.card_congr ConjAct.ofConjAct.toEquiv))
  have single (g : G) (h : Nat.card (ConjClasses.mk g).carrier = 1) : g ∈ center G := by
    rw [Nat.card_eq_one_iff_unique] at h
    obtain ⟨hs, -⟩ := h
    rw [mem_center_iff]
    intro x
    have h1 : x * g * x⁻¹ ∈ (ConjClasses.mk g).carrier := by
      rw [mem]; exact (isConj_iff.mpr ⟨x, rfl⟩).symm
    have h2 : g ∈ (ConjClasses.mk g).carrier := by rw [mem]
    have := congrArg Subtype.val (Subsingleton.elim
      (⟨_, h1⟩ : (ConjClasses.mk g).carrier) ⟨g, h2⟩)
    exact mul_inv_eq_iff_eq_mul.mp this
  have central (z : G) (hz : z ∈ center G) : Nat.card (ConjClasses.mk z).carrier = 1 := by
    have : (ConjClasses.mk z).carrier = {z} := by
      ext h
      rw [mem, Set.mem_singleton_iff, isConj_iff]
      constructor
      · rintro ⟨c, hc⟩
        have e : h = c⁻¹ * z * c := by rw [← hc]; group
        have hh : h = z := by rw [e, mem_center_iff.mp hz c⁻¹, inv_mul_cancel_right]
        exact hh
      · rintro rfl; exact ⟨1, by simp⟩
    rw [this]; simp
  have size (c : ConjClasses G) : Nat.card c.carrier = 1 ∨ Nat.card c.carrier = p := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (dvd g)
    interval_cases k
    · left; rw [h, pow_zero]
    · right; rw [h, pow_one]
    · exfalso
      have full : (ConjClasses.mk g).carrier = Set.univ := by
        apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        rw [Set.ncard_univ, hG, ← Nat.card_coe_set_eq, h]
      have h1 : (1 : G) ∈ (ConjClasses.mk g).carrier := full ▸ Set.mem_univ _
      have e : ConjClasses.mk g = ConjClasses.mk 1 :=
        (ConjClasses.mem_carrier_iff_mk_eq.mp h1).symm
      rw [e, central 1 (one_mem _)] at h
      exact absurd h.symm (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
  have ones : Nat.card {c : ConjClasses G // Nat.card c.carrier = 1} = Nat.card (center G) := by
    symm
    refine Nat.card_eq_of_bijective
      (fun z : center G => ⟨ConjClasses.mk z.val, central _ z.property⟩) ⟨?_, ?_⟩
    · intro z w h
      have e : ConjClasses.mk z.val = ConjClasses.mk w.val := congrArg Subtype.val h
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
      apply Subtype.ext
      rw [← hc, mem_center_iff.mp z.property c, mul_inv_cancel_right]
    · rintro ⟨c, hc⟩
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      exact ⟨⟨g, single g hc⟩, rfl⟩
  have eqn : p ^ 2 = Nat.card (center G) +
      Nat.card {c : ConjClasses G // Nat.card c.carrier = p} * p := by
    have total : Nat.card G = ∑ c : ConjClasses G, Nat.card c.carrier := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr ((Equiv.sigmaFiberEquiv (ConjClasses.mk : G → ConjClasses G)).symm.trans
        (Equiv.sigmaCongrRight fun c => Equiv.subtypeEquivRight fun x =>
          (ConjClasses.mem_carrier_iff_mk_eq).symm))
    rw [← hG, total, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : ConjClasses G => Nat.card c.carrier = 1), ← ones]
    have h1 : ∑ c ∈ Finset.univ.filter (fun c : ConjClasses G => Nat.card c.carrier = 1),
        Nat.card c.carrier =
        (Finset.univ.filter (fun c : ConjClasses G => Nat.card c.carrier = 1)).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
    have e : Finset.univ.filter (fun c : ConjClasses G => ¬ Nat.card c.carrier = 1) =
        Finset.univ.filter (fun c : ConjClasses G => Nat.card c.carrier = p) := by
      apply Finset.filter_congr
      intro c _
      constructor
      · exact (size c).resolve_left
      · intro h h'; exact hp.ne_one (h.symm.trans h')
    have h2 : ∑ c ∈ Finset.univ.filter (fun c : ConjClasses G => Nat.card c.carrier = p),
        Nat.card c.carrier =
        (Finset.univ.filter (fun c : ConjClasses G => Nat.card c.carrier = p)).card * p := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)
    rw [e, h1, h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
  have two : Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2 := by
    have d : p ∣ Nat.card (center G) := by
      have h : p ∣ Nat.card (center G) +
          Nat.card {c : ConjClasses G // Nat.card c.carrier = p} * p :=
        eqn ▸ dvd_pow_self p two_ne_zero
      exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp h
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ (center G).card_subgroup_dvd_card)
    interval_cases k
    · rw [h, pow_zero] at d
      exact absurd (Nat.dvd_one.mp d) hp.ne_one
    · left; rw [h, pow_one]
    · exact Or.inr h
  refine ⟨size, ones, eqn, two, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
  have : center G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_center_iff]
    intro y
    exact mul_comm' y x
  rw [this, card_top, hG]

/-- x.grp.pgroups.order-p-squared.03.solution -/
theorem sol03 (G : Type*) [Group G] :
    (∀ (g a : G) (i : ℤ), (a : G ⧸ center G) = (g : G ⧸ center G) ^ i →
      ∃ z ∈ center G, a = g ^ i * z) ∧
    (∀ (g : G) (i : ℤ), (g : G ⧸ center G) ^ i = ((g ^ i : G) : G ⧸ center G)) ∧
    (∀ g : G, zpowers (g : G ⧸ center G) = ⊤ → ∀ a b : G, a * b = b * a) := by
  have step (g a : G) (i : ℤ) (h : (a : G ⧸ center G) = (g : G ⧸ center G) ^ i) :
      ∃ z ∈ center G, a = g ^ i * z := by
    rw [← QuotientGroup.mk_zpow] at h
    exact ⟨(g ^ i)⁻¹ * a, QuotientGroup.eq.mp h.symm, (mul_inv_cancel_left _ _).symm⟩
  refine ⟨step, fun g i => (QuotientGroup.mk_zpow _ g i).symm, fun g hg a b => ?_⟩
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (show (a : G ⧸ center G) ∈ zpowers (g : G ⧸ center G)
    by rw [hg]; trivial)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (show (b : G ⧸ center G) ∈ zpowers (g : G ⧸ center G)
    by rw [hg]; trivial)
  obtain ⟨z, hz, rfl⟩ := step g a i hi.symm
  obtain ⟨w, hw, rfl⟩ := step g b j hj.symm
  have cz := mem_center_iff.mp hz
  have cw := mem_center_iff.mp hw
  calc g ^ i * z * (g ^ j * w) = g ^ i * (z * g ^ j) * w := by group
    _ = g ^ i * g ^ j * (z * w) := by rw [← cz]; group
    _ = g ^ j * g ^ i * (w * z) := by rw [← zpow_add, add_comm, zpow_add, cw z]
    _ = g ^ j * (g ^ i * w) * z := by group
    _ = g ^ j * w * (g ^ i * z) := by rw [cw]; group

/-- A subgroup other than the trivial one and the whole group has order `p`, and conversely. -/
lemma proper_iff {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] (hG : Nat.card G = p ^ 2)
    (H : Subgroup G) : (H ≠ ⊥ ∧ H ≠ ⊤) ↔ Nat.card H = p := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have lt : p < p ^ 2 := by nlinarith [hp.one_lt]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ H.card_subgroup_dvd_card)
    interval_cases k
    · exact absurd (card_eq_one.mp (by rw [h, pow_zero])) h1
    · rw [h, pow_one]
    · exact absurd (H.eq_top_of_card_eq (h.trans hG.symm)) h2
  · intro h
    constructor
    · rintro rfl
      rw [card_bot] at h
      exact hp.ne_one h.symm
    · rintro rfl
      rw [card_top, hG] at h
      exact lt.ne' h

lemma count_proper {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] (hG : Nat.card G = p ^ 2) :
    Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} = Nat.card {H : Subgroup G // Nat.card H = p} :=
  Nat.card_congr (Equiv.subtypeEquivRight (proper_iff hp hG))

/-- x.grp.pgroups.order-p-squared.04.solution -/
theorem sol04 :
    -- (a)
    ((¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Nat.card G = p ^ 2 →
        ∃ x : G, orderOf x = p ^ 2) ∧
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 ∧
      ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → orderOf x = 2) ∧
    -- (b)
    ((¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Nat.card G = p ^ 2 →
        Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} = p + 1) ∧
      Nat.card {H : Subgroup (Multiplicative (ZMod 4)) // H ≠ ⊥ ∧ H ≠ ⊤} = 1 ∧
      (∀ H : AddSubgroup (ZMod 4), H ≠ ⊥ → H ≠ ⊤ → (H : Set (ZMod 4)) = {0, 2}) ∧
      ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Nat.card G = p ^ 2 →
        (Nat.card {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} = p + 1 ↔
          Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)))) ∧
    -- (c)
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G], Nat.card G = p ^ 2 →
      ∃ H : Subgroup G, Nat.card H = p) ∧
    -- (d)
    ((¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Nat.card G = p ^ 2 →
        ∃ f : G →* Equiv.Perm (Fin (2 * p)), Function.Injective f) ∧
      (¬ ∃ f : Multiplicative (ZMod 9) →* Equiv.Perm (Fin 6), Function.Injective f) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 2 ^ 2 →
        ∃ f : G →* Equiv.Perm (Fin 4), Function.Injective f) ∧
      Nonempty (zpowers (finRotate 4) ≃* Multiplicative (ZMod 4)) ∧
      ∃ V : Subgroup (Equiv.Perm (Fin 4)),
        (V : Set (Equiv.Perm (Fin 4))) =
          {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
            Equiv.swap 0 3 * Equiv.swap 1 2} ∧
        Nonempty (V ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have v4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have v4o (x : Multiplicative (ZMod 2 × ZMod 2)) (hx : x ≠ 1) : orderOf x = 2 := by
    have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
    exact orderOf_eq_prime (this x) hx
  have c4 : Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 := Nat.card_zmod 4
  have c4count : Nat.card {H : Subgroup (Multiplicative (ZMod 4)) // H ≠ ⊥ ∧ H ≠ ⊤} = 1 := by
    rw [count_proper p2 c4]
    exact (certificate.{0} 2 p2).1.2.1
  have no9 : ¬ ∃ f : Multiplicative (ZMod 9) →* Equiv.Perm (Fin 6),
      Function.Injective f := by
    rintro ⟨f, hf⟩
    have key : ∀ σ : Equiv.Perm (Fin 6), σ ^ 9 = 1 → σ ^ 3 = 1 := by decide +kernel
    have h9 : ∀ y : Multiplicative (ZMod 9), y ^ 9 = 1 := by decide
    have := key (f (Multiplicative.ofAdd 1)) (by rw [← map_pow, h9, map_one])
    rw [← map_pow, ← map_one f] at this
    exact absurd (hf this) (by decide)
  refine ⟨⟨?_, v4, v4o⟩, ⟨?_, c4count, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h 2 p2 _ v4
    by_cases e : x = 1
    · rw [e, orderOf_one] at hx; exact absurd hx (by norm_num)
    · rw [v4o x e] at hx; exact absurd hx (by norm_num)
  · intro h
    have := h 2 p2 _ c4
    omega
  · intro H hb ht
    have no1 : (1 : ZMod 4) ∉ H := by
      intro h
      apply ht
      rw [eq_top_iff]
      intro x _
      have := H.nsmul_mem h x.val
      rwa [nsmul_one, ZMod.natCast_zmod_val] at this
    have no3 : (3 : ZMod 4) ∉ H := by
      intro h
      have := H.nsmul_mem h 3
      rw [show (3 : ℕ) • (3 : ZMod 4) = 1 by decide] at this
      exact no1 this
    have sub : ∀ x ∈ H, x = 0 ∨ x = 2 := by
      intro x hx
      have all : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
      rcases all x with h | h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hx) no1
      · exact Or.inr h
      · exact absurd (h ▸ hx) no3
    obtain ⟨u, hu, ne⟩ := H.bot_or_exists_ne_zero.resolve_left hb
    have two : (2 : ZMod 4) ∈ H := by
      rcases sub u hu with h | h
      · exact absurd h ne
      · exact h ▸ hu
    ext x
    rw [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨sub x, ?_⟩
    rintro (rfl | rfl)
    · exact H.zero_mem
    · exact two
  · intro p hp G _ hG
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [count_proper hp hG]
    have transport : ∀ (K : Type) [Group K], (G ≃* K) →
        Nat.card {H : Subgroup G // Nat.card H = p} =
        Nat.card {H : Subgroup K // Nat.card H = p} := by
      intro K _ e
      refine Nat.card_congr (Equiv.subtypeEquiv e.mapSubgroup.toEquiv (fun H => ?_))
      have : Nat.card (e.mapSubgroup H) = Nat.card H :=
        (Nat.card_congr (e.subgroupMap H).toEquiv).symm
      exact (Eq.congr_left this).symm
    have cp : Nat.card {H : Subgroup (Multiplicative (ZMod p × ZMod p)) // Nat.card H = p}
        = p + 1 := by
      rw [show Nat.card {H : Subgroup (Multiplicative (ZMod p × ZMod p)) // Nat.card H = p} =
          Nat.card {H : Subgroup (C p × C p) // Nat.card H = p} from ?_]
      · exact (certificate.{0} p hp).2.1.2.1
      let e : Multiplicative (ZMod p × ZMod p) ≃* C p × C p := MulEquiv.prodMultiplicative _ _
      refine Nat.card_congr (Equiv.subtypeEquiv e.mapSubgroup.toEquiv (fun H => ?_))
      have : Nat.card (e.mapSubgroup H) = Nat.card H :=
        (Nat.card_congr (e.subgroupMap H).toEquiv).symm
      exact (Eq.congr_left this).symm
    constructor
    · intro h
      rcases classify hp G hG with ⟨⟨e⟩⟩ | h'
      · have c : Nat.card {H : Subgroup (C (p ^ 2)) // Nat.card H = p} = 1 :=
          (certificate.{0} p hp).1.2.1
        rw [transport _ e, c] at h
        exact absurd h (by have := hp.pos; omega)
      · exact h'
    · rintro ⟨e⟩
      rw [transport _ e, cp]
  · intro p hp G _ hG
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_pow_self p two_ne_zero)
    exact ⟨zpowers x, (Nat.card_zpowers x).trans hx⟩
  · intro h
    exact no9 (h 3 Nat.prime_three (Multiplicative (ZMod 9)) (Nat.card_zmod 9))
  · exact no9
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
    let e : G ≃ Fin 4 := Finite.equivFinOfCardEq hG
    refine ⟨(e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G G), ?_⟩
    exact e.permCongrHom.injective.comp MulAction.toPerm_injective
  · have o : orderOf (finRotate 4) = 2 ^ (1 + 1) :=
      orderOf_eq_prime_pow (by decide) (by decide)
    have card : Nat.card (zpowers (finRotate 4)) = 4 := by rw [Nat.card_zpowers, o]; rfl
    exact ⟨(card ▸ zmodCyclicMulEquiv (G := zpowers (finRotate 4)) inferInstance).symm⟩
  · let S : Finset (Equiv.Perm (Fin 4)) :=
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2}
    have hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by decide
    have hi : ∀ a ∈ S, a⁻¹ ∈ S := by decide
    have h1 : (1 : Equiv.Perm (Fin 4)) ∈ S := by decide
    have hs : ∀ a ∈ S, a ^ 2 = 1 := by decide
    have hc : S.card = 4 := by decide
    let V : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := S
        one_mem' := h1
        mul_mem' := fun ha hb => hm _ ha _ hb
        inv_mem' := fun ha => hi _ ha }
    have card : Nat.card V = 2 ^ 2 := by
      show Nat.card S = 4
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hc]
    refine ⟨V, by simp [V, S], ?_⟩
    refine (classify p2 V card).resolve_left ?_
    rintro ⟨e⟩
    have h2 : (Multiplicative.ofAdd (1 : ZMod (2 ^ 2))) ^ 2 = 1 := by
      apply e.symm.injective
      rw [map_pow, map_one e.symm]
      exact Subtype.ext (hs _ (e.symm _).property)
    exact absurd h2 (by decide)

/-- x.grp.pgroups.order-p-squared.05.solution -/
theorem sol05 (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] (hG : Nat.card G = p ^ 2) :
    (center G).Normal ∧
    Nat.card (G ⧸ center G) = p ^ 2 / Nat.card (center G) ∧
    (Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2) ∧
    (Nat.card (center G) = p → IsCyclic (G ⧸ center G)) ∧
    (IsCyclic (G ⧸ center G) → ∀ a b : G, a * b = b * a) ∧
    center G = ⊤ ∧ Nat.card (center G) = p ^ 2 ∧ ∀ a b : G, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have q : Nat.card (G ⧸ center G) = p ^ 2 / Nat.card (center G) := by
    rw [← hG, card_eq_card_quotient_mul_card_subgroup (center G),
      Nat.mul_div_cancel _ Nat.card_pos]
  have two : Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2 := by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hG]; exact Nat.one_lt_pow two_ne_zero hp.one_lt)
    have nt := (IsPGroup.of_card hG).center_nontrivial
    have one := Finite.one_lt_card_iff_nontrivial.mpr nt
    obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ (center G).card_subgroup_dvd_card)
    interval_cases k
    · rw [h, pow_zero] at one; exact absurd one (lt_irrefl 1)
    · left; rw [h, pow_one]
    · exact Or.inr h
  have cyc : Nat.card (center G) = p → IsCyclic (G ⧸ center G) := by
    intro h
    exact isCyclic_of_prime_card (p := p) (by rw [q, h, sq, Nat.mul_div_cancel _ hp.pos])
  have ab : IsCyclic (G ⧸ center G) → ∀ a b : G, a * b = b * a := by
    intro _ a b
    exact ((QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk'])).is_comm.comm a b
  have top : center G = ⊤ := by
    rcases two with h | h
    · rw [eq_top_iff]
      intro x _
      exact mem_center_iff.mpr (fun y => ab (cyc h) y x)
    · exact (center G).eq_top_of_card_eq (h.trans hG.symm)
  refine ⟨inferInstance, q, two, cyc, ab, top, ?_, fun a b => ?_⟩
  · rw [top, card_top, hG]
  · exact mem_center_iff.mp (top ▸ mem_top b) a

lemma mem_zm {A : Type*} [AddGroup A] {n : ℕ} (hn : 0 < n) {u x : A} (hu : n • u = 0) :
    x ∈ AddSubgroup.zmultiples u ↔ ∃ k : Fin n, k.val • u = x := by
  constructor
  · rintro ⟨i, rfl⟩
    have h0 : (0 : ℤ) ≤ i % n := Int.emod_nonneg _ (by omega)
    have h1 : i % n < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨(i % n).toNat, by omega⟩, ?_⟩
    show (i % n).toNat • u = i • u
    rw [← natCast_zsmul, Int.toNat_of_nonneg h0]
    conv_rhs => rw [← Int.emod_add_mul_ediv i n]
    rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hu, zsmul_zero, add_zero]
  · rintro ⟨k, rfl⟩
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) _

/-- A subgroup of a group of order `p ^ 2` is trivial, everything, or generated by one element. -/
lemma add_subgroups {p : ℕ} (hp : p.Prime) {A : Type*} [AddGroup A] (hA : Nat.card A = p ^ 2)
    (H : AddSubgroup A) : H = ⊥ ∨ H = ⊤ ∨ ∃ u : A, u ≠ 0 ∧ H = AddSubgroup.zmultiples u := by
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp (hA ▸ H.card_addSubgroup_dvd_card)
  interval_cases k
  · exact Or.inl (AddSubgroup.card_eq_one.mp (by rw [h, pow_zero]))
  · right; right
    rw [pow_one] at h
    have nb : H ≠ ⊥ := by
      rintro rfl
      rw [AddSubgroup.card_bot] at h
      exact hp.ne_one h.symm
    obtain ⟨u, hu, ne⟩ := H.bot_or_exists_ne_zero.resolve_left nb
    have le : AddSubgroup.zmultiples u ≤ H := AddSubgroup.zmultiples_le.mpr hu
    have d := AddSubgroup.card_dvd_of_le le
    rw [Nat.card_zmultiples, h] at d
    have o := ((Nat.dvd_prime hp).mp d).resolve_left (mt AddMonoid.addOrderOf_eq_one_iff.mp ne)
    exact ⟨u, ne, (AddSubgroup.eq_of_le_of_card_ge le
      (by rw [Nat.card_zmultiples, o, h])).symm⟩
  · exact Or.inr (Or.inl (H.eq_top_of_card_eq (h.trans hA.symm)))

lemma zm_eq {A : Type*} [AddGroup A] {u v : A} (h1 : v ∈ AddSubgroup.zmultiples u)
    (h2 : u ∈ AddSubgroup.zmultiples v) :
    AddSubgroup.zmultiples u = AddSubgroup.zmultiples v :=
  le_antisymm (AddSubgroup.zmultiples_le.mpr h2) (AddSubgroup.zmultiples_le.mpr h1)

/-- x.grp.pgroups.order-p-squared.06.solution -/
theorem sol06 :
    -- (a), C_9
    ((∀ H : AddSubgroup (ZMod 9), H = ⊥ ∨ H = AddSubgroup.zmultiples 3 ∨ H = ⊤) ∧
      (AddSubgroup.zmultiples (3 : ZMod 9) : Set (ZMod 9)) = {0, 3, 6} ∧
      Nat.card (AddSubgroup (ZMod 9)) = 3) ∧
    -- (a), C_3 × C_3
    ((∀ H : AddSubgroup (ZMod 3 × ZMod 3), H = ⊥ ∨
        H = AddSubgroup.zmultiples (1, 0) ∨ H = AddSubgroup.zmultiples (0, 1) ∨
        H = AddSubgroup.zmultiples (1, 1) ∨ H = AddSubgroup.zmultiples (1, 2) ∨ H = ⊤) ∧
      Nat.card (AddSubgroup (ZMod 3 × ZMod 3)) = 6) ∧
    -- (b)
    (Nat.card (AddSubgroup (ZMod 25)) = 3 ∧ Nat.card (AddSubgroup (ZMod 5 × ZMod 5)) = 8) ∧
    -- the counting rule
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G] [Finite G],
      Nat.card {x : G // orderOf x = p} = Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1)) := by
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have cyc (p : ℕ) (hp : p.Prime) : Nat.card (AddSubgroup (ZMod (p ^ 2))) = 3 :=
    (Nat.card_congr (AddSubgroup.toSubgroup (A := ZMod (p ^ 2))).toEquiv).trans
      (certificate.{0} p hp).1.2.2
  have prd (p : ℕ) (hp : p.Prime) : Nat.card (AddSubgroup (ZMod p × ZMod p)) = p + 3 := by
    let e : Multiplicative (ZMod p × ZMod p) ≃* C p × C p := MulEquiv.prodMultiplicative _ _
    exact ((Nat.card_congr (AddSubgroup.toSubgroup (A := ZMod p × ZMod p)).toEquiv).trans
      (Nat.card_congr e.mapSubgroup.toEquiv)).trans (certificate.{0} p hp).2.1.2.2
  have c9 : Nat.card (ZMod 9) = 3 ^ 2 := by rw [Nat.card_zmod]; rfl
  have c33 : Nat.card (ZMod 3 × ZMod 3) = 3 ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, sq]
  refine ⟨⟨?_, ?_, cyc 3 p3⟩, ⟨?_, prd 3 p3⟩, ⟨cyc 5 p5, prd 5 p5⟩,
    fun p hp G _ _ => blocks G hp⟩
  · intro H
    rcases add_subgroups p3 c9 H with h | h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    have : Finite (ZMod 9) := inferInstance
    -- u generates either a subgroup of order 3 or the whole group
    have key : ∀ u : ZMod 9, u ≠ 0 → (u = 3 ∨ u = 6) ∨ ∃ k : Fin 9, k.val • u = 1 := by decide
    rcases key u hu with (rfl | rfl) | ⟨k, hk⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inl (h.trans (zm_eq ?_ ?_)))
      · exact (mem_zm (n := 9) (by norm_num) (by decide)).mpr (by decide)
      · exact (mem_zm (n := 9) (by norm_num) (by decide)).mpr (by decide)
    · right; right
      rw [h, eq_top_iff]
      intro x _
      have one : (1 : ZMod 9) ∈ AddSubgroup.zmultiples u := by
        rw [← hk]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) _
      have := AddSubgroup.nsmul_mem _ one x.val
      rwa [nsmul_one, ZMod.natCast_zmod_val] at this
  · ext x
    rw [SetLike.mem_coe, mem_zm (n := 3) (by norm_num) (by decide)]
    revert x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · intro H
    rcases add_subgroups p3 c33 H with h | h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have three : ∀ v : ZMod 3 × ZMod 3, 3 • v = 0 := by decide
    have eqz (v : ZMod 3 × ZMod 3) (a : ∃ k : Fin 3, k.val • u = v)
        (b : ∃ k : Fin 3, k.val • v = u) : H = AddSubgroup.zmultiples v :=
      h.trans (zm_eq ((mem_zm (by norm_num) (three u)).mpr a)
        ((mem_zm (by norm_num) (three v)).mpr b))
    have key : ∀ u : ZMod 3 × ZMod 3, u ≠ 0 →
        ((∃ k : Fin 3, k.val • u = (1, 0)) ∧ ∃ k : Fin 3, k.val • (1, 0) = u) ∨
        ((∃ k : Fin 3, k.val • u = (0, 1)) ∧ ∃ k : Fin 3, k.val • (0, 1) = u) ∨
        ((∃ k : Fin 3, k.val • u = (1, 1)) ∧ ∃ k : Fin 3, k.val • (1, 1) = u) ∨
        ((∃ k : Fin 3, k.val • u = (1, 2)) ∧ ∃ k : Fin 3, k.val • (1, 2) = u) := by decide
    rcases key u hu with k | k | k | k
    · exact Or.inr (Or.inl (eqz _ k.1 k.2))
    · exact Or.inr (Or.inr (Or.inl (eqz _ k.1 k.2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eqz _ k.1 k.2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eqz _ k.1 k.2)))))

/-- x.grp.pgroups.order-p-squared.07.solution -/
theorem sol07 :
    -- the counterexample
    ((∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2) ∧
      (∀ a b : DihedralGroup 4 ⧸ center (DihedralGroup 4), a * b = b * a) ∧
      closure ({((DihedralGroup.r 1 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _),
        ((DihedralGroup.sr 0 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _)} : Set _) = ⊤ ∧
      (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 4) =
        DihedralGroup.sr 0 * DihedralGroup.r 1 * DihedralGroup.r 2 ∧
      (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 4) ≠
        DihedralGroup.sr 0 * DihedralGroup.r 1) ∧
    -- what step (3) says, and the correct steps
    (∀ (G : Type*) [Group G],
      (∀ x y : G, ((x * y : G) : G ⧸ center G) = ((y * x : G) : G ⧸ center G) ↔
        ∃ z ∈ center G, x * y = y * x * z) ∧
      (∀ S : Set G, closure ((fun g : G => (g : G ⧸ center G)) '' S) = ⊤ →
        (∀ a : G, ∃ w ∈ closure S, ∃ z ∈ center G, a = w * z) ∧
        ((∀ x ∈ S, ∀ y ∈ S, x * y = y * x) → ∀ a b : G, a * b = b * a)) ∧
      (IsCyclic (G ⧸ center G) → ∀ a b : G, a * b = b * a)) := by
  refine ⟨⟨?_, ?_, ?_, by decide, by decide⟩, ?_⟩
  · intro x
    rw [mem_center_iff]
    revert x
    decide
  · intro a b
    induction a using QuotientGroup.induction_on with
    | _ x =>
    induction b using QuotientGroup.induction_on with
    | _ y =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_center_iff]
    revert x y
    decide
  · rw [eq_top_iff]
    intro a _
    induction a using QuotientGroup.induction_on with
    | _ x =>
    have rr : ((DihedralGroup.r 1 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _) ∈
        closure ({((DihedralGroup.r 1 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _),
          ((DihedralGroup.sr 0 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _)} : Set _) :=
      subset_closure (Set.mem_insert _ _)
    have ss : ((DihedralGroup.sr 0 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _) ∈
        closure ({((DihedralGroup.r 1 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _),
          ((DihedralGroup.sr 0 : DihedralGroup 4) : DihedralGroup 4 ⧸ center _)} : Set _) :=
      subset_closure (Set.mem_insert_of_mem _ rfl)
    have key : ∀ x : DihedralGroup 4, ∃ i : Fin 4,
        x = DihedralGroup.r 1 ^ i.val ∨ x = DihedralGroup.sr 0 * DihedralGroup.r 1 ^ i.val := by
      decide
    obtain ⟨i, h | h⟩ := key x
    · rw [h, QuotientGroup.mk_pow]; exact pow_mem rr _
    · rw [h, QuotientGroup.mk_mul, QuotientGroup.mk_pow]
      exact mul_mem ss (pow_mem rr _)
  · intro G _
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [eq_comm, QuotientGroup.eq]
      constructor
      · intro h
        exact ⟨_, h, (mul_inv_cancel_left _ _).symm⟩
      · rintro ⟨z, hz, e⟩
        rw [e, inv_mul_cancel_left]
        exact hz
    · intro S hS
      have dec (a : G) : ∃ w ∈ closure S, ∃ z ∈ center G, a = w * z := by
        have h : (a : G ⧸ center G) ∈ (closure S).map (QuotientGroup.mk' (center G)) := by
          rw [MonoidHom.map_closure]
          show (a : G ⧸ center G) ∈ closure ((fun g : G => (g : G ⧸ center G)) '' S)
          rw [hS]; trivial
        obtain ⟨w, hw, e⟩ := h
        exact ⟨w, hw, w⁻¹ * a, QuotientGroup.eq.mp e, (mul_inv_cancel_left _ _).symm⟩
      refine ⟨dec, fun comm a b => ?_⟩
      have := isMulCommutative_closure (fun x hx y hy _ => comm x hx y hy)
      obtain ⟨w, hw, z, hz, rfl⟩ := dec a
      obtain ⟨v, hv, t, ht, rfl⟩ := dec b
      have wv : w * v = v * w :=
        congrArg Subtype.val (mul_comm' (⟨w, hw⟩ : closure S) ⟨v, hv⟩)
      have cz := mem_center_iff.mp hz
      have ct := mem_center_iff.mp ht
      calc w * z * (v * t) = w * (z * v) * t := by group
        _ = w * v * (z * t) := by rw [← cz]; group
        _ = v * w * (t * z) := by rw [wv, ct z]
        _ = v * (w * t) * z := by group
        _ = v * t * (w * z) := by rw [ct]; group
    · intro _ a b
      exact ((QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
        (by rw [QuotientGroup.ker_mk'])).is_comm.comm a b

/-- Homomorphisms from a cyclic group of order `n` are the elements killed by `n`. -/
lemma homs_zmod (n : ℕ) (A : Type*) [AddGroup A] :
    Nat.card (ZMod n →+ A) = Nat.card {y : A // n • y = 0} := by
  refine (Nat.card_congr ((Equiv.subtypeEquiv (zmultiplesHom A) (fun y => ?_)).trans
    (ZMod.lift n))).symm
  rw [zmultiplesHom_apply, natCast_zsmul]

lemma homs_all (n : ℕ) (A : Type*) [AddGroup A] (h : ∀ y : A, n • y = 0) :
    Nat.card (ZMod n →+ A) = Nat.card A := by
  rw [homs_zmod]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv h)

lemma homs_prod (n : ℕ) (A : Type*) [AddCommGroup A] :
    Nat.card (ZMod n × ZMod n →+ A) = Nat.card (ZMod n →+ A) * Nat.card (ZMod n →+ A) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun f => (f.comp (AddMonoidHom.inl _ _), f.comp (AddMonoidHom.inr _ _))
      invFun := fun g => g.1.coprod g.2
      left_inv := fun f => AddMonoidHom.coprod_unique f
      right_inv := fun g => Prod.ext (AddMonoidHom.coprod_comp_inl _ _)
        (AddMonoidHom.coprod_comp_inr _ _) }

/-- x.grp.pgroups.order-p-squared.08.solution -/
theorem sol08 (p : ℕ) (hp : p.Prime) :
    Nat.card (ZMod p × ZMod p →+ ZMod p) = p ^ 2 ∧
    Nat.card (ZMod (p ^ 2) →+ ZMod p × ZMod p) = p ^ 2 ∧
    Nat.card (ZMod p × ZMod p →+ ZMod (p ^ 2)) = p ^ 2 ∧
    Nat.card (ZMod (p ^ 2) →+ ZMod (p ^ 2)) = p ^ 2 ∧
    (∀ f : ZMod (p ^ 2) →+ ZMod p × ZMod p, ¬ Function.Injective f) ∧
    (∀ f : ZMod p × ZMod p →+ ZMod (p ^ 2), ¬ Function.Surjective f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have zp (y : ZMod p) : p • y = 0 := by simp
  have zpp (y : ZMod p × ZMod p) : p • y = 0 := by ext <;> simp
  have pne : (p : ZMod (p ^ 2)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.one_lt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [homs_prod, homs_all p _ zp, Nat.card_zmod, sq]
  · rw [homs_all, Nat.card_prod, Nat.card_zmod, sq]
    intro y
    rw [sq, mul_nsmul, zpp]
  · have k : Nat.card {y : ZMod (p ^ 2) // p • y = 0} = p := by
      have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (p ^ 2)) p
      rw [Nat.card_zmod, Nat.gcd_eq_right (dvd_pow_self p two_ne_zero)] at h
      exact h
    rw [homs_prod, homs_zmod, k, sq]
  · rw [homs_all, Nat.card_zmod]
    intro y
    simp [nsmul_eq_mul]
  · intro f hf
    apply pne
    apply hf
    rw [map_zero, ← nsmul_one, map_nsmul, zpp]
  · intro f hf
    obtain ⟨x, hx⟩ := hf 1
    apply pne
    rw [← nsmul_one, ← hx, ← map_nsmul]
    have : p • x = 0 := by ext <;> simp
    rw [this, map_zero]

end Arche.Lessons.Sol.L6.B02
