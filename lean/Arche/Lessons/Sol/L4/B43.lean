import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect

/-!
Witnesses of false claims about direct and semidirect products and holomorphs (batch L4/B43).
-/

namespace Arche.Lessons.Sol.L4.B43

open SemidirectProduct Multiplicative
open scoped Pointwise

/-! ## Common lemmas -/

instance {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) [Fintype N] [Fintype H] :
    Fintype (N ⋊[φ] H) :=
  Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := φ)).symm

lemma sub_le_of_dvd {A : Type*} [Group A] [Finite A] [IsCyclic A] (H K : Subgroup A)
    (h : Nat.card H ∣ Nat.card K) : H ≤ K := by
  classical
  have := Fintype.ofFinite A
  have pow : ∀ (L : Subgroup A), ∀ x ∈ L, x ^ Nat.card L = 1 := fun L x hx => by
    have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
    exact congrArg Subtype.val this
  set d := Nat.card K with hd
  have hK : (K : Set A).toFinset = Finset.univ.filter (fun x : A => x ^ d = 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Set.mem_toFinset, SetLike.mem_coe] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, pow K x hx⟩
    · refine (IsCyclic.card_pow_eq_one_le Nat.card_pos).trans ?_
      rw [Set.toFinset_card]
      exact le_of_eq Nat.card_eq_fintype_card
  intro x hx
  have : x ∈ Finset.univ.filter (fun x : A => x ^ d = 1) := by
    obtain ⟨c, hc⟩ := h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hc, pow_mul, pow H x hx, one_pow]⟩
  rw [← hK] at this
  simpa using this

lemma sub_eq_of_card {A : Type*} [Group A] [Finite A] [IsCyclic A] (H K : Subgroup A)
    (h : Nat.card H = Nat.card K) : H = K :=
  le_antisymm (sub_le_of_dvd H K (h ▸ dvd_rfl)) (sub_le_of_dvd K H (h ▸ dvd_rfl))

/-- Subgroups of the same order are conjugate in a cyclic group and in a group of order six. -/
lemma conj_of_card {A : Type*} [Group A] [Finite A] (hA : IsCyclic A ∨ Nat.card A = 6)
    (H K : Subgroup A) (h : Nat.card H = Nat.card K) :
    ∃ α : A, H = K.map (MulAut.conj α).toMonoidHom := by
  rcases hA with hA | hA
  · refine ⟨1, ?_⟩
    have : (MulAut.conj (1 : A)).toMonoidHom = MonoidHom.id A := by ext; simp
    rw [this, Subgroup.map_id]
    exact sub_eq_of_card H K h
  have hdvd : Nat.card H ∣ 6 := hA ▸ Subgroup.card_subgroup_dvd_card H
  have main : ∀ p : ℕ, p.Prime → p = 2 ∨ p = 3 → Nat.card H = p →
      ∃ α : A, H = K.map (MulAut.conj α).toMonoidHom := by
    intro p hp h23 hH
    have : Fact p.Prime := ⟨hp⟩
    have hf : (Nat.card A).factorization p = 1 := by
      rw [hA, show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.prime_two.factorization, Nat.prime_three.factorization]
      rcases h23 with rfl | rfl <;> simp
    let P : Sylow p A := Sylow.ofCard H (by rw [hf, pow_one]; exact hH)
    let Q : Sylow p A := Sylow.ofCard K (by rw [hf, pow_one, ← h]; exact hH)
    obtain ⟨α, hα⟩ := MulAction.exists_smul_eq A Q P
    refine ⟨α, ?_⟩
    have := congrArg (fun S : Sylow p A => (S : Subgroup A)) hα
    exact this.symm
  have h1 : ∀ d, d ∣ 6 → d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> revert hd <;> decide
  rcases h1 _ hdvd with e | e | e | e
  · refine ⟨1, ?_⟩
    have hH : H = ⊥ := Subgroup.card_eq_one.1 e
    have hK : K = ⊥ := Subgroup.card_eq_one.1 (h.symm.trans e)
    rw [hH, hK, Subgroup.map_bot]
  · exact main 2 Nat.prime_two (Or.inl rfl) e
  · exact main 3 Nat.prime_three (Or.inr rfl) e
  · refine ⟨1, ?_⟩
    have hH : H = ⊤ := Subgroup.eq_top_of_card_eq H (e.trans hA.symm)
    have hK : K = ⊤ := Subgroup.eq_top_of_card_eq K ((h ▸ e : Nat.card K = 6).trans hA.symm)
    rw [hH, hK, Subgroup.map_top_of_surjective]
    exact (MulAut.conj (1 : A)).surjective

/-- A finite cyclic acting group and conjugate images give equivalent actions. -/
lemma equivalent_of_conj {N H : Type*} [Group N] [Group H] [Finite H] [IsCyclic H]
    (φ ψ : H →* MulAut N) (α : MulAut N)
    (h : φ.range = ψ.range.map (MulAut.conj α).toMonoidHom) :
    ∃ β : MulAut H, ∀ x, ψ (β x) = α⁻¹ * φ x * α := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have gtop : Subgroup.zpowers g = ⊤ := by rw [eq_top_iff]; intro x _; exact hg x
  have rng : ∀ f : H →* MulAut N, f.range = Subgroup.zpowers (f g) := fun f => by
    rw [MonoidHom.range_eq_map, ← gtop, MonoidHom.map_zpowers]
  set ψ' : H →* MulAut N := (MulAut.conj α).toMonoidHom.comp ψ with hψ'
  have hr : Subgroup.zpowers (φ g) = Subgroup.zpowers (ψ' g) := by
    rw [← rng, ← rng, hψ', MonoidHom.range_comp, h]
  set a := φ g
  set b := ψ' g with hb
  have hn : orderOf g = Nat.card H := orderOf_eq_card_of_forall_mem_zpowers hg
  have hd : orderOf b = orderOf a := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hr]
  have hdn : orderOf a ∣ Nat.card H := hn ▸ orderOf_map_dvd φ g
  have ha0 : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdn Nat.card_pos
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have : NeZero (orderOf a) := ⟨ha0.ne'⟩
  -- `a = b ^ k` with `k` a unit modulo the order
  have ha : a ∈ Subgroup.zpowers b := hr ▸ Subgroup.mem_zpowers a
  have hfin : IsOfFinOrder b := orderOf_pos_iff.1 (hd ▸ ha0)
  obtain ⟨k, hk⟩ := (hfin.mem_powers_iff_mem_zpowers.2 ha)
  dsimp only at hk
  have hcop : Nat.Coprime k (orderOf a) := by
    have h1 := hfin.orderOf_pow b k
    rw [hk, hd] at h1
    have h2 : Nat.gcd (orderOf a) k = 1 := by
      have h3 := Nat.gcd_dvd_left (orderOf a) k
      have h4 : orderOf a / Nat.gcd (orderOf a) k = orderOf a := h1.symm
      rcases Nat.div_eq_self.1 h4 with h5 | h5
      · omega
      · exact h5
    exact Nat.Coprime.symm h2
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdn (ZMod.unitOfCoprime k hcop)
  set k' := (u : ZMod (Nat.card H)).val with hk'
  have hcop' : Nat.Coprime k' (Nat.card H) := ZMod.val_coe_unit_coprime u
  have hmod : b ^ k' = a := by
    rw [← hk, pow_eq_pow_iff_modEq, hd, ← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun z : (ZMod (orderOf a))ˣ => (z : ZMod (orderOf a))) hu
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime] at this
    rw [← this, hk']
    simp [ZMod.natCast_val]
  let _ : CommGroup H := IsCyclic.commGroup
  let β : MulAut H := MulEquiv.ofBijective (powMonoidHom k' : H →* H)
    (powCoprime (G := H) hcop'.symm).bijective
  refine ⟨β, ?_⟩
  have key : ψ'.comp β.toMonoidHom = φ := by
    refine MonoidHom.eq_of_eqOn_top (gtop ▸ ?_)
    rw [Subgroup.zpowers_eq_closure]
    refine MonoidHom.eqOn_closure (fun x hx => ?_)
    rw [Set.mem_singleton_iff.1 hx]
    show ψ' (g ^ k') = a
    rw [map_pow, ← hb, hmod]
  intro x
  have : α * ψ (β x) * α⁻¹ = φ x := by
    have := DFunLike.congr_fun key x
    simpa [hψ'] using this
  rw [← this]; group

lemma iso_of_equivalent {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N) (α : MulAut N)
    (β : MulAut H) (h : ∀ x, ψ (β x) = α⁻¹ * φ x * α) : Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H) := by
  refine ⟨SemidirectProduct.congr (α⁻¹ : MulAut N) β fun g => ?_⟩
  ext x
  simp only [MulEquiv.trans_apply, h g, MulAut.mul_apply]
  simp

/-- Automorphism groups of the groups of order at most seven are cyclic or of order six. -/
lemma aut_cyclic (N : Type*) [Group N] [IsCyclic N] [Finite N] (h : Nat.card N ≤ 7) :
    IsCyclic (MulAut N) := by
  have : IsCyclic (ZMod (Nat.card N))ˣ := by
    have h0 : 0 < Nat.card N := Nat.card_pos
    generalize Nat.card N = n at h h0 ⊢
    have gen : ∀ n : ℕ, [NeZero n] → (∃ g : (ZMod n)ˣ, ∀ x, ∃ k : Fin 7, g ^ (k : ℕ) = x) →
        IsCyclic (ZMod n)ˣ := fun n _ ⟨g, hg⟩ =>
      ⟨g, fun x => by
        obtain ⟨k, hk⟩ := hg x
        exact ⟨(k : ℕ), by simpa using hk⟩⟩
    interval_cases n <;> exact gen _ (by decide)
  exact isCyclic_of_surjective (IsCyclic.mulAutMulEquiv N).symm
    (IsCyclic.mulAutMulEquiv N).symm.surjective

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

lemma card_aut_V : Nat.card (MulAut V) = 6 := by
  have hV : IsKleinFour V :=
    { card_four := by simp [V], exponent_two := by
        rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
        intro g hg
        rw [orderOf_eq_prime_iff]
        exact ⟨by revert g; decide, hg⟩ }
  have e : MulAut V ≃ {e : Equiv.Perm V // e 1 = 1} :=
    { toFun := fun f => ⟨f.toEquiv, map_one f⟩
      invFun := fun e => IsKleinFour.mulEquiv' e.1 e.2 hV.exponent_two
      left_inv := fun f => by ext x <;> rfl
      right_inv := fun e => by ext x <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- A non-cyclic group of order six is the dihedral group. -/
lemma six (G : Type*) [Group G] (h6 : Nat.card G = 6) (hc : ¬ IsCyclic G) :
    Nonempty (DihedralGroup 3 ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by omega)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by omega)
  have a3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have b2 : b * b = 1 := by rw [← pow_two, ← hb]; exact pow_orderOf_eq_one b
  have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_right b2
  have hbA : b ∉ Subgroup.zpowers a := fun h => by
    have h1 := Subgroup.orderOf_dvd_natCard _ h
    rw [hb, Nat.card_zpowers, ha] at h1
    omega
  have hidx : (Subgroup.zpowers a).index = 2 := by
    have := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, h6] at this
    omega
  have hn : (Subgroup.zpowers a).Normal := Subgroup.normal_of_index_eq_two hidx
  have hconj : b * a * b⁻¹ = a⁻¹ := by
    have hm := hn.conj_mem a (Subgroup.mem_zpowers a) b
    have hf : IsOfFinOrder a := isOfFinOrder_of_finite a
    classical
    rw [← hf.mem_powers_iff_mem_zpowers, hf.mem_powers_iff_mem_range_orderOf, ha] at hm
    simp only [Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨k, hk, e⟩ := hm
    interval_cases k
    · exfalso
      rw [pow_zero] at e
      have : a = 1 := by
        have := congrArg (fun x => b⁻¹ * x * b) e.symm
        simpa [mul_assoc] using this
      rw [this, orderOf_one] at ha; omega
    · exfalso
      rw [pow_one] at e
      have com : Commute a b := by
        have := congrArg (· * b) e
        simpa [mul_assoc, Commute, SemiconjBy] using this
      apply hc
      apply isCyclic_of_orderOf_eq_card (a * b)
      rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide), ha, hb, h6]
    · rw [← e]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact a3)
  -- the map
  let p : ZMod 3 → G := fun i => a ^ i.val
  have padd : ∀ i j, p (i + j) = p i * p j := fun i j => by
    simp only [p, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ a3).symm
  have p0 : p 0 = 1 := by simp [p]
  have pneg : ∀ i, p (-i) = (p i)⁻¹ := fun i =>
    eq_inv_of_mul_eq_one_left (by rw [← padd, neg_add_cancel, p0])
  have psub : ∀ i j, p (j - i) = (p i)⁻¹ * p j := fun i j => by
    rw [sub_eq_neg_add, padd, pneg]
  have swap : ∀ i, p i * b = b * (p i)⁻¹ := fun i => by
    have h1 : b * p i * b⁻¹ = (p i)⁻¹ := by
      simp only [p]
      rw [← conj_pow, hconj, inv_pow]
    rw [← h1, binv]
    simp only [← mul_assoc, b2, one_mul]
  let f : DihedralGroup 3 → G := fun x => match x with
    | .r i => p i
    | .sr i => b * p i
  have fm : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact padd i j
    · show b * p (j - i) = p i * (b * p j)
      rw [psub, ← mul_assoc (p i), swap, mul_assoc]
    · show b * p (i + j) = b * p i * p j
      rw [padd, mul_assoc]
    · show p (j - i) = b * p i * (b * p j)
      rw [psub, mul_assoc b, ← mul_assoc (p i), swap]
      simp only [← mul_assoc, b2, one_mul]
  have finj : Function.Injective (MonoidHom.mk' f fm) := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · change p i = 1 at h
      have : a ^ i.val = 1 := h
      rw [← orderOf_dvd_iff_pow_eq_one, ha] at this
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).1 this]; rfl
    · change b * p i = 1 at h
      exfalso
      apply hbA
      have : b = (p i)⁻¹ := eq_inv_of_mul_eq_one_left h
      rw [this]
      exact inv_mem (pow_mem (Subgroup.mem_zpowers a) _)
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f fm)
    ((Nat.bijective_iff_injective_and_card _).2 ⟨finj, ?_⟩)⟩
  rw [DihedralGroup.nat_card, h6]

lemma card_aut_six (G : Type*) [Group G] (h6 : Nat.card G = 6) (hc : ¬ IsCyclic G) :
    Nat.card (MulAut G) = 6 := by
  obtain ⟨e⟩ := six G h6 hc
  rw [← Nat.card_congr (MulAut.congr e).toEquiv]
  have up : Function.Injective (fun f : MulAut (DihedralGroup 3) =>
      ((⟨f (.r 1), by
          have h1 : (DihedralGroup.r 1 : DihedralGroup 3) ^ 3 = 1 ∧
              (DihedralGroup.r 1 : DihedralGroup 3) ≠ 1 := by decide
          exact ⟨by rw [← map_pow, h1.1, map_one], fun h => h1.2 (f.injective (h.trans (map_one f).symm))⟩⟩ :
            {x : DihedralGroup 3 // x ^ 3 = 1 ∧ x ≠ 1}),
        (⟨f (.sr 0), by
          have h1 : (DihedralGroup.sr 0 : DihedralGroup 3) ^ 2 = 1 ∧
              (DihedralGroup.sr 0 : DihedralGroup 3) ≠ 1 := by decide
          exact ⟨by rw [← map_pow, h1.1, map_one], fun h => h1.2 (f.injective (h.trans (map_one f).symm))⟩⟩ :
            {x : DihedralGroup 3 // x ^ 2 = 1 ∧ x ≠ 1}))) := by
    intro f g h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have gen : ∀ x : DihedralGroup 3, ∃ i j : Fin 3, x = (.sr 0) ^ (i : ℕ) * (.r 1) ^ (j : ℕ) := by
      decide
    ext x
    obtain ⟨i, j, rfl⟩ := gen x
    simp only [map_mul, map_pow, h.1, h.2]
  have le : Nat.card (MulAut (DihedralGroup 3)) ≤ 6 := by
    refine (Nat.card_le_card_of_injective _ up).trans ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have inj : Function.Injective (MulAut.conj : DihedralGroup 3 →* MulAut (DihedralGroup 3)) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have key : ∀ x : DihedralGroup 3, x * .r 1 * x⁻¹ = .r 1 → x * .sr 0 * x⁻¹ = .sr 0 → x = 1 := by
      decide
    exact key x (DFunLike.congr_fun hx _) (DFunLike.congr_fun hx _)
  have : Finite (MulAut (DihedralGroup 3)) := Finite.of_injective _ up
  have ge := Nat.card_le_card_of_injective _ inj
  rw [DihedralGroup.nat_card] at ge
  omega

lemma comm_of_small (N : Type*) [Group N] [Finite N] (h : Nat.card N < 8) (h6 : Nat.card N ≠ 6) :
    IsCyclic N ∨ (Nat.card N = 4 ∧ ¬ IsCyclic N) := by
  by_cases hc : IsCyclic N
  · exact Or.inl hc
  refine Or.inr ⟨?_, hc⟩
  have h0 : 0 < Nat.card N := Nat.card_pos
  have prime : ∀ p, p.Prime → Nat.card N = p → False := fun p hp e => by
    have : Fact p.Prime := ⟨hp⟩
    exact hc (isCyclic_of_prime_card e)
  have h1 : Nat.card N ≠ 1 := fun e => by
    have : Subsingleton N := (Nat.card_eq_one_iff_unique.1 e).1
    exact hc inferInstance
  have h2 : Nat.card N ≠ 2 := prime 2 Nat.prime_two
  have h3 : Nat.card N ≠ 3 := prime 3 Nat.prime_three
  have h5 : Nat.card N ≠ 5 := prime 5 Nat.prime_five
  have h7 : Nat.card N ≠ 7 := prime 7 (by norm_num)
  omega

lemma aut_small (N : Type*) [Group N] [Finite N] (h : Nat.card N ≤ 7) :
    IsCyclic (MulAut N) ∨ Nat.card (MulAut N) = 6 := by
  by_cases hc : IsCyclic N
  · exact Or.inl (aut_cyclic N h)
  by_cases h6 : Nat.card N = 6
  · exact Or.inr (card_aut_six N h6 hc)
  rcases comm_of_small N (by omega) h6 with h' | ⟨h4, _⟩
  · exact absurd h' hc
  right
  have hK : IsKleinFour N := by
    refine ⟨h4, ?_⟩
    have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd := orderOf_dvd_natCard g
    rw [h4] at hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h1 : orderOf g ≠ 1 := fun e => hg (orderOf_eq_one_iff.1 e)
    have h4' : orderOf g ≠ 4 := fun e => hc (isCyclic_of_orderOf_eq_card g (e.trans h4.symm))
    have h0 := orderOf_pos g
    interval_cases e : orderOf g <;> omega
  have hV : IsKleinFour V :=
    { card_four := by simp [V], exponent_two := by
        rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
        intro g hg
        rw [orderOf_eq_prime_iff]
        exact ⟨by revert g; decide, hg⟩ }
  obtain ⟨e⟩ : Nonempty (V ≃* N) := IsKleinFour.nonempty_mulEquiv
  rw [← Nat.card_congr (MulAut.congr e).toEquiv, card_aut_V]

/-! ## Cyclic semidirect products with a multiplier -/

abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-- Multiplication by a unit, as an automorphism of the cyclic group. -/
def uaut (n : ℕ) : (ZMod n)ˣ →* MulAut (C n) where
  toFun u :=
    { toFun := fun x => ofAdd ((u : ZMod n) * x.toAdd)
      invFun := fun x => ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    show ofAdd (((u * v : (ZMod n)ˣ) : ZMod n) * x.toAdd) = ofAdd ((u : ZMod n) * ((v : ZMod n) * x.toAdd))
    rw [Units.val_mul, mul_assoc]

/-- The action of `C m` on `C n` with multiplier `u`. -/
def act (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (hu : u ^ m = 1) : C m →* MulAut (C n) :=
  MonoidHom.mk' (fun h => uaut n (u ^ h.toAdd.val)) fun a b => by
    rw [← map_mul, ← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu]

lemma act_apply (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (hu : u ^ m = 1) (h : C m) (x : C n) :
    act n m u hu h x = ofAdd (((u ^ h.toAdd.val : (ZMod n)ˣ) : ZMod n) * x.toAdd) := rfl

abbrev M (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (hu : u ^ m = 1) := C n ⋊[act n m u hu] C m

lemma M_card (n m : ℕ) [NeZero n] [NeZero m] (u : (ZMod n)ˣ) (hu : u ^ m = 1) :
    Nat.card (M n m u hu) = n * m := by
  rw [SemidirectProduct.card]; simp [C]

/-! ## Glide reflection -/

/-- Atom `grp.products.false-isometry-with-nontrivial-linear-part-has-fixed-point.witness`. -/
theorem glide_reflection :
    (∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (b : EuclideanSpace ℝ (Fin 2)),
      (∀ v, A v 0 = v 0 ∧ A v 1 = -v 1) ∧ b 0 = 1 ∧ b 1 = 0 ∧
      Isometry (fun x => A x + b) ∧ A ≠ LinearIsometryEquiv.refl ℝ _ ∧
      (∀ x, A x + b ≠ x) ∧
      (∀ v, (v - A v) 0 = 0 ∧ (v - A v) 1 = 2 * v 1) ∧ (∀ v, v - A v ≠ b)) ∧
    ¬ (∀ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (b : EuclideanSpace ℝ (Fin n)), A ≠ LinearIsometryEquiv.refl ℝ _ → ∃ x, A x + b = x) ∧
    (∀ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (b : EuclideanSpace ℝ (Fin n)), (∀ v, A v = v → v = 0) → ∃! x, A x + b = x) := by
  have w : ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (b : EuclideanSpace ℝ (Fin 2)),
      (∀ v, A v 0 = v 0 ∧ A v 1 = -v 1) ∧ b 0 = 1 ∧ b 1 = 0 ∧
      Isometry (fun x => A x + b) ∧ A ≠ LinearIsometryEquiv.refl ℝ _ ∧
      (∀ x, A x + b ≠ x) ∧
      (∀ v, (v - A v) 0 = 0 ∧ (v - A v) 1 = 2 * v 1) ∧ (∀ v, v - A v ≠ b) := by
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearIsometryEquiv.piLpCongrRight 2
        (![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ] : Fin 2 → ℝ ≃ₗᵢ[ℝ] ℝ)
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hA : ∀ v, A v 0 = v 0 ∧ A v 1 = -v 1 := fun v => by
      simp [A, LinearIsometryEquiv.piLpCongrRight_apply]
    have b0 : b 0 = 1 := by simp [b]
    have b1 : b 1 = 0 := by simp [b]
    have nofix : ∀ x, A x + b ≠ x := fun x h => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
      simp [(hA x).1, b0] at this
    have diff : ∀ v, (v - A v) 0 = 0 ∧ (v - A v) 1 = 2 * v 1 := fun v => by
      simp [(hA v).1, (hA v).2, two_mul]
    refine ⟨A, b, hA, b0, b1, ?_, ?_, nofix, diff, ?_⟩
    · exact Isometry.of_dist_eq fun x y => by rw [dist_add_right, A.dist_map]
    · intro h
      have := (hA (EuclideanSpace.single 1 1)).2
      rw [h] at this
      simp at this
      norm_num at this
    · intro v h
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
      simp only at this
      rw [(diff v).1, b0] at this
      exact zero_ne_one this
  refine ⟨w, ?_, ?_⟩
  · intro h
    obtain ⟨A, b, -, -, -, -, hne, hno, -, -⟩ := w
    obtain ⟨x, hx⟩ := h 2 A b hne
    exact hno x hx
  · intro n A b h1
    obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ v, L v = v - A v := ⟨LinearMap.id - A, fun _ => rfl⟩
    have inj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply h1
      rw [hL, sub_eq_zero] at hv
      exact hv.symm
    have bij : Function.Bijective L := ⟨inj, LinearMap.injective_iff_surjective.1 inj⟩
    have eq : ∀ x, A x + b = x ↔ L x = b := fun x => by
      rw [hL, sub_eq_iff_eq_add]
      rw [add_comm]; exact eq_comm
    simp only [eq]
    exact bij.existsUnique b

/-! ## Isomorphic products do not force equivalent actions -/

def Equivalent {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N) : Prop :=
  ∃ (α : MulAut N) (β : MulAut H), ∀ h, ψ (β h) = α * φ h * α⁻¹

lemma abelian_iff_trivial {N H : Type*} [Group N] [Group H] [IsMulCommutative N]
    [IsMulCommutative H] (φ : H →* MulAut N) :
    (∀ x y : N ⋊[φ] H, x * y = y * x) ↔ φ = 1 := by
  constructor
  · intro h
    ext g n
    have := congrArg SemidirectProduct.left (h (inr g) (inl n))
    simpa using this
  · rintro rfl x y
    refine SemidirectProduct.ext ?_ ?_
    · simpa using mul_comm' x.left y.left
    · exact mul_comm' x.right y.right

lemma small_order (N H : Type*) [Group N] [Group H] [Finite N] [Finite H]
    (hle : Nat.card N * Nat.card H ≤ 11) (φ ψ : H →* MulAut N)
    (hi : Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) : Equivalent φ ψ := by
  have triv : φ = ψ → Equivalent φ ψ := by
    rintro rfl; exact ⟨1, 1, fun h => by simp⟩
  have hN0 : 0 < Nat.card N := Nat.card_pos
  have hH0 : 0 < Nat.card H := Nat.card_pos
  by_cases hN2 : Nat.card N ≤ 2
  · apply triv
    have : ∀ α : MulAut N, α = 1 := fun α => by
      ext x
      show α x = x
      by_contra hx
      have := Fintype.ofFinite N
      classical
      have h1 : x ≠ 1 := fun e => hx (by rw [e, map_one])
      have h2 : α x ≠ 1 := fun e => h1 (α.injective (e.trans (map_one α).symm))
      have : ({1, x, α x} : Finset N).card = 3 :=
        Finset.card_eq_three.2 ⟨1, x, α x, h1.symm, h2.symm, Ne.symm hx, rfl⟩
      have h3 := Finset.card_le_univ ({1, x, α x} : Finset N)
      rw [this, ← Nat.card_eq_fintype_card] at h3
      omega
    ext1 h
    rw [this (φ h), this (ψ h)]
  by_cases hH1 : Nat.card H = 1
  · apply triv
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 hH1).1
    ext1 h
    rw [Subsingleton.elim h 1, map_one, map_one]
  have hH2 : 2 ≤ Nat.card H := by omega
  have hN5 : Nat.card N ≤ 5 := by
    have := Nat.mul_le_mul_left (Nat.card N) hH2
    omega
  have hH3 : Nat.card H ≤ 3 := by
    have := Nat.mul_le_mul_right (Nat.card H) (show 3 ≤ Nat.card N by omega)
    omega
  have hHp : (Nat.card H).Prime := by
    interval_cases Nat.card H
    · exact Nat.prime_two
    · exact Nat.prime_three
  have : Fact (Nat.card H).Prime := ⟨hHp⟩
  have : IsCyclic H := isCyclic_of_prime_card rfl
  have hNc : IsMulCommutative N := by
    rcases comm_of_small N (by omega) (by omega) with h | ⟨h4, -⟩
    · exact inferInstance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h4]; norm_num)
  have kertriv : ∀ χ : H →* MulAut N, χ ≠ 1 → Function.Injective χ := by
    intro χ hχ
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases χ.ker.eq_bot_or_eq_top_of_prime_card with h | h
    · exact h
    · exact absurd (MonoidHom.ker_eq_top_iff.1 h) hχ
  obtain ⟨e⟩ := hi
  have comm : (∀ x y : N ⋊[φ] H, x * y = y * x) ↔ (∀ x y : N ⋊[ψ] H, x * y = y * x) := by
    constructor
    · intro h x y
      apply e.symm.injective
      rw [map_mul, map_mul, h]
    · intro h x y
      apply e.injective
      rw [map_mul, map_mul, h]
  rw [abelian_iff_trivial, abelian_iff_trivial] at comm
  by_cases hφ : φ = 1
  · exact triv (hφ.trans (comm.1 hφ).symm)
  have hψ : ψ ≠ 1 := fun h => hφ (comm.2 h)
  have hcard : Nat.card φ.range = Nat.card ψ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (kertriv φ hφ)).toEquiv,
      ← Nat.card_congr (MonoidHom.ofInjective (kertriv ψ hψ)).toEquiv]
  obtain ⟨α, hα⟩ := conj_of_card (aut_small N (by omega)) _ _ hcard
  obtain ⟨β, hβ⟩ := equivalent_of_conj φ ψ α hα
  exact ⟨α⁻¹, β, fun h => by rw [hβ h, inv_inv]⟩

abbrev S3 := Equiv.Perm (Fin 3)
def τ : S3 := Equiv.swap 0 1
def t2 : C 2 →* S3 :=
  MonoidHom.mk' (fun h => τ ^ h.toAdd.val) (by
    intro a b
    revert a b
    decide)
def φ2 : C 2 →* MulAut S3 := MulAut.conj.comp t2

/-- Atom `grp.products.false-isomorphic-forces-equivalent-actions.witness`. -/
theorem forces_equivalent :
    φ2 (ofAdd 1) = MulAut.conj τ ∧
    Nonempty (S3 ⋊[φ2] C 2 ≃* S3 × C 2) ∧
    Nonempty (S3 ⋊[(1 : C 2 →* MulAut S3)] C 2 ≃* S3 × C 2) ∧
    ¬ Equivalent φ2 1 ∧ ¬ Equivalent 1 φ2 ∧ Function.Injective φ2 ∧ (1 : C 2 →* MulAut S3).ker = ⊤ ∧
    (∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H], Nat.card N * Nat.card H ≤ 11 →
      ∀ φ ψ : H →* MulAut N, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H) → Equivalent φ ψ) ∧
    (∀ χ : C 2 →* MulAut S3, Equivalent 1 χ → χ = 1) ∧
    (let K1 : Subgroup (S3 × C 2) := (MonoidHom.inr S3 (C 2)).range
     let K2 : Subgroup (S3 × C 2) := (t2.prod (MonoidHom.id (C 2))).range
     let N0 : Subgroup (S3 × C 2) := (MonoidHom.inl S3 (C 2)).range
     Subgroup.IsComplement' N0 K1 ∧ Subgroup.IsComplement' N0 K2 ∧
     (∀ h : C 2, ∀ n : S3, ((1 : S3), h) * (n, 1) * ((1 : S3), h)⁻¹ = (n, 1)) ∧
     (∀ h : C 2, ∀ n : S3, (t2 h, h) * (n, 1) * (t2 h, h)⁻¹ = (φ2 h n, 1)) ∧
     K1.Normal ∧ ¬ ∃ g : S3 × C 2, K2 = K1.map (MulAut.conj g).toMonoidHom) := by
  have ne : φ2 (ofAdd 1) ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h (Equiv.swap 1 2)
    revert this
    show ¬ (t2 (ofAdd 1) * Equiv.swap 1 2 * (t2 (ofAdd 1))⁻¹ = Equiv.swap 1 2)
    decide
  have two : ∀ h : C 2, h = 1 ∨ h = ofAdd 1 := by decide
  have inj : Function.Injective φ2 := by
    rw [injective_iff_map_eq_one]
    intro h hh
    rcases two h with e | e
    · exact e
    · rw [e] at hh; exact absurd hh ne
  refine ⟨rfl, ?_, ?_, ?_, ?_, inj, MonoidHom.ker_one,
    fun N H _ _ _ _ h φ ψ e => small_order N H h φ ψ e, ?_, ?_⟩
  · let f : S3 ⋊[φ2] C 2 →* S3 × C 2 :=
      MonoidHom.mk' (fun x => (x.left * t2 x.right, x.right)) (by
        intro x y
        refine Prod.ext ?_ rfl
        change x.left * (t2 x.right * y.left * (t2 x.right)⁻¹) * t2 (x.right * y.right) =
          x.left * t2 x.right * (y.left * t2 y.right)
        rw [map_mul]; group)
    refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro x y h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change x.right = y.right at h2
      change x.left * t2 x.right = y.left * t2 y.right at h1
      rw [h2] at h1
      exact SemidirectProduct.ext (mul_right_cancel h1) h2
    · rintro ⟨n, h⟩
      exact ⟨⟨n * (t2 h)⁻¹, h⟩, Prod.ext (inv_mul_cancel_right _ _) rfl⟩
  · exact ⟨SemidirectProduct.mulEquivProd⟩
  · rintro ⟨α, β, h⟩
    have := h (ofAdd 1)
    rw [MonoidHom.one_apply] at this
    apply ne
    have h2 := congrArg (fun x => α⁻¹ * x * α) this
    simpa [mul_assoc] using h2.symm
  · rintro ⟨α, β, h⟩
    have := h (β.symm (ofAdd 1))
    rw [MulEquiv.apply_symm_apply, MonoidHom.one_apply, mul_one, mul_inv_cancel] at this
    exact ne this
  · rintro χ ⟨α, β, h⟩
    refine MonoidHom.ext fun x => ?_
    have := h (β.symm x)
    rw [MulEquiv.apply_symm_apply, MonoidHom.one_apply, mul_one, mul_inv_cancel] at this
    exact this
  · intro K1 K2 N0
    have comp : ∀ s : C 2 →* S3, Subgroup.IsComplement' N0 (s.prod (MonoidHom.id (C 2))).range := by
      intro s
      apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
      · rw [Subgroup.disjoint_def]
        rintro x ⟨n, rfl⟩ ⟨h, hh⟩
        have h2 : h = 1 := congrArg Prod.snd hh
        subst h2
        rw [map_one] at hh
        exact hh.symm
      · rw [Set.eq_univ_iff_forall]
        rintro ⟨n, h⟩
        refine ⟨(n * (s h)⁻¹, 1), ⟨_, rfl⟩, (s h, h), ⟨h, rfl⟩, ?_⟩
        simp
    have k1 : K1 = ((1 : C 2 →* S3).prod (MonoidHom.id (C 2))).range := rfl
    have n1 : K1.Normal := by
      constructor
      rintro x ⟨h, rfl⟩ g
      refine ⟨h, Prod.ext ?_ ?_⟩
      · simp
      · change h = g.2 * h * g.2⁻¹
        rw [mul_comm g.2, mul_inv_cancel_right]
    refine ⟨k1 ▸ comp 1, comp t2, fun h n => by simp, fun h n => ?_, n1, ?_⟩
    · refine Prod.ext rfl ?_
      simp
    · rintro ⟨g, hg⟩
      have : K1.map (MulAut.conj g).toMonoidHom = K1 := by
        have := Subgroup.Normal.conj_smul_eq_self g K1
        exact this
      rw [this] at hg
      have m : (τ, ofAdd (1 : ZMod 2)) ∈ K2 := ⟨ofAdd 1, rfl⟩
      rw [hg] at m
      obtain ⟨h, hh⟩ := m
      have := congrArg Prod.fst hh
      revert this
      show ¬ ((1 : S3) = τ)
      decide

/-! ## Three products `C₈ ⋊ C₂` -/

def u3 : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
def u5 : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
def u7 : (ZMod 8)ˣ := ⟨7, 7, by decide, by decide⟩
lemma h3 : u3 ^ 2 = 1 := by decide
lemma h5 : u5 ^ 2 = 1 := by decide
lemma h7 : u7 ^ 2 = 1 := by decide

lemma card_inv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {g : G // g ^ 2 = 1 ∧ g ≠ 1} = Nat.card {h : H // h ^ 2 = 1 ∧ h ≠ 1} := by
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun g => ?_)
  change _ ↔ (e g) ^ 2 = 1 ∧ e g ≠ 1
  rw [← map_pow, MulEquiv.map_eq_one_iff, Ne, Ne, MulEquiv.map_eq_one_iff]

lemma inv3 : Nat.card {g : M 8 2 u3 h3 // g ^ 2 = 1 ∧ g ≠ 1} = 5 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma inv5 : Nat.card {g : M 8 2 u5 h5 // g ^ 2 = 1 ∧ g ≠ 1} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma inv7 : Nat.card {g : M 8 2 u7 h7 // g ^ 2 = 1 ∧ g ≠ 1} = 9 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma noniso16 : IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u5 h5) ∧ IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u7 h7) ∧
    IsEmpty (M 8 2 u5 h5 ≃* M 8 2 u7 h7) := by
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩ <;> have := card_inv e
  · rw [inv3, inv5] at this; omega
  · rw [inv3, inv7] at this; omega
  · rw [inv5, inv7] at this; omega

/-- The product with multiplier `-1` is the dihedral group. -/
def dihMap (n : ℕ) (x : C n × C 2) : DihedralGroup n :=
  if x.2.toAdd = 0 then .r x.1.toAdd else .sr (-x.1.toAdd)

lemma dih8 : Nonempty (M 8 2 u7 h7 ≃* DihedralGroup 8) := by
  have hm : ∀ a b : M 8 2 u7 h7,
      dihMap 8 ((a * b).left, (a * b).right) = dihMap 8 (a.left, a.right) * dihMap 8 (b.left, b.right) := by
    decide +kernel
  have hb : Function.Bijective (fun a : M 8 2 u7 h7 => dihMap 8 (a.left, a.right)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by unfold Function.Injective; decide +kernel, ?_⟩
    rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, M_card]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' _ hm) hb⟩

/-- Atom `grp.products.false-isomorphic-images-same-product.witness`. -/
theorem images_same_product :
    (let φ3 := act 8 2 u3 h3
     let φ5 := act 8 2 u5 h5
     let φ7 := act 8 2 u7 h7
     Nat.card φ3.range = 2 ∧ Nat.card φ5.range = 2 ∧ Nat.card φ7.range = 2 ∧
     Nonempty (φ3.range ≃* φ5.range) ∧ Nonempty (φ3.range ≃* φ7.range)) ∧
    (Nat.card (M 8 2 u3 h3) = 16 ∧ Nat.card (M 8 2 u5 h5) = 16 ∧ Nat.card (M 8 2 u7 h7) = 16) ∧
    (Nat.card {g : M 8 2 u3 h3 // g ^ 2 = 1 ∧ g ≠ 1} = 5 ∧
     Nat.card {g : M 8 2 u5 h5 // g ^ 2 = 1 ∧ g ≠ 1} = 3 ∧
     Nat.card {g : M 8 2 u7 h7 // g ^ 2 = 1 ∧ g ≠ 1} = 9) ∧
    (IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u5 h5) ∧ IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u7 h7) ∧
      IsEmpty (M 8 2 u5 h5 ≃* M 8 2 u7 h7)) ∧
    Nonempty (M 8 2 u7 h7 ≃* DihedralGroup 8) ∧
    (∀ (N H : Type) [Group N] [Group H] [Finite N] [Finite H] [IsCyclic H],
      Nat.card N * Nat.card H < 16 → ∀ φ ψ : H →* MulAut N,
      Nonempty (φ.range ≃* ψ.range) → Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) := by
  have rng : ∀ (u : (ZMod 8)ˣ) (hu : u ^ 2 = 1), act 8 2 u hu (ofAdd 1) ≠ 1 →
      Nat.card (act 8 2 u hu).range = 2 := by
    intro u hu hne
    have inj : Function.Injective (act 8 2 u hu) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have two : ∀ h : C 2, h = 1 ∨ h = ofAdd 1 := by decide
      rcases two x with e | e
      · exact e
      · rw [e] at hx; exact absurd hx hne
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    simp [C]
  have ne : ∀ (u : (ZMod 8)ˣ) (hu : u ^ 2 = 1), u ≠ 1 → act 8 2 u hu (ofAdd 1) ≠ 1 := by
    intro u hu h1 h
    apply h1
    have := congrArg toAdd (DFunLike.congr_fun h (ofAdd 1))
    rw [act_apply] at this
    apply Units.ext
    change ((u ^ (1 : ZMod 2).val : (ZMod 8)ˣ) : ZMod 8) * 1 = 1 at this
    rwa [mul_one, ZMod.val_one, pow_one] at this
  have c3 := rng u3 h3 (ne _ _ (by decide))
  have c5 := rng u5 h5 (ne _ _ (by decide))
  have c7 := rng u7 h7 (ne _ _ (by decide))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨c3, c5, c7, ⟨mulEquivOfPrimeCardEq c3 c5⟩, ⟨mulEquivOfPrimeCardEq c3 c7⟩⟩,
    ⟨M_card .., M_card .., M_card ..⟩, ⟨inv3, inv5, inv7⟩, noniso16, dih8, ?_⟩
  intro N H _ _ _ _ _ hlt φ ψ ⟨e⟩
  have hN0 : 0 < Nat.card N := Nat.card_pos
  have hH0 : 0 < Nat.card H := Nat.card_pos
  by_cases hH1 : Nat.card H = 1
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 hH1).1
    have : φ = ψ := by
      ext1 h; rw [Subsingleton.elim h 1, map_one, map_one]
    exact this ▸ ⟨MulEquiv.refl _⟩
  have hN : Nat.card N ≤ 7 := by
    have := Nat.mul_le_mul_left (Nat.card N) (show 2 ≤ Nat.card H by omega)
    omega
  obtain ⟨α, hα⟩ := conj_of_card (aut_small N hN) _ _ (Nat.card_congr e.toEquiv)
  obtain ⟨β, hβ⟩ := equivalent_of_conj φ ψ α hα
  exact iso_of_equivalent φ ψ α β hβ

/-! ## The product and its coordinate subgroups -/

abbrev P := ℕ → C 2

def W : Subgroup P where
  carrier := {f | (Function.mulSupport f).Finite}
  one_mem' := by simp
  mul_mem' ha hb := (ha.union hb).subset (Function.mulSupport_mul _ _)
  inv_mem' ha := by simpa using ha

instance : W.Normal := ⟨fun x hx g => by
  have : g * x * g⁻¹ = x := by rw [mul_comm g, mul_inv_cancel_right]
  rwa [this]⟩

/-- Atom `grp.products.false-map-out-of-product-determined-by-factors.witness`. -/
theorem map_out_of_product :
    W.Normal ∧
    (∀ k (x : C 2), QuotientGroup.mk' W (Pi.mulSingle k x) = 1) ∧
    (fun _ => ofAdd 1 : P) ∉ W ∧
    QuotientGroup.mk' W (fun _ => ofAdd 1) ≠ 1 ∧
    QuotientGroup.mk' W ≠ 1 ∧
    Subgroup.closure (⋃ k : ℕ, Set.range (fun x : C 2 => (Pi.mulSingle k x : P))) = W ∧
    W ≠ ⊤ := by
  have single : ∀ k (x : C 2), (Pi.mulSingle k x : P) ∈ W := fun k x =>
    (Set.finite_singleton k).subset Pi.mulSupport_mulSingle_subset
  have one : (fun _ => ofAdd 1 : P) ∉ W := by
    intro h
    have : Function.mulSupport (fun _ => ofAdd 1 : P) = Set.univ := by
      ext k
      simp only [Function.mem_mulSupport, Set.mem_univ, iff_true]
      decide
    change (Function.mulSupport _).Finite at h
    rw [this] at h
    exact Set.infinite_univ h
  have q : QuotientGroup.mk' W (fun _ => ofAdd 1) ≠ 1 := by
    rw [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact one
  refine ⟨inferInstance, fun k x => ?_, one, q, fun h => q (by rw [h]; rfl), ?_,
    fun h => one (h ▸ trivial)⟩
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact single k x
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro f hf
    obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.1 hf
    exact single k x
  · intro f hf
    have key : ∀ (s : Finset ℕ) (f : P), (∀ k ∉ s, f k = 1) →
        f ∈ Subgroup.closure (⋃ k : ℕ, Set.range (fun x : C 2 => (Pi.mulSingle k x : P))) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro f h
          have : f = 1 := funext fun k => h k (by simp)
          rw [this]; exact one_mem _
      | insert a s ha ih =>
          intro f h
          have e : f = Pi.mulSingle a (f a) * Function.update f a 1 := by
            funext k
            by_cases hk : k = a
            · subst hk; simp
            · simp [hk]
          rw [e]
          refine mul_mem (Subgroup.subset_closure (Set.mem_iUnion.2 ⟨a, _, rfl⟩)) (ih _ fun k hk => ?_)
          by_cases hka : k = a
          · subst hka; simp
          · rw [Function.update_of_ne hka]
            exact h k (by simp [hka, hk])
    refine key (Set.Finite.toFinset (s := Function.mulSupport f) hf) f fun k hk => ?_
    by_contra h
    exact hk ((Set.Finite.mem_toFinset _).2 h)

/-! ## Three groups of order thirty -/

def k4 : (ZMod 15)ˣ := ⟨4, 4, by decide, by decide⟩
def k11 : (ZMod 15)ˣ := ⟨11, 11, by decide, by decide⟩
def k14 : (ZMod 15)ˣ := ⟨14, 14, by decide, by decide⟩
lemma k4s : k4 ^ 2 = 1 := by decide
lemma k11s : k11 ^ 2 = 1 := by decide
lemma k14s : k14 ^ 2 = 1 := by decide

lemma center4 : Nat.card (Subgroup.center (M 15 2 k4 k4s)) = 3 := by
  simp only [Subgroup.mem_center_iff, Nat.card_eq_fintype_card]; decide +kernel
lemma center11 : Nat.card (Subgroup.center (M 15 2 k11 k11s)) = 5 := by
  simp only [Subgroup.mem_center_iff, Nat.card_eq_fintype_card]; decide +kernel
lemma center14 : Nat.card (Subgroup.center (M 15 2 k14 k14s)) = 1 := by
  simp only [Subgroup.mem_center_iff, Nat.card_eq_fintype_card]; decide +kernel

lemma desc4 : ∀ g : M 15 2 k4 k4s,
    g ∈ Subgroup.center (M 15 2 k4 k4s) ↔ g.right = 1 ∧ ((k4 : ZMod 15) - 1) * g.left.toAdd = 0 := by
  simp only [Subgroup.mem_center_iff]; decide +kernel
lemma desc11 : ∀ g : M 15 2 k11 k11s,
    g ∈ Subgroup.center (M 15 2 k11 k11s) ↔ g.right = 1 ∧ ((k11 : ZMod 15) - 1) * g.left.toAdd = 0 := by
  simp only [Subgroup.mem_center_iff]; decide +kernel
lemma desc14 : ∀ g : M 15 2 k14 k14s,
    g ∈ Subgroup.center (M 15 2 k14 k14s) ↔ g.right = 1 ∧ ((k14 : ZMod 15) - 1) * g.left.toAdd = 0 := by
  simp only [Subgroup.mem_center_iff]; decide +kernel

lemma centre_desc (k : (ZMod 15)ˣ) (hk : k ^ 2 = 1) (h : k = k4 ∨ k = k11 ∨ k = k14)
    (g : M 15 2 k hk) :
    g ∈ Subgroup.center (M 15 2 k hk) ↔ g.right = 1 ∧ ((k : ZMod 15) - 1) * g.left.toAdd = 0 := by
  rcases h with rfl | rfl | rfl
  · exact desc4 g
  · exact desc11 g
  · exact desc14 g

def D3S3 (x : DihedralGroup 3) : S3 := match x with
  | .r i => (finRotate 3) ^ i.val
  | .sr i => Equiv.swap 1 2 * (finRotate 3) ^ i.val

lemma d3s3 : Nonempty (DihedralGroup 3 ≃* S3) := by
  have hm : ∀ a b, D3S3 (a * b) = D3S3 a * D3S3 b := by decide
  have hb : Function.Bijective D3S3 := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by unfold Function.Injective; decide, by rw [DihedralGroup.card, Fintype.card_perm]; rfl⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' _ hm) hb⟩

lemma iso4 : Nonempty (M 15 2 k4 k4s ≃* C 3 × DihedralGroup 5) := by
  let f : M 15 2 k4 k4s → C 3 × DihedralGroup 5 := fun a =>
    (ofAdd (a.left.toAdd.val : ZMod 3), dihMap 5 (ofAdd (a.left.toAdd.val : ZMod 5), a.right))
  have hm : ∀ a b, f (a * b) = f a * f b := by unfold f; decide +kernel
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by unfold Function.Injective f; decide +kernel, ?_⟩
    rw [← Nat.card_eq_fintype_card, M_card, Fintype.card_prod, DihedralGroup.card]
    simp [C]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hm) hb⟩

lemma iso11 : Nonempty (M 15 2 k11 k11s ≃* C 5 × S3) := by
  let f : M 15 2 k11 k11s → C 5 × DihedralGroup 3 := fun a =>
    (ofAdd (a.left.toAdd.val : ZMod 5), dihMap 3 (ofAdd (a.left.toAdd.val : ZMod 3), a.right))
  have hm : ∀ a b, f (a * b) = f a * f b := by unfold f; decide +kernel
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by unfold Function.Injective f; decide +kernel, ?_⟩
    rw [← Nat.card_eq_fintype_card, M_card, Fintype.card_prod, DihedralGroup.card]
    simp [C]
  obtain ⟨e⟩ := d3s3
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' f hm) hb).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) e)⟩

lemma iso14 : Nonempty (M 15 2 k14 k14s ≃* DihedralGroup 15) := by
  have hm : ∀ a b : M 15 2 k14 k14s,
      dihMap 15 ((a * b).left, (a * b).right) =
        dihMap 15 (a.left, a.right) * dihMap 15 (b.left, b.right) := by
    decide +kernel
  have hb : Function.Bijective (fun a : M 15 2 k14 k14s => dihMap 15 (a.left, a.right)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by unfold Function.Injective; decide +kernel, ?_⟩
    rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, M_card]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' _ hm) hb⟩

lemma small_units : ∀ n < 15, ∀ m < 15, (n + 1) * (m + 1) < 16 →
    ∀ u v : (ZMod (n + 1))ˣ, u ^ (m + 1) = 1 → v ^ (m + 1) = 1 →
      (∀ i < m + 1, u ^ i = 1 ↔ v ^ i = 1) →
      ∃ t : (ZMod (m + 1))ˣ, v ^ (t : ZMod (m + 1)).val = u := by
  intro n hn m hm h
  interval_cases n <;> interval_cases m <;> (try omega) <;> decide +kernel

lemma least (n m : ℕ) [NeZero n] [NeZero m] (h : n * m < 16) (u v : (ZMod n)ˣ)
    (hu : u ^ m = 1) (hv : v ^ m = 1) (ho : orderOf u = orderOf v) :
    Nonempty (M n m u hu ≃* M n m v hv) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : n < 16 := lt_of_le_of_lt (Nat.le_mul_of_pos_right n hm0) h
  have hm : m < 16 := lt_of_le_of_lt (Nat.le_mul_of_pos_left m hn0) h
  have main : ∃ t : (ZMod m)ˣ, v ^ (t : ZMod m).val = u := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact small_units n' (by omega) m' (by omega) h u v hu hv fun i _ => by
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, ho]
  obtain ⟨t, ht⟩ := main
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) (uaut m t) fun g => ?_⟩
  ext x
  have key : v ^ ((t : ZMod m) * g.toAdd).val = u ^ g.toAdd.val := by
    rw [ZMod.val_mul, ← pow_eq_pow_mod _ hv, pow_mul, ht]
  change (act n m u hu g) x = act n m v hv (uaut m t g) x
  rw [act_apply, act_apply]
  change _ = ofAdd (((v ^ ((t : ZMod m) * g.toAdd).val : (ZMod n)ˣ) : ZMod n) * x.toAdd)
  rw [key]

/-- Atom `grp.products.false-multiplier-order-determines-group.witness`. -/
theorem multiplier_order :
    (orderOf k4 = 2 ∧ orderOf k11 = 2 ∧ orderOf k14 = 2) ∧
    (Nat.card (M 15 2 k4 k4s) = 30 ∧ Nat.card (M 15 2 k11 k11s) = 30 ∧
      Nat.card (M 15 2 k14 k14s) = 30) ∧
    (∀ (k : (ZMod 15)ˣ) (hk : k ^ 2 = 1), k = k4 ∨ k = k11 ∨ k = k14 → ∀ g : M 15 2 k hk,
      g ∈ Subgroup.center (M 15 2 k hk) ↔
        g.right = 1 ∧ ((k : ZMod 15) - 1) * g.left.toAdd = 0) ∧
    (Nat.card (Subgroup.center (M 15 2 k4 k4s)) = 3 ∧
      Nat.card (Subgroup.center (M 15 2 k11 k11s)) = 5 ∧
      Nat.card (Subgroup.center (M 15 2 k14 k14s)) = 1) ∧
    (IsEmpty (M 15 2 k4 k4s ≃* M 15 2 k11 k11s) ∧ IsEmpty (M 15 2 k4 k4s ≃* M 15 2 k14 k14s) ∧
      IsEmpty (M 15 2 k11 k11s ≃* M 15 2 k14 k14s)) ∧
    (Nonempty (M 15 2 k4 k4s ≃* C 3 × DihedralGroup 5) ∧
      Nonempty (M 15 2 k11 k11s ≃* C 5 × S3) ∧ Nonempty (M 15 2 k14 k14s ≃* DihedralGroup 15)) ∧
    ((orderOf u3 = 2 ∧ orderOf u5 = 2 ∧ orderOf u7 = 2) ∧
      IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u5 h5) ∧ IsEmpty (M 8 2 u3 h3 ≃* M 8 2 u7 h7) ∧
      IsEmpty (M 8 2 u5 h5 ≃* M 8 2 u7 h7)) ∧
    (∀ (n m : ℕ) [NeZero n] [NeZero m], n * m < 16 → ∀ (u v : (ZMod n)ˣ) (hu : u ^ m = 1)
      (hv : v ^ m = 1), orderOf u = orderOf v → Nonempty (M n m u hu ≃* M n m v hv)) ∧
    (¬ IsCyclic (ZMod 15)ˣ ∧ Subgroup.zpowers k4 ≠ Subgroup.zpowers k11 ∧
      Subgroup.zpowers k4 ≠ Subgroup.zpowers k14 ∧ Subgroup.zpowers k11 ≠ Subgroup.zpowers k14) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o : ∀ (n : ℕ) (u : (ZMod n)ˣ), u ^ 2 = 1 → u ≠ 1 → orderOf u = 2 :=
    fun n u h1 h2 => orderOf_eq_prime h1 h2
  have noc : ∀ {A B : Type} [Group A] [Group B], Nat.card (Subgroup.center A) ≠
      Nat.card (Subgroup.center B) → IsEmpty (A ≃* B) := fun h =>
    ⟨fun e => h (Nat.card_congr (Subgroup.centerCongr e).toEquiv)⟩
  have zne : ∀ a b : (ZMod 15)ˣ, a ^ 2 = 1 → b ≠ 1 → b ≠ a →
      Subgroup.zpowers a ≠ Subgroup.zpowers b := by
    intro a b ha hb1 hba h
    have m : b ∈ Subgroup.zpowers a := h ▸ Subgroup.mem_zpowers b
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 m
    have : a ^ j = 1 ∨ a ^ j = a := by
      have a2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
      rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
      · left; rw [zpow_mul, a2, one_zpow]
      · right; rw [zpow_add, zpow_mul, a2, one_zpow, one_mul, zpow_one]
    rw [hj] at this
    rcases this with h | h
    · exact hb1 h
    · exact hba h
  refine ⟨⟨o _ _ k4s (by decide), o _ _ k11s (by decide), o _ _ k14s (by decide)⟩,
    ⟨M_card .., M_card .., M_card ..⟩, centre_desc, ⟨center4, center11, center14⟩,
    ⟨noc (by rw [center4, center11]; omega), noc (by rw [center4, center14]; omega),
      noc (by rw [center11, center14]; omega)⟩,
    ⟨iso4, iso11, iso14⟩,
    ⟨⟨o _ _ h3 (by decide), o _ _ h5 (by decide), o _ _ h7 (by decide)⟩, noniso16⟩,
    fun n m _ _ h u v hu hv ho => least n m h u v hu hv ho,
    ?_, zne _ _ k4s (by decide) (by decide), zne _ _ k4s (by decide) (by decide),
    zne _ _ k11s (by decide) (by decide)⟩
  intro hc
  have := sub_eq_of_card (Subgroup.zpowers k4) (Subgroup.zpowers k11) (by
    rw [Nat.card_zpowers, Nat.card_zpowers, o _ _ k4s (by decide), o _ _ k11s (by decide)])
  exact zne _ _ k4s (by decide) (by decide) this

/-! ## Mutual quotients -/

lemma c2c2 : ∀ x : C 2 × C 2, x ^ 2 = 1 := by decide
lemma c4c2 : ∀ x : C 4 × C 2, x ^ 4 = 1 := by decide

/-- Atom `grp.products.false-mutual-quotients.witness`. -/
theorem mutual_quotients :
    (let H : Subgroup (C 4) := Subgroup.zpowers (ofAdd 2)
     Nat.card H = 2 ∧ Nat.card (C 4 ⧸ H) = 2 ∧ Nonempty (C 4 ⧸ H ≃* H) ∧
     IsEmpty (C 4 ≃* H × H) ∧ IsEmpty (C 4 ≃* C 2 × C 2)) ∧
    (let H : Subgroup (C 8) := Subgroup.zpowers (ofAdd 2)
     let K : Subgroup (C 8) := Subgroup.zpowers (ofAdd 4)
     H ≠ K ∧ Nonempty (H ≃* C 4) ∧ Nonempty (K ≃* C 2) ∧ Nonempty (C 8 ⧸ H ≃* K) ∧
     Nonempty (C 8 ⧸ K ≃* H) ∧ orderOf (ofAdd (1 : ZMod 8)) = 8 ∧
     (∀ x : C 4 × C 2, orderOf x ≠ 8) ∧ IsEmpty (C 8 ≃* H × K) ∧ K ≤ H ∧ H ⊓ K ≠ ⊥) := by
  have ord : ∀ (n : ℕ) [NeZero n] (a : ZMod n) (k : ℕ), k ∣ n → 0 < k → (a.val = n / k) →
      orderOf (ofAdd a) = k := by
    intro n _ a k hk hk0 ha
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [orderOf_ofAdd_eq_addOrderOf, ← ZMod.natCast_zmod_val a, ha,
      ZMod.addOrderOf_coe _ hn0.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk),
      Nat.div_div_self hk hn0.ne']
  have cq : ∀ (n : ℕ) [NeZero n] (H : Subgroup (C n)) (k : ℕ), Nat.card H = k → 0 < k →
      Nat.card (C n ⧸ H) = n / k := by
    intro n _ H k hk hk0
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    have hn : Nat.card (C n) = n := by simp [C]
    rw [hn, hk] at h
    exact (Nat.div_eq_of_eq_mul_left hk0 h).symm
  have expo : ∀ {A B : Type} [Group A] [Group B] (g : A) (k : ℕ), (∀ x : B, x ^ k = 1) →
      g ^ k ≠ 1 → IsEmpty (A ≃* B) := by
    intro A B _ _ g k h hg
    exact ⟨fun e => hg (e.injective (by rw [map_pow, h, map_one]))⟩
  constructor
  · intro H
    have c2 : Nat.card H = 2 := by
      rw [Nat.card_zpowers]; exact ord 4 2 2 (by norm_num) (by norm_num) (by decide)
    have q2 : Nat.card (C 4 ⧸ H) = 2 := cq 4 H 2 c2 (by norm_num)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨c2, q2, ⟨mulEquivOfPrimeCardEq q2 c2⟩, ?_, ?_⟩
    · refine expo (ofAdd 1) 2 (fun x => ?_) (by decide)
      have : ∀ y : H, y ^ 2 = 1 := fun y => c2 ▸ pow_card_eq_one'
      exact Prod.ext (this _) (this _)
    · exact expo (ofAdd 1) 2 c2c2 (by decide)
  · intro H K
    have cH : Nat.card H = 4 := by
      rw [Nat.card_zpowers]; exact ord 8 2 4 (by norm_num) (by norm_num) (by decide)
    have cK : Nat.card K = 2 := by
      rw [Nat.card_zpowers]; exact ord 8 4 2 (by norm_num) (by norm_num) (by decide)
    have qH : Nat.card (C 8 ⧸ H) = 2 := cq 8 H 4 cH (by norm_num)
    have qK : Nat.card (C 8 ⧸ K) = 4 := cq 8 K 2 cK (by norm_num)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hKH : K ≤ H := by
      rw [Subgroup.zpowers_le]
      exact Subgroup.mem_zpowers_iff.2 ⟨2, by decide⟩
    refine ⟨fun h => by rw [h, cK] at cH; omega,
      ⟨mulEquivOfCyclicCardEq (by rw [cH]; simp [C])⟩,
      ⟨mulEquivOfPrimeCardEq (p := 2) cK (by simp [C])⟩,
      ⟨mulEquivOfPrimeCardEq qH cK⟩,
      ⟨mulEquivOfCyclicCardEq (qK.trans cH.symm)⟩,
      ord 8 1 8 (by norm_num) (by norm_num) (by decide), ?_, ?_, hKH, ?_⟩
    · intro x h
      have := orderOf_dvd_of_pow_eq_one (c4c2 x)
      rw [h] at this
      omega
    · refine expo (ofAdd 1) 4 (fun x => ?_) (by decide)
      have a : ∀ y : H, y ^ 4 = 1 := fun y => cH ▸ pow_card_eq_one'
      have b : ∀ y : K, y ^ 4 = 1 := fun y => by
        have h2 : y ^ 2 = 1 := cK ▸ pow_card_eq_one'
        rw [show 4 = 2 * 2 from rfl, pow_mul, h2, one_pow]
      exact Prod.ext (a _) (b _)
    · rw [inf_eq_right.2 hKH]
      intro h
      rw [h, Subgroup.card_bot] at cK
      omega

/-! ## Order fifteen -/

/-- A non-abelian `C q ⋊ C p` exists exactly when `p` divides `q - 1`. -/
lemma pq_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (∃ φ : C p →* MulAut (C q), ¬ ∀ x y : C q ⋊[φ] C p, x * y = y * x) ↔ p ∣ q - 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have cardAut : Nat.card (MulAut (C q)) = q - 1 := by
    rw [IsCyclic.card_mulAut]
    simp [C, Nat.totient_prime hq]
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite (MulAut (C q)) := Finite.of_injective (fun f => (f : C q → C q)) DFunLike.coe_injective
  have cp : Nat.card (C p) = p := by simp [C]
  simp only [abelian_iff_trivial]
  constructor
  · rintro ⟨φ, hφ⟩
    have inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      have : Fact (Nat.card (C p)).Prime := ⟨cp.symm ▸ hp⟩
      rcases φ.ker.eq_bot_or_eq_top_of_prime_card with h | h
      · exact h
      · exact absurd (MonoidHom.ker_eq_top_iff.1 h) hφ
    have := Subgroup.card_subgroup_dvd_card φ.range
    rwa [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, cp, cardAut] at this
  · intro h
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := MulAut (C q)) p (cardAut ▸ h)
    have e : C p ≃* Subgroup.zpowers u :=
      mulEquivOfPrimeCardEq (p := p) cp (by rw [Nat.card_zpowers, hu])
    refine ⟨(Subgroup.zpowers u).subtype.comp e.toMonoidHom, fun h1 => ?_⟩
    have : u = 1 := by
      have hx := DFunLike.congr_fun h1 (e.symm ⟨u, Subgroup.mem_zpowers u⟩)
      simpa using hx
    rw [this, orderOf_one] at hu
    exact hp.one_lt.ne hu

/-- Atom `grp.products.false-nonabelian-pq-always-exists.witness`. -/
theorem order_fifteen :
    Nat.card (MulAut (C 5)) = 4 ∧
    (∀ φ : C 3 →* MulAut (C 5), φ = 1 ∧ Nonempty (C 5 ⋊[φ] C 3 ≃* C 5 × C 3) ∧
      IsCyclic (C 5 ⋊[φ] C 3) ∧ Nat.card (C 5 ⋊[φ] C 3) = 15 ∧
      ∀ x y : C 5 ⋊[φ] C 3, x * y = y * x) ∧
    (∀ (G : Type) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → p < q → ∀ [NeZero p] [NeZero q],
      ∃ φ : C p →* MulAut (C q), ¬ ∀ x y : C q ⋊[φ] C p, x * y = y * x) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ((¬ ∃ φ : C p →* MulAut (C q), ¬ ∀ x y : C q ⋊[φ] C p, x * y = y * x) ↔ ¬ p ∣ q - 1)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 →
      3 ≤ p ∧ 5 ≤ q ∧ 15 ≤ p * q ∧ (p * q = 15 → p = 3 ∧ q = 5)) ∧
    (¬ 3 ∣ 11 - 1 ∧ ¬ 5 ∣ 7 - 1 ∧ ¬ 3 ∣ 17 - 1) ∧
    (∀ p < 52, ∀ q < 52, p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 → p * q ≤ 51 →
      p * q = 15 ∨ p * q = 33 ∨ p * q = 35 ∨ p * q = 51) := by
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have no : ¬ ∃ φ : C 3 →* MulAut (C 5), ¬ ∀ x y : C 5 ⋊[φ] C 3, x * y = y * x := by
    rw [pq_iff]; decide
  have least : ∀ p q : ℕ, p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 →
      3 ≤ p ∧ 5 ≤ q ∧ 15 ≤ p * q ∧ (p * q = 15 → p = 3 ∧ q = 5) := by
    intro p q hp hq hpq h
    have h2 := hp.two_le
    have p2 : p ≠ 2 := by
      rintro rfl
      apply h
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
      omega
    have p3 : 3 ≤ p := by omega
    have q4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
    have q5 : 5 ≤ q := by
      by_contra hc
      have : q = 4 := by omega
      exact q4 this
    have m : 15 ≤ p * q := Nat.mul_le_mul p3 q5
    refine ⟨p3, q5, m, fun e => ?_⟩
    have a : p * 5 ≤ 15 := e ▸ Nat.mul_le_mul_left p q5
    have b : 3 * q ≤ 15 := e ▸ Nat.mul_le_mul_right q p3
    omega
  refine ⟨?_, fun φ => ?_, ?_, ?_, ?_, least, by decide, ?_⟩
  · rw [IsCyclic.card_mulAut]
    have : Nat.card (C 5) = 5 := by simp [C]
    rw [this]; decide
  · have h1 : φ = 1 := by
      by_contra h
      exact no ⟨φ, fun hc => h ((abelian_iff_trivial φ).1 hc)⟩
    have cyc : IsCyclic (C 5 × C 3) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      have a : Nat.card (C 5) = 5 := by simp [C]
      have b : Nat.card (C 3) = 3 := by simp [C]
      rw [a, b]; decide
    subst h1
    have e : C 5 ⋊[(1 : C 3 →* MulAut (C 5))] C 3 ≃* C 5 × C 3 := SemidirectProduct.mulEquivProd
    refine ⟨rfl, ⟨e⟩, isCyclic_of_surjective e.symm e.symm.surjective, ?_,
      (abelian_iff_trivial _).2 rfl⟩
    rw [SemidirectProduct.card]; simp [C]
  · intro G _ hG
    exact (((Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect.classification (p := 3) (q := 5)
      Nat.prime_three (by norm_num)).2.1 (by decide)) G (by rw [hG])).1
  · intro h
    exact no (h 3 5 Nat.prime_three Nat.prime_five (by norm_num))
  · intro p q hp hq _
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    rw [pq_iff]
  · intro p _ q _ hp hq hpq h hle
    obtain ⟨p3, q5, -, -⟩ := least p q hp hq hpq h
    have pu : p ≤ 7 := by
      by_contra hc
      have : 8 * 9 ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have qu : q ≤ 17 := by
      have := Nat.mul_le_mul_right q p3
      omega
    interval_cases p <;> interval_cases q <;>
      first
      | omega
      | (revert hp; decide)
      | (revert hq; decide)

/-! ## Non-simple groups that do not split -/

def Splits (G : Type*) [Group G] : Prop :=
  ∃ N K : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ K ≠ ⊥ ∧ Subgroup.IsComplement' N K

lemma not_splits {G : Type*} [Group G] (z : G) (hz : z ≠ 1)
    (h : ∀ H : Subgroup G, H ≠ ⊥ → z ∈ H) : ¬ Splits G := by
  rintro ⟨N, K, -, hN, hK, c⟩
  exact hz (Subgroup.disjoint_def.1 c.disjoint (h N hN) (h K hK))

lemma cyclic_p (G : Type*) [Group G] [IsCyclic G] (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k)
    (hG : Nat.card G = p ^ k) :
    (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧ (∀ i ≤ k, ∃! H : Subgroup G, Nat.card H = p ^ i) ∧
    (∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊥ → ∃ P : Subgroup G, Nat.card P = p ∧ P ≤ H ∧ P ≤ K) ∧
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) ∧ ¬ Splits G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  have pows : ∀ H : Subgroup G, ∃ i ≤ k, Nat.card H = p ^ i := fun H =>
    (Nat.dvd_prime_pow hp).1 (hG ▸ Subgroup.card_subgroup_dvd_card H)
  have ex : ∀ i ≤ k, ∃ H : Subgroup G, Nat.card H = p ^ i := fun i hi =>
    Sylow.exists_subgroup_card_pow_prime p (hG ▸ pow_dvd_pow p hi)
  obtain ⟨P, hP⟩ := ex 1 (by omega)
  rw [pow_one] at hP
  have le : ∀ H : Subgroup G, H ≠ ⊥ → P ≤ H := by
    intro H hH
    obtain ⟨i, -, hi⟩ := pows H
    apply sub_le_of_dvd
    rw [hP, hi]
    refine dvd_pow_self p fun h0 => hH ?_
    rw [h0, pow_zero] at hi
    exact Subgroup.card_eq_one.1 hi
  have Pne : P ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at hP
    exact hp.one_lt.ne hP
  refine ⟨fun H K => ?_, fun i hi => ?_, fun H K hH hK => ⟨P, hP, le H hH, le K hK⟩, ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := pows H
    obtain ⟨j, -, hj⟩ := pows K
    rcases le_total i j with h | h
    · exact Or.inl (sub_le_of_dvd _ _ (by rw [hi, hj]; exact pow_dvd_pow p h))
    · exact Or.inr (sub_le_of_dvd _ _ (by rw [hi, hj]; exact pow_dvd_pow p h))
  · obtain ⟨H, hH⟩ := ex i hi
    exact ⟨H, hH, fun K hK => sub_eq_of_card K H (hK.trans hH.symm)⟩
  · have : IsMulCommutative G := inferInstance
    refine ⟨P, inferInstance, Pne, fun h => ?_⟩
    rw [h, Subgroup.card_top, hG] at hP
    have : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at this
    omega
  · have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).2 Pne
    obtain ⟨z, hz⟩ := exists_ne (1 : P)
    exact not_splits z.val (fun h => hz (Subtype.ext h)) fun H hH => le H hH z.2

abbrev Q8 := QuaternionGroup 2

lemma four_le (G : Type*) [Group G] [Finite G] (N : Subgroup G) (h1 : N ≠ ⊥) (h2 : N ≠ ⊤) :
    4 ≤ Nat.card G := by
  have a : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.2 h1
  have b : 1 < N.index := Subgroup.one_lt_index_of_ne_top h2
  rw [← N.card_mul_index]
  exact Nat.mul_le_mul a b

/-- Atom `grp.products.false-nonsimple-groups-split.witness`. -/
theorem nonsimple_split :
    ((Subgroup.zpowers (ofAdd (2 : ZMod 4))).Normal ∧
      Subgroup.zpowers (ofAdd (2 : ZMod 4)) ≠ ⊥ ∧ Subgroup.zpowers (ofAdd (2 : ZMod 4)) ≠ ⊤ ∧
      (∀ x : C 4, x ∈ Subgroup.zpowers (ofAdd (2 : ZMod 4)) ↔ x = 1 ∨ x = ofAdd 2) ∧
      ¬ Splits (C 4)) ∧
    ¬ (∀ (G : Type) [Group G], (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) → Splits G) ∧
    (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G), N ≠ ⊥ → N ≠ ⊤ → 4 ≤ Nat.card G) ∧
    (∀ (G : Type) [Group G] [IsCyclic G] (p k : ℕ), p.Prime → 2 ≤ k → Nat.card G = p ^ k →
      (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧ (∀ i ≤ k, ∃! H : Subgroup G, Nat.card H = p ^ i) ∧
      (∀ H K : Subgroup G, H ≠ ⊥ → K ≠ ⊥ → ∃ P : Subgroup G, Nat.card P = p ∧ P ≤ H ∧ P ≤ K) ∧
      (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) ∧ ¬ Splits G) ∧
    (Nat.card Q8 = 8 ∧ (¬ ∀ x y : Q8, x * y = y * x) ∧
      (∀ H : Subgroup Q8, H ≠ ⊥ → (QuaternionGroup.a 2 : Q8) ∈ H) ∧
      (∃ N : Subgroup Q8, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) ∧ ¬ Splits Q8) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → (¬ ∀ x y : G, x * y = y * x) →
      Nonempty (DihedralGroup 3 ≃* G)) ∧
    (Subgroup.IsComplement' (alternatingGroup (Fin 3)) (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      Splits S3 ∧ Nonempty (DihedralGroup 3 ≃* S3)) := by
  have c4 := cyclic_p (C 4) 2 2 Nat.prime_two le_rfl (by simp [C])
  have mem : ∀ x : C 4, x ∈ Subgroup.zpowers (ofAdd (2 : ZMod 4)) ↔ x = 1 ∨ x = ofAdd 2 := by
    intro x
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : (ofAdd (2 : ZMod 4)) ^ 2 = 1 := by decide
      rw [pow_eq_pow_mod n h2]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, pow_one _⟩
  have q8mem : ∀ H : Subgroup Q8, H ≠ ⊥ → (QuaternionGroup.a 2 : Q8) ∈ H := by
    intro H hH
    obtain ⟨x, hx, h1⟩ := H.bot_or_exists_ne_one.resolve_left hH
    have key : ∀ x : Q8, x ≠ 1 → x = .a 2 ∨ x ^ 2 = .a 2 := by decide
    rcases key x h1 with h | h
    · exact h ▸ hx
    · exact h ▸ pow_mem hx 2
  have q8c : Nat.card Q8 = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have S3s : Subgroup.IsComplement' (alternatingGroup (Fin 3))
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
    have ot : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      (Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩)
    apply Subgroup.isComplement'_of_coprime
    · rw [Nat.card_zpowers, ot, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_perm]
      rfl
    · rw [Nat.card_zpowers, ot, nat_card_alternatingGroup]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
  have h2 : (QuaternionGroup.a 2 : Q8) ≠ 1 := by decide
  refine ⟨⟨inferInstance, ?_, ?_, mem, c4.2.2.2.2⟩, ?_,
    fun G _ _ N a b => four_le G N a b, fun G _ _ p k hp hk h => cyclic_p G p k hp hk h,
    ⟨q8c, by decide, q8mem, ?_, not_splits _ h2 q8mem⟩, ?_, S3s, ?_, d3s3⟩
  · rw [Ne, Subgroup.zpowers_eq_bot]; decide
  · intro h
    have := (mem (ofAdd 1)).1 (h ▸ trivial)
    revert this; decide
  · intro h
    exact c4.2.2.2.2 (h (C 4) c4.2.2.2.1)
  · refine ⟨Subgroup.zpowers (.a 2), ⟨fun x hx g => ?_⟩, by rwa [Ne, Subgroup.zpowers_eq_bot], ?_⟩
    · have central : ∀ g : Q8, g * .a 2 * g⁻¹ = .a 2 := by decide
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [← conj_zpow, central]
      exact Subgroup.zpow_mem_zpowers _ _
    · intro h
      have o : orderOf (QuaternionGroup.a 2 : Q8) = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime (by decide) h2
      have := congrArg (fun H : Subgroup Q8 => Nat.card H) h
      simp only [Nat.card_zpowers, Subgroup.card_top, o, q8c] at this
      omega
  · intro G _ _ h8 hna
    by_cases h6 : Nat.card G = 6
    · refine six G h6 fun hc => hna fun x y => ?_
      have : IsMulCommutative G := inferInstance
      exact mul_comm' x y
    exfalso
    apply hna
    rcases comm_of_small G h8 h6 with h | ⟨h4, -⟩
    · have : IsMulCommutative G := inferInstance
      exact mul_comm'
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h4]; norm_num)
      exact mul_comm'
  · refine ⟨_, _, inferInstance, ?_, ?_, S3s⟩
    · intro h
      have m : (finRotate 3) ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]; decide
      rw [h, Subgroup.mem_bot] at m
      revert m; decide
    · rw [Ne, Subgroup.zpowers_eq_bot]; decide

/-! ## Normal with product everything -/

/-- Atom `grp.products.false-normal-and-product-suffice.witness`. -/
theorem normal_and_product :
    (let i : Q8 := .a 1
     let j : Q8 := .xa 0
     let H := Subgroup.zpowers i
     let K := Subgroup.zpowers j
     H.index = 2 ∧ K.index = 2 ∧ H.Normal ∧ K.Normal ∧ Nat.card H = 4 ∧ Nat.card K = 4 ∧
     H ≠ ⊤ ∧ K ≠ ⊤ ∧ (↑H : Set Q8) * (↑K : Set Q8) = Set.univ ∧
     (∀ x, x ∈ H ⊓ K ↔ x = 1 ∨ x = .a 2) ∧ Nat.card (H × K) = 16 ∧
     ¬ Function.Injective (fun p : H × K => (p.1 : Q8) * p.2) ∧
     (¬ ∀ p q : H × K, ((p * q).1 : Q8) * (p * q).2 = ((p.1 : Q8) * p.2) * ((q.1 : Q8) * q.2)) ∧
     i * j ≠ j * i ∧ j * i = .a 2 * (i * j) ∧ i * j * i⁻¹ * j⁻¹ = .a 2 ∧ (.a 2 : Q8) ≠ 1) ∧
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), Nat.card G < 8 → H.Normal → K.Normal →
      H ≠ ⊤ → K ≠ ⊤ → (↑H : Set G) * (↑K : Set G) = Set.univ → H ⊓ K = ⊥) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) (h k : G), h ∈ H → k ∈ K →
      (h * k = 1 ↔ ∃ x ∈ H ⊓ K, h = x ∧ k = x⁻¹)) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal],
      (↑H : Set G) * (↑K : Set G) = Set.univ → Nonempty (G ⧸ (H ⊓ K) ≃* (G ⧸ H) × (G ⧸ K))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j H K
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have q8c : Nat.card Q8 = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have oi : orderOf i = 4 := by
      have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := i) (by decide) (by decide)
      simpa using this
    have oj : orderOf j = 4 := by
      have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := j) (by decide) (by decide)
      simpa using this
    have cH : Nat.card H = 4 := by rw [Nat.card_zpowers, oi]
    have cK : Nat.card K = 4 := by rw [Nat.card_zpowers, oj]
    have idx : ∀ L : Subgroup Q8, Nat.card L = 4 → L.index = 2 := fun L h => by
      have := L.card_mul_index
      rw [h, q8c] at this; omega
    have iH := idx H cH
    have iK := idx K cK
    have mem : ∀ (g x : Q8), x ∈ Subgroup.zpowers g ↔ ∃ n : Fin 4, g ^ (n : ℕ) = x := by
      intro g x
      have g4 : ∀ g : Q8, g ^ 4 = 1 := by decide
      rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n (g4 g)).symm⟩
      · rintro ⟨n, h⟩; exact ⟨n, h⟩
    have prod : (↑H : Set Q8) * (↑K : Set Q8) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      have key : ∀ x : Q8, ∃ a b : Fin 4, i ^ (a : ℕ) * j ^ (b : ℕ) = x := by decide
      obtain ⟨a, b, h⟩ := key x
      exact ⟨_, (mem i _).2 ⟨a, rfl⟩, _, (mem j _).2 ⟨b, rfl⟩, h⟩
    have inter : ∀ x, x ∈ H ⊓ K ↔ x = 1 ∨ x = .a 2 := by
      intro x
      rw [Subgroup.mem_inf, mem, mem]
      revert x; decide
    have ne : i * j ≠ j * i := by decide
    have mi : i ∈ H := Subgroup.mem_zpowers i
    have mj : j ∈ K := Subgroup.mem_zpowers j
    refine ⟨iH, iK, Subgroup.normal_of_index_eq_two iH, Subgroup.normal_of_index_eq_two iK, cH, cK,
      fun h => by rw [h, Subgroup.index_top] at iH; omega,
      fun h => by rw [h, Subgroup.index_top] at iK; omega, prod, inter,
      by rw [Nat.card_prod, cH, cK], ?_, ?_, ne, by decide, by decide, by decide⟩
    · intro inj
      have := Nat.card_le_card_of_injective _ inj
      rw [Nat.card_prod, cH, cK, q8c] at this
      omega
    · intro h
      have := h (1, ⟨j, mj⟩) (⟨i, mi⟩, 1)
      simp at this
      exact ne this
  · intro G _ _ H K h8 _ _ hH hK hprod
    by_contra hne
    have i2 : ∀ L : Subgroup G, L ≠ ⊤ → 2 ≤ L.index := fun L h => Subgroup.one_lt_index_of_ne_top h
    have key : ∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B ≠ ⊥ → ¬ A ≤ B → Nat.card A ≤ 3 → False := by
      intro A B _ _ hne hAB h3
      have h1 : 1 < Nat.card (A ⊓ B : Subgroup G) := Subgroup.one_lt_card_iff_ne_bot _ |>.2 hne
      have hd : Nat.card (A ⊓ B : Subgroup G) ∣ Nat.card A := Subgroup.card_dvd_of_le inf_le_left
      have hlt : Nat.card (A ⊓ B : Subgroup G) ≠ Nat.card A := fun e =>
        hAB (inf_eq_left.1 (Subgroup.eq_of_le_of_card_ge inf_le_left e.ge))
      obtain ⟨c, hc⟩ := hd
      have c2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · rw [mul_zero] at hc
          exact absurd hc (Nat.card_pos (α := A)).ne'
        · exact absurd (by simpa using hc.symm) hlt
        · omega
      have := Nat.mul_le_mul (show 2 ≤ Nat.card (A ⊓ B : Subgroup G) by omega) c2
      omega
    have small : Nat.card H ≤ 3 := by
      have := Nat.mul_le_mul_left (Nat.card H) (i2 H hH)
      rw [H.card_mul_index] at this
      omega
    have nle : ¬ H ≤ K := fun h => by
      apply hK
      rw [eq_top_iff]
      intro x _
      have : x ∈ (↑H : Set G) * (↑K : Set G) := hprod ▸ trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      exact mul_mem (h ha) hb
    exact key H K hH hK hne nle small
  · intro G _ H K h k hh hk
    constructor
    · intro e
      have e1 : k = h⁻¹ := eq_inv_of_mul_eq_one_right e
      refine ⟨h, ⟨hh, ?_⟩, rfl, e1⟩
      have := inv_mem hk
      rwa [e1, inv_inv] at this
    · rintro ⟨x, -, rfl, rfl⟩
      exact mul_inv_cancel _
  · intro G _ H K _ _ hprod
    let f : G →* (G ⧸ H) × (G ⧸ K) := (QuotientGroup.mk' H).prod (QuotientGroup.mk' K)
    have ker : f.ker = H ⊓ K := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    have surj : Function.Surjective f := by
      rintro ⟨x, y⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      have : x⁻¹ * y ∈ (↑H : Set G) * (↑K : Set G) := hprod ▸ trivial
      obtain ⟨a, ha, b, hb, e⟩ := this
      refine ⟨x * a, Prod.ext ?_ ?_⟩
      · change ((x * a : G) : G ⧸ H) = x
        rw [QuotientGroup.eq]
        simpa using ha
      · change ((x * a : G) : G ⧸ K) = y
        rw [QuotientGroup.eq]
        have : (x * a)⁻¹ * y = b := by
          rw [mul_inv_rev, mul_assoc, ← e]; simp
        rw [this]; exact hb
    exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f surj)⟩

/-! ## Normal subgroups of a product -/

def E : Subgroup (S3 × S3) :=
  (MonoidHom.eqLocus (Equiv.Perm.sign.comp (MonoidHom.fst S3 S3))
    (Equiv.Perm.sign.comp (MonoidHom.snd S3 S3)))

instance : DecidablePred (· ∈ E) := fun p =>
  inferInstanceAs (Decidable (Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2))

lemma not_prod {G H : Type*} [Group G] [Group H] (L : Subgroup (G × H))
    (h1 : ∀ g, ∃ h, (g, h) ∈ L) (h2 : ∀ h, ∃ g, (g, h) ∈ L) (hne : L ≠ ⊤) :
    ¬ ∃ (M : Subgroup G) (N : Subgroup H), L = M.prod N := by
  rintro ⟨M, N, rfl⟩
  apply hne
  rw [eq_top_iff]
  rintro ⟨g, h⟩ -
  obtain ⟨_, a⟩ := h1 g
  obtain ⟨_, b⟩ := h2 h
  exact ⟨(Subgroup.mem_prod.1 a).1, (Subgroup.mem_prod.1 b).2⟩

/-- Atom `grp.products.false-normal-subgroups-are-products.witness`. -/
theorem normal_subgroups :
    ((∀ p, p ∈ E ↔ Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2) ∧ E.Normal ∧ Nat.card E = 18 ∧
      E.map (MonoidHom.fst S3 S3) = ⊤ ∧ E.map (MonoidHom.snd S3 S3) = ⊤ ∧
      (¬ ∃ (M N : Subgroup S3), E = M.prod N) ∧
      E.comap (MonoidHom.inl S3 S3) = alternatingGroup (Fin 3) ∧
      (alternatingGroup (Fin 3)).index = 2) ∧
    (let D : Subgroup (C 2 × C 2) := ((MonoidHom.id (C 2)).prod (MonoidHom.id (C 2))).range
     D.Normal ∧ ¬ ∃ (M N : Subgroup (C 2)), D = M.prod N) ∧
    (∀ (G H : Type) [Group G] [Group H] (L : Subgroup (G × H)) [L.Normal],
      let A := L.map (MonoidHom.fst G H)
      let A0 := L.comap (MonoidHom.inl G H)
      (∀ g : G, ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ A0) ∧
      (∀ a ∈ A, ∀ a' ∈ A, a * a' * a⁻¹ * a'⁻¹ ∈ A0)) := by
  have p1 : ∀ g : S3, (g, g) ∈ E := fun g => (rfl : Equiv.Perm.sign g = Equiv.Perm.sign g)
  refine ⟨⟨fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor
    intro x hx g
    change Equiv.Perm.sign (g.1 * x.1 * g.1⁻¹) = Equiv.Perm.sign (g.2 * x.2 * g.2⁻¹)
    change Equiv.Perm.sign x.1 = Equiv.Perm.sign x.2 at hx
    simp only [map_mul, map_inv, mul_inv_cancel_comm, hx]
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [eq_top_iff]; intro g _; exact ⟨(g, g), p1 g, rfl⟩
  · rw [eq_top_iff]; intro g _; exact ⟨(g, g), p1 g, rfl⟩
  · refine not_prod E (fun g => ⟨g, p1 g⟩) (fun g => ⟨g, p1 g⟩) fun h => ?_
    have m : (Equiv.swap (0 : Fin 3) 1, (1 : S3)) ∈ E := h ▸ trivial
    revert m; decide
  · ext a
    change Equiv.Perm.sign a = Equiv.Perm.sign (1 : S3) ↔ _
    rw [map_one, Equiv.Perm.mem_alternatingGroup]
  · exact alternatingGroup.index_eq_two
  · intro D
    have : D.Normal := by
      constructor
      intro x hx g
      have : g * x * g⁻¹ = x := by rw [mul_comm g, mul_inv_cancel_right]
      rwa [this]
    have p : ∀ g : C 2, (g, g) ∈ D := fun g => ⟨g, rfl⟩
    refine ⟨this, not_prod D (fun g => ⟨g, p g⟩) (fun g => ⟨g, p g⟩) fun h => ?_⟩
    have m : (ofAdd (1 : ZMod 2), (1 : C 2)) ∈ D := h ▸ trivial
    obtain ⟨x, hx⟩ := m
    have a : x = ofAdd (1 : ZMod 2) := congrArg Prod.fst hx
    have b : x = 1 := congrArg Prod.snd hx
    rw [b] at a
    revert a; decide
  · intro G H _ _ L hL A A0
    have main : ∀ g : G, ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ A0 := by
      rintro g _ ⟨⟨a, b⟩, hab, rfl⟩
      change (g * a * g⁻¹ * a⁻¹, (1 : H)) ∈ L
      have c := hL.conj_mem _ hab (g, 1)
      have := mul_mem c (inv_mem hab)
      simpa using this
    exact ⟨main, fun a _ a' ha' => main a a' ha'⟩

/-! ## Normalisers of four-groups in `S₄` -/

abbrev S4 := Equiv.Perm (Fin 4)
def s01 : S4 := Equiv.swap 0 1
def s23 : S4 := Equiv.swap 2 3
def cyc : S4 := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 1 3

def T : Subgroup S4 where
  carrier := {g | g = 1 ∨ g = s01 ∨ g = s23 ∨ g = s01 * s23}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : S4, (a = 1 ∨ a = s01 ∨ a = s23 ∨ a = s01 * s23) →
        (b = 1 ∨ b = s01 ∨ b = s23 ∨ b = s01 * s23) →
        (a * b = 1 ∨ a * b = s01 ∨ a * b = s23 ∨ a * b = s01 * s23) := by decide
    exact key a b ha hb
  inv_mem' {a} ha := by
    have key : ∀ a : S4, (a = 1 ∨ a = s01 ∨ a = s23 ∨ a = s01 * s23) →
        (a⁻¹ = 1 ∨ a⁻¹ = s01 ∨ a⁻¹ = s23 ∨ a⁻¹ = s01 * s23) := by decide
    exact key a ha

def R : Subgroup S4 where
  carrier := {g | g = 1 ∨ g = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
    g = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ g = (Equiv.swap 0 3 * Equiv.swap 1 2)}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : S4, (a = 1 ∨ a = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
        a = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ a = (Equiv.swap 0 3 * Equiv.swap 1 2)) →
        (b = 1 ∨ b = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
        b = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ b = (Equiv.swap 0 3 * Equiv.swap 1 2)) →
        (a * b = 1 ∨ a * b = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
        a * b = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ a * b = (Equiv.swap 0 3 * Equiv.swap 1 2)) := by
      decide
    exact key a b ha hb
  inv_mem' {a} ha := by
    have key : ∀ a : S4, (a = 1 ∨ a = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
        a = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ a = (Equiv.swap 0 3 * Equiv.swap 1 2)) →
        (a⁻¹ = 1 ∨ a⁻¹ = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
        a⁻¹ = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ a⁻¹ = (Equiv.swap 0 3 * Equiv.swap 1 2)) := by
      decide
    exact key a ha

instance : DecidablePred (· ∈ T) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = s01 ∨ g = s23 ∨ g = s01 * s23))
instance : DecidablePred (· ∈ R) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = (Equiv.swap 0 1 * Equiv.swap 2 3) ∨
    g = (Equiv.swap 0 2 * Equiv.swap 1 3) ∨ g = (Equiv.swap 0 3 * Equiv.swap 1 2)))

abbrev Hol (G : Type*) [Group G] := G ⋊[MonoidHom.id (MulAut G)] MulAut G

def rho (G : Type*) [Group G] : Hol G →* Equiv.Perm G :=
  MonoidHom.mk' (fun x => x.right.toEquiv.trans (Equiv.mulLeft x.left)) fun x y => by
    ext g
    show x.left * x.right y.left * x.right (y.right g) = x.left * x.right (y.left * y.right g)
    rw [map_mul, mul_assoc]

lemma rho_inj (G : Type*) [Group G] : Function.Injective (rho G) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : x.left = 1 := by
    have := DFunLike.congr_fun hx 1
    change x.left * x.right 1 = 1 at this
    rwa [map_one, mul_one] at this
  refine SemidirectProduct.ext h1 ?_
  ext g
  have := DFunLike.congr_fun hx g
  change x.left * x.right g = g at this
  rwa [h1, one_mul] at this

lemma hol_card (G : Type*) [Group G] : Nat.card (Hol G) = Nat.card G * Nat.card (MulAut G) :=
  SemidirectProduct.card

lemma holV : Nat.card (Hol V) = 24 ∧ Nonempty (Hol V ≃* S4) := by
  have c : Nat.card (Hol V) = 24 := by
    rw [hol_card, card_aut_V]; simp [V]
  have cp : Nat.card (Equiv.Perm V) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have b : Function.Bijective (rho V) :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨rho_inj V, c.trans cp.symm⟩
  have e : V ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [V])
  exact ⟨c, ⟨(MulEquiv.ofBijective _ b).trans e.permCongrHom⟩⟩

/-- Atom `grp.products.false-normaliser-of-any-copy-is-the-holomorph.witness`. -/
theorem normaliser_copy :
    ((∀ g, g ∈ T ↔ g = 1 ∨ g = s01 ∨ g = s23 ∨ g = s01 * s23) ∧ Nonempty (T ≃* V) ∧
      (∀ g ∈ T, g.IsSwap → g = s01 ∨ g = s23) ∧ s01 ∈ T ∧ s23 ∈ T) ∧
    (∀ g : S4, g ∈ Subgroup.normalizer (T : Set S4) ↔
      (({g 0, g 1} : Finset (Fin 4)) = {0, 1} ∧ ({g 2, g 3} : Finset (Fin 4)) = {2, 3}) ∨
      (({g 0, g 1} : Finset (Fin 4)) = {2, 3} ∧ ({g 2, g 3} : Finset (Fin 4)) = {0, 1})) ∧
    (Nat.card (Subgroup.normalizer (T : Set S4)) = 8 ∧
      Subgroup.closure {cyc, s01} = Subgroup.normalizer (T : Set S4) ∧
      Nonempty (DihedralGroup 4 ≃* Subgroup.closure ({cyc, s01} : Set S4)) ∧
      (cyc 0 = 2 ∧ cyc 2 = 1 ∧ cyc 1 = 3 ∧ cyc 3 = 0)) ∧
    (Nat.card (Hol V) = 24 ∧ Nonempty (Hol V ≃* S4) ∧
      IsEmpty (Subgroup.normalizer (T : Set S4) ≃* Hol V)) ∧
    (Nonempty (R ≃* V) ∧ Function.Bijective (fun r : R => r.val 0) ∧
      Subgroup.normalizer (R : Set S4) = ⊤ ∧ Nonempty (Subgroup.normalizer (R : Set S4) ≃* Hol V)) ∧
    ((∀ t ∈ T, t 0 = 0 ∨ t 0 = 1) ∧ (∃ t ∈ T, t 0 = 1) ∧ s23 0 = 0 ∧
      ¬ Function.Bijective (fun t : T => t.val 0)) := by
  have four : ∀ (L : Subgroup S4) [Fintype L], Fintype.card L = 4 → (∀ x : L, x ^ 2 = 1) →
      Nonempty (L ≃* V) := by
    intro L _ hc h2
    have hL : IsKleinFour L := by
      have c : Nat.card L = 4 := by rw [Nat.card_eq_fintype_card, hc]
      refine ⟨c, ?_⟩
      have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
      intro g hg
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (h2 g) hg
    have hV : IsKleinFour V :=
      { card_four := by simp [V], exponent_two := by
          rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
          intro g hg
          rw [orderOf_eq_prime_iff]
          exact ⟨by revert g; decide, hg⟩ }
    exact IsKleinFour.nonempty_mulEquiv
  have norm : ∀ g : S4, g ∈ Subgroup.normalizer (T : Set S4) ↔
      (({g 0, g 1} : Finset (Fin 4)) = {0, 1} ∧ ({g 2, g 3} : Finset (Fin 4)) = {2, 3}) ∨
      (({g 0, g 1} : Finset (Fin 4)) = {2, 3} ∧ ({g 2, g 3} : Finset (Fin 4)) = {0, 1}) := by
    intro g
    rw [Subgroup.mem_normalizer_iff]
    revert g
    decide +kernel
  have ncard : Nat.card (Subgroup.normalizer (T : Set S4)) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight norm), Nat.card_eq_fintype_card]
    decide +kernel
  -- the dihedral group
  let f : DihedralGroup 4 → S4 := fun x => match x with
    | .r i => cyc ^ i.val
    | .sr i => s01 * cyc ^ i.val
  have fm : ∀ a b, f (a * b) = f a * f b := by decide +kernel
  have finj : Function.Injective (MonoidHom.mk' f fm) := by
    change Function.Injective f
    unfold Function.Injective; decide +kernel
  have frange : (MonoidHom.mk' f fm).range = Subgroup.closure {cyc, s01} := by
    apply le_antisymm
    · rintro x ⟨a, rfl⟩
      have c : cyc ∈ Subgroup.closure ({cyc, s01} : Set S4) := Subgroup.subset_closure (by simp)
      have s : s01 ∈ Subgroup.closure ({cyc, s01} : Set S4) := Subgroup.subset_closure (by simp)
      cases a with
      | r i => exact pow_mem c _
      | sr i => exact mul_mem s (pow_mem c _)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨.r 1, by show cyc ^ (1 : ZMod 4).val = cyc; decide⟩
      · exact ⟨.sr 0, by show s01 * cyc ^ (0 : ZMod 4).val = s01; simp⟩
  have dih : Nonempty (DihedralGroup 4 ≃* Subgroup.closure ({cyc, s01} : Set S4)) :=
    ⟨(MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr frange)⟩
  have le : Subgroup.closure {cyc, s01} ≤ Subgroup.normalizer (T : Set S4) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact (norm _).2 (by decide)
    · exact (norm _).2 (by decide)
  have eq : Subgroup.closure {cyc, s01} = Subgroup.normalizer (T : Set S4) := by
    refine Subgroup.eq_of_le_of_card_ge le ?_
    obtain ⟨e⟩ := dih
    rw [ncard, ← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have noiso : IsEmpty (Subgroup.normalizer (T : Set S4) ≃* Hol V) :=
    ⟨fun e => by
      have := Nat.card_congr e.toEquiv
      rw [ncard, holV.1] at this
      omega⟩
  have Rbij : Function.Bijective (fun r : R => r.val 0) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by decide⟩
    unfold Function.Injective; decide +kernel
  have Rtop : Subgroup.normalizer (R : Set S4) = ⊤ := by
    rw [eq_top_iff]
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    clear hg
    revert g
    decide +kernel
  have T0 : ∀ t ∈ T, t 0 = 0 ∨ t 0 = 1 := by
    intro t ht
    have key : ∀ t ∈ T, t 0 = 0 ∨ t 0 = 1 := by decide
    exact key t ht
  obtain ⟨eH⟩ := holV.2
  refine ⟨⟨fun _ => Iff.rfl, four T (by decide) (by decide), ?_, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl rfl))⟩, norm, ⟨ncard, eq, dih, by decide⟩,
    ⟨holV.1, holV.2, noiso⟩,
    ⟨four R (by decide) (by decide), Rbij, Rtop,
      ⟨(MulEquiv.subgroupCongr Rtop).trans (Subgroup.topEquiv.trans eH.symm)⟩⟩,
    T0, ⟨s01, Or.inr (Or.inl rfl), by decide⟩, by decide, ?_⟩
  · have key : ∀ g ∈ T, (∃ x y : Fin 4, x ≠ y ∧ g = Equiv.swap x y) → g = s01 ∨ g = s23 := by
      decide +kernel
    exact fun g hg h => key g hg h
  · intro h
    obtain ⟨t, ht⟩ := h.2 2
    have := T0 t.val t.2
    change t.val 0 = 2 at ht
    rw [ht] at this
    revert this; decide

/-! ## Isomorphic holomorphs -/

abbrev D6 := DihedralGroup 6
abbrev Q := QuaternionGroup 3

/-- The automorphism `r ↦ r^k`, `s ↦ s r^j` of `D6`. -/
def aD (k : (ZMod 6)ˣ) (j : ZMod 6) : MulAut D6 where
  toFun x := match x with
    | .r i => .r ((k : ZMod 6) * i)
    | .sr i => .sr (j + (k : ZMod 6) * i)
  invFun x := match x with
    | .r i => .r (((k⁻¹ : (ZMod 6)ˣ) : ZMod 6) * i)
    | .sr i => .sr (((k⁻¹ : (ZMod 6)ˣ) : ZMod 6) * (i - j))
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    cases x <;> cases y <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> congr 1 <;> ring

def alpha : MulAut D6 := aD 1 3

lemma autD (b : MulAut D6) : ∃ (k : (ZMod 6)ˣ) (j : ZMod 6), b = aD k j := by
  have o : ∀ x : D6, x ^ 6 = 1 → x ^ 2 ≠ 1 → x ^ 3 ≠ 1 → x = .r 1 ∨ x = .r 5 := by decide
  have h1 := o (b (.r 1)) (by rw [← map_pow]; exact (congrArg b (by decide)).trans (map_one b))
    (fun h => by
      rw [← map_pow, MulEquiv.map_eq_one_iff] at h
      revert h; decide)
    (fun h => by
      rw [← map_pow, MulEquiv.map_eq_one_iff] at h
      revert h; decide)
  obtain ⟨k, hk⟩ : ∃ k : (ZMod 6)ˣ, b (.r 1) = .r (k : ZMod 6) := by
    rcases h1 with h | h
    · exact ⟨1, h⟩
    · exact ⟨-1, h.trans (by decide)⟩
  have rot : ∀ i : ZMod 6, b (.r i) = .r ((k : ZMod 6) * i) := fun i => by
    have e : (DihedralGroup.r i : D6) = (.r 1) ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [e, map_pow, hk, DihedralGroup.r_pow, ZMod.natCast_zmod_val]
  obtain ⟨j, hj⟩ : ∃ j, b (.sr 0) = .sr j := by
    cases h : b (.sr 0) with
    | r i =>
        have : b (.sr 0) = b (.r (((k⁻¹ : (ZMod 6)ˣ) : ZMod 6) * i)) := by
          rw [h, rot, Units.mul_inv_cancel_left]
        exact absurd (b.injective this) (by simp [reduceCtorEq])
    | sr j => exact ⟨j, rfl⟩
  refine ⟨k, j, ?_⟩
  ext x
  cases x with
  | r i => exact rot i
  | sr i =>
      have e : (DihedralGroup.sr i : D6) = .sr 0 * .r i := by simp
      conv_lhs => rw [e, map_mul, hj, rot]
      simp [aD]

lemma alpha_comm (b : MulAut D6) : alpha * b = b * alpha := by
  obtain ⟨k, j, rfl⟩ := autD b
  have three : ∀ k : (ZMod 6)ˣ, (k : ZMod 6) * 3 = 3 := by decide
  ext x
  cases x with
  | r i =>
      change (DihedralGroup.r ((1 : (ZMod 6)ˣ) * ((k : ZMod 6) * i)) : D6) =
        .r ((k : ZMod 6) * (((1 : (ZMod 6)ˣ) : ZMod 6) * i))
      simp
  | sr i =>
      change (DihedralGroup.sr (3 + ((1 : (ZMod 6)ˣ) : ZMod 6) * (j + (k : ZMod 6) * i)) : D6) =
        .sr (j + (k : ZMod 6) * (3 + ((1 : (ZMod 6)ˣ) : ZMod 6) * i))
      congr 1
      rw [Units.val_one, one_mul, one_mul, mul_add, three]; ring

lemma alpha_sq : alpha * alpha = 1 := by
  ext x
  cases x with
  | r i => change (DihedralGroup.r ((1 : ZMod 6) * ((1 : ZMod 6) * i)) : D6) = .r i; simp
  | sr i =>
      change (DihedralGroup.sr (3 + (1 : ZMod 6) * (3 + (1 : ZMod 6) * i)) : D6) = .sr i
      congr 1
      rw [one_mul, one_mul, ← add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, zero_add]

def cst : ZMod (2 * 3) → ZMod 6 := id

/-- The regular copy of the dicyclic group inside `Hol D6`. -/
def θf : Q → Hol D6
  | .a i => ⟨.r (cst i), 1⟩
  | .xa i => ⟨.sr (cst i), alpha⟩

lemma cst_add (i j : ZMod (2 * 3)) : cst (i + j) = cst i + cst j := rfl
lemma cst_sub (i j : ZMod (2 * 3)) : cst (i - j) = cst i - cst j := rfl

lemma al_r (i : ZMod 6) : alpha (.r i) = .r i := by
  change (DihedralGroup.r ((1 : ZMod 6) * i) : D6) = .r i
  rw [one_mul]
lemma al_sr (i : ZMod 6) : alpha (.sr i) = .sr (3 + i) := by
  change (DihedralGroup.sr (3 + (1 : ZMod 6) * i) : D6) = .sr (3 + i)
  rw [one_mul]

def θ : Q →* Hol D6 := MonoidHom.mk' θf (by
  rintro (i | i) (j | j)
  · refine SemidirectProduct.ext ?_ (one_mul _).symm
    change (DihedralGroup.r (cst (i + j)) : D6) = .r (cst i) * .r (cst j)
    rw [DihedralGroup.r_mul_r, cst_add]
  · refine SemidirectProduct.ext ?_ (one_mul _).symm
    change (DihedralGroup.sr (cst (j - i)) : D6) = .r (cst i) * .sr (cst j)
    rw [DihedralGroup.r_mul_sr, cst_sub]
  · refine SemidirectProduct.ext ?_ (mul_one _).symm
    change (DihedralGroup.sr (cst (i + j)) : D6) = .sr (cst i) * alpha (.r (cst j))
    rw [al_r, DihedralGroup.sr_mul_r, cst_add]
  · refine SemidirectProduct.ext ?_ alpha_sq.symm
    change (DihedralGroup.r (cst (((3 : ℕ) : ZMod (2 * 3)) + j - i)) : D6) =
      .sr (cst i) * alpha (.sr (cst j))
    rw [al_sr, DihedralGroup.sr_mul_sr, cst_sub, cst_add]
    rfl)

def e1 : Q ≃ D6 where
  toFun q := (θ q).left
  invFun x := match x with
    | .r i => .a i
    | .sr i => .xa i
  left_inv q := by cases q <;> rfl
  right_inv x := by cases x <;> rfl

lemma θ_inj : Function.Injective θ := fun _ _ h =>
  e1.injective (congrArg SemidirectProduct.left h)

lemma θ_right (q : Q) : (θ q).right = 1 ∨ (θ q).right = alpha := by
  cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma θ_right_comm (q : Q) (b : MulAut D6) : (θ q).right * b = b * (θ q).right := by
  rcases θ_right q with h | h
  · rw [h, one_mul, mul_one]
  · rw [h, alpha_comm]

/-- Conjugation by an automorphism preserves the copy. -/
lemma conj_inr (b : MulAut D6) (q : Q) : ∃ q' : Q, inr b * θ q * (inr b)⁻¹ = θ q' := by
  have form : inr b * θ q * (inr b)⁻¹ = (⟨b (θ q).left, (θ q).right⟩ : Hol D6) := by
    refine SemidirectProduct.ext ?_ ?_
    · simp [mul_left, mul_right, inv_left]
    · change b * (θ q).right * b⁻¹ = (θ q).right
      rw [← θ_right_comm, mul_inv_cancel_right]
  obtain ⟨k, j, hb⟩ := autD b
  cases q with
  | a i =>
      refine ⟨.a ((k : ZMod 6) * cst i : ZMod 6), form.trans (SemidirectProduct.ext ?_ rfl)⟩
      rw [hb]; rfl
  | xa i =>
      refine ⟨.xa (j + (k : ZMod 6) * cst i : ZMod 6), form.trans (SemidirectProduct.ext ?_ rfl)⟩
      rw [hb]; rfl

lemma decomp (n : Hol D6) : n = θ (e1.symm n.left) * inr ((θ (e1.symm n.left)).right⁻¹ * n.right) := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [mul_left, left_inr, map_one, mul_one]
    exact (e1.apply_symm_apply n.left).symm
  · rw [mul_right, right_inr, mul_inv_cancel_left]

instance θ_normal : θ.range.Normal := by
  constructor
  rintro x ⟨q, rfl⟩ n
  rw [decomp n]
  obtain ⟨q', h⟩ := conj_inr ((θ (e1.symm n.left)).right⁻¹ * n.right) q
  refine ⟨e1.symm n.left * q' * (e1.symm n.left)⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, ← h]
  group

noncomputable def cj : Hol D6 →* MulAut Q :=
  (MulAut.congr (MonoidHom.ofInjective θ_inj).symm).toMonoidHom.comp
    (MulAut.conjNormal (H := θ.range))

lemma cj_spec (n : Hol D6) (q : Q) : θ (cj n q) = n * θ q * n⁻¹ := by
  have h : ∀ y : θ.range, θ ((MonoidHom.ofInjective θ_inj).symm y) = y.val := fun y =>
    congrArg Subtype.val ((MonoidHom.ofInjective θ_inj).apply_symm_apply y)
  change θ ((MonoidHom.ofInjective θ_inj).symm
    (MulAut.conjNormal n ((MonoidHom.ofInjective θ_inj) q))) = _
  rw [h]
  rfl

noncomputable def Φf (n : Hol D6) : Hol Q :=
  ⟨e1.symm n.left, cj (inr ((θ (e1.symm n.left)).right⁻¹ * n.right))⟩

lemma Φ_of (t : Q) (b : MulAut D6) : Φf (θ t * inr b) = ⟨t, cj (inr b)⟩ := by
  have hl : (θ t * inr b : Hol D6).left = (θ t).left := by
    rw [mul_left, left_inr, map_one, mul_one]
  have ht : e1.symm (θ t * inr b : Hol D6).left = t := by
    rw [hl]; exact e1.symm_apply_apply t
  unfold Φf
  rw [ht, mul_right, right_inr, inv_mul_cancel_left]

noncomputable def Φ : Hol D6 →* Hol Q := MonoidHom.mk' Φf (by
  intro n m
  obtain ⟨t, b, rfl⟩ : ∃ t b, n = θ t * inr b := ⟨_, _, decomp n⟩
  obtain ⟨s, c, rfl⟩ : ∃ s c, m = θ s * inr c := ⟨_, _, decomp m⟩
  have prod : θ t * inr b * (θ s * inr c) = θ (t * cj (inr b) s) * inr (b * c) := by
    rw [map_mul θ, cj_spec, map_mul (inr : MulAut D6 →* Hol D6)]
    group
  rw [prod, Φ_of, Φ_of, Φ_of]
  refine SemidirectProduct.ext rfl ?_
  change cj (inr (b * c)) = cj (inr b) * cj (inr c)
  rw [map_mul inr, map_mul])

lemma Φ_inj : Function.Injective Φ := by
  rw [injective_iff_map_eq_one]
  intro n hn
  obtain ⟨t, b, rfl⟩ : ∃ t b, n = θ t * inr b := ⟨_, _, decomp n⟩
  change Φf _ = 1 at hn
  rw [Φ_of] at hn
  have ht : t = 1 := congrArg SemidirectProduct.left hn
  have hc : cj (inr b) = 1 := congrArg SemidirectProduct.right hn
  have hb : b = 1 := by
    ext x
    have h1 : inr b * θ (e1.symm x) * (inr b)⁻¹ = θ (e1.symm x) := by
      rw [← cj_spec, hc]; rfl
    rw [mul_inv_eq_iff_eq_mul] at h1
    have h2 := congrArg SemidirectProduct.left h1
    rw [mul_left, mul_left, left_inr, map_one, one_mul, mul_one, right_inr] at h2
    have h3 : (θ (e1.symm x)).left = x := e1.apply_symm_apply x
    rw [h3] at h2
    exact h2
  rw [ht, hb, map_one, map_one, one_mul]

lemma autQ_le : Finite (MulAut Q) ∧ Nat.card (MulAut Q) ≤ 12 := by
  have up : Function.Injective (fun f : MulAut Q =>
      ((⟨f (.a 1), by
          have h1 : (QuaternionGroup.a 1 : Q) ^ 6 = 1 ∧ (QuaternionGroup.a 1 : Q) ^ 2 ≠ 1 ∧
              (QuaternionGroup.a 1 : Q) ^ 3 ≠ 1 := by decide
          refine ⟨by rw [← map_pow, h1.1, map_one], fun h => h1.2.1 ?_, fun h => h1.2.2 ?_⟩
          · rwa [← map_pow, MulEquiv.map_eq_one_iff] at h
          · rwa [← map_pow, MulEquiv.map_eq_one_iff] at h⟩ :
            {x : Q // x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1}),
        (⟨f (.xa 0), by
          have h1 : (QuaternionGroup.xa 0 : Q) ^ 4 = 1 ∧ (QuaternionGroup.xa 0 : Q) ^ 2 ≠ 1 := by
            decide
          refine ⟨by rw [← map_pow, h1.1, map_one], fun h => h1.2 ?_⟩
          rwa [← map_pow, MulEquiv.map_eq_one_iff] at h⟩ :
            {x : Q // x ^ 4 = 1 ∧ x ^ 2 ≠ 1}))) := by
    intro f g h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have gen : ∀ x : Q, ∃ (i : Fin 2) (j : Fin 6), x = (.xa 0) ^ (i : ℕ) * (.a 1) ^ (j : ℕ) := by
      decide
    ext x
    obtain ⟨i, j, rfl⟩ := gen x
    simp only [map_mul, map_pow, h.1, h.2]
  refine ⟨Finite.of_injective _ up, (Nat.card_le_card_of_injective _ up).trans ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

lemma autD_ge : 12 ≤ Nat.card (MulAut D6) := by
  have : Finite (MulAut D6) := Finite.of_injective (fun f => (f : D6 → D6)) DFunLike.coe_injective
  have inj : Function.Injective (fun p : (ZMod 6)ˣ × ZMod 6 => aD p.1 p.2) := by
    rintro ⟨k, j⟩ ⟨l, i⟩ h
    have h1 := DFunLike.congr_fun h (.r 1)
    have h2 := DFunLike.congr_fun h (.sr 0)
    change (DihedralGroup.r ((k : ZMod 6) * 1) : D6) = .r ((l : ZMod 6) * 1) at h1
    change (DihedralGroup.sr (j + (k : ZMod 6) * 0) : D6) = .sr (i + (l : ZMod 6) * 0) at h2
    simp only [mul_one, DihedralGroup.r.injEq] at h1
    simp only [mul_zero, add_zero, DihedralGroup.sr.injEq] at h2
    rw [Units.ext h1, h2]
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  exact le_trans (by decide) this

/-- Atom `grp.products.false-isomorphic-holomorphs.witness`. -/
theorem holomorphs :
    Nat.card D6 = 12 ∧ Nat.card Q = 12 ∧ IsEmpty (D6 ≃* Q) ∧ (∀ x : D6, orderOf x ≠ 4) ∧
    orderOf (QuaternionGroup.xa 0 : Q) = 4 ∧
    Nat.card (Hol D6) = 144 ∧ Nat.card (Hol Q) = 144 ∧ Nat.card (MulAut Q) = 12 ∧
    Nonempty (Hol D6 ≃* Hol Q) ∧
    (θ.range.Normal ∧ Function.Injective θ ∧ Function.Bijective (fun q => (θ q).left)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H], Nonempty (Hol G ≃* Hol H) → Nonempty (G ≃* H)) := by
  have cD : Nat.card D6 = 12 := DihedralGroup.nat_card
  have cQ : Nat.card Q = 12 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have o4 : orderOf (QuaternionGroup.xa 0 : Q) = 4 := QuaternionGroup.orderOf_xa 0
  have no4 : ∀ x : D6, orderOf x ≠ 4 := by
    intro x h
    have key : ∀ x : D6, x ^ 4 = 1 → x ^ 2 = 1 := by decide
    have h4 := pow_orderOf_eq_one x
    rw [h] at h4
    have := orderOf_dvd_of_pow_eq_one (key x h4)
    rw [h] at this
    omega
  have noiso : IsEmpty (D6 ≃* Q) := ⟨fun e => by
    have := e.symm.orderOf_eq (QuaternionGroup.xa 0)
    exact no4 _ (this.trans o4)⟩
  obtain ⟨fQ, leQ⟩ := autQ_le
  have geD := autD_ge
  have : Finite (MulAut D6) := Finite.of_injective (fun f => (f : D6 → D6)) DFunLike.coe_injective
  have : Finite (Hol Q) := Finite.of_equiv _ (SemidirectProduct.equivProd).symm
  have le := Nat.card_le_card_of_injective _ Φ_inj
  rw [hol_card, hol_card, cD, cQ] at le
  have aQ : Nat.card (MulAut Q) = 12 := by omega
  have aD' : Nat.card (MulAut D6) = 12 := by omega
  have hD : Nat.card (Hol D6) = 144 := by rw [hol_card, cD, aD']
  have hQ : Nat.card (Hol Q) = 144 := by rw [hol_card, cQ, aQ]
  have iso : Nonempty (Hol D6 ≃* Hol Q) :=
    ⟨MulEquiv.ofBijective Φ ((Nat.bijective_iff_injective_and_card _).2 ⟨Φ_inj, hD.trans hQ.symm⟩)⟩
  refine ⟨cD, cQ, noiso, no4, o4, hD, hQ, aQ, iso, ⟨θ_normal, θ_inj, e1.bijective⟩, fun h => ?_⟩
  obtain ⟨e⟩ := h D6 Q iso
  exact noiso.false e

/-! ## The false claims as stated -/

/-- Atom `grp.products.false-isomorphic-forces-equivalent-actions.witness`: the claim is false. -/
theorem forces_equivalent_refutes :
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ ψ : H →* MulAut N),
      Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H) → Equivalent φ ψ) := by
  intro h
  obtain ⟨-, ⟨a⟩, ⟨b⟩, ne, -⟩ := forces_equivalent
  exact ne (h S3 (C 2) φ2 1 ⟨a.trans b.symm⟩)

/-- Atom `grp.products.false-isomorphic-images-same-product.witness`: the claim is false. -/
theorem images_same_product_refutes :
    ¬ (∀ (N H : Type) [Group N] [Group H] [Finite H] [IsCyclic H] (φ ψ : H →* MulAut N),
      Nonempty (φ.range ≃* ψ.range) → Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) := by
  intro h
  obtain ⟨⟨-, -, -, r, -⟩, -, -, ⟨n35, -, -⟩, -⟩ := images_same_product
  obtain ⟨e⟩ := h (C 8) (C 2) (act 8 2 u3 h3) (act 8 2 u5 h5) r
  exact n35.false e

/-- Atom `grp.products.false-map-out-of-product-determined-by-factors.witness`: the claim is
false. -/
theorem map_out_of_product_refutes :
    ¬ (∀ (I : Type) [DecidableEq I] (G : I → Type) [∀ i, Group (G i)] (H : Type) [Group H]
      (f : (∀ i, G i) →* H), (∀ i (x : G i), f (Pi.mulSingle i x) = 1) → f = 1) := by
  intro h
  obtain ⟨-, triv, -, -, ne, -⟩ := map_out_of_product
  exact ne (h ℕ (fun _ => C 2) (P ⧸ W) (QuotientGroup.mk' W) triv)

/-- Atom `grp.products.false-multiplier-order-determines-group.witness`: the claim is false. -/
theorem multiplier_order_refutes :
    ¬ (∀ (n m : ℕ) [NeZero n] [NeZero m] (u v : (ZMod n)ˣ) (hu : u ^ m = 1) (hv : v ^ m = 1),
      orderOf u = orderOf v → Nonempty (M n m u hu ≃* M n m v hv)) := by
  intro h
  obtain ⟨⟨a, b, -⟩, -, -, -, ⟨n411, -, -⟩, -⟩ := multiplier_order
  obtain ⟨e⟩ := h 15 2 k4 k11 k4s k11s (a.trans b.symm)
  exact n411.false e

/-- Atom `grp.products.false-mutual-quotients.witness`: the claim is false. -/
theorem mutual_quotients_refutes :
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal],
      Nonempty (G ⧸ H ≃* K) → Nonempty (G ⧸ K ≃* H) → Nonempty (G ≃* H × K)) := by
  intro h
  obtain ⟨⟨-, -, q, no, -⟩, -⟩ := mutual_quotients
  obtain ⟨e⟩ := h (C 4) (Subgroup.zpowers (ofAdd 2)) (Subgroup.zpowers (ofAdd 2)) q q
  exact no.false e

/-- Atom `grp.products.false-normal-and-product-suffice.witness`: the claim is false. -/
theorem normal_and_product_refutes :
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal → K.Normal →
      (↑H : Set G) * (↑K : Set G) = Set.univ → ∃ e : H × K ≃* G, ∀ p, e p = (p.1 : G) * p.2) := by
  intro h
  obtain ⟨-, -, nH, nK, -, -, -, -, prod, -, -, ninj, -⟩ := normal_and_product.1
  obtain ⟨e, he⟩ := h Q8 _ _ nH nK prod
  apply ninj
  intro a b hab
  exact e.injective ((he a).trans (hab.trans (he b).symm))

/-- Atom `grp.products.false-normal-subgroups-are-products.witness`: the claim is false. -/
theorem normal_subgroups_refutes :
    ¬ (∀ (G H : Type) [Group G] [Group H] (L : Subgroup (G × H)), L.Normal →
      ∃ (M : Subgroup G) (N : Subgroup H), M.Normal ∧ N.Normal ∧ L = M.prod N) := by
  intro h
  obtain ⟨⟨-, nE, -, -, -, np, -⟩, -⟩ := normal_subgroups
  obtain ⟨M, N, -, -, e⟩ := h S3 S3 E nE
  exact np ⟨M, N, e⟩

/-- Atom `grp.products.false-normaliser-of-any-copy-is-the-holomorph.witness`: the claim is
false. -/
theorem normaliser_copy_refutes :
    ¬ (∀ (n : ℕ) (G : Type) [Group G] (T : Subgroup (Equiv.Perm (Fin n))), Nat.card G = n →
      Nonempty (T ≃* G) → Nonempty (Subgroup.normalizer (T : Set (Equiv.Perm (Fin n))) ≃* Hol G)) := by
  intro h
  obtain ⟨⟨-, iso, -⟩, -, -, ⟨-, -, no⟩, -⟩ := normaliser_copy
  obtain ⟨e⟩ := h 4 V T (by simp [V]) iso
  exact no.false e

/-- Atom `grp.products.false-nonabelian-pq-always-exists.witness`: the order of the image. -/
theorem image_order (p q : ℕ) [Fact p.Prime] (φ : C p →* MulAut (C q)) :
    Nat.card φ.range = 1 ∨ Nat.card φ.range = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : Nat.card φ.range ∣ Nat.card (C p) := Subgroup.card_range_dvd φ
  have c : Nat.card (C p) = p := by simp [C]
  rw [c] at h
  exact hp.eq_one_or_self_of_dvd _ h

theorem forces_equivalent_all :
    type_of% @forces_equivalent ∧ type_of% @forces_equivalent_refutes :=
  ⟨forces_equivalent, forces_equivalent_refutes⟩
theorem images_same_product_all :
    type_of% @images_same_product ∧ type_of% @images_same_product_refutes :=
  ⟨images_same_product, images_same_product_refutes⟩
theorem map_out_of_product_all :
    type_of% @map_out_of_product ∧ type_of% @map_out_of_product_refutes :=
  ⟨map_out_of_product, map_out_of_product_refutes⟩
theorem multiplier_order_all :
    type_of% @multiplier_order ∧ type_of% @multiplier_order_refutes :=
  ⟨multiplier_order, multiplier_order_refutes⟩
theorem mutual_quotients_all :
    type_of% @mutual_quotients ∧ type_of% @mutual_quotients_refutes :=
  ⟨mutual_quotients, mutual_quotients_refutes⟩
theorem order_fifteen_all : type_of% @order_fifteen ∧ type_of% @image_order :=
  ⟨order_fifteen, @image_order⟩
theorem normal_and_product_all :
    type_of% @normal_and_product ∧ type_of% @normal_and_product_refutes :=
  ⟨normal_and_product, normal_and_product_refutes⟩
theorem normal_subgroups_all :
    type_of% @normal_subgroups ∧ type_of% @normal_subgroups_refutes :=
  ⟨normal_subgroups, normal_subgroups_refutes⟩
theorem normaliser_copy_all :
    type_of% @normaliser_copy ∧ type_of% @normaliser_copy_refutes :=
  ⟨normaliser_copy, normaliser_copy_refutes⟩

end Arche.Lessons.Sol.L4.B43
