import Mathlib

/-! Certificates for worked solutions, batch B73: exercises 17 to 19 of
"do linear algebra over F_p" and exercises 1 to 5 of "fibres are cosets". -/

namespace Arche.Lessons.Sol.L8.B73

open Subgroup
open scoped commutatorElement

section Elementary

section Vector

variable (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A] [Module (ZMod p) A]

lemma card_dual_aux : Nat.card (A →+ ZMod p) = Nat.card A := by
  have : Module.Finite (ZMod p) A := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) A
  let e : (A →+ ZMod p) ≃ (A →ₗ[ZMod p] ZMod p) :=
    { toFun := fun f => f.toZModLinearMap p
      invFun := fun f => f.toAddMonoidHom
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, ← Nat.card_congr b.toDualEquiv.toEquiv]

lemma exists_hom_aux (x : A) (hx : x ≠ 0) : ∃ f : A →+ ZMod p, f x = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hx
  exact ⟨f.toAddMonoidHom, hf⟩

lemma equiv_pi_aux (n : ℕ) (hn : Nat.card A = p ^ n) : Nonempty (A ≃+ (Fin n → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have hd : Module.finrank (ZMod p) A = n := by
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)
    rw [Nat.card_zmod, hn] at h2
    exact (Nat.pow_right_injective hp.two_le h2).symm
  exact ⟨((Module.finBasisOfFinrankEq (ZMod p) A hd).equivFun).toAddEquiv⟩

end Vector

variable (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]

lemma card_dual (h : ∀ x : A, p • x = 0) : Nat.card (A →+ ZMod p) = Nat.card A :=
  @card_dual_aux p _ A _ _ (AddCommGroup.zmodModule h)

lemma exists_hom_ne (h : ∀ x : A, p • x = 0) (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ ZMod p, f x = 1 :=
  @exists_hom_aux p _ A _ _ (AddCommGroup.zmodModule h) x hx

lemma equiv_pi (h : ∀ x : A, p • x = 0) (n : ℕ) (hn : Nat.card A = p ^ n) :
    Nonempty (A ≃+ (Fin n → ZMod p)) :=
  @equiv_pi_aux p _ A _ _ (AddCommGroup.zmodModule h) n hn

end Elementary

section PGroups

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

lemma coatom_index [Fact p.Prime] (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    M.index = p := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have hQ : IsPGroup p (G ⧸ M) := hG.to_quotient M
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  obtain ⟨n, hn, hc⟩ := (IsPGroup.nontrivial_iff_card hQ).mp this
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p (hc ▸ dvd_pow_self p hn.ne')
  have hlt : M < (zpowers y).comap (QuotientGroup.mk' M) := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun h => ?_)
    · have h1 : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [mem_comap, h1]; exact one_mem _
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y
      have : g ∈ M := by
        rw [h, mem_comap, hg]; exact mem_zpowers y
      have h1 : y = 1 := by rw [← hg]; exact (QuotientGroup.eq_one_iff g).mpr this
      rw [h1, orderOf_one] at hy
      exact (Fact.out : p.Prime).one_lt.ne hy
  have htop : zpowers y = ⊤ := by
    apply comap_injective (QuotientGroup.mk'_surjective M)
    rw [hM.2 _ hlt, comap_top]
  rw [index_eq_card, ← card_top (G := G ⧸ M), ← htop, Nat.card_zpowers, hy]

lemma coatom_of_index [Fact p.Prime] {M : Subgroup G} (hM : M.index = p) : IsCoatom M := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · rw [h, index_top] at hM; exact hp.one_lt.ne hM
  · have hd : K.index ∣ p := hM ▸ index_dvd_of_le hK.le
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact index_eq_one.mp h
    · have h1 := relIndex_mul_index hK.le
      rw [h, hM] at h1
      have h2 : M.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h1, one_mul])
      exact absurd (relIndex_eq_one.mp h2) (not_le_of_gt hK)

lemma cyclic_of_unique [Fact p.Prime] (hG : IsPGroup p G) (M : Subgroup G) (hM : M.index = p)
    (hu : ∀ K : Subgroup G, K.index = p → K = M) : IsCyclic G := by
  have : M ≠ ⊤ := (coatom_of_index hM).1
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr this)
  refine ⟨⟨g, fun x => ?_⟩⟩
  have h : zpowers g = ⊤ := by
    rcases eq_top_or_exists_le_coatom (zpowers g) with h | ⟨K, hK, hle⟩
    · exact h
    · have := hu K (coatom_index hG hK)
      exact absurd (this ▸ hle (mem_zpowers g)) hg
  show x ∈ zpowers g
  rw [h]; trivial

lemma cyclic_subgroups (C : Type*) [Group C] [Finite C] [IsCyclic C] (d : ℕ)
    (hd : d ∣ Nat.card C) : ∃! H : Subgroup C, Nat.card H = d := by
  letI : CommGroup C := IsCyclic.commGroup
  have hk : Nat.card (powMonoidHom d : C →* C).ker = d := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]
  refine ⟨_, hk, fun H hH => ?_⟩
  have hle : H ≤ (powMonoidHom d : C →* C).ker := by
    intro x hx
    have : (⟨x, hx⟩ : H) ^ d = 1 := by rw [← hH]; exact pow_card_eq_one'
    simpa [MonoidHom.mem_ker] using congrArg Subtype.val this
  exact eq_of_le_of_card_ge hle (by rw [hk, hH])

lemma cyclic_index_p [Fact p.Prime] (C : Type*) [Group C] [Finite C] [IsCyclic C] (n : ℕ)
    (hn : 1 ≤ n) (hC : Nat.card C = p ^ n) : ∃! H : Subgroup C, H.index = p := by
  have hp : p.Prime := Fact.out
  have key : ∀ H : Subgroup C, H.index = p ↔ Nat.card H = p ^ (n - 1) := by
    intro H
    have h := H.card_mul_index
    rw [hC, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at h
    constructor
    · intro hi
      rw [hi] at h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro hc
      rw [hc] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  simp only [key]
  exact cyclic_subgroups C _ (hC ▸ pow_dvd_pow p (by omega))

/-- x.tech.do-linear-algebra-over-fp.17.solution -/
theorem ex17 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G →
      (∃! M : Subgroup G, M.index = p) → IsCyclic G) ∧
    (∀ (p : ℕ) [Fact p.Prime] (C : Type*) [Group C] [Finite C] [IsCyclic C] (n : ℕ), 1 ≤ n →
      Nat.card C = p ^ n →
      (∀ d, d ∣ p ^ n → ∃! H : Subgroup C, Nat.card H = d) ∧ ∃! H : Subgroup C, H.index = p) ∧
    ((∃! H : Subgroup (Equiv.Perm (Fin 3)), H.index = 2) ∧
      (alternatingGroup (Fin 3)).index = 2 ∧ ¬ IsCyclic (Equiv.Perm (Fin 3))) := by
  refine ⟨?_, ?_, ?_, alternatingGroup.index_eq_two, ?_⟩
  · intro p _ G _ _ hG ⟨M, hM, hu⟩
    exact cyclic_of_unique hG M hM hu
  · intro p _ C _ _ _ n hn hC
    exact ⟨fun d hd => cyclic_subgroups C d (hC ▸ hd), cyclic_index_p C n hn hC⟩
  · exact ⟨_, alternatingGroup.index_eq_two,
      fun H hH => Equiv.Perm.eq_alternatingGroup_of_index_eq_two hH⟩
  · intro h
    have h2 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
        ≠ Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    letI : CommGroup (Equiv.Perm (Fin 3)) := IsCyclic.commGroup
    exact h2 (mul_comm _ _)

/-- The subgroup generated (as a normal subgroup) by commutators and `p`-th powers. -/
def NS (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  normalClosure (commutatorSet G ∪ Set.range fun x : G => x ^ p)

instance (p : ℕ) (G : Type*) [Group G] : (NS p G).Normal := by unfold NS; infer_instance

lemma comm_mem_NS (p : ℕ) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ NS p G :=
  subset_normalClosure (Or.inl ⟨a, b, rfl⟩)

lemma pow_mem_NS (p : ℕ) (a : G) : a ^ p ∈ NS p G :=
  subset_normalClosure (Or.inr ⟨a, rfl⟩)

lemma NS_le_ker (p : ℕ) [NeZero p] (φ : G →* Multiplicative (ZMod p)) : NS p G ≤ φ.ker := by
  refine normalClosure_le_normal ?_
  rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩)
  · simp [MonoidHom.mem_ker, commutatorElement_def, mul_comm (φ a)]
  · show φ (a ^ p) = 1
    rw [map_pow]
    have := pow_card_eq_one' (G := Multiplicative (ZMod p)) (x := φ a)
    simpa using this

lemma card_homs (p : ℕ) [Fact p.Prime] :
    Nat.card (G →* Multiplicative (ZMod p)) = (NS p G).index := by
  letI : CommGroup (G ⧸ NS p G) :=
    { (inferInstance : Group (G ⧸ NS p G)) with
      mul_comm := by
        intro x y
        induction x using QuotientGroup.induction_on with | _ a => ?_
        induction y using QuotientGroup.induction_on with | _ b => ?_
        have h := (QuotientGroup.eq_one_iff _).mpr (comm_mem_NS p a b)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
        exact h }
  have hq : ∀ y : G ⧸ NS p G, y ^ p = 1 := by
    intro y
    induction y using QuotientGroup.induction_on with | _ a => ?_
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_NS p a)
  have hexp : ∀ x : Additive (G ⧸ NS p G), p • x = 0 := fun x => hq x.toMul
  have : Finite (Additive (G ⧸ NS p G)) := inferInstanceAs (Finite (G ⧸ NS p G))
  let e1 : (G →* Multiplicative (ZMod p)) ≃ (G ⧸ NS p G →* Multiplicative (ZMod p)) :=
    { toFun := fun φ => QuotientGroup.lift (NS p G) φ (NS_le_ker p φ)
      invFun := fun ψ => ψ.comp (QuotientGroup.mk' _)
      left_inv := fun φ => by ext; simp
      right_inv := fun ψ => by
        apply QuotientGroup.monoidHom_ext
        ext; simp }
  let e2 : (G ⧸ NS p G →* Multiplicative (ZMod p)) ≃ (Additive (G ⧸ NS p G) →+ ZMod p) :=
    MonoidHom.toAdditiveLeft
  rw [Nat.card_congr (e1.trans e2), card_dual p _ hexp, index_eq_card]
  rfl

lemma count_formula [Fact p.Prime] (hG : IsPGroup p G) :
    Nat.card {H : Subgroup G // H.index = p} * (p - 1) = (NS p G).index - 1 := by
  classical
  have hp : p.Prime := Fact.out
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  have hker : ∀ φ : G →* C, φ ≠ 1 → Function.Surjective φ := by
    intro φ hφ
    have : Fact (Nat.card C).Prime := ⟨hC.symm ▸ hp⟩
    rcases φ.range.eq_bot_or_eq_top_of_prime_card with h | h
    · exact absurd (MonoidHom.range_eq_bot_iff.mp h) hφ
    · exact MonoidHom.range_eq_top.mp h
  have hidx : ∀ φ : G →* C, φ ≠ 1 → φ.ker.index = p := by
    intro φ hφ
    rw [index_ker, MonoidHom.range_eq_top.mpr (hker φ hφ), card_top, hC]
  let k : {φ : G →* C // φ ≠ 1} → {H : Subgroup G // H.index = p} :=
    fun φ => ⟨φ.1.ker, hidx _ φ.2⟩
  have fib : ∀ H : {H : Subgroup G // H.index = p}, Nat.card {φ // k φ = H} = p - 1 := by
    rintro ⟨H, hH⟩
    have hn : H.Normal := by
      obtain ⟨n, hn⟩ := hG.exists_card_eq
      apply normal_of_index_eq_minFac_card
      have h0 : n ≠ 0 := by
        rintro rfl
        have := H.index_dvd_card
        rw [hH, hn, pow_zero, Nat.dvd_one] at this
        exact hp.one_lt.ne' this
      rw [hH, hn, hp.pow_minFac h0]
    have : Fact p.Prime := ⟨hp⟩
    have hQ : Nat.card (G ⧸ H) = p := by rw [← index_eq_card, hH]
    let e : G ⧸ H ≃* C := mulEquivOfPrimeCardEq hQ hC
    let φ0 : G →* C := e.toMonoidHom.comp (QuotientGroup.mk' H)
    have h0s : Function.Surjective φ0 := e.surjective.comp (QuotientGroup.mk'_surjective H)
    have h0k : φ0.ker = H := by
      ext x; simp [φ0, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    have hne : ∀ α : MulAut C, α.toMonoidHom.comp φ0 ≠ 1 ∧ (α.toMonoidHom.comp φ0).ker = H := by
      intro α
      have hk : (α.toMonoidHom.comp φ0).ker = H := by
        rw [← h0k]; ext x; simp [MonoidHom.mem_ker]
      refine ⟨fun h => ?_, hk⟩
      rw [h, MonoidHom.ker_one] at hk
      rw [← hk, index_top] at hH
      exact hp.one_lt.ne hH
    let f : MulAut C → {φ // k φ = ⟨H, hH⟩} :=
      fun α => ⟨⟨_, (hne α).1⟩, Subtype.ext (hne α).2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro α β h
        apply MulEquiv.ext
        intro c
        obtain ⟨x, rfl⟩ := h0s c
        exact DFunLike.congr_fun (congrArg (fun φ => φ.1.1) h) x
      · rintro ⟨⟨φ, hφ⟩, h⟩
        have hk : φ.ker = H := congrArg Subtype.val h
        let α : MulAut C :=
          ((QuotientGroup.quotientKerEquivOfSurjective φ0 h0s).symm.trans
            (QuotientGroup.quotientMulEquivOfEq (h0k.trans hk.symm))).trans
            (QuotientGroup.quotientKerEquivOfSurjective φ (hker φ hφ))
        refine ⟨α, Subtype.ext (Subtype.ext ?_)⟩
        ext x
        have h1 : (QuotientGroup.quotientKerEquivOfSurjective φ0 h0s).symm (φ0 x) = (x : G ⧸ φ0.ker) := by
          rw [MulEquiv.symm_apply_eq]; rfl
        show α (φ0 x) = φ x
        simp only [α, MulEquiv.trans_apply, h1]
        rfl
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr (IsCyclic.mulAutMulEquiv C).toEquiv,
      hC, Nat.card_eq_fintype_card, ZMod.card_units]
  have : Finite (G →* C) := Finite.of_injective (fun φ => (φ : G → C)) DFunLike.coe_injective
  have h1 : Nat.card {φ : G →* C // φ ≠ 1} = (NS p G).index - 1 := by
    have := Fintype.ofFinite (G →* C)
    rw [← card_homs p, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := Fintype.ofFinite {H : Subgroup G // H.index = p}
  rw [← h1, ← Nat.card_congr (Equiv.sigmaFiberEquiv k), Nat.card_sigma,
    Finset.sum_congr rfl (fun H _ => fib H), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul]

lemma sq_count (p : ℕ) (hp : 1 ≤ p) : (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  symm
  apply Nat.sub_eq_of_eq_add
  ring

lemma part18a (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hc : Nat.card G = p ^ 3)
    (h : Nat.card {H : Subgroup G // H.index = p} = p ^ 2 + p + 1) :
    (∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1) ∧ frattini G = ⊥ ∧
      Nonempty (G ≃* Multiplicative (Fin 3 → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hc
  have h1 := count_formula hG
  rw [h, sq_count p hp.one_lt.le] at h1
  have hi : (NS p G).index = p ^ 3 := by
    have := Nat.one_le_pow 3 p hp.pos
    have : (NS p G).index ≠ 0 := FiniteIndex.index_ne_zero
    omega
  have hbot : NS p G = ⊥ := by
    have := (NS p G).card_mul_index
    rw [hi, hc] at this
    exact card_eq_one.mp (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (by rw [this, one_mul]))
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    have := comm_mem_NS p a b
    rwa [hbot, mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  have hpow : ∀ a : G, a ^ p = 1 := by
    intro a
    have := pow_mem_NS p a
    rwa [hbot, mem_bot] at this
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hexp : ∀ x : Additive G, p • x = 0 := fun x => hpow x.toMul
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  refine ⟨hcomm, hpow, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [mem_bot]
    by_contra hx1
    obtain ⟨f, hf⟩ := exists_hom_ne p (Additive G) hexp (Additive.ofMul x) hx1
    let φ : G →* Multiplicative (ZMod p) := AddMonoidHom.toMultiplicativeRight f
    have hsurj : Function.Surjective φ := by
      intro c
      refine ⟨x ^ c.toAdd.val, ?_⟩
      have h1 : φ x = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd hf
      rw [map_pow, h1, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
      rfl
    have hidx : φ.ker.index = p := by
      rw [index_ker, MonoidHom.range_eq_top.mpr hsurj, card_top]
      simp
    have : x ∈ φ.ker := frattini_le_coatom (coatom_of_index hidx) hx
    have h0 : f (Additive.ofMul x) = 0 := congrArg Multiplicative.toAdd this
    rw [hf] at h0
    exact one_ne_zero h0
  · obtain ⟨e⟩ := equiv_pi p (Additive G) hexp 3 hc
    exact ⟨AddEquiv.toMultiplicativeRight e⟩

lemma part18b (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hc : Nat.card G = p ^ 3)
    (hcyc : ¬ IsCyclic G) (hel : ¬ ((∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1))) :
    Nat.card {H : Subgroup G // H.index = p} = p + 1 := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hc
  have h1 := count_formula hG
  obtain ⟨d, hd, hi⟩ := (Nat.dvd_prime_pow hp).mp (hc ▸ (NS p G).index_dvd_card)
  have hle : ∀ H : Subgroup G, H.index = p → NS p G ≤ H := by
    intro H hH
    have hn : H.Normal := by
      apply normal_of_index_eq_minFac_card
      rw [hH, hc, hp.pow_minFac (by norm_num)]
    have hQ : Nat.card (G ⧸ H) = p := by rw [← index_eq_card, hH]
    let e : G ⧸ H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hQ (by simp)
    have := NS_le_ker p (e.toMonoidHom.comp (QuotientGroup.mk' H))
    intro x hx
    simpa [MonoidHom.mem_ker, QuotientGroup.eq_one_iff] using this hx
  have hexists : ∃ H : Subgroup G, H.index = p := by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (hc ▸ Nat.one_lt_pow (by norm_num) hp.one_lt)
    obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    exact ⟨M, coatom_index hG hM⟩
  interval_cases d
  · obtain ⟨H, hH⟩ := hexists
    have := index_dvd_of_le (hle H hH)
    rw [hH, hi, pow_zero, Nat.dvd_one] at this
    exact absurd this hp.one_lt.ne'
  · obtain ⟨H, hH⟩ := hexists
    rw [pow_one] at hi
    have huniq : ∀ K : Subgroup G, K.index = p → K = NS p G := by
      intro K hK
      refine ((coatom_of_index hi).le_iff.mp (hle K hK)).resolve_left ?_
      exact (coatom_of_index hK).1
    exact absurd (cyclic_of_unique hG (NS p G) hi huniq) hcyc
  · rw [hi] at h1
    have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      simpa using Nat.sq_sub_sq p 1
    rw [this] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h1
  · have hbot : NS p G = ⊥ := by
      have := (NS p G).card_mul_index
      rw [hi, hc] at this
      exact card_eq_one.mp (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (by rw [this, one_mul]))
    refine absurd ⟨fun a b => ?_, fun a => ?_⟩ hel
    · have := comm_mem_NS p a b
      rwa [hbot, mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    · have := pow_mem_NS p a
      rwa [hbot, mem_bot] at this

/-- x.tech.do-linear-algebra-over-fp.18.solution -/
theorem ex18 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], Nat.card G = p ^ 3 →
      Nat.card {H : Subgroup G // H.index = p} = p ^ 2 + p + 1 →
      (∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1) ∧ frattini G = ⊥ ∧
        Nonempty (G ≃* Multiplicative (Fin 3 → ZMod p))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], Nat.card G = p ^ 3 →
      IsCyclic G → Nat.card {H : Subgroup G // H.index = p} = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], Nat.card G = p ^ 3 →
      ¬ IsCyclic G → ¬ ((∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ p = 1)) →
      Nat.card {H : Subgroup G // H.index = p} = p + 1) := by
  refine ⟨fun p _ G _ _ hc h => part18a p G hc h, ?_,
    fun p _ G _ _ hc h1 h2 => part18b p G hc h1 h2⟩
  intro p _ G _ _ hc hcyc
  obtain ⟨H, hH, hu⟩ := cyclic_index_p (p := p) G 3 (by norm_num) hc
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((hu a.1 a.2).trans (hu b.1 b.2).symm)⟩, ⟨⟨H, hH⟩⟩⟩

end PGroups

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

section AFive

abbrev A5 := alternatingGroup (Fin 5)

def σ : A5 := ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def τ : A5 := ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma card_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

instance : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

lemma orderOf_σ : orderOf σ = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

lemma orderOf_τ : orderOf τ = 3 := by
  exact orderOf_eq_prime (by decide) (by decide)

lemma gen_A5 : closure ({σ, τ} : Set A5) = ⊤ := by
  set H := closure ({σ, τ} : Set A5) with hH
  have h5 : 5 ∣ Nat.card H := by
    have := H.orderOf_dvd_natCard (subset_closure (by simp) : σ ∈ H)
    rwa [orderOf_σ] at this
  have h3 : 3 ∣ Nat.card H := by
    have := H.orderOf_dvd_natCard (subset_closure (by simp) : τ ∈ H)
    rwa [orderOf_τ] at this
  have h15 : 15 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5
  have hmul := H.card_mul_index
  rw [card_A5] at hmul
  have hidx : H.index ∣ 4 := by
    obtain ⟨m, hm⟩ := h15
    rw [hm, mul_assoc] at hmul
    have h4 : m * H.index = 4 := by omega
    exact ⟨m, by rw [mul_comm, h4]⟩
  have hle : H.index ≤ 4 := Nat.le_of_dvd (by norm_num) hidx
  rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with h | h
  · exfalso
    have h1 : H.normalCore.index ∣ H.index.factorial := by
      rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
      exact card_subgroup_dvd_card _
    rw [h, index_bot, card_A5] at h1
    have h2 := Nat.le_of_dvd (Nat.factorial_pos _) h1
    have h3' := Nat.factorial_le hle
    have : Nat.factorial 4 = 24 := rfl
    omega
  · exact top_le_iff.mp (h ▸ H.normalCore_le)

/-- x.tech.do-linear-algebra-over-fp.19.solution -/
theorem ex19 :
    (∃ S : Finset (A5 × A5), S.card = 2 ∧ closure (S : Set (A5 × A5)) = ⊤) ∧
    (∀ S : Finset (A5 × A5), closure (S : Set (A5 × A5)) = ⊤ → 2 ≤ S.card) ∧
    Group.rank (A5 × A5) = 2 ∧
    ¬ IsCyclic (A5 × A5) ∧
    commutator (A5 × A5) = ⊤ ∧
    (orderOf σ = 5 ∧ orderOf τ = 3 ∧ closure ({σ, τ} : Set A5) = ⊤) ∧
    closure ({(σ, τ), (τ, σ)} : Set (A5 × A5)) = ⊤ ∧
    ((σ, τ) ^ 3 = (σ ^ 3, (1 : A5)) ∧ σ ^ 3 ≠ 1) ∧
    (closure ({(σ, σ), (τ, τ)} : Set (A5 × A5))
        = ((MonoidHom.id A5).prod (MonoidHom.id A5)).range ∧
      Nat.card (closure ({(σ, σ), (τ, τ)} : Set (A5 × A5))) = 60) := by
  have hs3 : σ ^ 3 ≠ 1 := by decide
  have ht3 : τ ^ 3 = 1 := by decide
  have hcube : (σ, τ) ^ 3 = (σ ^ 3, (1 : A5)) := by rw [Prod.pow_mk, ht3]
  have hcube' : (τ, σ) ^ 3 = ((1 : A5), σ ^ 3) := by rw [Prod.pow_mk, ht3]
  have hgen : closure ({(σ, τ), (τ, σ)} : Set (A5 × A5)) = ⊤ := by
    set H := closure ({(σ, τ), (τ, σ)} : Set (A5 × A5)) with hH
    have hx : (σ, τ) ∈ H := subset_closure (by simp)
    have hy : (τ, σ) ∈ H := subset_closure (by simp)
    have hproj : ∀ f : A5 × A5 →* A5, σ ∈ H.map f → τ ∈ H.map f → H.map f = ⊤ := by
      intro f h1 h2
      rw [eq_top_iff, ← gen_A5, closure_le]
      rintro z (rfl | rfl)
      exacts [h1, h2]
    have p1 : H.map (MonoidHom.fst A5 A5) = ⊤ :=
      hproj _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
    have p2 : H.map (MonoidHom.snd A5 A5) = ⊤ :=
      hproj _ ⟨_, hy, rfl⟩ ⟨_, hx, rfl⟩
    have K1 : H.comap (MonoidHom.inl A5 A5) = ⊤ := by
      have hn : (H.comap (MonoidHom.inl A5 A5)).Normal := by
        refine ⟨fun a ha c => ?_⟩
        obtain ⟨⟨c1, c2⟩, hc, rfl⟩ : c ∈ H.map (MonoidHom.fst A5 A5) := p1 ▸ mem_top c
        have := H.mul_mem (H.mul_mem hc (mem_comap.mp ha)) (H.inv_mem hc)
        simpa [mem_comap, Prod.mul_def] using this
      refine hn.eq_bot_or_eq_top.resolve_left fun h => hs3 ?_
      have : σ ^ 3 ∈ H.comap (MonoidHom.inl A5 A5) := by
        have := H.pow_mem hx 3
        rwa [hcube] at this
      rwa [h, mem_bot] at this
    have K2 : H.comap (MonoidHom.inr A5 A5) = ⊤ := by
      have hn : (H.comap (MonoidHom.inr A5 A5)).Normal := by
        refine ⟨fun a ha c => ?_⟩
        obtain ⟨⟨c1, c2⟩, hc, rfl⟩ : c ∈ H.map (MonoidHom.snd A5 A5) := p2 ▸ mem_top c
        have := H.mul_mem (H.mul_mem hc (mem_comap.mp ha)) (H.inv_mem hc)
        simpa [mem_comap, Prod.mul_def] using this
      refine hn.eq_bot_or_eq_top.resolve_left fun h => hs3 ?_
      have : σ ^ 3 ∈ H.comap (MonoidHom.inr A5 A5) := by
        have := H.pow_mem hy 3
        rwa [hcube'] at this
      rwa [h, mem_bot] at this
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have ha : a ∈ H.comap (MonoidHom.inl A5 A5) := K1 ▸ mem_top a
    have hb : b ∈ H.comap (MonoidHom.inr A5 A5) := K2 ▸ mem_top b
    have := H.mul_mem (mem_comap.mp ha) (mem_comap.mp hb)
    simpa using this
  have hst : σ * τ ≠ τ * σ := by decide
  have hnc : ¬ IsCyclic (A5 × A5) := by
    intro h
    letI : CommGroup (A5 × A5) := IsCyclic.commGroup
    exact hst (congrArg Prod.fst (mul_comm (σ, (1 : A5)) (τ, 1)))
  have hex : ∃ S : Finset (A5 × A5), S.card = 2 ∧ closure (S : Set (A5 × A5)) = ⊤ := by
    refine ⟨{(σ, τ), (τ, σ)}, Finset.card_pair ?_, by simpa using hgen⟩
    intro h
    have h1 : σ = τ := congrArg Prod.fst h
    exact hst (by rw [h1])
  have hlow : ∀ S : Finset (A5 × A5), closure (S : Set (A5 × A5)) = ⊤ → 2 ≤ S.card := by
    intro S hS
    by_contra hlt
    have h1 : S.card ≤ 1 := by omega
    apply hnc
    rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨g, hg⟩
    refine ⟨⟨g, fun x => ?_⟩⟩
    have : closure (S : Set (A5 × A5)) ≤ zpowers g := by
      rw [closure_le]
      intro z hz
      rw [Finset.mem_singleton.mp (hg hz)]
      exact mem_zpowers g
    exact this (hS ▸ mem_top x)
  have hrank : Group.rank (A5 × A5) = 2 := by
    obtain ⟨S, hS, hS'⟩ := hex
    refine le_antisymm (hS ▸ Group.rank_le hS') ?_
    obtain ⟨T, hT, hT'⟩ := Group.rank_spec (A5 × A5)
    exact hT ▸ hlow T hT'
  have hcomm : commutator (A5 × A5) = ⊤ := by
    have h5 : commutator A5 = ⊤ := by
      refine (inferInstance : (commutator A5).Normal).eq_bot_or_eq_top.resolve_left fun h => hst ?_
      have : ⁅σ, τ⁆ ∈ commutator A5 := by
        rw [_root_.commutator_def]
        exact commutator_mem_commutator (mem_top _) (mem_top _)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    have hmap : ∀ f : A5 →* A5 × A5, ∀ a, f a ∈ commutator (A5 × A5) := by
      intro f a
      have h1 : (commutator A5).map f ≤ commutator (A5 × A5) := by
        rw [_root_.commutator_def, _root_.commutator_def, map_commutator]
        exact commutator_mono le_top le_top
      exact h1 ⟨a, h5 ▸ mem_top a, rfl⟩
    rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have := (commutator (A5 × A5)).mul_mem (hmap (MonoidHom.inl A5 A5) a)
      (hmap (MonoidHom.inr A5 A5) b)
    simpa using this
  have hdiag : closure ({(σ, σ), (τ, τ)} : Set (A5 × A5))
      = ((MonoidHom.id A5).prod (MonoidHom.id A5)).range := by
    rw [MonoidHom.range_eq_map, ← gen_A5, MonoidHom.map_closure, Set.image_pair]
    rfl
  refine ⟨hex, hlow, hrank, hnc, hcomm, ⟨orderOf_σ, orderOf_τ, gen_A5⟩, hgen, ⟨hcube, hs3⟩,
    hdiag, ?_⟩
  rw [hdiag, ← card_A5]
  exact (Nat.card_congr (MonoidHom.ofInjective (f := (MonoidHom.id A5).prod (MonoidHom.id A5))
    (fun a b h => congrArg Prod.fst h)).toEquiv).symm

end AFive

section Fibres

/-- x.tech.fibres-are-cosets.01.solution -/
theorem fib01 :
    (∀ x y : ZMod 24, 9 * (x + y) = 9 * x + 9 * y) ∧
    (∀ x : ZMod 24, 9 * x = 0 ↔ x = 0 ∨ x = 8 ∨ x = 16) ∧
    (∀ x : ZMod 24, 9 * x = 6 ↔ x = 6 ∨ x = 14 ∨ x = 22) ∧
    (∀ x : ZMod 24, 9 * x ≠ 5) ∧
    (∀ y : ZMod 24, (∃ x, 9 * x = y) ↔ ∃ k : ZMod 24, y = 3 * k) ∧
    (Finset.univ.image fun x : ZMod 24 => 9 * x).card = 8 ∧
    (∀ x : ZMod 24, (Finset.univ.filter fun z : ZMod 24 => 9 * z = 9 * x).card = 3) := by
  refine ⟨fun x y => mul_add _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

open DihedralGroup in
/-- x.tech.fibres-are-cosets.02.solution -/
theorem fib02 :
    let r : DihedralGroup 5 := r 1
    let s : DihedralGroup 5 := sr 0
    (∀ g : DihedralGroup 5, g * s * g⁻¹ = r * s ↔ g = r ^ 3 ∨ g = r ^ 3 * s) ∧
    (∀ g : DihedralGroup 5, g * s = s * g ↔ g = 1 ∨ g = s) ∧
    r ^ 3 ≠ r ^ 3 * s ∧ (r ^ 3 * s)⁻¹ = r ^ 3 * s := by
  decide

instance : DecidablePred fun d : (ZMod 7)ˣ => IsSquare (d : ZMod 7) := fun d =>
  inferInstanceAs (Decidable (∃ r, (d : ZMod 7) = r * r))

lemma card_sq_units : Fintype.card {d : (ZMod 7)ˣ // IsSquare (d : ZMod 7)} = 3 := by decide

/-- x.tech.fibres-are-cosets.03.solution -/
theorem fib03 :
    Function.Surjective (Matrix.GeneralLinearGroup.det :
      GL (Fin 2) (ZMod 7) →* (ZMod 7)ˣ) ∧
    (∀ d : (ZMod 7)ˣ,
      Nat.card {A : GL (Fin 2) (ZMod 7) // Matrix.GeneralLinearGroup.det A = d} = 336) ∧
    (∀ d : ZMod 7, d ≠ 0 → (IsSquare d ↔ d = 1 ∨ d = 2 ∨ d = 4)) ∧
    Nat.card (GL (Fin 2) (ZMod 7)) = 2016 ∧
    Nat.card {A : GL (Fin 2) (ZMod 7) // IsSquare (A : Matrix (Fin 2) (Fin 2) (ZMod 7)).det}
      = 1008 := by
  set f : GL (Fin 2) (ZMod 7) →* (ZMod 7)ˣ := Matrix.GeneralLinearGroup.det with hf
  have hsurj : Function.Surjective f := by
    intro d
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ZMod 7), 0; 0, 1]
      (by simp [Matrix.det_fin_two]), ?_⟩
    apply Units.ext
    simp [hf, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  have hG : Nat.card (GL (Fin 2) (ZMod 7)) = 2016 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have hfib : ∀ d : (ZMod 7)ˣ, Nat.card {A // f A = d} = 336 := by
    intro d
    have h1 : ∀ d, Nat.card {A // f A = d} = Nat.card f.ker := by
      intro d
      obtain ⟨B, hB⟩ := hsurj d
      exact Nat.card_congr
        { toFun := fun A => ⟨B⁻¹ * A.1, by simp [MonoidHom.mem_ker, hB, A.2]⟩
          invFun := fun K => ⟨B * K.1, by rw [map_mul, hB, MonoidHom.mem_ker.mp K.2, mul_one]⟩
          left_inv := fun A => by simp
          right_inv := fun K => by simp }
    have h2 := f.ker.card_mul_index
    rw [index_ker, MonoidHom.range_eq_top.mpr hsurj, card_top, hG,
      Nat.card_eq_fintype_card (α := (ZMod 7)ˣ), ZMod.card_units] at h2
    rw [h1]
    omega
  have hsq : ∀ d : ZMod 7, d ≠ 0 → (IsSquare d ↔ d = 1 ∨ d = 2 ∨ d = 4) := by
    unfold IsSquare; decide
  refine ⟨hsurj, hfib, hsq, hG, ?_⟩
  have e : {A : GL (Fin 2) (ZMod 7) // IsSquare (A : Matrix (Fin 2) (Fin 2) (ZMod 7)).det}
      ≃ Σ d : {d : (ZMod 7)ˣ // IsSquare (d : ZMod 7)}, {A // f A = d.1} :=
    { toFun := fun A => ⟨⟨f A.1, A.2⟩, A.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by
        have h : (x.2.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = (x.1.1 : ZMod 7) :=
          congrArg Units.val x.2.2
        rw [h]; exact x.1.2⟩
      left_inv := fun A => rfl
      right_inv := by
        rintro ⟨⟨d, hd⟩, A, hA⟩
        change f A = d at hA
        subst hA
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun d _ => hfib d.1),
    Finset.sum_const, Finset.card_univ, card_sq_units]
  rfl

abbrev M3 := Matrix (Fin 2) (Fin 2) (ZMod 3)

def tr (A : GL (Fin 2) (ZMod 3)) : ZMod 3 := (A : M3).trace

lemma count_tr (t : ZMod 3) (n : ℕ)
    (h : (Finset.univ.filter fun M : M3 => M.det ≠ 0 ∧ M.trace = t).card = n) :
    Nat.card {A : GL (Fin 2) (ZMod 3) // tr A = t} = n := by
  have e : {A : GL (Fin 2) (ZMod 3) // tr A = t} ≃ {M : M3 // M.det ≠ 0 ∧ M.trace = t} :=
    { toFun := fun A => ⟨(A.1 : M3),
        ((Matrix.isUnit_iff_isUnit_det _).mp A.1.isUnit).ne_zero, A.2⟩
      invFun := fun M => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2.1, M.2.2⟩
      left_inv := fun A => Subtype.ext (Units.ext rfl)
      right_inv := fun M => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

/-- x.tech.fibres-are-cosets.04.solution -/
theorem fib04 :
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧
    Nat.card {A : GL (Fin 2) (ZMod 3) // tr A = 0} = 18 ∧
    Nat.card {A : GL (Fin 2) (ZMod 3) // tr A = 1} = 15 ∧
    Nat.card {A : GL (Fin 2) (ZMod 3) // tr A = 2} = 15 ∧
    (Finset.univ.filter fun M : M3 => M.trace = 0).card = 27 ∧
    (Finset.univ.filter fun M : M3 => M.det = 0 ∧ M.trace = 0).card = 9 ∧
    (∃ A B : GL (Fin 2) (ZMod 3), (A : M3) = !![1, 1; 0, 1] ∧ (B : M3) = !![1, 0; 1, 1] ∧
      tr 1 = 2 ∧ tr (1 * 1) = 2 ∧ tr A = 2 ∧ tr B = 2 ∧
      ((A * B : GL (Fin 2) (ZMod 3)) : M3) = !![2, 1; 1, 1] ∧ tr (A * B) = 0) ∧
    (¬ ∃ h : ZMod 3 → ZMod 3 → ZMod 3, ∀ A B : GL (Fin 2) (ZMod 3),
      tr (A * B) = h (tr A) (tr B)) ∧
    (∀ (H : Type) [Group H] (f : GL (Fin 2) (ZMod 3) →* H) (e : H → ZMod 3),
      Set.InjOn e (Set.range f) → ¬ ∀ A, tr A = e (f A)) ∧
    (∀ (X : Type) [MulAction (GL (Fin 2) (ZMod 3)) X] (x : X) (e : X → ZMod 3),
      Set.InjOn e (MulAction.orbit (GL (Fin 2) (ZMod 3)) x) → ¬ ∀ A, tr A = e (A • x)) := by
  have c0 := count_tr 0 18 (by decide)
  have c1 := count_tr 1 15 (by decide)
  have c2 := count_tr 2 15 (by decide)
  have hG : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have hex : ∃ A B : GL (Fin 2) (ZMod 3), (A : M3) = !![1, 1; 0, 1] ∧ (B : M3) = !![1, 0; 1, 1] ∧
      tr 1 = 2 ∧ tr (1 * 1) = 2 ∧ tr A = 2 ∧ tr B = 2 ∧
      ((A * B : GL (Fin 2) (ZMod 3)) : M3) = !![2, 1; 1, 1] ∧ tr (A * B) = 0 := by
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by decide),
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by decide), rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (1 : M3).trace = 2
      decide
    · show ((1 : M3) * 1).trace = 2
      decide
    · show (!![1, 1; 0, 1] : M3).trace = 2
      decide
    · show (!![1, 0; 1, 1] : M3).trace = 2
      decide
    · show (!![1, 1; 0, 1] : M3) * !![1, 0; 1, 1] = !![2, 1; 1, 1]
      decide
    · show ((!![1, 1; 0, 1] : M3) * !![1, 0; 1, 1]).trace = 0
      decide
  have horb : ∀ (X : Type) [MulAction (GL (Fin 2) (ZMod 3)) X] (x : X) (e : X → ZMod 3),
      Set.InjOn e (MulAction.orbit (GL (Fin 2) (ZMod 3)) x) → ¬ ∀ A, tr A = e (A • x) := by
    intro X _ x e he h
    have key : ∀ B C : GL (Fin 2) (ZMod 3),
        Nat.card {A // tr A = tr B} ≤ Nat.card {A // tr A = tr C} := by
      intro B C
      have hfix : ∀ A, tr A = tr B → A • x = B • x := fun A hA =>
        he (MulAction.mem_orbit _ _) (MulAction.mem_orbit _ _) (by rw [← h, ← h, hA])
      refine Nat.card_le_card_of_injective
        (fun A => ⟨C * B⁻¹ * A.1, ?_⟩) (fun A A' hAA => ?_)
      · rw [h, h C, mul_smul, hfix _ A.2, mul_smul, inv_smul_smul]
      · exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hAA))
    obtain ⟨A, B, -, -, h1, -, -, -, -, h0⟩ := hex
    have := key (A * B) 1
    rw [h0, h1, c0, c2] at this
    omega
  refine ⟨hG, c0, c1, c2, by decide, by decide, hex, ?_, ?_, horb⟩
  · rintro ⟨h, hh⟩
    obtain ⟨A, B, -, -, h1, h11, hA, hB, -, h0⟩ := hex
    have e1 := hh 1 1
    have e2 := hh A B
    rw [h11, h1] at e1
    rw [h0, hA, hB, ← e1] at e2
    exact absurd e2 (by decide)
  · intro H _ f e he h
    let _ : MulAction (GL (Fin 2) (ZMod 3)) H := MulAction.compHom H f
    have hs : ∀ A : GL (Fin 2) (ZMod 3), A • (1 : H) = f A := fun A => mul_one (f A)
    refine horb H 1 e ?_ (fun A => by rw [hs]; exact h A)
    refine he.mono ?_
    rintro _ ⟨A, rfl⟩
    exact ⟨A, (hs A).symm⟩

/-- x.tech.fibres-are-cosets.05.solution -/
theorem fib05 (G : Type*) [Group G] [Finite G] :
    ((∀ x y : G, x ^ 2 = y ^ 2 → x = y) → Odd (Nat.card G)) ∧
    (Even (Nat.card G) →
      Even (Nat.card {x : G // x = x⁻¹}) ∧ 2 ≤ Nat.card {x : G // x = x⁻¹} ∧
      ∃ x : G, x ≠ 1 ∧ x = x⁻¹ ∧ x ^ 2 = 1 ^ 2) ∧
    (Odd (Nat.card G) → ∀ x y : G, x ^ 2 = y ^ 2 → x = y) := by
  classical
  have := Fintype.ofFinite G
  have heven : Even (Nat.card G) →
      Even (Nat.card {x : G // x = x⁻¹}) ∧ 2 ≤ Nat.card {x : G // x = x⁻¹} ∧
      ∃ x : G, x ≠ 1 ∧ x = x⁻¹ ∧ x ^ 2 = 1 ^ 2 := by
    intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hm := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (α := G) (f := fun x => x⁻¹)
      (by funext x; simp)
    have hcard : Nat.card {x : G // x = x⁻¹}
        = Fintype.card (Function.fixedPoints fun x : G => x⁻¹) := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      show x = x⁻¹ ↔ x⁻¹ = x
      exact eq_comm
    have hev : Even (Nat.card {x : G // x = x⁻¹}) := by
      rw [hcard, Nat.even_iff, ← hm, ← Nat.card_eq_fintype_card, ← Nat.even_iff]
      exact h
    have hpos : 0 < Nat.card {x : G // x = x⁻¹} := by
      have : Nonempty {x : G // x = x⁻¹} := ⟨⟨1, inv_one.symm⟩⟩
      exact Nat.card_pos
    have h2 : 2 ≤ Nat.card {x : G // x = x⁻¹} := by
      obtain ⟨k, hk⟩ := hev
      omega
    refine ⟨hev, h2, ?_⟩
    have : Nontrivial {x : G // x = x⁻¹} := Finite.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨1, inv_one.symm⟩ : {x : G // x = x⁻¹})
    refine ⟨x, fun hx1 => hne (Subtype.ext hx1), hx, ?_⟩
    rw [one_pow, pow_two]
    nth_rw 2 [hx]
    exact mul_inv_cancel x
  refine ⟨fun h => ?_, heven, fun ⟨m, hm⟩ x y hxy => ?_⟩
  · rw [← Nat.not_even_iff_odd]
    intro he
    obtain ⟨-, -, x, hx1, -, hx2⟩ := heven he
    exact hx1 (h x 1 hx2)
  · have key : ∀ z : G, z = (z ^ 2) ^ (m + 1) := by
      intro z
      rw [← pow_mul, show 2 * (m + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    rw [key x, key y, hxy]

end Fibres

end Arche.Lessons.Sol.L8.B73
