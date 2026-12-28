import Mathlib

/-! Certificates for worked solutions on split extensions and the transfer. -/

namespace Arche.Lessons.Sol.L5.B22

open Subgroup
open scoped Pointwise

/-! ### Dedekind: a complement cuts down to intermediate subgroups -/

abbrev S3 := Equiv.Perm (Fin 3)

lemma swap_complement :
    IsComplement' (alternatingGroup (Fin 3)) (zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  apply isComplement'_of_card_mul_and_disjoint
  · have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    rw [Nat.card_zpowers, h2, h3, Nat.card_eq_fintype_card]
    decide
  · rw [disjoint_def]
    intro x hx hz
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hz
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [zpow_mul]
      have : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      rw [this, one_zpow]
    · have : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      rw [zpow_add, zpow_mul, this, one_zpow, one_mul, zpow_one] at hx
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hx
      exact absurd hx (by decide)

/-- x.grp.extensions.split-extensions.08.solution -/
theorem split08 :
    (∀ (G : Type*) [Group G] (N K H : Subgroup G) [N.Normal], IsComplement' N K → N ≤ H →
      (N.subgroupOf H).Normal ∧ N ⊓ (H ⊓ K) = ⊥ ∧ N ⊔ (K ⊓ H) = (N ⊔ K) ⊓ H ∧
      (N ⊔ K) ⊓ H = H ∧ N ⊔ (H ⊓ K) = H ∧
      IsComplement' (N.subgroupOf H) (K.subgroupOf H) ∧
      Nonempty (K.subgroupOf H ≃* H ⧸ N.subgroupOf H)) ∧
    (∃ (N K H : Subgroup S3), N.Normal ∧ IsComplement' N K ∧ N ≤ H ∧ N = alternatingGroup (Fin 3) ∧
      K = zpowers (Equiv.swap 0 1) ∧ ¬ (K.subgroupOf H).Normal) ∧
    (∃ (N K H : Subgroup S3) (_ : N.Normal), IsComplement' N K ∧ N ≤ H ∧
      IsEmpty ((H ⊓ K : Subgroup S3) ≃* S3 ⧸ N)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ N K H _ hNK hNH
    have hbot : N ⊓ (H ⊓ K) = ⊥ := by
      rw [eq_bot_iff, ← hNK.disjoint.eq_bot]
      exact inf_le_inf_left N inf_le_right
    have htop : N ⊔ K = ⊤ := hNK.sup_eq_top
    have hded : N ⊔ (K ⊓ H) = (N ⊔ K) ⊓ H := by
      apply le_antisymm
      · exact sup_le (le_inf le_sup_left hNH) (inf_le_inf_right H le_sup_right)
      · rintro x ⟨-, hxH⟩
        have hx : x ∈ N ⊔ K := htop ▸ mem_top x
        obtain ⟨n, hn, k, hk, rfl⟩ := mem_sup_of_normal_left.1 hx
        have hkH : k ∈ H := by
          have := H.mul_mem (H.inv_mem (hNH hn)) hxH
          rwa [inv_mul_cancel_left] at this
        exact mem_sup_of_normal_left.2 ⟨n, hn, k, ⟨hk, hkH⟩, rfl⟩
    have h3 : (N ⊔ K) ⊓ H = H := by rw [htop, top_inf_eq]
    have hcomp : IsComplement' (N.subgroupOf H) (K.subgroupOf H) := by
      apply isComplement'_of_disjoint_and_mul_eq_univ
      · rw [disjoint_def]
        intro x hxN hxK
        have := disjoint_def.1 hNK.disjoint (mem_subgroupOf.1 hxN) (mem_subgroupOf.1 hxK)
        exact Subtype.ext this
      · rw [Set.eq_univ_iff_forall]
        rintro ⟨x, hx⟩
        have hx' : x ∈ N ⊔ (K ⊓ H) := by rw [hded, h3]; exact hx
        obtain ⟨n, hn, k, hk, rfl⟩ := mem_sup_of_normal_left.1 hx'
        exact Set.mem_mul.2 ⟨⟨n, hNH hn⟩, mem_subgroupOf.2 hn, ⟨k, hk.2⟩,
          mem_subgroupOf.2 hk.1, rfl⟩
    refine ⟨inferInstance, hbot, hded, h3, ?_, hcomp, ⟨?_⟩⟩
    · rw [inf_comm H K, hded, h3]
    · exact (hcomp.symm.QuotientMulEquiv).symm
  · refine ⟨alternatingGroup (Fin 3), zpowers (Equiv.swap 0 1), ⊤, inferInstance,
      swap_complement, le_top, rfl, rfl, ?_⟩
    intro h
    have hmem : (⟨Equiv.swap (0 : Fin 3) 1, mem_top _⟩ : (⊤ : Subgroup S3)) ∈
        (zpowers (Equiv.swap (0 : Fin 3) 1)).subgroupOf ⊤ := mem_subgroupOf.2 (mem_zpowers _)
    have := h.conj_mem _ hmem ⟨Equiv.swap 1 2, mem_top _⟩
    rw [mem_subgroupOf] at this
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    have h2 : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
    change _ = Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ at hk
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hk
      exact absurd hk (by decide)
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk
      exact absurd hk (by decide)
  · refine ⟨alternatingGroup (Fin 3), zpowers (Equiv.swap 0 1), alternatingGroup (Fin 3),
      inferInstance, swap_complement, le_rfl, ⟨fun e => ?_⟩⟩
    have h1 : (alternatingGroup (Fin 3) ⊓ zpowers (Equiv.swap (0 : Fin 3) 1) : Subgroup S3) = ⊥ :=
      swap_complement.disjoint.eq_bot
    have h2 : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
    have h3 := Nat.card_congr e.toEquiv
    rw [h1, card_bot, ← index_eq_card, h2] at h3
    exact absurd h3 (by decide)

/-! ### A normal subgroup of prime order in a finite p-group -/

/-- x.grp.extensions.split-extensions.10.solution -/
theorem split10 (P : Type*) [Group P] [Finite P] (p : ℕ) [Fact p.Prime] (hP : IsPGroup p P)
    (N : Subgroup P) [N.Normal] (hN : Nat.card N = p) :
    ((∃ K : Subgroup P, IsComplement' N K) ↔ ¬ N ≤ frattini P) ∧
    (¬ N ≤ frattini P → ∃ M : Subgroup P, M.Normal ∧ M.index = p ∧ IsCoatom M ∧
      IsComplement' N M ∧ Nonempty (N × M ≃* P)) := by
  have hp : p.Prime := Fact.out
  have second : ¬ N ≤ frattini P → ∃ M : Subgroup P, M.Normal ∧ M.index = p ∧ IsCoatom M ∧
      IsComplement' N M ∧ Nonempty (N × M ≃* P) := by
    intro h
    have : ∃ M : Subgroup P, IsCoatom M ∧ ¬ N ≤ M := by
      by_contra hc
      push Not at hc
      apply h
      unfold frattini Order.radical
      exact le_iInf₂ fun M hM => hc M hM
    obtain ⟨M, hM, hNM⟩ := this
    have := hP.isNilpotent
    have hMn : M.Normal :=
      NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    have hbot : N ⊓ M = ⊥ := by
      have hdvd : Nat.card (N ⊓ M : Subgroup P) ∣ p := hN ▸ card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
      · exact card_eq_one.1 h1
      · exfalso
        apply hNM
        have : N ⊓ M = N := eq_of_le_of_card_ge inf_le_left (by rw [hN, h1])
        exact this ▸ inf_le_right
    have htop : N ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right
      (fun e => hNM (e ▸ le_sup_left)))
    have hc : IsComplement' N M := by
      apply isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 hbot)
      rw [← normal_mul, htop, coe_top]
    have hidx : M.index = p := by rw [hc.index_eq_card, hN]
    have hcomm : ∀ (a : N) (b : M), Commute (N.subtype a) (M.subtype b) := fun a b =>
      commute_of_normal_of_disjoint N M inferInstance hMn (disjoint_iff.2 hbot) _ _ a.2 b.2
    refine ⟨M, hMn, hidx, hM, hc, ⟨MulEquiv.ofBijective
      (MonoidHom.noncommCoprod N.subtype M.subtype hcomm) ?_⟩⟩
    exact hc
  refine ⟨⟨?_, fun h => ?_⟩, second⟩
  · rintro ⟨K, hK⟩ hle
    have hidx : K.index = p := by rw [hK.index_eq_card, hN]
    have hco : IsCoatom K := by
      refine ⟨fun e => ?_, fun L hL => ?_⟩
      · rw [e, index_top] at hidx
        exact hp.one_lt.ne hidx
      · have hm := relIndex_mul_index hL.le
        rw [hidx] at hm
        rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ hm) with h1 | h1
        · exact index_eq_one.1 h1
        · exfalso
          rw [h1] at hm
          have : K.relIndex L = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hm, one_mul])
          exact hL.not_ge (relIndex_eq_one.1 this)
    have hNK : N ≤ K := by
      refine hle.trans ?_
      unfold frattini Order.radical
      exact iInf₂_le K hco
    have : N = ⊥ := by
      rw [eq_bot_iff, ← hK.disjoint.eq_bot]
      exact le_inf le_rfl hNK
    rw [this, card_bot] at hN
    exact hp.one_lt.ne hN
  · obtain ⟨M, -, -, -, hc, -⟩ := second h
    exact ⟨M, hc⟩

/-! ### Infinite cyclic quotient -/

lemma part_a {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (c : G ⧸ N)
    (hc : ∀ x : G ⧸ N, x ∈ zpowers c) (hinf : ¬ IsOfFinOrder c) :
    Set.BijOn (fun t : G => zpowers t) {t | (t : G ⧸ N) = c} {K | IsComplement' N K} := by
  have hz : ∀ k : ℤ, c ^ k = 1 → k = 0 := by
    intro k hk
    have := (injective_zpow_iff_not_isOfFinOrder.2 hinf) (show c ^ k = c ^ (0 : ℤ) by simpa using hk)
    exact this
  refine ⟨?_, ?_, ?_⟩
  · intro t (ht : (t : G ⧸ N) = c)
    show IsComplement' N (zpowers t)
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_def]
      intro x hx hxt
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hxt
      have : c ^ k = 1 := by
        rw [← ht, ← QuotientGroup.mk_zpow]
        exact (QuotientGroup.eq_one_iff _).2 hx
      rw [hz k this, zpow_zero]
    · rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc (x : G ⧸ N))
      refine Set.mem_mul.2 ⟨x * (t ^ k)⁻¹, ?_, t ^ k, zpow_mem (mem_zpowers t) k, by group⟩
      apply (QuotientGroup.eq_one_iff _).1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, ht, hk,
        mul_inv_cancel]
  · intro t (ht : (t : G ⧸ N) = c) t' (ht' : (t' : G ⧸ N) = c) (h : zpowers t = zpowers t')
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (h ▸ mem_zpowers t' : t' ∈ zpowers t)
    have : c ^ k = c ^ (1 : ℤ) := by
      rw [zpow_one]
      conv_lhs => rw [← ht, ← QuotientGroup.mk_zpow, hk, ht']
    have hk1 := (injective_zpow_iff_not_isOfFinOrder.2 hinf) this
    rw [hk1, zpow_one] at hk
    exact hk
  · intro K (hK : IsComplement' N K)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective c
    have hxt : x ∈ N ⊔ K := hK.sup_eq_top ▸ mem_top x
    obtain ⟨n, hn, t, htK, rfl⟩ := mem_sup_of_normal_left.1 hxt
    have ht : (t : G ⧸ N) = c := by
      rw [← hx, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul]
    refine ⟨t, ht, ?_⟩
    apply le_antisymm (zpowers_le.2 htK)
    intro y hy
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc (y : G ⧸ N))
    have h1 : y * (t ^ k)⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, ht, hk,
        mul_inv_cancel]
    have h2 : y * (t ^ k)⁻¹ ∈ K := mul_mem hy (inv_mem (zpow_mem htK k))
    have h3 := disjoint_def.1 hK.disjoint h1 h2
    rw [mul_inv_eq_one.1 h3]
    exact zpow_mem (mem_zpowers t) k

abbrev C3 := Multiplicative (ZMod 3)

def φ11 : Multiplicative ℤ →* MulAut C3 := zpowersHom _ (MulEquiv.inv C3)

abbrev G11 := C3 ⋊[φ11] Multiplicative ℤ

lemma φ11_one (b : C3) : φ11 (Multiplicative.ofAdd 1) b = b⁻¹ := by
  simp [φ11, zpowersHom_apply]

lemma φ11_apply (k : ℤ) (b : C3) :
    (φ11 (Multiplicative.ofAdd k) b).toAdd = ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : ZMod 3) * b.toAdd := by
  have h1 : ∀ b : C3, φ11 (Multiplicative.ofAdd 1) b = b⁻¹ := φ11_one
  have hs : ∀ (k : ℤ) (b : C3), φ11 (Multiplicative.ofAdd (k + 1)) b
      = φ11 (Multiplicative.ofAdd k) b⁻¹ := fun k b => by
    rw [ofAdd_add, map_mul, MulAut.mul_apply, h1]
  induction k using Int.induction_on generalizing b with
  | zero => simp
  | succ i ih =>
    rw [hs, ih, zpow_add_one]
    simp
  | pred i ih =>
    have := hs (-(i : ℤ) - 1) b⁻¹
    rw [sub_add_cancel, inv_inv] at this
    rw [← this, ih, zpow_sub_one]
    simp

lemma part_b :
    let N : Subgroup G11 := (SemidirectProduct.rightHom).ker
    let t : ZMod 3 → G11 := fun a => ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 1⟩
    (∀ x y : G11,
      (x * y).left.toAdd = x.left.toAdd
          + ((((-1 : ℤˣ) ^ x.right.toAdd : ℤˣ) : ℤ) : ZMod 3) * y.left.toAdd ∧
        (x * y).right.toAdd = x.right.toAdd + y.right.toAdd) ∧
    (∀ x : G11, x ∈ N ↔ x.right = 1) ∧ Nat.card N = 3 ∧
      Nonempty (G11 ⧸ N ≃* Multiplicative ℤ) ∧ (¬ ∀ x y : G11, x * y = y * x) ∧
      (∀ K : Subgroup G11, IsComplement' N K → ¬ K.Normal) ∧
      Function.Injective (fun a => zpowers (t a)) ∧
        ∀ K : Subgroup G11, IsComplement' N K ↔ ∃ a, K = zpowers (t a) := by
  intro N t
  have hmul : ∀ x y : G11,
      (x * y).left.toAdd = x.left.toAdd
          + ((((-1 : ℤˣ) ^ x.right.toAdd : ℤˣ) : ℤ) : ZMod 3) * y.left.toAdd ∧
        (x * y).right.toAdd = x.right.toAdd + y.right.toAdd := by
    intro x y
    refine ⟨?_, rfl⟩
    rw [SemidirectProduct.mul_left, toAdd_mul, ← φ11_apply]
    rfl
  have hNr : N = (SemidirectProduct.inl : C3 →* G11).range :=
    (SemidirectProduct.range_inl_eq_ker_rightHom).symm
  have hcard : Nat.card N = 3 := by
    rw [hNr, ← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv]
    exact Nat.card_zmod 3
  let e : G11 ⧸ N ≃* Multiplicative ℤ :=
    QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
  have hnc : ¬ ∀ x y : G11, x * y = y * x := by
    intro h
    have := congrArg SemidirectProduct.left (h (SemidirectProduct.inr (Multiplicative.ofAdd 1))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp [SemidirectProduct.mul_left, φ11_one] at this
    exact absurd this (by decide)
  have hnn : ∀ K : Subgroup G11, IsComplement' N K → ¬ K.Normal := by
    intro K hK hKn
    apply hnc
    have hKQ : ∀ a b : K, a * b = b * a := by
      let f : K ≃* Multiplicative ℤ := hK.symm.QuotientMulEquiv.symm.trans e
      intro a b
      apply f.injective
      rw [map_mul, map_mul, mul_comm]
    have hNN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      intro a ha b hb
      rw [hNr] at ha hb
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      rw [← map_mul, ← map_mul, mul_comm]
    intro x y
    have hx : x ∈ N ⊔ K := hK.sup_eq_top ▸ mem_top x
    have hy : y ∈ N ⊔ K := hK.sup_eq_top ▸ mem_top y
    obtain ⟨n, hn, k, hk, rfl⟩ := mem_sup_of_normal_left.1 hx
    obtain ⟨m, hm, l, hl, rfl⟩ := mem_sup_of_normal_left.1 hy
    have c1 : Commute n m := hNN n hn m hm
    have c2 : Commute n l :=
      commute_of_normal_of_disjoint N K inferInstance hKn hK.disjoint _ _ hn hl
    have c3 : Commute m k :=
      commute_of_normal_of_disjoint N K inferInstance hKn hK.disjoint _ _ hm hk
    have c4 : Commute k l := congrArg Subtype.val (hKQ ⟨k, hk⟩ ⟨l, hl⟩)
    exact (c1.mul_right c2).mul_left (c3.symm.mul_right c4)
  let c : G11 ⧸ N := e.symm (Multiplicative.ofAdd 1)
  have hcoset : ∀ x : G11, (x : G11 ⧸ N) = c ↔ x.right = Multiplicative.ofAdd 1 := by
    intro x
    have : e (x : G11 ⧸ N) = x.right := rfl
    rw [← this]
    exact ⟨fun h => by rw [h]; exact e.apply_symm_apply _, fun h => e.injective (by
      rw [h]; exact (e.apply_symm_apply _).symm)⟩
  have hgen : ∀ x : G11 ⧸ N, x ∈ zpowers c := by
    intro x
    refine mem_zpowers_iff.2 ⟨(e x).toAdd, e.injective ?_⟩
    simp only [c, map_zpow, MulEquiv.apply_symm_apply]
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
  have hinf : ¬ IsOfFinOrder c := by
    intro h
    have h' := e.toMonoidHom.isOfFinOrder h
    simp only [c, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply] at h'
    rw [isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero] at h'
    obtain ⟨n, hn, h0⟩ := h'
    simp at h0
    omega
  have hbij := part_a N c hgen hinf
  have ht : ∀ a, (t a : G11 ⧸ N) = c := fun a => (hcoset _).2 rfl
  refine ⟨hmul, fun x => Iff.rfl, hcard, ⟨e⟩, hnc, hnn, ?_, ?_⟩
  · intro a b h
    have := hbij.injOn (ht a) (ht b) h
    exact Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left this)
  · intro K
    constructor
    · intro hK
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hK
      have hxr := (hcoset x).1 hx
      refine ⟨x.left.toAdd, ?_⟩
      have : x = t x.left.toAdd := by
        ext
        · rfl
        · exact congrArg _ hxr
      exact congrArg zpowers this
    · rintro ⟨a, rfl⟩
      exact hbij.mapsTo (ht a)

/-- x.grp.extensions.split-extensions.11.solution -/
theorem split11 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (c : G ⧸ N),
      (∀ x : G ⧸ N, x ∈ zpowers c) → ¬ IsOfFinOrder c →
      Set.BijOn (fun t : G => zpowers t) {t | (t : G ⧸ N) = c} {K | IsComplement' N K}) ∧
    (let N : Subgroup G11 := (SemidirectProduct.rightHom).ker
      let t : ZMod 3 → G11 := fun a => ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 1⟩
      (∀ x y : G11,
        (x * y).left.toAdd = x.left.toAdd
            + ((((-1 : ℤˣ) ^ x.right.toAdd : ℤˣ) : ℤ) : ZMod 3) * y.left.toAdd ∧
          (x * y).right.toAdd = x.right.toAdd + y.right.toAdd) ∧
      (∀ x : G11, x ∈ N ↔ x.right = 1) ∧ Nat.card N = 3 ∧
        Nonempty (G11 ⧸ N ≃* Multiplicative ℤ) ∧ (¬ ∀ x y : G11, x * y = y * x) ∧
        (∀ K : Subgroup G11, IsComplement' N K → ¬ K.Normal) ∧
        Function.Injective (fun a => zpowers (t a)) ∧
          ∀ K : Subgroup G11, IsComplement' N K ↔ ∃ a, K = zpowers (t a)) :=
  ⟨fun _ _ N _ c h1 h2 => part_a N c h1 h2, part_b⟩

/-! ### The centre of a dihedral group -/

open DihedralGroup in
/-- The parity of the exponent, with a shift on reflections. -/
def χ {n : ℕ} (h : 2 ∣ n) (ε : ZMod 2) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) i + ε)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) 0) = 1
    rw [map_zero]; rfl
  map_mul' x y := by
    have key : ∀ a b e : ZMod 2, b - a = a + e + (b + e) ∧ b - a + e = a + e + b := by decide
    have key2 : ∀ a b : ZMod 2, b - a = a + b := by decide
    cases x with
    | r i =>
      cases y with
      | r j =>
        simp only [r_mul_r]
        rw [← ofAdd_add]; apply congrArg Multiplicative.ofAdd
        exact map_add _ _ _
      | sr j =>
        simp only [r_mul_sr]
        rw [← ofAdd_add]; apply congrArg Multiplicative.ofAdd
        rw [map_sub, key2, add_assoc]
    | sr i =>
      cases y with
      | r j =>
        simp only [sr_mul_r]
        rw [← ofAdd_add]; apply congrArg Multiplicative.ofAdd
        rw [map_add]; ring
      | sr j =>
        simp only [sr_mul_sr]
        rw [← ofAdd_add]; apply congrArg Multiplicative.ofAdd
        rw [map_sub]; exact (key _ _ _).1

open DihedralGroup in
lemma dih_even (m : ℕ) (hm : 2 ≤ m) :
    (Odd m → (∀ j : ZMod (2 * m), j = 0 ∨ j = -1 →
        IsComplement' (zpowers (r (m : ZMod (2 * m)))) (closure {r 2, sr j})) ∧
      closure {r (2 : ZMod (2 * m)), sr 0} ≠ closure {r 2, sr (-1)} ∧
      ∀ K : Subgroup (DihedralGroup (2 * m)), IsComplement' (zpowers (r (m : ZMod (2 * m)))) K →
        K = closure {r 2, sr 0} ∨ K = closure {r 2, sr (-1)}) ∧
    (Even m → ∀ K : Subgroup (DihedralGroup (2 * m)),
      ¬ IsComplement' (zpowers (r (m : ZMod (2 * m)))) K) := by
  have hne : NeZero (2 * m) := ⟨by omega⟩
  have h2 : 2 ∣ 2 * m := dvd_mul_right 2 m
  set z : DihedralGroup (2 * m) := r (m : ZMod (2 * m)) with hz
  have hz2 : z ^ 2 = 1 := by
    rw [hz, r_pow, ← Nat.cast_mul, mul_comm, ZMod.natCast_self, r_zero]
  have hz1 : z ≠ 1 := by
    rw [hz, ← r_zero]
    intro h
    have h' := r.inj h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  have hzc : Nat.card (zpowers z) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime hz2 hz1
  have hG : Nat.card (DihedralGroup (2 * m)) = 2 * (2 * m) := nat_card
  have hsq : ∀ K : Subgroup (DihedralGroup (2 * m)), IsComplement' (zpowers z) K →
      Nat.card K = 2 * m ∧ r (2 : ZMod (2 * m)) ∈ K := by
    intro K hK
    have hc := hK.card_mul_card
    rw [hzc, hG] at hc
    have hK' : Nat.card K = 2 * m := by omega
    have hidx : K.index = 2 := by rw [hK.index_eq_card, hzc]
    refine ⟨hK', ?_⟩
    have := sq_mem_of_index_two hidx (r 1)
    rwa [r_pow, one_mul, Nat.cast_two] at this
  have hrpow : ∀ k : ℕ, (r (2 : ZMod (2 * m))) ^ k = r ((2 * k : ℕ) : ZMod (2 * m)) := by
    intro k; rw [r_pow]; push_cast; rfl
  have heven : ∀ K : Subgroup (DihedralGroup (2 * m)), r (2 : ZMod (2 * m)) ∈ K →
      ∀ i : ZMod (2 * m), ZMod.castHom h2 (ZMod 2) i = 0 → r i ∈ K := by
    intro K hK i hi
    have hv : 2 ∣ i.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val i, map_natCast] at hi
      exact hi
    obtain ⟨k, hk⟩ := hv
    have := pow_mem hK k
    rwa [hrpow, ← hk, ZMod.natCast_zmod_val] at this
  refine ⟨fun hodd => ?_, fun hev K hK => ?_⟩
  swap
  · obtain ⟨k, hk⟩ := hev
    have hzK : z ∈ K := by
      have := pow_mem (hsq K hK).2 k
      rw [hrpow] at this
      have e : (m : ZMod (2 * m)) = ((2 * k : ℕ) : ZMod (2 * m)) := congrArg _ (by omega)
      rwa [hz, e]
    exact hz1 (disjoint_def.1 hK.disjoint (mem_zpowers z) hzK)
  have hpm : ZMod.castHom h2 (ZMod 2) (m : ZMod (2 * m)) = 1 := by
    rw [map_natCast, ZMod.natCast_eq_one_iff_odd]; exact hodd
  have hzmem : ∀ x ∈ zpowers z, x = 1 ∨ x = z := by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    have hz2' : z ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, hz2]
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; rw [zpow_mul, hz2', one_zpow]
    · right; rw [zpow_add, zpow_mul, hz2', one_zpow, one_mul, zpow_one]
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have hcomp : ∀ j : ZMod (2 * m), j = 0 ∨ j = -1 →
      IsComplement' (zpowers z) (closure {r 2, sr j}) := by
    intro j hj
    set ε : ZMod 2 := ZMod.castHom h2 (ZMod 2) j with hε
    have hεε : ε + ε = 0 := by
      have : ∀ a : ZMod 2, a + a = 0 := by decide
      exact this _
    have hker : closure {r (2 : ZMod (2 * m)), sr j} = (χ h2 ε).ker := by
      apply le_antisymm
      · rw [closure_le]
        rintro x (rfl | rfl)
        · show Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) 2) = 1
          rw [map_ofNat]; rfl
        · show Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) j + ε) = 1
          rw [← hε, hεε]; rfl
      · intro x hx
        have h2mem : r (2 : ZMod (2 * m)) ∈ closure {r (2 : ZMod (2 * m)), sr j} :=
          subset_closure (Set.mem_insert _ _)
        have hsmem : sr j ∈ closure {r (2 : ZMod (2 * m)), sr j} :=
          subset_closure (Set.mem_insert_of_mem _ rfl)
        cases x with
        | r i =>
          exact heven _ h2mem i hx
        | sr i =>
          have hi : ZMod.castHom h2 (ZMod 2) i + ε = 0 := hx
          have : r (i - j) ∈ closure {r (2 : ZMod (2 * m)), sr j} := by
            apply heven _ h2mem
            rw [map_sub, ← hε]
            have : ∀ a b : ZMod 2, a + b = 0 → a - b = 0 := by decide
            exact this _ _ hi
          have := mul_mem hsmem this
          rwa [sr_mul_r, add_sub_cancel] at this
    have hsurj : Function.Surjective (χ h2 ε) := by
      intro y
      have : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
      rcases this y with rfl | rfl
      · exact ⟨1, map_one _⟩
      · refine ⟨r 1, ?_⟩
        show Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) 1) = _
        rw [map_one]
    have hidx : (χ h2 ε).ker.index = 2 := by
      rw [index_ker, MonoidHom.range_eq_top.2 hsurj, card_top]
      exact Nat.card_zmod 2
    rw [hker]
    have hcard := (χ h2 ε).ker.card_mul_index
    rw [hidx, hG] at hcard
    apply isComplement'_of_card_mul_and_disjoint
    · rw [hzc, hG]; omega
    · rw [disjoint_def]
      intro x hx hk
      rcases hzmem x hx with rfl | rfl
      · rfl
      · change Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) (m : ZMod (2 * m))) = 1 at hk
        rw [hpm] at hk
        exact absurd hk (by decide)
  have hm1 : ZMod.castHom h2 (ZMod 2) (-1 : ZMod (2 * m)) = 1 := by
    rw [map_neg, map_one]; decide
  refine ⟨hcomp, ?_, ?_⟩
  · intro h
    have h0 : sr (0 : ZMod (2 * m)) ∈ closure {r (2 : ZMod (2 * m)), sr (-1)} := by
      rw [← h]; exact subset_closure (Set.mem_insert_of_mem _ rfl)
    have hle : closure {r (2 : ZMod (2 * m)), sr (-1)} ≤ (χ h2 1).ker := by
      rw [closure_le]
      rintro x (rfl | rfl)
      · show Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) 2) = 1
        rw [map_ofNat]; rfl
      · show Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) (-1) + 1) = 1
        rw [hm1]; decide
    have := hle h0
    change Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) 0 + 1) = 1 at this
    rw [map_zero] at this
    exact absurd this (by decide)
  · intro K hK
    obtain ⟨hKc, h2K⟩ := hsq K hK
    have href : ∃ j : ZMod (2 * m), sr j ∈ K := by
      by_contra hc
      push Not at hc
      have hzK : z ∉ K := fun h => hz1 (disjoint_def.1 hK.disjoint (mem_zpowers z) h)
      have hsub : ∀ x ∈ K, x ∈ zpowers (r (2 : ZMod (2 * m))) := by
        intro x hx
        cases x with
        | sr i => exact absurd hx (hc i)
        | r i =>
          have h01' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01' (ZMod.castHom h2 (ZMod 2) i) with hi | hi
          · exact heven _ (mem_zpowers _) i hi
          · exfalso
            have : r (m - i : ZMod (2 * m)) ∈ K := by
              apply heven K h2K
              rw [map_sub, hpm, hi, sub_self]
            have := mul_mem this hx
            rw [r_mul_r, sub_add_cancel] at this
            exact hzK this
      have hle := card_le_of_le (H := K) (K := zpowers (r (2 : ZMod (2 * m)))) hsub
      have hord : orderOf (r (2 : ZMod (2 * m))) ∣ m := by
        apply orderOf_dvd_of_pow_eq_one
        rw [hrpow, ZMod.natCast_self, r_zero]
      have := Nat.le_of_dvd (by omega) hord
      rw [hKc, Nat.card_zpowers] at hle
      omega
    obtain ⟨j, hj⟩ := href
    have main : ∀ j0 : ZMod (2 * m), j0 = 0 ∨ j0 = -1 →
        ZMod.castHom h2 (ZMod 2) (j0 - j) = 0 → K = closure {r 2, sr j0} := by
      intro j0 hj0 hp
      have hle : closure {r (2 : ZMod (2 * m)), sr j0} ≤ K := by
        rw [closure_le]
        rintro x (rfl | rfl)
        · exact h2K
        · have := mul_mem hj (heven K h2K _ hp)
          rwa [sr_mul_r, add_sub_cancel] at this
      refine (eq_of_le_of_card_ge hle ?_).symm
      have hc := (hcomp j0 hj0).card_mul_card
      rw [hzc, hG] at hc
      omega
    have h01' : ∀ a : ZMod 2, 0 - a = 0 ∨ 1 - a = 0 := by decide
    rcases h01' (ZMod.castHom h2 (ZMod 2) j) with h | h
    · exact Or.inl (main 0 (Or.inl rfl) (by rw [map_sub, map_zero]; exact h))
    · exact Or.inr (main (-1) (Or.inr rfl) (by rw [map_sub, hm1]; exact h))

open DihedralGroup in
lemma dih_iso (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) :
    Nonempty (closure {r (2 : ZMod (2 * m)), sr 0} ≃* DihedralGroup m) ∧
    Nonempty (DihedralGroup (2 * m) ≃* Multiplicative (ZMod 2) × DihedralGroup m) := by
  have hne : NeZero (2 * m) := ⟨by omega⟩
  have hne' : NeZero m := ⟨by omega⟩
  let f : ℤ →+ ZMod (2 * m) := (AddMonoidHom.mulLeft 2).comp (Int.castAddHom (ZMod (2 * m)))
  have hfk : ∀ k : ℤ, f k = ((2 * k : ℤ) : ZMod (2 * m)) := by
    intro k; simp [f]
  have hf : f m = 0 := by
    rw [hfk, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_rfl
  let ι : ZMod m →+ ZMod (2 * m) := ZMod.lift m ⟨f, hf⟩
  have hι : Function.Injective ι := by
    refine (ZMod.lift_injective _).2 ?_
    intro k hk
    change f k = 0 at hk
    rw [hfk, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hk
    exact (mul_dvd_mul_iff_left (two_ne_zero)).1 hk
  let g : DihedralGroup m →* DihedralGroup (2 * m) :=
    { toFun := fun x => match x with
        | r i => r (ι i)
        | sr i => sr (ι i)
      map_one' := by
        change r (ι 0) = 1
        rw [map_zero, r_zero]
      map_mul' := by
        rintro (i | i) (j | j)
        · change r (ι (i + j)) = r (ι i) * r (ι j)
          rw [map_add, r_mul_r]
        · change sr (ι (j - i)) = r (ι i) * sr (ι j)
          rw [map_sub, r_mul_sr]
        · change sr (ι (i + j)) = sr (ι i) * r (ι j)
          rw [map_add, sr_mul_r]
        · change r (ι (j - i)) = sr (ι i) * sr (ι j)
          rw [map_sub, sr_mul_sr] }
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg r (hι (r.inj h))
    · cases (show (r (ι i) : DihedralGroup (2 * m)) = sr (ι j) from h)
    · cases (show (sr (ι i) : DihedralGroup (2 * m)) = r (ι j) from h)
    · exact congrArg sr (hι (sr.inj h))
  obtain ⟨hcomp, -, -⟩ := (dih_even m (by omega)).1 hodd
  have hc := hcomp 0 (Or.inl rfl)
  set K : Subgroup (DihedralGroup (2 * m)) := closure {r 2, sr 0} with hK
  have hι1 : ι 1 = 2 := by
    have : ι ((1 : ℤ) : ZMod m) = f 1 := ZMod.lift_coe m _ _
    rw [Int.cast_one] at this
    rw [this, hfk]; norm_num
  have hrange : K = g.range := by
    apply le_antisymm
    · rw [hK, closure_le]
      rintro x (rfl | rfl)
      · exact ⟨r 1, show r (ι 1) = r 2 by rw [hι1]⟩
      · exact ⟨sr 0, show sr (ι 0) = sr 0 by rw [map_zero]⟩
    · rintro _ ⟨x, rfl⟩
      have h2K : r (2 : ZMod (2 * m)) ∈ K := subset_closure (Set.mem_insert _ _)
      have h0K : sr (0 : ZMod (2 * m)) ∈ K := subset_closure (Set.mem_insert_of_mem _ rfl)
      have hr : ∀ i : ZMod m, r (ι i) ∈ K := by
        intro i
        have : ι i = ((2 * i.val : ℕ) : ZMod (2 * m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val i, ← nsmul_one, map_nsmul, hι1]
          rw [nsmul_eq_mul]; push_cast; ring
        have h := pow_mem h2K i.val
        rw [r_pow] at h
        rw [this]; push_cast; exact h
      cases x with
      | r i => exact hr i
      | sr i =>
        have := mul_mem h0K (hr i)
        rw [sr_mul_r, zero_add] at this
        exact this
  let eK : K ≃* DihedralGroup m :=
    (MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hg).symm
  refine ⟨⟨eK⟩, ?_⟩
  have hcen : zpowers (r (m : ZMod (2 * m))) = center (DihedralGroup (2 * m)) := by
    rw [center_eq_closure_of_even_ne_two (even_two_mul m) (by omega)]
    rw [show 2 * m / 2 = m by omega]
  have hzc : Nat.card (zpowers (r (m : ZMod (2 * m)))) = 2 := by
    have h := hc.card_mul_card
    have hk : Nat.card K = 2 * m := by
      rw [Nat.card_congr eK.toEquiv, nat_card]
    rw [hk, nat_card] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * m) h
  have eZ : Multiplicative (ZMod 2) ≃* zpowers (r (m : ZMod (2 * m))) :=
    mulEquivOfPrimeCardEq (p := 2) (Nat.card_zmod 2) hzc
  have hcomm : ∀ (a : zpowers (r (m : ZMod (2 * m)))) (b : K),
      Commute ((zpowers (r (m : ZMod (2 * m)))).subtype a) (K.subtype b) := by
    intro a b
    have ha : (a : DihedralGroup (2 * m)) ∈ center (DihedralGroup (2 * m)) := hcen ▸ a.2
    exact (mem_center_iff.1 ha b).symm
  let e := MulEquiv.ofBijective (MonoidHom.noncommCoprod _ K.subtype hcomm) hc
  exact ⟨(e.symm.trans (MulEquiv.prodCongr eZ.symm eK))⟩

lemma d3 : Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) := by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : DihedralGroup 3 → Equiv.Perm (Fin 3) := fun x => match x with
    | .r i => c ^ (i : ZMod 3).val
    | .sr i => s * c ^ (i : ZMod 3).val
  have hm : ∀ x y, f (x * y) = f x * f y := by decide
  have hb : Function.Bijective f := by decide
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hm) hb⟩

open DihedralGroup in
/-- x.grp.extensions.split-extensions.12.solution -/
theorem split12 :
    (∀ n : ℕ, 3 ≤ n → ((∃ K : Subgroup (DihedralGroup n),
      IsComplement' (center (DihedralGroup n)) K) ↔ Odd n ∨ n % 4 = 2)) ∧
    (∀ n ∈ Finset.Icc 3 12, ((∃ K : Subgroup (DihedralGroup n),
      IsComplement' (center (DihedralGroup n)) K) ↔ n ≠ 4 ∧ n ≠ 8 ∧ n ≠ 12)) ∧
    (∀ n : ℕ, 3 ≤ n → n % 4 = 2 →
      closure {r (2 : ZMod n), sr 0} ≠ closure {r 2, sr (-1)} ∧
      (∀ K : Subgroup (DihedralGroup n), IsComplement' (center (DihedralGroup n)) K ↔
        K = closure {r 2, sr 0} ∨ K = closure {r 2, sr (-1)}) ∧
      (closure {r (2 : ZMod n), sr 0}).Normal ∧
      Nonempty (closure {r (2 : ZMod n), sr 0} ≃* DihedralGroup (n / 2)) ∧
      Nonempty (DihedralGroup n ≃* Multiplicative (ZMod 2) × DihedralGroup (n / 2))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n → center (DihedralGroup n) = ⊥ ∧
      ∀ K : Subgroup (DihedralGroup n), IsComplement' (center (DihedralGroup n)) K ↔ K = ⊤) ∧
    Nonempty (DihedralGroup 6 ≃* Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) ∧
    Nonempty (DihedralGroup 10 ≃* Multiplicative (ZMod 2) × DihedralGroup 5) := by
  have hodd : ∀ n : ℕ, 3 ≤ n → Odd n → center (DihedralGroup n) = ⊥ ∧
      ∀ K : Subgroup (DihedralGroup n), IsComplement' (center (DihedralGroup n)) K ↔ K = ⊤ := by
    intro n hn ho
    have h := center_eq_bot_of_odd_ne_one ho (by omega)
    exact ⟨h, fun K => by rw [h, isComplement'_bot_left]⟩
  have even_case : ∀ m : ℕ, 2 ≤ m → center (DihedralGroup (2 * m)) =
      zpowers (r (m : ZMod (2 * m))) := by
    intro m hm
    rw [center_eq_closure_of_even_ne_two (even_two_mul m) (by omega),
      show 2 * m / 2 = m by omega]
  have rule : ∀ n : ℕ, 3 ≤ n → ((∃ K : Subgroup (DihedralGroup n),
      IsComplement' (center (DihedralGroup n)) K) ↔ Odd n ∨ n % 4 = 2) := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 2 ≤ m := by omega
      have hno : ¬ Odd (2 * m) := Nat.not_odd_iff_even.2 (even_two_mul m)
      rw [even_case m hm]
      rcases Nat.even_or_odd m with he | ho
      · have h4 : ¬ (2 * m) % 4 = 2 := by
          obtain ⟨k, hk⟩ := he; omega
        simp only [hno, h4, or_self, iff_false, not_exists]
        exact (dih_even m hm).2 he
      · have h4 : (2 * m) % 4 = 2 := by
          obtain ⟨k, hk⟩ := ho; omega
        simp only [h4, or_true, iff_true]
        exact ⟨_, ((dih_even m hm).1 ho).1 0 (Or.inl rfl)⟩
    · have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
      simp only [ho, true_or, iff_true]
      exact ⟨⊤, ((hodd _ hn ho).2 ⊤).2 rfl⟩
  have two : ∀ n : ℕ, 3 ≤ n → n % 4 = 2 →
      closure {r (2 : ZMod n), sr 0} ≠ closure {r 2, sr (-1)} ∧
      (∀ K : Subgroup (DihedralGroup n), IsComplement' (center (DihedralGroup n)) K ↔
        K = closure {r 2, sr 0} ∨ K = closure {r 2, sr (-1)}) ∧
      (closure {r (2 : ZMod n), sr 0}).Normal ∧
      Nonempty (closure {r (2 : ZMod n), sr 0} ≃* DihedralGroup (n / 2)) ∧
      Nonempty (DihedralGroup n ≃* Multiplicative (ZMod 2) × DihedralGroup (n / 2)) := by
    intro n hn h4
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have ho : Odd m := Nat.odd_iff.2 (by omega)
    have hm : 3 ≤ m := by omega
    obtain ⟨hcomp, hne, hall⟩ := (dih_even m (by omega)).1 ho
    rw [even_case m (by omega), show 2 * m / 2 = m by omega]
    refine ⟨hne, fun K => ⟨hall K, ?_⟩, ?_, dih_iso m hm ho⟩
    · rintro (rfl | rfl)
      · exact hcomp 0 (Or.inl rfl)
      · exact hcomp (-1) (Or.inr rfl)
    · apply normal_of_index_eq_two
      have : NeZero (2 * m) := ⟨by omega⟩
      rw [(hcomp 0 (Or.inl rfl)).index_eq_card, Nat.card_zpowers]
      apply orderOf_eq_prime
      · rw [r_pow, ← Nat.cast_mul, mul_comm, ZMod.natCast_self, r_zero]
      · rw [← r_zero]
        intro h
        have h' := r.inj h
        rw [ZMod.natCast_eq_zero_iff] at h'
        have := Nat.le_of_dvd (by omega) h'
        omega
  refine ⟨rule, ?_, two, hodd, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [rule n hn.1, Nat.odd_iff]
    omega
  · obtain ⟨e⟩ := (two 6 (by norm_num) (by norm_num)).2.2.2.2
    obtain ⟨f⟩ := d3
    exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _) f)⟩
  · exact (two 10 (by norm_num) (by norm_num)).2.2.2.2

/-! ### An abstract product decomposition of a finite abelian group splits -/

/-- x.grp.extensions.split-extensions.13.solution -/
theorem split13 (G : Type*) [CommGroup G] [Finite G] (N : Subgroup G) (e : G ≃* N × (G ⧸ N)) :
    ∃ K : Subgroup G, IsComplement' N K ∧ K.Normal ∧ Nonempty (N × K ≃* G) := by
  let proj : ((G ⧸ N) →* G) →* ((G ⧸ N) →* (G ⧸ N)) := MonoidHom.compHom (QuotientGroup.mk' N)
  have : Finite ((G ⧸ N) →* G) := Finite.of_injective (fun f : (G ⧸ N) →* G => (f : (G ⧸ N) → G)) DFunLike.coe_injective
  have : Finite ((G ⧸ N) →* (G ⧸ N)) :=
    Finite.of_injective (fun f : (G ⧸ N) →* (G ⧸ N) => (f : (G ⧸ N) → (G ⧸ N))) DFunLike.coe_injective
  have : Finite ((G ⧸ N) →* N) :=
    Finite.of_injective (fun f : (G ⧸ N) →* N => (f : (G ⧸ N) → N)) DFunLike.coe_injective
  have hker : Nat.card proj.ker = Nat.card ((G ⧸ N) →* N) := by
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun α => ⟨N.subtype.comp α, ?_⟩) ⟨?_, ?_⟩)
    · rw [MonoidHom.mem_ker]
      ext x
      exact (QuotientGroup.eq_one_iff _).2 (α x).2
    · intro α β h
      have h' : N.subtype.comp α = N.subtype.comp β := congrArg Subtype.val h
      refine MonoidHom.ext fun x => Subtype.ext ?_
      exact DFunLike.congr_fun h' x
    · rintro ⟨α, hα⟩
      have h : ∀ x, α x ∈ N := fun x => (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun hα x)
      exact ⟨α.codRestrict N h, Subtype.ext (MonoidHom.ext fun _ => rfl)⟩
  have hprod : Nat.card ((G ⧸ N) →* G) =
      Nat.card ((G ⧸ N) →* N) * Nat.card ((G ⧸ N) →* (G ⧸ N)) := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact
      { toFun := fun α => ((MonoidHom.fst _ _).comp (e.toMonoidHom.comp α),
          (MonoidHom.snd _ _).comp (e.toMonoidHom.comp α))
        invFun := fun p => e.symm.toMonoidHom.comp (p.1.prod p.2)
        left_inv := fun α => by
          ext x
          exact e.symm_apply_apply (α x)
        right_inv := fun p => by
          refine Prod.ext (MonoidHom.ext fun x => ?_) (MonoidHom.ext fun x => ?_)
          · exact congrArg Prod.fst (e.apply_symm_apply (p.1 x, p.2 x))
          · exact congrArg Prod.snd (e.apply_symm_apply (p.1 x, p.2 x)) }
  have hrange : Nat.card proj.range = Nat.card ((G ⧸ N) →* (G ⧸ N)) := by
    have h := proj.ker.card_mul_index
    rw [index_ker, hker, hprod] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  have htop : proj.range = ⊤ := eq_top_of_card_eq _ hrange
  obtain ⟨s, hs⟩ : MonoidHom.id (G ⧸ N) ∈ proj.range := htop ▸ mem_top _
  have hs' : ∀ q, (s q : G ⧸ N) = q := fun q => DFunLike.congr_fun hs q
  have hc : IsComplement' N s.range := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_def]
      rintro x hx ⟨q, rfl⟩
      have : q = 1 := by rw [← hs' q]; exact (QuotientGroup.eq_one_iff _).2 hx
      rw [this, map_one]
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine Set.mem_mul.2 ⟨x * (s x)⁻¹, ?_, s x, ⟨_, rfl⟩, inv_mul_cancel_right _ _⟩
      apply (QuotientGroup.eq_one_iff _).1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs', mul_inv_cancel]
  refine ⟨s.range, hc, inferInstance, ⟨MulEquiv.ofBijective
    (MonoidHom.coprod N.subtype s.range.subtype) ?_⟩⟩
  exact hc

/-! ### Transfer -/

open Subgroup.leftTransversals in
/-- The transfer into a subgroup of index two, from the transversal `{1, t}`. -/
lemma transfer_two {G A : Type*} [Group G] [CommGroup A] (H : Subgroup G) [H.FiniteIndex]
    (hH : H.index = 2) (ϕ : H →* A) (t : G) (ht : t ∉ H) (g : G) :
    (∀ (_ : g ∈ H) (h1 : g ∈ H) (h2 : t⁻¹ * g * t ∈ H),
      MonoidHom.transfer ϕ g = ϕ ⟨g, h1⟩ * ϕ ⟨t⁻¹ * g * t, h2⟩) ∧
    (g ∉ H → ∀ (h1 : g * t ∈ H) (h2 : t⁻¹ * g ∈ H),
      MonoidHom.transfer ϕ g = ϕ ⟨g * t, h1⟩ * ϕ ⟨t⁻¹ * g, h2⟩) := by
  classical
  have hne : (QuotientGroup.mk t : G ⧸ H) ≠ QuotientGroup.mk 1 := by
    intro h
    rw [QuotientGroup.eq, mul_one] at h
    exact ht (inv_mem_iff.1 h)
  let f : G ⧸ H → G := fun q => if q = QuotientGroup.mk 1 then 1 else t
  have hcard : Nat.card (G ⧸ H) = 2 := hH
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  have huniv : (Finset.univ : Finset (G ⧸ H)) = {QuotientGroup.mk 1, QuotientGroup.mk t} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne.symm, ← Nat.card_eq_fintype_card, hcard]
  have hf : ∀ q, (f q : G ⧸ H) = q := by
    intro q
    have hq := Finset.mem_univ q
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [f]
    · simp only [f, ite_eq_right hne]
  let T : H.LeftTransversal := ⟨Set.range f, isComplement_range_left hf⟩
  have hf1 : f (QuotientGroup.mk 1) = 1 := ite_eq_left rfl
  have hft : f (QuotientGroup.mk t) = t := ite_eq_right hne
  have key : ∀ (a b : G) (ha : a ∈ H) (hb : b ∈ H),
      g * f (g⁻¹ • (QuotientGroup.mk 1 : G ⧸ H)) = a →
      t⁻¹ * (g * f (g⁻¹ • (QuotientGroup.mk t : G ⧸ H))) = b →
      MonoidHom.transfer ϕ g = ϕ ⟨a, ha⟩ * ϕ ⟨b, hb⟩ := by
    intro a b ha hb h1 h2
    rw [MonoidHom.transfer_def ϕ T g]
    unfold Subgroup.leftTransversals.diff
    have hα : ∀ q, (T.2.leftQuotientEquiv q : G) = f q :=
      fun q => IsComplement.leftQuotientEquiv_apply hf q
    have hβ : ∀ q, ((g • T).2.leftQuotientEquiv q : G) = g * f (g⁻¹ • q) := by
      intro q
      rw [smul_apply_eq_smul_apply_inv_smul, hα]; rfl
    dsimp only
    have all : ∀ q : G ⧸ H, q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk t := by
      intro q
      have hq := Finset.mem_univ q
      rwa [huniv, Finset.mem_insert, Finset.mem_singleton] at hq
    refine Eq.trans (Finset.prod_eq_mul (M := A) (QuotientGroup.mk (s := H) 1) (QuotientGroup.mk (s := H) t) hne.symm
      (fun c _ hc => ((all c).elim hc.1 hc.2).elim)
      (fun h => (h (Finset.mem_univ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)) ?_
    refine congrArg₂ (· * ·) (congrArg ϕ (Subtype.ext ?_)) (congrArg ϕ (Subtype.ext ?_))
    · show (T.2.leftQuotientEquiv _ : G)⁻¹ * ((g • T).2.leftQuotientEquiv _ : G) = a
      rw [hα, hβ, hf1, inv_one, one_mul, ← h1]
    · show (T.2.leftQuotientEquiv _ : G)⁻¹ * ((g • T).2.leftQuotientEquiv _ : G) = b
      rw [hα, hβ, hft, ← h2]
  have act : ∀ x : G, g⁻¹ • (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk (g⁻¹ * x) :=
    fun _ => rfl
  have hn : H.Normal := normal_of_index_eq_two hH
  constructor
  · intro hg h1 h2
    have e1 : (QuotientGroup.mk (g⁻¹ * 1) : G ⧸ H) = QuotientGroup.mk 1 := by
      rw [QuotientGroup.eq]; simpa using hg
    have e2 : (QuotientGroup.mk (g⁻¹ * t) : G ⧸ H) = QuotientGroup.mk t := by
      rw [QuotientGroup.eq]
      have := hn.conj_mem g hg t⁻¹
      simpa [mul_inv_rev, mul_assoc] using this
    apply key
    · rw [act, e1, hf1, mul_one]
    · rw [act, e2, hft, mul_assoc]
  · intro hg h1 h2
    have e1 : (QuotientGroup.mk (g⁻¹ * 1) : G ⧸ H) = QuotientGroup.mk t := by
      rw [QuotientGroup.eq, mul_one, inv_inv]
      rw [mul_mem_iff_of_index_two hH]
      exact iff_of_false hg ht
    have e2 : (QuotientGroup.mk (g⁻¹ * t) : G ⧸ H) = QuotientGroup.mk 1 := by
      rw [QuotientGroup.eq, mul_one, mul_inv_rev, inv_inv]
      exact h2
    apply key
    · rw [act, e1, hft]
    · rw [act, e2, hf1, mul_one]

open QuaternionGroup in
/-- x.grp.extensions.transfer.01.solution -/
theorem transfer01 :
    let H : Subgroup (QuaternionGroup 2) := zpowers (a 1)
    (∀ x, x ∈ H ↔ ∃ k, x = a k) ∧ H.index = 2 ∧ commutator H = ⊥ ∧
    Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H) ∧
    ∃ (_ : H.FiniteIndex) (m : H), (m : QuaternionGroup 2) = a 2 ∧
      let V := MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H)
      (∀ k, V (a k) = 1) ∧ (∀ k, V (xa k) = Group.Abelianization.of m) ∧
      Group.Abelianization.of m ≠ 1 ∧
      (V.range : Set (Group.Abelianization H)) = {1, Group.Abelianization.of m} ∧
      V.ker = H ∧
      (∀ x, x ∈ center (QuaternionGroup 2) ↔ x = 1 ∨ x = a 2) ∧
      MonoidHom.transfer
        (Group.Abelianization.of : center (QuaternionGroup 2) →*
          Group.Abelianization (center (QuaternionGroup 2))) = 1 := by
  intro H
  have hH : ∀ x, x ∈ H ↔ ∃ k, x = a k := by
    intro x
    constructor
    · intro hx
      have hfin : IsOfFinOrder (a 1 : QuaternionGroup 2) := isOfFinOrder_of_finite _
      obtain ⟨j, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 hx
      exact ⟨_, a_one_pow j⟩
    · rintro ⟨k, rfl⟩
      have : ∀ k : ZMod (2 * 2), (a 1 : QuaternionGroup 2) ^ k.val = a k := by decide
      rw [← this k]
      exact pow_mem (mem_zpowers _) _
  have hcard : Nat.card H = 4 := by
    rw [Nat.card_zpowers, orderOf_a_one]
  have hQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hidx : H.index = 2 := by
    have := H.card_mul_index
    rw [hcard, hQ] at this
    omega
  have hcomm : ∀ x y : H, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := (hH x).1 hx
    obtain ⟨j, rfl⟩ := (hH y).1 hy
    apply Subtype.ext
    show a i * a j = a j * a i
    rw [a_mul_a, a_mul_a, add_comm]
  have hc : commutator H = ⊥ := by
    rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [mem_centralizer_iff]
    intro y _
    exact hcomm y x
  have hinj : Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, hc]
  have hfi : H.FiniteIndex := ⟨by omega⟩
  have hm : (a 2 : QuaternionGroup 2) ∈ H := (hH _).2 ⟨2, rfl⟩
  refine ⟨hH, hidx, hc, hinj, hfi, ⟨a 2, hm⟩, rfl, ?_⟩
  intro V
  have ht : (xa 0 : QuaternionGroup 2) ∉ H := by
    rw [hH]; rintro ⟨k, hk⟩; cases hk
  have mem : ∀ k, (a k : QuaternionGroup 2) ∈ H := fun k => (hH _).2 ⟨k, rfl⟩
  have va : ∀ k, V (a k) = 1 := by
    intro k
    have e : (xa 0 : QuaternionGroup 2)⁻¹ * a k * xa 0 = a (-k) := by
      revert k; decide
    have h2 : (xa 0 : QuaternionGroup 2)⁻¹ * a k * xa 0 ∈ H := e ▸ mem _
    rw [(transfer_two H hidx _ (xa 0) ht (a k)).1 (mem k) (mem k) h2, ← map_mul]
    rw [← map_one (Group.Abelianization.of : H →* Group.Abelianization H)]
    apply congrArg
    apply Subtype.ext
    show a k * ((xa 0)⁻¹ * a k * xa 0) = 1
    rw [e, a_mul_a, add_neg_cancel, a_zero]
  have vx : ∀ k, V (xa k) = Group.Abelianization.of ⟨a 2, hm⟩ := by
    intro k
    have hk : (xa k : QuaternionGroup 2) ∉ H := by
      rw [hH]; rintro ⟨j, hj⟩; cases hj
    have e1 : ∀ k : ZMod (2 * 2), (xa k : QuaternionGroup 2) * xa 0 = a (2 - k) := by decide
    have e2 : ∀ k : ZMod (2 * 2), (xa 0 : QuaternionGroup 2)⁻¹ * xa k = a k := by decide
    have h1 : (xa k : QuaternionGroup 2) * xa 0 ∈ H := e1 k ▸ mem _
    have h2 : (xa 0 : QuaternionGroup 2)⁻¹ * xa k ∈ H := e2 k ▸ mem _
    rw [(transfer_two H hidx _ (xa 0) ht (xa k)).2 hk h1 h2, ← map_mul]
    apply congrArg
    apply Subtype.ext
    show xa k * xa 0 * ((xa 0)⁻¹ * xa k) = a 2
    rw [e1, e2, a_mul_a, sub_add_cancel]
  have hm1 : Group.Abelianization.of (⟨a 2, hm⟩ : H) ≠ 1 := by
    intro h
    rw [← map_one (Group.Abelianization.of : H →* Group.Abelianization H)] at h
    have := congrArg Subtype.val (hinj h)
    exact absurd this (show (a 2 : QuaternionGroup 2) ≠ 1 by decide)
  have hcen : ∀ x, x ∈ center (QuaternionGroup 2) ↔ x = 1 ∨ x = a 2 := by
    intro x
    rw [mem_center_iff]
    revert x
    decide
  refine ⟨va, vx, hm1, ?_, ?_, hcen, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | a k => exact Or.inl (va k)
      | xa k => exact Or.inr (vx k)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨xa 0, vx 0⟩
  · ext x
    rw [MonoidHom.mem_ker, hH]
    cases x with
    | a k => exact iff_of_true (va k) ⟨k, rfl⟩
    | xa k =>
      refine iff_of_false (by rw [vx]; exact hm1) ?_
      rintro ⟨j, hj⟩; cases hj
  · have hzc : Nat.card (center (QuaternionGroup 2)) = 2 := by
      have hset : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, a 2} := by
        ext x; exact hcen x
      rw [← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq,
        Set.ncard_pair (by decide)]
    have hzi : (center (QuaternionGroup 2)).index = 4 := by
      have := (center (QuaternionGroup 2)).card_mul_index
      rw [hzc, hQ] at this
      omega
    ext g
    have key : ∀ (k : ℕ) (g₀ : QuaternionGroup 2), g₀⁻¹ * g ^ k * g₀ ∈ center (QuaternionGroup 2) →
        g₀⁻¹ * g ^ k * g₀ = g ^ k := by
      intro k g₀ h
      have h' := mem_center_iff.1 h g₀
      have : g ^ k * g₀ = g₀ * (g₀⁻¹ * g ^ k * g₀) := by group
      rw [h'] at this
      exact (mul_right_cancel this).symm
    rw [MonoidHom.transfer_eq_pow _ g key, MonoidHom.one_apply]
    rw [← map_one (Group.Abelianization.of : center (QuaternionGroup 2) →* _)]
    apply congrArg
    apply Subtype.ext
    show g ^ (center (QuaternionGroup 2)).index = 1
    rw [hzi]
    have h4 : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
    exact h4 g

/-- x.grp.extensions.transfer.02.solution -/
theorem transfer02 (G : Type*) [Group G] (g : G) (hgen : ∀ x, x ∈ zpowers g)
    (hord : orderOf g = 12) :
    let H : Subgroup G := zpowers (g ^ 3)
    Nat.card H = 4 ∧ H.index = 3 ∧
    Function.Bijective (Group.Abelianization.of : H →* Group.Abelianization H) ∧
    ∃ (_ : H.FiniteIndex) (mem : ∀ k : ℤ, g ^ (3 * k) ∈ H),
      let V := MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H)
      (∀ k : ℤ, V (g ^ k) = Group.Abelianization.of ⟨g ^ (3 * k), mem k⟩) ∧
      V.range = ⊤ ∧ V.ker = zpowers (g ^ 4) ∧
      (zpowers (g ^ 4) : Set G) = {1, g ^ 4, g ^ 8} := by
  intro H
  have hcomm : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hgen x)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 (hgen y)
    rw [← zpow_add, ← zpow_add, add_comm]
  have hG : Nat.card G = 12 := by
    rw [← hord, orderOf_eq_card_of_forall_mem_zpowers hgen]
  have hcard : Nat.card H = 4 := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (by norm_num) (by rw [hord]; norm_num), hord]
  have hidx : H.index = 3 := by
    have := H.card_mul_index
    rw [hcard, hG] at this
    omega
  have hfi : H.FiniteIndex := ⟨by omega⟩
  have hinj : Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H) := by
    have hc : commutator H = ⊥ := by
      rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      rw [mem_centralizer_iff]
      intro y _
      exact Subtype.ext (hcomm _ _)
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, hc]
  have hsurj : Function.Surjective (Group.Abelianization.of : H →* Group.Abelianization H) :=
    fun y => QuotientGroup.mk_surjective y
  have mem : ∀ k : ℤ, g ^ (3 * k) ∈ H := by
    intro k
    rw [show g ^ (3 * k) = (g ^ 3) ^ k by rw [zpow_mul, zpow_ofNat]]
    exact zpow_mem (mem_zpowers (g ^ 3)) k
  refine ⟨hcard, hidx, ⟨hinj, hsurj⟩, hfi, mem, ?_⟩
  intro V
  have hV : ∀ x : G, ∃ h : x ^ 3 ∈ H, V x = Group.Abelianization.of ⟨x ^ 3, h⟩ := by
    intro x
    have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * x ^ k * g₀ ∈ H → g₀⁻¹ * x ^ k * g₀ = x ^ k := by
      intro k g₀ _
      rw [mul_assoc, hcomm (x ^ k), inv_mul_cancel_left]
    have h3 : x ^ 3 ∈ H := hidx ▸ MonoidHom.transfer_eq_pow_aux x key
    refine ⟨h3, ?_⟩
    change MonoidHom.transfer _ x = _
    rw [MonoidHom.transfer_eq_pow _ x key]
    apply congrArg
    apply Subtype.ext
    show x ^ H.index = x ^ 3
    rw [hidx]
  have hk : ∀ k : ℤ, V (g ^ k) = Group.Abelianization.of ⟨g ^ (3 * k), mem k⟩ := by
    intro k
    obtain ⟨h, e⟩ := hV (g ^ k)
    rw [e]
    apply congrArg
    apply Subtype.ext
    show (g ^ k) ^ 3 = g ^ (3 * k)
    rw [mul_comm, zpow_mul, zpow_ofNat]
  have hker : V.ker = zpowers (g ^ 4) := by
    ext x
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hgen x)
    rw [MonoidHom.mem_ker, hk,
      ← map_one (Group.Abelianization.of : H →* Group.Abelianization H), hinj.eq_iff,
      Subtype.ext_iff]
    show g ^ (3 * k) = 1 ↔ g ^ k ∈ zpowers (g ^ 4)
    rw [← orderOf_dvd_iff_zpow_eq_one, hord]
    constructor
    · intro h
      obtain ⟨j, rfl⟩ : (4 : ℤ) ∣ k := by push_cast at h; omega
      rw [show g ^ (4 * j) = (g ^ 4) ^ j by rw [zpow_mul, zpow_ofNat]]
      exact zpow_mem (mem_zpowers (g ^ 4)) j
    · intro h
      obtain ⟨j, hj⟩ := mem_zpowers_iff.1 h
      have : g ^ (3 * k) = 1 := by
        rw [mul_comm, zpow_mul, ← hj, ← zpow_natCast g 4, ← zpow_mul, ← zpow_mul,
          ← orderOf_dvd_iff_zpow_eq_one, hord]
        exact ⟨j, by push_cast; ring⟩
      exact orderOf_dvd_iff_zpow_eq_one.2 this |> fun h => by rwa [hord] at h
  refine ⟨hk, ?_, hker, ?_⟩
  · rw [MonoidHom.range_eq_top]
    intro y
    obtain ⟨⟨h, hh⟩, rfl⟩ := hsurj y
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hh
    refine ⟨g ^ j, ?_⟩
    rw [hk]
    apply congrArg
    apply Subtype.ext
    show g ^ (3 * j) = h
    rw [← hj, zpow_mul, zpow_ofNat]
  · have h12 : g ^ 12 = 1 := hord ▸ pow_orderOf_eq_one g
    ext x
    constructor
    · intro hx
      have hfin : IsOfFinOrder (g ^ 4) :=
        (orderOf_pos_iff.1 (by omega : 0 < orderOf g)).pow
      obtain ⟨n, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 hx
      have h3 : (g ^ 4) ^ 3 = 1 := by rw [← pow_mul]; exact h12
      change (g ^ 4) ^ n ∈ ({1, g ^ 4, g ^ 8} : Set G)
      rw [pow_eq_pow_mod n h3]
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h]
      · exact Or.inl (pow_zero _)
      · exact Or.inr (Or.inl (pow_one _))
      · exact Or.inr (Or.inr (by rw [Set.mem_singleton_iff, ← pow_mul]))
    · rintro (rfl | rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
      · rw [show g ^ 8 = (g ^ 4) ^ 2 by rw [← pow_mul]]
        exact pow_mem (mem_zpowers _) _

open DihedralGroup

/-- The subgroup `{e, r², s, r² s}` of the dihedral group of order eight. -/
def K4 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ x y : DihedralGroup 4, (x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
        (y = r 0 ∨ y = r 2 ∨ y = sr 0 ∨ y = sr 2) →
        (x * y = r 0 ∨ x * y = r 2 ∨ x * y = sr 0 ∨ x * y = sr 2) := by decide
    exact fun {a b} hx hy => h a b hx hy
  inv_mem' := by
    have h : ∀ x : DihedralGroup 4, (x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
        (x⁻¹ = r 0 ∨ x⁻¹ = r 2 ∨ x⁻¹ = sr 0 ∨ x⁻¹ = sr 2) := by decide
    exact fun {a} hx => h a hx

instance : DecidablePred (· ∈ K4) := fun x =>
  inferInstanceAs (Decidable (x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2))

lemma perm_model : ∃ f : DihedralGroup 4 →* Equiv.Perm (Fin 4), Function.Injective f ∧
    f (r 1) = finRotate 4 ∧ f (sr 0) = Equiv.swap 1 3 ∧
    f (r 2) = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ f (sr 2) = Equiv.swap 0 2 ∧
    f (sr 3) = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    f (sr 1) = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  let c : Equiv.Perm (Fin 4) := finRotate 4
  let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let f : DihedralGroup 4 → Equiv.Perm (Fin 4) := fun x => match x with
    | .r i => c ^ (i : ZMod 4).val
    | .sr i => s * c ^ (i : ZMod 4).val
  have hm : ∀ x y, f (x * y) = f x * f y := by decide
  have hb : Function.Injective f := by decide
  refine ⟨MonoidHom.mk' f hm, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [MonoidHom.mk'_apply]; decide

/-- x.grp.extensions.transfer.03.solution -/
theorem transfer03 :
    (∃ f : DihedralGroup 4 →* Equiv.Perm (Fin 4), Function.Injective f ∧
      f (r 1) = finRotate 4 ∧ f (sr 0) = Equiv.swap 1 3 ∧
      f (r 2) = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ f (sr 2) = Equiv.swap 0 2 ∧
      f (sr 3) = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
      f (sr 1) = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    (r 1 * sr 0 = (sr 3 : DihedralGroup 4) ∧ r 1 ^ 3 * sr 0 = (sr 1 : DihedralGroup 4) ∧
      r 1 ^ 2 = (r 2 : DihedralGroup 4) ∧ r 1 ^ 2 * sr 0 = (sr 2 : DihedralGroup 4)) ∧
    (∀ x, x ∈ K4 ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) ∧
    Nat.card K4 = 4 ∧ (∀ x : K4, x ^ 2 = 1) ∧ K4.index = 2 ∧ commutator K4 = ⊥ ∧
    Function.Injective (Group.Abelianization.of : K4 →* Group.Abelianization K4) ∧
    ∃ (_ : K4.FiniteIndex) (m : K4), (m : DihedralGroup 4) = r 2 ∧
      let V := MonoidHom.transfer (Group.Abelianization.of : K4 →* Group.Abelianization K4)
      V (r 1) = Group.Abelianization.of m ∧ V (sr 0) = Group.Abelianization.of m ∧
      V (sr 3) = 1 ∧ Group.Abelianization.of m ≠ 1 ∧
      (V.range : Set (Group.Abelianization K4)) = {1, Group.Abelianization.of m} ∧
      (∀ x, x ∈ V.ker ↔ x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1) := by
  have hcard : Nat.card K4 = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hidx : K4.index = 2 := by
    have := K4.card_mul_index
    rw [hcard, DihedralGroup.nat_card] at this
    omega
  have hsq : ∀ x : K4, x ^ 2 = 1 := by
    have h : ∀ x : DihedralGroup 4, x ∈ K4 → x ^ 2 = 1 := by decide
    exact fun x => Subtype.ext (h x x.2)
  have hcomm : ∀ x y : K4, x * y = y * x := by
    have h : ∀ x y : DihedralGroup 4, x ∈ K4 → y ∈ K4 → x * y = y * x := by decide
    exact fun x y => Subtype.ext (h x y x.2 y.2)
  have hc : commutator K4 = ⊥ := by
    rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [mem_centralizer_iff]
    intro y _
    exact hcomm y x
  have hinj : Function.Injective (Group.Abelianization.of : K4 →* Group.Abelianization K4) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, hc]
  have hfi : K4.FiniteIndex := ⟨by omega⟩
  have hm : (r 2 : DihedralGroup 4) ∈ K4 := by decide
  refine ⟨perm_model, by decide, fun x => Iff.rfl, hcard, hsq, hidx, hc, hinj, hfi,
    ⟨r 2, hm⟩, rfl, ?_⟩
  intro V
  have ht : (r 1 : DihedralGroup 4) ∉ K4 := by decide
  have vin : ∀ g : DihedralGroup 4, g ∈ K4 → ∀ h : g * ((r 1)⁻¹ * g * r 1) ∈ K4,
      V g = Group.Abelianization.of ⟨_, h⟩ := by
    intro g hg h
    have h2 : ∀ g : DihedralGroup 4, g ∈ K4 → (r 1)⁻¹ * g * r 1 ∈ K4 := by decide
    rw [(transfer_two K4 hidx _ (r 1) ht g).1 hg hg (h2 g hg), ← map_mul]
    rfl
  have vout : ∀ g : DihedralGroup 4, g ∉ K4 → ∀ h : g * r 1 * ((r 1)⁻¹ * g) ∈ K4,
      V g = Group.Abelianization.of ⟨_, h⟩ := by
    intro g hg h
    have h1 : ∀ g : DihedralGroup 4, g ∉ K4 → g * r 1 ∈ K4 := by decide
    have h2 : ∀ g : DihedralGroup 4, g ∉ K4 → (r 1)⁻¹ * g ∈ K4 := by decide
    rw [(transfer_two K4 hidx _ (r 1) ht g).2 hg (h1 g hg) (h2 g hg), ← map_mul]
    rfl
  have vr : V (r 1) = Group.Abelianization.of ⟨r 2, hm⟩ := by
    rw [vout (r 1) ht (by decide)]
    exact congrArg _ (Subtype.ext (show r 1 * r 1 * ((r 1)⁻¹ * r 1) = (r 2 : DihedralGroup 4)
      by decide))
  have vs : V (sr 0) = Group.Abelianization.of ⟨r 2, hm⟩ := by
    rw [vin (sr 0) (by decide) (by decide)]
    exact congrArg _ (Subtype.ext
      (show sr 0 * ((r 1)⁻¹ * sr 0 * r 1) = (r 2 : DihedralGroup 4) by decide))
  have hm2 : Group.Abelianization.of (⟨r 2, hm⟩ : K4) * Group.Abelianization.of ⟨r 2, hm⟩ = 1 := by
    rw [← map_mul, ← pow_two, hsq, map_one]
  have vrs : V (sr 3) = 1 := by
    rw [show (sr 3 : DihedralGroup 4) = r 1 * sr 0 by decide, map_mul, vr, vs, hm2]
  have hm1 : Group.Abelianization.of (⟨r 2, hm⟩ : K4) ≠ 1 := by
    intro h
    rw [← map_one (Group.Abelianization.of : K4 →* Group.Abelianization K4)] at h
    have := congrArg Subtype.val (hinj h)
    exact absurd this (show (r 2 : DihedralGroup 4) ≠ 1 by decide)
  have vr2 : V (r 2) = 1 := by
    rw [show (r 2 : DihedralGroup 4) = r 1 * r 1 by decide, map_mul, vr, hm2]
  have all : ∀ x : DihedralGroup 4,
      (V x = 1 ∧ (x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1)) ∨
      (V x = Group.Abelianization.of ⟨r 2, hm⟩ ∧ ¬(x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1)) := by
    have v1 : V (sr 1) = 1 := by
      rw [show (sr 1 : DihedralGroup 4) = sr 3 * r 2 by decide, map_mul, vrs, vr2, one_mul]
    have gen : ∀ x : DihedralGroup 4, (x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1) ∨
        x = r 1 ∨ x = r 1 * r 2 ∨ x = sr 0 ∨ x = sr 0 * r 2 := by decide
    have no : ∀ x : DihedralGroup 4, x = r 1 ∨ x = r 1 * r 2 ∨ x = sr 0 ∨ x = sr 0 * r 2 →
        ¬(x = 1 ∨ x = r 2 ∨ x = sr 3 ∨ x = sr 1) := by decide
    intro x
    rcases gen x with h | h
    · left
      refine ⟨?_, h⟩
      rcases h with rfl | rfl | rfl | rfl
      exacts [map_one V, vr2, vrs, v1]
    · right
      refine ⟨?_, no x h⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact vr
      · rw [map_mul, vr, vr2, mul_one]
      · exact vs
      · rw [map_mul, vs, vr2, mul_one]
  refine ⟨vr, vs, vrs, hm1, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      rcases all x with h | h
      exacts [Or.inl h.1, Or.inr h.1]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨_, vr⟩
  · intro x
    rw [MonoidHom.mem_ker]
    rcases all x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false (by rw [h1]; exact hm1) h2

end Arche.Lessons.Sol.L5.B22
