import Mathlib
import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Arche.Lessons.CertFour.PermSmall.A4NoSix

/-!
Certificates for worked solutions of the exercises on the transfer, and for two witnesses of false
claims about Sylow theory.
-/

namespace Arche.Lessons.Sol.L5.B24

open Subgroup Equiv
open scoped commutatorElement Pointwise

universe u v

/-! ### The transfer by a section of the cosets -/

section Formula

variable {G : Type u} [Group G] {H : Subgroup G} {A : Type v} [CommGroup A] (φ : H →* A)

lemma section_mem (s : G ⧸ H → G) (hs : ∀ q, (s q : G ⧸ H) = q) (g : G) (q : G ⧸ H) :
    (s q)⁻¹ * (g * s (g⁻¹ • q)) ∈ H := by
  rw [← QuotientGroup.eq, hs]
  change q = g • (s (g⁻¹ • q) : G ⧸ H)
  rw [hs, smul_inv_smul]

lemma transfer_section [H.FiniteIndex] [Fintype (G ⧸ H)] (s : G ⧸ H → G)
    (hs : ∀ q, (s q : G ⧸ H) = q) (g : G) :
    MonoidHom.transfer φ g = ∏ q, φ ⟨(s q)⁻¹ * (g * s (g⁻¹ • q)), section_mem s hs g q⟩ := by
  let T : H.LeftTransversal := ⟨Set.range s, isComplement_range_left hs⟩
  rw [MonoidHom.transfer_def φ T g]
  unfold Subgroup.leftTransversals.diff
  refine Finset.prod_congr (by congr 1; exact Subsingleton.elim _ _) fun q _ => ?_
  have h1 : ∀ r, (T.2.leftQuotientEquiv r : G) = s r := fun r =>
    IsComplement.leftQuotientEquiv_apply hs r
  congr 1
  apply Subtype.ext
  change (T.2.leftQuotientEquiv q : G)⁻¹ * ((g • T).2.leftQuotientEquiv q : G) = _
  rw [smul_apply_eq_smul_apply_inv_smul, h1, h1, smul_eq_mul]

end Formula

/-! ### Exercise 13: transitivity of the transfer -/

theorem transfer_tower {G : Type u} [Group G] {K H : Subgroup G} {A : Type v} [CommGroup A]
    (hKH : K ≤ H) [H.FiniteIndex] [(K.subgroupOf H).FiniteIndex] [K.FiniteIndex] (φ : K →* A)
    (ψ : K.subgroupOf H →* A) (hψ : ∀ x : K.subgroupOf H, ψ x = φ ⟨x.1.1, x.2⟩)
    (W : Group.Abelianization H →* A)
    (hW : ∀ h : H, W (Group.Abelianization.of h) = MonoidHom.transfer ψ h) (g : G) :
    MonoidHom.transfer φ g =
      W (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H) g) := by
  classical
  have : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  have : Fintype (H ⧸ K.subgroupOf H) := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  have : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
  let a : G ⧸ H → G := fun q => q.out
  let b : H ⧸ K.subgroupOf H → H := fun q => q.out
  have ha : ∀ q, (a q : G ⧸ H) = q := fun q => q.out_eq'
  have hb : ∀ q, (b q : H ⧸ K.subgroupOf H) = q := fun q => q.out_eq'
  let s : (G ⧸ H) × (H ⧸ K.subgroupOf H) → G := fun p => a p.1 * (b p.2 : G)
  let e : (G ⧸ H) × (H ⧸ K.subgroupOf H) → G ⧸ K := fun p => (s p : G ⧸ K)
  have inj : Function.Injective e := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' : (s (x, y))⁻¹ * s (x', y') ∈ K := QuotientGroup.eq.mp h
    have hx : x = x' := by
      rw [← ha x, ← ha x', QuotientGroup.eq]
      have h2 := H.mul_mem (H.mul_mem (b y).2 (hKH h')) (H.inv_mem (b y').2)
      have e1 : (b y : G) * ((s (x, y))⁻¹ * s (x', y')) * (b y' : G)⁻¹ = (a x)⁻¹ * a x' := by
        simp only [s]; group
      rwa [e1] at h2
    subst hx
    have hy : y = y' := by
      rw [← hb y, ← hb y', QuotientGroup.eq, mem_subgroupOf]
      have e1 : (s (x, y))⁻¹ * s (x, y') = (((b y)⁻¹ * b y' : H) : G) := by
        simp only [s, Subgroup.coe_mul, Subgroup.coe_inv]; group
      rwa [e1] at h'
    rw [hy]
  have surj : Function.Surjective e := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      have hx : (a (x : G ⧸ H))⁻¹ * x ∈ H := QuotientGroup.eq.mp (ha _)
      let h : H := ⟨_, hx⟩
      refine ⟨((x : G ⧸ H), (h : H ⧸ K.subgroupOf H)), ?_⟩
      have hk : (b (h : H ⧸ K.subgroupOf H))⁻¹ * h ∈ K.subgroupOf H := QuotientGroup.eq.mp (hb _)
      rw [mem_subgroupOf] at hk
      refine QuotientGroup.eq.mpr ?_
      have e1 : (s ((x : G ⧸ H), (h : H ⧸ K.subgroupOf H)))⁻¹ * x
          = (((b (h : H ⧸ K.subgroupOf H))⁻¹ * h : H) : G) := by
        simp only [s, h, Subgroup.coe_mul, Subgroup.coe_inv]; group
      rwa [e1]
  let E := Equiv.ofBijective e ⟨inj, surj⟩
  let σ : G ⧸ K → G := fun q => s (E.symm q)
  have hσ : ∀ q, (σ q : G ⧸ K) = q := fun q => E.apply_symm_apply q
  have hE : ∀ p, σ (E p) = s p := fun p => by simp only [σ, E.symm_apply_apply]
  let c : G ⧸ H → H := fun x => ⟨(a x)⁻¹ * (g * a (g⁻¹ • x)), section_mem a ha g x⟩
  have key : ∀ x y, g⁻¹ • E (x, y) = E (g⁻¹ • x, (c x)⁻¹ • y) := by
    intro x y
    rw [inv_smul_eq_iff]
    have hm := section_mem b hb (c x) y
    rw [mem_subgroupOf] at hm
    change (s (x, y) : G ⧸ K) = g • (s (g⁻¹ • x, (c x)⁻¹ • y) : G ⧸ K)
    change _ = ((g * s (g⁻¹ • x, (c x)⁻¹ • y) : G) : G ⧸ K)
    rw [QuotientGroup.eq]
    have e1 : (s (x, y))⁻¹ * (g * s (g⁻¹ • x, (c x)⁻¹ • y))
        = (((b y)⁻¹ * (c x * b ((c x)⁻¹ • y)) : H) : G) := by
      simp only [s, c, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rwa [e1]
  rw [transfer_section φ σ hσ, transfer_section _ a ha, map_prod, ← E.prod_comp,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  change _ = W (Group.Abelianization.of (c x))
  rw [hW, transfer_section ψ b hb]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [hψ]
  congr 1
  apply Subtype.ext
  change (σ (E (x, y)))⁻¹ * (g * σ (g⁻¹ • E (x, y))) = _
  rw [key, hE, hE]
  simp only [s, c, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- Atom: `x.grp.extensions.transfer.13.solution`. -/
theorem transferTower {G : Type u} [Group G] (K H : Subgroup G) (hKH : K ≤ H) [H.FiniteIndex]
    [(K.subgroupOf H).FiniteIndex] :
    ∃ (_ : K.FiniteIndex) (Vbar : Group.Abelianization H →* Group.Abelianization K),
      (∀ h : H, Vbar (Group.Abelianization.of h) =
        MonoidHom.transfer ((Group.Abelianization.of : K →* Group.Abelianization K).comp
          (subgroupOfEquivOfLe hKH).toMonoidHom) h) ∧
      MonoidHom.transfer (Group.Abelianization.of : K →* Group.Abelianization K) =
        Vbar.comp (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H)) := by
  have hK : K.FiniteIndex := ⟨by
    rw [← relIndex_mul_index hKH]
    exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero⟩
  refine ⟨hK, Group.Abelianization.lift (MonoidHom.transfer
    ((Group.Abelianization.of : K →* Group.Abelianization K).comp (subgroupOfEquivOfLe hKH).toMonoidHom)),
    fun h => Group.Abelianization.lift_apply_of _ h, ?_⟩
  ext g
  exact transfer_tower hKH _ _ (fun x => rfl) _ (fun h => Group.Abelianization.lift_apply_of _ h) g

/-! ### Exercise 12: Gauss's lemma -/

/-- Atom: `x.grp.extensions.transfer.12.solution`. -/
theorem gaussLemma (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    [(zpowers (-1 : (ZMod p)ˣ)).FiniteIndex] :
    let H : Subgroup (ZMod p)ˣ := zpowers (-1)
    let V : (ZMod p)ˣ →* H := MonoidHom.transfer (MonoidHom.id H)
    let n := (p - 1) / 2
    let μ : (ZMod p)ˣ → ℕ := fun g =>
      ((Finset.Icc 1 n).filter fun i : ℕ => n < ((g : ZMod p) * (i : ZMod p)).val).card
    (∀ g, (V g : (ZMod p)ˣ) = (-1) ^ μ g) ∧ (∀ g, (V g : (ZMod p)ˣ) = g ^ n) ∧
      (∀ g : (ZMod p)ˣ, IsSquare (g : ZMod p) ↔ Even (μ g)) := by
  intro H V n μ
  have pp : p.Prime := Fact.out
  have h3 : 2 < p := lt_of_le_of_ne pp.two_le (Ne.symm hp)
  have hodd : p % 2 = 1 := pp.eq_two_or_odd.resolve_left hp
  have hn : p / 2 = n := by simp only [n]; omega
  have : Fact (2 < p) := ⟨h3⟩
  have neg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
    simp only [Units.val_neg, Units.val_one] at this
    exact ZMod.neg_one_ne_one this
  have cardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime (by simp) neg_ne
  have hidx : H.index = n := by
    have h := H.card_mul_index
    rw [cardH, Nat.card_eq_fintype_card, ZMod.card_units p] at h
    simp only [n]; omega
  have hb : ∀ g, (V g : (ZMod p)ˣ) = g ^ n := by
    intro g
    have h := MonoidHom.transfer_eq_pow (H := H) (MonoidHom.id H) g
      (fun k g₀ _ => by rw [mul_comm g₀⁻¹, inv_mul_cancel_right])
    have h' := congrArg (fun x : H => (x : (ZMod p)ˣ)) h
    rw [← hidx]
    exact h'
  have gauss : ∀ g : (ZMod p)ˣ, (g : ZMod p) ^ n = (-1) ^ μ g := by
    intro g
    have hg : (((g : ZMod p).val : ℤ) : ZMod p) = (g : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h0 : (((g : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by rw [hg]; exact g.ne_zero
    have h1 := ZMod.gauss_lemma (p := p) (a := ((g : ZMod p).val : ℤ)) hp h0
    have h2 := legendreSym.eq_pow p ((g : ZMod p).val : ℤ)
    rw [h1, hg, hn] at h2
    rw [← h2]
    push_cast
    congr 1
  have ha : ∀ g, (V g : (ZMod p)ˣ) = (-1) ^ μ g := by
    intro g
    rw [hb]
    apply Units.ext
    simpa using gauss g
  refine ⟨ha, hb, fun g => ?_⟩
  rw [ZMod.euler_criterion p g.ne_zero, hn, gauss g, neg_one_pow_eq_one_iff_even
    ZMod.neg_one_ne_one]

/-- Atom: `x.grp.extensions.transfer.12.solution`, the case `p = 7`, `g = 2` and `g = 3`. -/
theorem gaussSeven :
    ((Finset.Icc 1 3).filter fun i : ℕ => 3 < ((2 : ZMod 7) * (i : ZMod 7)).val).card = 2 ∧
    ((Finset.Icc 1 3).filter fun i : ℕ => 3 < ((3 : ZMod 7) * (i : ZMod 7)).val).card = 1 ∧
    (3 : ZMod 7) ^ 2 = 2 ∧ IsSquare (2 : ZMod 7) ∧ ¬ IsSquare (3 : ZMod 7) := by
  refine ⟨by decide, by decide, by decide, ⟨3, by decide⟩, ?_⟩
  rintro ⟨x, hx⟩
  revert hx
  revert x
  decide

/-- Atom: `x.grp.extensions.transfer.12.solution`, all parts together. -/
theorem quadraticCharacter :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ [(zpowers (-1 : (ZMod p)ˣ)).FiniteIndex],
      let H : Subgroup (ZMod p)ˣ := zpowers (-1)
      let V : (ZMod p)ˣ →* H := MonoidHom.transfer (MonoidHom.id H)
      let n := (p - 1) / 2
      let μ : (ZMod p)ˣ → ℕ := fun g =>
        ((Finset.Icc 1 n).filter fun i : ℕ => n < ((g : ZMod p) * (i : ZMod p)).val).card
      (∀ g, (V g : (ZMod p)ˣ) = (-1) ^ μ g) ∧ (∀ g, (V g : (ZMod p)ˣ) = g ^ n) ∧
        (∀ g : (ZMod p)ˣ, IsSquare (g : ZMod p) ↔ Even (μ g))) ∧
    (((Finset.Icc 1 3).filter fun i : ℕ => 3 < ((2 : ZMod 7) * (i : ZMod 7)).val).card = 2 ∧
      ((Finset.Icc 1 3).filter fun i : ℕ => 3 < ((3 : ZMod 7) * (i : ZMod 7)).val).card = 1 ∧
      (3 : ZMod 7) ^ 2 = 2 ∧ IsSquare (2 : ZMod 7) ∧ ¬ IsSquare (3 : ZMod 7)) :=
  ⟨fun p _ hp _ => gaussLemma p hp, gaussSeven⟩

/-! ### Exercise 14: a central Sylow subgroup is a direct factor -/

/-- Atom: `x.grp.extensions.transfer.14.solution`. -/
theorem centralSylow {G : Type u} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (hP : (P : Subgroup G) ≤ center G) :
    ∃ K : Subgroup G, K.Normal ∧ (P : Subgroup G).Normal ∧ (P : Subgroup G) ⊓ K = ⊥ ∧
      (P : Subgroup G) ⊔ K = ⊤ ∧
      ∃ e : ↥(P : Subgroup G) × K ≃* G, ∀ x, e x = (x.1 : G) * (x.2 : G) := by
  have hN : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    intro g _
    rw [mem_centralizer_iff]
    intro x hx
    exact (mem_center_iff.mp (hP hx) g).symm
  have hc := MonoidHom.ker_transferSylow_isComplement' P hN
  have hc' : IsComplement' (P : Subgroup G) (MonoidHom.transferSylow P hN).ker := hc.symm
  refine ⟨(MonoidHom.transferSylow P hN).ker, inferInstance, ?_, hc'.disjoint.eq_bot,
    hc'.sup_eq_top, ?_⟩
  · refine ⟨fun x hx g => ?_⟩
    rw [mem_center_iff.mp (hP hx) g, mul_inv_cancel_right]
    exact hx
  · let f : ↥(P : Subgroup G) × (MonoidHom.transferSylow P hN).ker →* G :=
      { toFun := fun x => (x.1 : G) * (x.2 : G)
        map_one' := by simp
        map_mul' := fun x y => by
          have h := mem_center_iff.mp (hP y.1.2) (x.2 : G)
          simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
          rw [mul_assoc, mul_assoc, ← mul_assoc (y.1 : G), ← h, mul_assoc] }
    exact ⟨MulEquiv.ofBijective f hc', fun x => rfl⟩

/-- Atom: `x.grp.extensions.transfer.14.solution`, the example `S₃ × C₅`. -/
theorem centralSylowExample :
    ∃ (P : Sylow 5 (Perm (Fin 3) × Multiplicative (ZMod 5)))
      (hN : normalizer (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5))) ≤ centralizer
        (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5)))),
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5)))
        = (⊥ : Subgroup (Perm (Fin 3))).prod ⊤ ∧
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5))) ≤ center _ ∧
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5))).index = 6 ∧
      (∀ g, (MonoidHom.transferSylow P hN g : Perm (Fin 3) × Multiplicative (ZMod 5)) = g ^ 6) ∧
      (MonoidHom.transferSylow P hN).ker = (⊤ : Subgroup (Perm (Fin 3))).prod ⊥ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set Q : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5)) :=
    (⊥ : Subgroup (Perm (Fin 3))).prod ⊤ with hQ
  have card5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have cardQ : Nat.card Q = 5 := by
    rw [hQ, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot,
      Subgroup.card_top, card5]
  have idx : Q.index = 6 := by
    rw [hQ, index_prod, index_bot, index_top, mul_one, Nat.card_perm, Nat.card_fin]
    rfl
  have cent : Q ≤ center _ := by
    rintro ⟨a, b⟩ h
    have ha : a = 1 := (Subgroup.mem_prod.mp h).1
    subst ha
    rw [mem_center_iff]
    intro g
    exact Prod.ext (by simp) (mul_comm _ _)
  have hp : IsPGroup 5 Q := IsPGroup.of_card (n := 1) (by rw [cardQ, pow_one])
  set P : Sylow 5 (Perm (Fin 3) × Multiplicative (ZMod 5)) :=
    hp.toSylow (by rw [idx]; decide) with hPdef
  have hPQ : (P : Subgroup _) = Q := rfl
  have hN : normalizer (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5))) ≤ centralizer
      (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5))) := by
    intro g _
    rw [mem_centralizer_iff]
    intro x hx
    exact (mem_center_iff.mp (cent hx) g).symm
  have pw : ∀ g, (MonoidHom.transferSylow P hN g : Perm (Fin 3) × Multiplicative (ZMod 5))
      = g ^ 6 := by
    intro g
    have : IsMulCommutative (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5))) :=
      ⟨⟨fun a b => Subtype.ext (hN (le_normalizer b.property) a a.property)⟩⟩
    have key : ∀ (k : ℕ) (g₀ : Perm (Fin 3) × Multiplicative (ZMod 5)),
        g₀⁻¹ * g ^ k * g₀ ∈ (P : Subgroup _) → g₀⁻¹ * g ^ k * g₀ = g ^ k := by
      intro k g₀ h
      have h1 := mem_center_iff.mp (cent h) g₀
      have h2 : g ^ k * g₀ = g₀⁻¹ * g ^ k * g₀ * g₀ := by
        rw [← h1, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      exact (mul_right_cancel h2).symm
    open scoped IsMulCommutative in
    have h := MonoidHom.transfer_eq_pow (H := (P : Subgroup _)) (MonoidHom.id _) g key
    have h' := congrArg Subtype.val h
    rw [← idx]
    exact h'
  refine ⟨P, hN, hPQ, hPQ ▸ cent, hPQ ▸ idx, pw, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, pw, Subgroup.mem_prod, mem_bot]
  have h1 : g.1 ^ 6 = 1 := by
    have := pow_card_eq_one' (G := Perm (Fin 3)) (x := g.1)
    rwa [Nat.card_perm, Nat.card_fin] at this
  have h2 : g.2 ^ 6 = g.2 := by
    have := pow_card_eq_one' (G := Multiplicative (ZMod 5)) (x := g.2)
    rw [card5] at this
    rw [pow_succ, this, one_mul]
  rw [Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, h1, h2]
  simp

/-- Atom: `x.grp.extensions.transfer.14.solution`, the statement and the example together. -/
theorem centralSylowWithExample :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (P : Subgroup G) ≤ center G → ∃ K : Subgroup G, K.Normal ∧ (P : Subgroup G).Normal ∧
        (P : Subgroup G) ⊓ K = ⊥ ∧ (P : Subgroup G) ⊔ K = ⊤ ∧
        ∃ e : ↥(P : Subgroup G) × K ≃* G, ∀ x, e x = (x.1 : G) * (x.2 : G)) ∧
    (∃ (P : Sylow 5 (Perm (Fin 3) × Multiplicative (ZMod 5)))
      (hN : normalizer (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5))) ≤ centralizer
        (P : Set (Perm (Fin 3) × Multiplicative (ZMod 5)))),
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5)))
        = (⊥ : Subgroup (Perm (Fin 3))).prod ⊤ ∧
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5))) ≤ center _ ∧
      (P : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5))).index = 6 ∧
      (∀ g, (MonoidHom.transferSylow P hN g : Perm (Fin 3) × Multiplicative (ZMod 5)) = g ^ 6) ∧
      (MonoidHom.transferSylow P hN).ker = (⊤ : Subgroup (Perm (Fin 3))).prod ⊥) :=
  ⟨fun _ _ _ p _ P h => centralSylow p P h, centralSylowExample⟩

/-! ### Exercises 15 and 17: cyclic Sylow 2-subgroups -/

theorem cyclicTwoSylow {G : Type u} [Group G] [Finite G] (P : Sylow 2 G)
    (hc : IsCyclic (P : Subgroup G)) (hnt : Nontrivial (P : Subgroup G)) :
    (∃ K : Subgroup G, K.Normal ∧ K.index = 2) ∧
    (∃ (a : ℕ) (N : Subgroup G), Nat.card (P : Subgroup G) = 2 ^ a ∧ 0 < a ∧ N.Normal ∧
      N.index = 2 ^ a ∧ Odd (Nat.card N) ∧ ∀ g : G, g ∈ N ↔ Odd (orderOf g)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, pow_zero] at ha
      have := Finite.one_lt_card (α := (P : Subgroup G))
      omega
    · exact h
  have h2P : 2 ∣ Nat.card (P : Subgroup G) := ha ▸ dvd_pow_self 2 ha0.ne'
  have h2G : 2 ∣ Nat.card G := h2P.trans (card_subgroup_dvd_card _)
  have hmin : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr h2G
  have hN := hc.normalizer_le_centralizer hmin
  have hcomp := IsCyclic.isComplement' hmin hc
  set f := MonoidHom.transferSylow P (hc.normalizer_le_centralizer hmin) with hf
  have hidx : f.ker.index = 2 ^ a := by
    rw [hcomp.symm.index_eq_card, ha]
  have hodd : Odd (Nat.card f.ker) := by
    rw [← hcomp.index_eq_card, Nat.odd_iff]
    have := P.not_dvd_index
    omega
  have helem : ∀ g : G, g ∈ f.ker ↔ Odd (orderOf g) := by
    intro g
    constructor
    · intro hg
      refine hodd.of_dvd_nat ?_
      have := orderOf_dvd_natCard (⟨g, hg⟩ : f.ker)
      rwa [Subgroup.orderOf_mk] at this
    · intro hg
      rw [MonoidHom.mem_ker]
      have h1 : orderOf (f g) ∣ orderOf g := orderOf_map_dvd f g
      have h2 : orderOf (f g) ∣ 2 ^ a := ha ▸ orderOf_dvd_natCard (f g)
      have h3 : Nat.Coprime (orderOf g) (2 ^ a) := Nat.Coprime.pow_right _ hg.coprime_two_right
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h3 h1 h2)
  refine ⟨?_, a, f.ker, ha, ha0, inferInstance, hidx, hodd, helem⟩
  -- a subgroup of index 2 contains the kernel
  have hq : Nat.card (G ⧸ f.ker) = 2 ^ a := hidx
  have hdvd : 2 ^ (a - 1) ∣ Nat.card (G ⧸ f.ker) := hq ▸ pow_dvd_pow 2 (Nat.sub_le a 1)
  obtain ⟨L, hL⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  have hLi : L.index = 2 := by
    have h := L.card_mul_index
    rw [hL, hq] at h
    have e : 2 ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel ha0]
    rw [e] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) h
  have hi : (L.comap (QuotientGroup.mk' f.ker)).index = 2 := by
    rw [index_comap_of_surjective L (QuotientGroup.mk'_surjective _), hLi]
  exact ⟨_, normal_of_index_eq_two hi, hi⟩

/-- Atom: `x.grp.extensions.transfer.17.solution`. -/
theorem cyclicSylowTwoIndexTwo {G : Type u} [Group G] [Finite G]
    (h : ∀ P : Sylow 2 G, IsCyclic (P : Subgroup G) ∧ Nontrivial (P : Subgroup G)) :
    (∃ K : Subgroup G, K.Normal ∧ K.index = 2) ∧
    ∀ P : Sylow 2 G, ∃ (a : ℕ) (N : Subgroup G), Nat.card (P : Subgroup G) = 2 ^ a ∧ 0 < a ∧
      N.Normal ∧ N.index = 2 ^ a ∧ Odd (Nat.card N) ∧ ∀ g : G, g ∈ N ↔ Odd (orderOf g) := by
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  exact ⟨(cyclicTwoSylow P (h P).1 (h P).2).1, fun Q => (cyclicTwoSylow Q (h Q).1 (h Q).2).2⟩

/-- Atom: `x.grp.extensions.transfer.15.solution`. -/
theorem orderTwiceOdd {G : Type u} [Group G] [Finite G] (m : ℕ) (hm : Odd m)
    (hG : Nat.card G = 2 * m) : ∃ K : Subgroup G, K.Normal ∧ K.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP : Nat.card (P : Subgroup G) = 2 := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul two_ne_zero hm.pos.ne']
    have h0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      rw [Nat.odd_iff] at hm; omega)
    rw [add_apply, h0, Nat.Prime.factorization_self Nat.prime_two]
    rfl
  have hc : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
  have hnt : Nontrivial (P : Subgroup G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact (cyclicTwoSylow P hc hnt).1

/-! ### Exercise 16: the transfer into a point stabiliser -/

lemma transfer_of_restriction {G : Type u} [Group G] {H : Subgroup G} [H.FiniteIndex]
    {A : Type v} [CommGroup A] (χ : G →* A) (g : G) :
    MonoidHom.transfer (χ.comp H.subtype) g = χ g ^ H.index := by
  have : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  have hs : ∀ q : G ⧸ H, (q.out : G ⧸ H) = q := fun q => q.out_eq'
  rw [transfer_section _ (fun q : G ⧸ H => q.out) hs]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_inv_distrib]
  have e : ∏ q : G ⧸ H, χ ((g⁻¹ • q : G ⧸ H).out) = ∏ q : G ⧸ H, χ (q.out) :=
    Equiv.prod_comp (MulAction.toPerm g⁻¹) (fun q : G ⧸ H => χ (q.out))
  rw [e, mul_left_comm, inv_mul_cancel, mul_one, index_eq_card, Nat.card_eq_fintype_card,
    Finset.card_univ]

/-- Atom: `x.grp.extensions.transfer.16.solution`. The homomorphism `χ` reads `H/H'` as `{1, -1}`
by the sign. -/
theorem pointStabiliserTransfer (n : ℕ) (_hn : 3 ≤ n) (pt : Fin n)
    [(MulAction.stabilizer (Perm (Fin n)) pt).FiniteIndex] :
    let H : Subgroup (Perm (Fin n)) := MulAction.stabilizer (Perm (Fin n)) pt
    let χ : Group.Abelianization H →* ℤˣ := Group.Abelianization.lift (Perm.sign.comp H.subtype)
    let V : Perm (Fin n) →* ℤˣ :=
      χ.comp (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H))
    (∀ g, V g = Perm.sign g ^ n) ∧
    (∀ a b : Fin n, a ≠ b → V (swap a b) = (-1) ^ n) ∧
    (Odd n → ∀ g, V g = Perm.sign g) ∧ (Even n → ∀ g, V g = 1) := by
  intro H χ V
  have hidx : H.index = n := by
    change (MulAction.stabilizer (Perm (Fin n)) pt).index = n
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
  have main : ∀ g, V g = Perm.sign g ^ n := by
    intro g
    have nat : V g = MonoidHom.transfer (Perm.sign.comp H.subtype) g := by
      have : Fintype (Perm (Fin n) ⧸ H) := H.fintypeQuotientOfFiniteIndex
      have hs : ∀ q : Perm (Fin n) ⧸ H, (q.out : Perm (Fin n) ⧸ H) = q := fun q => q.out_eq'
      change χ (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H) g) = _
      rw [transfer_section _ (fun q : Perm (Fin n) ⧸ H => q.out) hs,
        transfer_section _ (fun q : Perm (Fin n) ⧸ H => q.out) hs, map_prod]
      exact Finset.prod_congr rfl fun q _ => Group.Abelianization.lift_apply_of _ _
    rw [nat, transfer_of_restriction, hidx]
  refine ⟨main, fun a b hab => by rw [main, Perm.sign_swap hab], fun ho g => ?_,
    fun he g => ?_⟩
  · rw [main]
    rcases Int.units_eq_one_or (Perm.sign g) with h | h
    · rw [h, one_pow]
    · rw [h, ho.neg_one_pow]
  · rw [main]
    rcases Int.units_eq_one_or (Perm.sign g) with h | h
    · rw [h, one_pow]
    · rw [h, he.neg_one_pow]

/-! ### A simple group with a subgroup of index `n` outside `A_n` -/

lemma two_simple : IsSimpleGroup (Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isSimpleGroup_of_prime_card (p := 2) (by simp)

lemma two_bot_index : (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 := by
  rw [index_bot, Nat.card_eq_fintype_card]; rfl

lemma no_embedding_two :
    ¬ ∃ f : Multiplicative (ZMod 2) →* alternatingGroup (Fin 2), Function.Injective f := by
  rintro ⟨f, hf⟩
  have h : Subsingleton (alternatingGroup (Fin 2)) := by
    have h' : ∀ x : Perm (Fin 2), Perm.sign x = 1 → x = 1 := by decide
    refine ⟨fun x y => Subtype.ext ?_⟩
    rw [h' x.1 (Perm.mem_alternatingGroup.mp x.2), h' y.1 (Perm.mem_alternatingGroup.mp y.2)]
  have := hf (Subsingleton.elim (f (Multiplicative.ofAdd 1)) (f 1))
  exact absurd this (by decide)

lemma only_two {G : Type u} [Group G] [IsSimpleGroup G] (H : Subgroup G) (h1 : 1 < H.index)
    (no : ¬ ∃ f : G →* alternatingGroup (Fin H.index), Function.Injective f) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have of_even : ∀ f : G →* Perm (Fin H.index), Function.Injective f →
      (∀ g, Perm.sign (f g) = 1) → False := by
    intro f hf he
    exact no ⟨f.codRestrict (alternatingGroup (Fin H.index))
      (fun g => Perm.mem_alternatingGroup.mpr (he g)),
      fun x y h => hf (congrArg Subtype.val h)⟩
  by_cases nonab : ∃ a b : G, a * b ≠ b * a
  · exfalso
    have c := (Arche.Lessons.Catalogue.Sylow.SimpleInAlternating.perfectGroup nonab).1 H h1
    obtain ⟨-, ⟨e⟩, hall, -⟩ := c
    obtain ⟨f, hf, -⟩ := hall e
    exact no ⟨f, hf⟩
  · push Not at nonab
    let _ : CommGroup G := { ‹Group G› with mul_comm := nonab }
    have hHtop : H ≠ ⊤ := fun h => by rw [h, index_top] at h1; omega
    have hbot : H = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal H).resolve_right hHtop
    have hcard : H.index = Nat.card G := by rw [hbot, index_bot]
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have pp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rcases pp.eq_two_or_odd' with h2 | hodd
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨mulEquivOfPrimeCardEq (p := 2) h2 (by simp)⟩
    · exfalso
      let e : G ≃ Fin H.index := (Finite.equivFin G).trans (finCongr hcard.symm)
      let f : G →* Perm (Fin H.index) :=
        e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
      have hf : Function.Injective f := e.permCongrHom.injective.comp MulAction.toPerm_injective
      refine of_even f hf fun g => ?_
      have h : Perm.sign (f g) ^ Nat.card G = 1 := by
        rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]
      rcases Int.units_eq_one_or (Perm.sign (f g)) with h' | h'
      · exact h'
      · rw [h', hodd.neg_one_pow] at h
        exact absurd h (by decide)

/-- Atom: `grp.sylow.false-abelian-simple-in-alternating.witness`. -/
theorem abelianSimpleWitness :
    IsSimpleGroup (Multiplicative (ZMod 2)) ∧
    (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 ∧
    (¬ ∃ f : Multiplicative (ZMod 2) →* alternatingGroup (Fin 2), Function.Injective f) ∧
    (Function.Bijective (MulAction.toPermHom (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))) ∧
      ∀ g : Multiplicative (ZMod 2), g ≠ 1 → ∀ [DecidableEq (Multiplicative (ZMod 2) ⧸
        (⊥ : Subgroup (Multiplicative (ZMod 2))))] [Fintype (Multiplicative (ZMod 2) ⧸
        (⊥ : Subgroup (Multiplicative (ZMod 2))))],
        Perm.sign (MulAction.toPermHom (Multiplicative (ZMod 2))
          (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2)))) g) = -1) ∧
    (∀ (G : Type u) [Group G] [IsSimpleGroup G] (H : Subgroup G), 1 < H.index →
      (¬ ∃ f : G →* alternatingGroup (Fin H.index), Function.Injective f) →
      Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    ¬ ∀ (G : Type) [Group G] [IsSimpleGroup G] (H : Subgroup G), 1 < H.index →
      ∃ f : G →* alternatingGroup (Fin H.index), Function.Injective f := by
  have hmove : ∀ g : Multiplicative (ZMod 2), g ≠ 1 →
      ∀ x : Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))),
        g • x ≠ x := by
    intro g hg x
    induction x using QuotientGroup.induction_on with
    | H y =>
      intro h
      have h' : ((g * y : Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup _))
          = y := h
      rw [QuotientGroup.eq, mem_bot] at h'
      apply hg
      have : y⁻¹ * g * y = 1 := by
        have := congrArg (·⁻¹) h'
        simpa [mul_assoc] using this
      rwa [mul_comm y⁻¹, inv_mul_cancel_right] at this
  have hcard : Nat.card (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2)))) = 2 :=
    two_bot_index
  refine ⟨two_simple, two_bot_index, no_embedding_two, ⟨?_, ?_⟩,
    fun G _ _ H h1 no => only_two H h1 no, fun all => ?_⟩
  · have inj : Function.Injective (MulAction.toPermHom (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))) := by
      rw [injective_iff_map_eq_one]
      intro g hg
      by_contra h
      have h1 := DFunLike.congr_fun hg ((1 : Multiplicative (ZMod 2)) :
        Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))
      rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Perm.one_apply] at h1
      exact hmove g h _ h1
    have : Finite (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2)))) :=
      Nat.finite_of_card_ne_zero (by omega)
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
    rw [Nat.card_perm, hcard, Nat.card_eq_fintype_card]
    rfl
  · intro g hg _ _
    have hc : Fintype.card (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))
        = 2 := by rw [← Nat.card_eq_fintype_card, hcard]
    obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hc)
    have hsw : MulAction.toPermHom (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2)))) g = swap x y := by
      have mem : ∀ z, z = x ∨ z = y := fun z => by
        have := Finset.mem_univ z
        rw [huniv] at this
        simpa using this
      refine Equiv.ext fun z => ?_
      change g • z = swap x y z
      rcases mem z with h | h <;> subst h
      · rw [swap_apply_left]
        exact (mem (g • z)).resolve_left (hmove g hg z)
      · rw [swap_apply_right]
        exact (mem (g • z)).resolve_right (hmove g hg z)
    rw [hsw, Perm.sign_swap hxy]
  · have := two_simple
    have h := all (Multiplicative (ZMod 2)) ⊥ (by rw [two_bot_index]; omega)
    rw [two_bot_index] at h
    exact no_embedding_two h

/-! ### The binomial congruence for a modulus that is not prime -/

section Binomial

open Polynomial

lemma middle_even (a b : ℕ) :
    (X * (1 + X ^ 2) ^ a : ℤ[X]).coeff (2 * b) = 0 := by
  have e : ((1 + X ^ 2) ^ a : ℤ[X]) = expand ℤ 2 ((1 + X) ^ a) := by
    simp [map_pow, map_add]
  rcases Nat.eq_zero_or_pos b with h | h
  · rw [h, mul_zero, coeff_X_mul_zero]
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [show 2 * (c + 1) = (2 * c + 1) + 1 by ring, coeff_X_mul, e, coeff_expand two_pos,
      ite_eq_right (by omega)]

lemma binomial_split (a : ℕ) (ha : 1 ≤ a) :
    ((1 + X) ^ (2 * a) : ℤ[X]) = (1 + X ^ 2) ^ a + C (2 * (a : ℤ)) * (X * (1 + X ^ 2) ^ (a - 1))
      + ∑ j ∈ Finset.Ico 2 (a + 1), C (a.choose j : ℤ) * (2 * X) ^ j * (1 + X ^ 2) ^ (a - j) := by
  have e : ((1 + X) ^ (2 * a) : ℤ[X]) = (2 * X + (1 + X ^ 2)) ^ a := by
    rw [pow_mul]; congr 1; ring
  rw [e, add_pow, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ a + 1 by omega)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, map_mul, map_ofNat, map_natCast]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_natCast]; ring

lemma four_dvd_tail (a : ℕ) :
    (C (4 : ℤ)) ∣
      ∑ j ∈ Finset.Ico 2 (a + 1), C (a.choose j : ℤ) * (2 * X) ^ j * (1 + X ^ 2) ^ (a - j) := by
  refine Finset.dvd_sum fun j hj => ?_
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
  have h2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
  refine dvd_trans ?_ (pow_dvd_pow _ h2)
  exact ⟨X ^ 2, by rw [map_ofNat]; ring⟩

lemma choose_double (a b : ℕ) (ha : 1 ≤ a) : (2 * a).choose (2 * b) ≡ a.choose b [MOD 4] := by
  have h := congrArg (fun f : ℤ[X] => f.coeff (2 * b)) (binomial_split a ha)
  have e : ((1 + X ^ 2) ^ a : ℤ[X]) = expand ℤ 2 ((1 + X) ^ a) := by
    simp [map_pow, map_add]
  simp only [coeff_add, coeff_C_mul, middle_even, mul_zero, add_zero] at h
  rw [coeff_one_add_X_pow, e, coeff_expand_mul' two_pos, coeff_one_add_X_pow] at h
  have hd := (C_dvd_iff_dvd_coeff _ _).mp (four_dvd_tail a) (2 * b)
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [h]
  simpa [sub_add_eq_sub_sub] using hd

lemma choose_two_pow (m t : ℕ) (hm : 1 ≤ m) : (2 ^ t * m).choose (2 ^ t) ≡ m [MOD 4] := by
  induction t with
  | zero => simp [Nat.ModEq.refl]
  | succ t ih =>
    have e : 2 ^ (t + 1) * m = 2 * (2 ^ t * m) := by ring
    rw [e, pow_succ']
    exact (choose_double _ _ (Nat.mul_pos (pow_pos two_pos _) hm)).trans ih

lemma four_congruence (n m : ℕ) (hm : 1 ≤ m) : (4 ^ n * m).choose (4 ^ n) ≡ m [MOD 4] := by
  have e : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [e]; exact choose_two_pow m _ hm

lemma small_cases (d n m : ℕ) (hd : 2 ≤ d) (hp : ¬ d.Prime) (h : d ^ n * m < 12) :
    (d ^ n * m).choose (d ^ n) ≡ m [MOD d] := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [Nat.ModEq.refl]
  have hpos : 0 < d ^ n := pow_pos (by omega) _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [mul_zero, Nat.choose_eq_zero_of_lt hpos]
    · rw [mul_one, Nat.choose_self]
  have h4 : 4 ≤ d := by
    rcases Nat.lt_or_ge d 4 with h' | h'
    · interval_cases d
      · exact absurd Nat.prime_two hp
      · exact absurd Nat.prime_three hp
    · exact h'
  have hn1 : n = 1 := by
    by_contra hne
    have h1 : 4 ^ 2 ≤ d ^ n :=
      (Nat.pow_le_pow_left h4 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : d ^ n ≤ d ^ n * m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  subst hn1
  rw [pow_one] at h ⊢
  have h5 : d < 6 := by
    by_contra h'
    have := Nat.mul_le_mul (Nat.le_of_not_lt h') hm
    omega
  have hd4 : d = 4 := by
    interval_cases d
    · rfl
    · exact absurd Nat.prime_five hp
  subst hd4
  have hm2 : m = 2 := by omega
  subst hm2
  decide

/-- The number of elements of `ZMod 12` that fix the set `S` by translation. -/
def stabCard (S : Finset (ZMod 12)) : ℕ := (Finset.univ.filter fun g => S.image (g + ·) = S).card

/-- The number of translates of `S`. -/
def orbitCard (S : Finset (ZMod 12)) : ℕ := (Finset.univ.image fun g => S.image (g + ·)).card

open scoped Pointwise in
lemma orbit_table (S : Finset (ZMod 12)) (hS : S.card = 6) :
    (stabCard S = 1 ∧ orbitCard S = 12 ∨ stabCard S = 2 ∧ orbitCard S = 6 ∨
      stabCard S = 3 ∧ orbitCard S = 4 ∨ stabCard S = 6 ∧ orbitCard S = 2) ∧
    (orbitCard S = 2 ↔ S = {0, 2, 4, 6, 8, 10} ∨ S = {1, 3, 5, 7, 9, 11}) := by
  classical
  set T := AddAction.stabilizer (ZMod 12) S with hT
  have hmem : ∀ g, g ∈ T ↔ S.image (g + ·) = S := fun g => Iff.rfl
  have hstab : stabCard S = Nat.card T := by
    unfold stabCard
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ fun g => by
      rw [hmem, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]).symm
  have horb : orbitCard S = Nat.card (AddAction.orbit (ZMod 12) S) := by
    have e : AddAction.orbit (ZMod 12) S
        = (Finset.univ.image fun g : ZMod 12 => S.image (g + ·) : Set (Finset (ZMod 12))) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rfl
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rfl
  have prod : orbitCard S * stabCard S = 12 := by
    rw [horb, hstab, ← Nat.card_prod,
      Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (ZMod 12) S), Nat.card_zmod]
  have dvd : stabCard S ∣ 6 := by
    have sat : (QuotientAddGroup.mk : ZMod 12 → ZMod 12 ⧸ T) ⁻¹'
        (QuotientAddGroup.mk '' (S : Set (ZMod 12))) = S := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro x ⟨y, hy, hxy⟩
      have h1 : -y + x ∈ T := QuotientAddGroup.eq.mp hxy
      have h2 : (-y + x) + y ∈ S.image ((-y + x) + ·) := Finset.mem_image_of_mem _ hy
      rw [(hmem _).mp h1] at h2
      simpa [add_comm] using h2
    have h := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet T
      (QuotientAddGroup.mk '' (S : Set (ZMod 12))))
    rw [sat, Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_coe_finset, hS, ← hstab] at h
    exact ⟨_, h⟩
  have table : stabCard S = 1 ∧ orbitCard S = 12 ∨ stabCard S = 2 ∧ orbitCard S = 6 ∨
      stabCard S = 3 ∧ orbitCard S = 4 ∨ stabCard S = 6 ∧ orbitCard S = 2 := by
    have h6 : stabCard S ≤ 6 := Nat.le_of_dvd (by omega) dvd
    interval_cases h : stabCard S <;> omega
  refine ⟨table, fun h2 => ?_, fun h => ?_⟩
  · have h6 : stabCard S = 6 := by rw [h2] at prod; omega
    have hfil : (Finset.univ.filter fun g => S.image (g + ·) = S)
        = ({0, 2, 4, 6, 8, 10} : Finset (ZMod 12)) := by
      refine Finset.eq_of_subset_of_card_le (fun g hg => ?_) (le_of_eq ?_)
      · have hg' : g ∈ T := (hmem g).mpr (Finset.mem_filter.mp hg).2
        have h0 : (6 : ℕ) • (⟨g, hg'⟩ : T) = 0 := by
          rw [← h6, hstab]; exact card_nsmul_eq_zero'
        have h1 : (6 : ℕ) • g = 0 := congrArg Subtype.val h0
        clear hg hg' h0
        revert h1 g
        decide
      · rw [show (Finset.univ.filter fun g => S.image (g + ·) = S).card = 6 from h6]
        decide
    have h2T : S.image ((2 : ZMod 12) + ·) = S := by
      have : (2 : ZMod 12) ∈ Finset.univ.filter fun g => S.image (g + ·) = S := by
        rw [hfil]; decide
      exact (Finset.mem_filter.mp this).2
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have step : ∀ y ∈ S, 2 + y ∈ S := fun y hy => by
      have := Finset.mem_image_of_mem ((2 : ZMod 12) + ·) hy
      rwa [h2T] at this
    have sub : ({x, 2 + x, 2 + (2 + x), 2 + (2 + (2 + x)), 2 + (2 + (2 + (2 + x))),
        2 + (2 + (2 + (2 + (2 + x))))} : Finset (ZMod 12)) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hx, step _ hx, step _ (step _ hx), step _ (step _ (step _ hx)),
        step _ (step _ (step _ (step _ hx))), step _ (step _ (step _ (step _ (step _ hx))))⟩
    have key : ∀ x : ZMod 12,
        let U : Finset (ZMod 12) := {x, 2 + x, 2 + (2 + x), 2 + (2 + (2 + x)),
          2 + (2 + (2 + (2 + x))), 2 + (2 + (2 + (2 + (2 + x))))}
        U.card = 6 ∧ (U = {0, 2, 4, 6, 8, 10} ∨ U = {1, 3, 5, 7, 9, 11}) := by decide
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [(key x).1, hS])
    rw [← eq]; exact (key x).2
  · have : orbitCard ({0, 2, 4, 6, 8, 10} : Finset (ZMod 12)) = 2 ∧
        orbitCard ({1, 3, 5, 7, 9, 11} : Finset (ZMod 12)) = 2 := by decide
    rcases h with h | h <;> rw [h]
    · exact this.1
    · exact this.2

lemma orbit_examples :
    (∀ k ∈ ({1, 2, 3, 6} : Finset ℕ), ∃ S : Finset (ZMod 12), S.card = 6 ∧ stabCard S = k) := by
  intro k hk
  fin_cases hk
  · exact ⟨{0, 1, 2, 3, 4, 5}, by decide, by decide⟩
  · exact ⟨{0, 1, 2, 6, 7, 8}, by decide, by decide⟩
  · exact ⟨{0, 1, 4, 5, 8, 9}, by decide, by decide⟩
  · exact ⟨{0, 2, 4, 6, 8, 10}, by decide, by decide⟩

lemma prime_divisors (p n k : ℕ) (hp : p.Prime) (hk : k ∣ p ^ n) (hlt : k < p ^ n) :
    (∃ j < n, k = p ^ j) ∧ p ∣ p ^ n / k := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk
  have hjn : j < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  refine ⟨⟨j, hjn, rfl⟩, ?_⟩
  rw [Nat.pow_div hj hp.pos]
  exact dvd_pow_self p (by omega)

lemma not_freshman (d k c : ℕ) (hk : k ≠ 0) (hkd : k ≠ d) (hc : d.choose k = c) (h : ¬ d ∣ c) :
    ((1 + X) ^ d : (ZMod d)[X]) ≠ 1 + X ^ d := by
  intro e
  have := congrArg (fun f : (ZMod d)[X] => f.coeff k) e
  simp only [coeff_one_add_X_pow, coeff_add, coeff_one, coeff_X_pow, ite_eq_right hk, ite_eq_right hkd,
    add_zero] at this
  rw [ZMod.natCast_eq_zero_iff, hc] at this
  exact h this

/-- Atom: `grp.sylow.false-binomial-congruence-for-any-modulus.witness`. -/
theorem binomialWitness :
    -- the witness and the false claim
    ((Nat.choose 12 6 = 924 ∧ 924 = 6 * 154 ∧ 924 % 6 = 0 ∧ ¬ Nat.choose (6 ^ 1 * 2) (6 ^ 1) ≡ 2
        [MOD 6]) ∧
      ¬ ∀ d : ℕ, 2 ≤ d → ∀ n m : ℕ, (d ^ n * m).choose (d ^ n) ≡ m [MOD d]) ∧
    -- no smaller witness
    (∀ d n m : ℕ, 2 ≤ d → ¬ d.Prime → d ^ n * m < 12 → (d ^ n * m).choose (d ^ n) ≡ m [MOD d]) ∧
    -- the group reading
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    -- the subsets of size 6 of the cyclic group of order 12
    ((∀ S : Finset (ZMod 12), S.card = 6 →
        (stabCard S = 1 ∧ orbitCard S = 12 ∨ stabCard S = 2 ∧ orbitCard S = 6 ∨
          stabCard S = 3 ∧ orbitCard S = 4 ∨ stabCard S = 6 ∧ orbitCard S = 2) ∧
        (orbitCard S = 2 ↔ S = {0, 2, 4, 6, 8, 10} ∨ S = {1, 3, 5, 7, 9, 11})) ∧
      (∀ k ∈ ({1, 2, 3, 6} : Finset ℕ), ∃ S : Finset (ZMod 12), S.card = 6 ∧ stabCard S = k) ∧
      ¬ 6 ∣ 4) ∧
    -- primes
    (∀ p n k : ℕ, p.Prime → k ∣ p ^ n → k < p ^ n → (∃ j < n, k = p ^ j) ∧ p ∣ p ^ n / k) ∧
    -- the polynomial proof
    ((Nat.choose 6 2 = 15 ∧ ¬ 6 ∣ 15 ∧ ((1 + X) ^ 6 : (ZMod 6)[X]) ≠ 1 + X ^ 6) ∧
      (Nat.choose 4 2 = 6 ∧ ¬ 4 ∣ 6 ∧ ((1 + X) ^ 4 : (ZMod 4)[X]) ≠ 1 + X ^ 4)) ∧
    -- the modulus 4
    ((∀ a : ℕ, 1 ≤ a →
        ((1 + X) ^ (2 * a) : ℤ[X]) = (1 + X ^ 2) ^ a + C (2 * (a : ℤ)) * (X * (1 + X ^ 2) ^ (a - 1))
          + ∑ j ∈ Finset.Ico 2 (a + 1),
              C (a.choose j : ℤ) * (2 * X) ^ j * (1 + X ^ 2) ^ (a - j)) ∧
      (∀ a : ℕ, C (4 : ℤ) ∣ ∑ j ∈ Finset.Ico 2 (a + 1),
          C (a.choose j : ℤ) * (2 * X) ^ j * (1 + X ^ 2) ^ (a - j)) ∧
      (∀ a b : ℕ, (X * (1 + X ^ 2) ^ a : ℤ[X]).coeff (2 * b) = 0) ∧
      (∀ a b : ℕ, 1 ≤ a → b ≤ a → (2 * a).choose (2 * b) ≡ a.choose b [MOD 4]) ∧
      (∀ m t : ℕ, 1 ≤ m → (2 ^ t * m).choose (2 ^ t) ≡ m [MOD 4]) ∧
      (∀ n m : ℕ, 1 ≤ m → (4 ^ n * m).choose (4 ^ n) ≡ m [MOD 4])) ∧
    -- the modulus 8
    (Nat.choose 16 8 = 12870 ∧ 12870 % 8 = 6 ∧ ¬ Nat.choose (8 ^ 1 * 2) (8 ^ 1) ≡ 2 [MOD 8]) := by
  have h6 : ¬ Nat.choose (6 ^ 1 * 2) (6 ^ 1) ≡ 2 [MOD 6] := by decide
  have a4 := Arche.Lessons.CertFour.PermSmall.A4NoSix.bySquares
  refine ⟨⟨⟨by decide, by decide, by decide, h6⟩, fun all => h6 (all 6 (by omega) 1 2)⟩,
    small_cases, ⟨a4.1, a4.2.1⟩, ⟨fun S hS => ?_, orbit_examples, by decide⟩, prime_divisors,
    ⟨⟨by decide, by decide, not_freshman 6 2 15 (by decide) (by decide) (by decide) (by decide)⟩,
      ⟨by decide, by decide, not_freshman 4 2 6 (by decide) (by decide) (by decide) (by decide)⟩⟩,
    ⟨binomial_split, four_dvd_tail, middle_even, fun a b ha _ => choose_double a b ha,
      choose_two_pow, four_congruence⟩, by decide, by decide, by decide⟩
  exact orbit_table S hS

end Binomial

end Arche.Lessons.Sol.L5.B24
