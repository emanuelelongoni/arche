import Mathlib
import Arche.Lessons.PGroups.AutActsOnASquare
import Arche.Lessons.PGroups.AutOfCyclicAndRankTwo

/-! # Sylow exercises 18 and 19, and eight witnesses about `p`-groups -/

namespace Arche.Lessons.Sol.L5.C16


open Subgroup DihedralGroup
open scoped Pointwise commutatorElement
open Arche.Lessons.PGroups.AutActsOnASquare
open Arche.Lessons.PGroups.AutOfCyclicAndRankTwo

/-! ## The `p`-core -/

/-- `O_p(G)`, the intersection of all Sylow `p`-subgroups. -/
def Op (p : ℕ) (G : Type*) [Group G] : Subgroup G := ⨅ P : Sylow p G, (P : Subgroup G)

theorem Op_char (p : ℕ) (G : Type*) [Group G] : (Op p G).Characteristic := by
  refine characteristic_iff_le_comap.2 fun φ x hx => ?_
  simp only [Op, mem_comap, mem_iInf] at hx ⊢
  intro P
  have hk : IsPGroup p φ.toMonoidHom.ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 (show Function.Injective φ.toMonoidHom from φ.injective)]
    exact IsPGroup.of_bot
  have hr : (P : Subgroup G) ≤ φ.toMonoidHom.range := fun y _ => φ.surjective y
  exact hx (P.comapOfKerIsPGroup φ.toMonoidHom hk hr)

instance (p : ℕ) (G : Type*) [Group G] : (Op p G).Characteristic := Op_char p G

theorem Op_isPGroup (p : ℕ) (G : Type*) [Group G] [Finite G] : IsPGroup p (Op p G) :=
  (default : Sylow p G).isPGroup.to_le (iInf_le _ _)

theorem le_Op {p : ℕ} {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) :
    H ≤ Op p G := by
  refine le_iInf fun P => ?_
  have h := P.isPGroup.to_sup_of_normal_right hH
  exact le_sup_right.trans (P.maximal_isPGroup.2 h le_sup_left)

/-- `x.grp.sylow.sylow-subgroups.18.solution`: `O_p` is the largest normal `p`-subgroup, then
(a) `O_p(N) = O_p(G) ∩ N` and (b) `O_p(G / O_p(G)) = 1`. -/
theorem sylow_18 (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] :
    ((Op p G).Normal ∧ IsPGroup p (Op p G) ∧
      ∀ H : Subgroup G, H.Normal → IsPGroup p H → H ≤ Op p G) ∧
    (∀ (N : Subgroup G) [N.Normal], (Op p N).map N.subtype = Op p G ⊓ N) ∧
    Op p (G ⧸ Op p G) = ⊥ := by
  refine ⟨⟨inferInstance, Op_isPGroup p G, fun H _ hH => le_Op H hH⟩, fun N _ => ?_, ?_⟩
  · apply le_antisymm
    · refine le_inf ?_ (map_subtype_le _)
      exact le_Op _ ((Op_isPGroup p N).map N.subtype)
    · intro x hx
      have h1 : (Op p G).subgroupOf N ≤ Op p N := by
        refine le_Op _ (IsPGroup.of_injective ((Op_isPGroup p G).to_le inf_le_left)
          (inclusion (le_refl (Op p G ⊓ N)) |>.comp
            { toFun := fun y => ⟨y.1.1, y.2, y.1.2⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl }) ?_)
        intro a b hab
        have := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext this)
      exact ⟨⟨x, hx.2⟩, h1 (mem_subgroupOf.2 hx.1), rfl⟩
  · set O := Op p G with hO
    set Kb := Op p (G ⧸ O)
    have hK : IsPGroup p (Kb.comap (QuotientGroup.mk' O)) := by
      refine (Op_isPGroup p (G ⧸ O)).comap_of_ker_isPGroup _ ?_
      rw [QuotientGroup.ker_mk']
      exact Op_isPGroup p G
    have hle : Kb.comap (QuotientGroup.mk' O) ≤ O := le_Op _ hK
    have := map_mono (f := QuotientGroup.mk' O) hle
    rw [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O),
      QuotientGroup.map_mk'_self] at this
    exact le_bot_iff.1 this

/-! ## All Sylow subgroups unique -/

theorem card_sup_disjoint {G : Type*} [Group G] (H K : Subgroup G) [K.Normal]
    (h : Disjoint H K) : Nat.card ↥(H ⊔ K) = Nat.card H * Nat.card K := by
  let f : H × K → ↥(H ⊔ K) := fun x =>
    ⟨x.1.1 * x.2.1, mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact mul_injective_of_disjoint h (congrArg Subtype.val hab)
    · rintro ⟨g, hg⟩
      have : g ∈ (H : Set G) * (K : Set G) := by rwa [← mul_normal]
      obtain ⟨a, ha, b, hb, rfl⟩ := this
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective f hf)]

theorem sup_normal_card {G : Type*} [Group G] [Finite G] {ι : Type*} [DecidableEq ι]
    (P : ι → Subgroup G) (hn : ∀ i, (P i).Normal) (c : ι → ℕ) (hc : ∀ i, Nat.card (P i) = c i)
    (hco : Pairwise fun i j => Nat.Coprime (c i) (c j)) (s : Finset ι) :
    (s.sup P).Normal ∧ Nat.card ↥(s.sup P) = ∏ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sup_empty, Finset.prod_empty]
      exact ⟨inferInstance, card_bot⟩
  | insert a s ha ih =>
      obtain ⟨hN, hC⟩ := ih
      have := hn a
      rw [Finset.sup_insert, Finset.prod_insert ha]
      have hd : Disjoint (P a) (s.sup P) := by
        refine disjoint_of_coprime_natCard ?_
        rw [hc, hC]
        exact Nat.Coprime.prod_right fun i hi => hco fun h => ha (h ▸ hi)
      exact ⟨sup_normal _ _, by rw [card_sup_disjoint _ _ hd, hc, hC]⟩

/-- `x.grp.sylow.sylow-subgroups.19.solution`: the direct statement and its converse. -/
theorem sylow_19 :
    (∀ (G : Type*) [Group G] [Finite G], (∀ q : ℕ, q.Prime → Nat.card (Sylow q G) = 1) →
      ∀ P : ∀ i : (Nat.card G).primeFactors, Sylow (i : ℕ) G,
      (∀ i, (P i : Subgroup G).Normal ∧
        Nat.card (P i : Subgroup G) = (i : ℕ) ^ (Nat.card G).factorization i) ∧
      (∀ i j, i ≠ j → ∀ x ∈ (P i : Subgroup G), ∀ y ∈ (P j : Subgroup G), Commute x y) ∧
      (∀ s : Finset (Nat.card G).primeFactors, (s.sup fun i => (P i : Subgroup G)).Normal ∧
        Nat.card ↥(s.sup fun i => (P i : Subgroup G)) =
          ∏ i ∈ s, (i : ℕ) ^ (Nat.card G).factorization i) ∧
      (⨆ i, (P i : Subgroup G)) = ⊤ ∧
      (∀ i, Disjoint (P i : Subgroup G) (⨆ j, ⨆ (_ : j ≠ i), (P j : Subgroup G))) ∧
      (∀ hc : Pairwise fun i j => ∀ x y : G, x ∈ (P i : Subgroup G) → y ∈ (P j : Subgroup G) →
          Commute x y, Function.Bijective (Subgroup.noncommPiCoprod hc))) ∧
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (H : ι → Type*) [∀ i, Group (H i)]
      [∀ i, Finite (H i)] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      (∀ i, IsPGroup (p i) (H i)) →
      (∀ i, (MonoidHom.mulSingle H i).range.Normal ∧
        Nat.card (MonoidHom.mulSingle H i).range =
          p i ^ (Nat.card (∀ j, H j)).factorization (p i) ∧
        ∀ Q : Sylow (p i) (∀ j, H j), (Q : Subgroup (∀ j, H j)) = (MonoidHom.mulSingle H i).range) ∧
      ∀ q : ℕ, q.Prime → Nat.card (Sylow q (∀ j, H j)) = 1) := by
  constructor
  · intro G _ _ h P
    have hp : ∀ i : (Nat.card G).primeFactors, Fact (i : ℕ).Prime :=
      fun i => ⟨Nat.prime_of_mem_primeFactors i.2⟩
    have hn : ∀ i, (P i : Subgroup G).Normal := fun i => by
      have : Subsingleton (Sylow (i : ℕ) G) :=
        (Nat.card_eq_one_iff_unique.1 (h _ (hp i).out)).1
      exact Sylow.normal_of_subsingleton _
    have hc : ∀ i, Nat.card (P i : Subgroup G) = (i : ℕ) ^ (Nat.card G).factorization i :=
      fun i => (P i).card_eq_multiplicity
    have hco : Pairwise fun i j : (Nat.card G).primeFactors =>
        Nat.Coprime ((i : ℕ) ^ (Nat.card G).factorization i)
          ((j : ℕ) ^ (Nat.card G).factorization j) := fun i j hij =>
      Nat.coprime_pow_primes _ _ (hp i).out (hp j).out fun e => hij (Subtype.ext e)
    have hs := sup_normal_card (fun i => (P i : Subgroup G)) hn _ hc hco
    have hcomm : ∀ i j, i ≠ j → ∀ x ∈ (P i : Subgroup G), ∀ y ∈ (P j : Subgroup G),
        Commute x y := fun i j hij x hx y hy => by
      refine commute_of_normal_of_disjoint _ _ (hn i) (hn j) (disjoint_of_coprime_natCard ?_) x y
        hx hy
      rw [hc, hc]; exact hco hij
    have hprod : ∏ i : (Nat.card G).primeFactors, (i : ℕ) ^ (Nat.card G).factorization i
        = Nat.card G := by
      rw [Finset.prod_coe_sort (Nat.card G).primeFactors
        (fun q => q ^ (Nat.card G).factorization q)]
      exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    have htop : (⨆ i, (P i : Subgroup G)) = ⊤ := by
      rw [← Finset.sup_univ_eq_iSup]
      refine eq_top_of_card_eq _ ?_
      rw [(hs _).2, hprod]
    refine ⟨fun i => ⟨hn i, hc i⟩, hcomm, hs, htop, fun i => ?_, fun hcm => ?_⟩
    · have he : (⨆ j, ⨆ (_ : j ≠ i), (P j : Subgroup G))
          = (Finset.univ.erase i).sup fun j => (P j : Subgroup G) := by
        rw [Finset.sup_eq_iSup]; simp
      rw [he]
      refine disjoint_of_coprime_natCard ?_
      rw [hc, (hs _).2]
      exact Nat.Coprime.prod_right fun j hj => hco (Finset.ne_of_mem_erase hj).symm
    · have hsur : Function.Surjective (Subgroup.noncommPiCoprod hcm) := by
        rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range, htop]
      refine (Nat.bijective_iff_surjective_and_card _).2 ⟨hsur, ?_⟩
      rw [Nat.card_pi]
      exact (Finset.prod_congr rfl fun i _ => hc i).trans hprod
  · intro ι _ _ H _ _ p hinj hp hH
    have ha : ∀ i, ∃ a, Nat.card (H i) = p i ^ a := fun i => by
      have := Fact.mk (hp i)
      exact IsPGroup.iff_card.1 (hH i)
    choose a ha using ha
    have hfac : ∀ i, (Nat.card (∀ j, H j)).factorization (p i) = a i := fun i => by
      rw [Nat.card_pi, Nat.factorization_prod_apply fun j _ => Nat.card_pos.ne']
      rw [Finset.sum_eq_single i]
      · rw [ha, (hp i).factorization_pow, Finsupp.single_eq_same]
      · intro j _ hj
        rw [ha, (hp j).factorization_pow, Finsupp.single_eq_of_ne fun e => hj (hinj e).symm]
      · simp
    have hrc : ∀ i, Nat.card (MonoidHom.mulSingle H i).range =
        p i ^ (Nat.card (∀ j, H j)).factorization (p i) := fun i => by
      rw [hfac, ← ha]
      exact (Nat.card_congr (MonoidHom.ofInjective
        (f := MonoidHom.mulSingle H i) (Pi.mulSingle_injective i)).toEquiv).symm
    have hrn : ∀ i, (MonoidHom.mulSingle H i).range.Normal := fun i => by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, rfl⟩ := hx
      refine ⟨g i * y * (g i)⁻¹, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have huniq : ∀ i, ∀ Q : Sylow (p i) (∀ j, H j),
        (Q : Subgroup (∀ j, H j)) = (MonoidHom.mulSingle H i).range := fun i Q => by
      have := Fact.mk (hp i)
      let R : Sylow (p i) (∀ j, H j) := Sylow.ofCard _ (hrc i)
      have hR : (R : Subgroup (∀ j, H j)) = (MonoidHom.mulSingle H i).range := rfl
      have : (R : Subgroup (∀ j, H j)).Normal := hR ▸ hrn i
      have := Sylow.unique_of_normal R this
      rw [Subsingleton.elim Q R, hR]
    refine ⟨fun i => ⟨hrn i, hrc i, huniq i⟩, fun q hq => ?_⟩
    have := Fact.mk hq
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun Q R => Sylow.ext ?_⟩, inferInstance⟩
    by_cases hd : q ∣ Nat.card (∀ j, H j)
    · rw [Nat.card_pi] at hd
      obtain ⟨i, -, hi⟩ := hq.prime.exists_mem_finset_dvd hd
      rw [ha] at hi
      have : q = p i := (Nat.prime_dvd_prime_iff_eq hq (hp i)).1 (hq.dvd_of_dvd_pow hi)
      subst this
      rw [huniq i Q, huniq i R]
    · have h0 : ∀ S : Sylow q (∀ j, H j), (S : Subgroup (∀ j, H j)) = ⊥ := fun S => by
        refine eq_bot_of_card_eq _ ?_
        rw [S.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
      rw [h0 Q, h0 R]

/-! ## `D₄` and its quotient by the centre -/

abbrev D4 := DihedralGroup 4
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def par : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- `rⁱ ↦ (i, 0)`, `s rⁱ ↦ (i, 1)`. -/
def phi : D4 →* V4 where
  toFun
    | r i => .ofAdd (par i, 0)
    | sr i => .ofAdd (par i, 1)
  map_one' := by decide
  map_mul' := by decide

theorem phi_surj : Function.Surjective phi := by
  unfold Function.Surjective; decide

theorem phi_ker : phi.ker = center D4 := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  revert x; decide

/-- `grp.pgroups.false-abelian-central-quotient.witness`: `D₄ / Z ≅ V₄`, so the claim is false. -/
theorem abelian_central_quotient :
    Nonempty (D4 ⧸ center D4 ≃* V4) ∧ (∀ a b : D4 ⧸ center D4, Commute a b) ∧
    (r 1 * sr 0 : D4) ≠ sr 0 * r 1 ∧
    (QuotientGroup.mk (r 1 * sr 0) : D4 ⧸ center D4) = QuotientGroup.mk (sr 0 * r 1) ∧
    (r 1 * sr 0 : D4) = sr 0 * r 1 * r 2 ∧ (r 2 : D4) ∈ center D4 ∧
    ¬ ∀ (G : Type) [Group G], (∀ a b : G ⧸ center G, Commute a b) → ∀ a b : G, Commute a b := by
  have e : D4 ⧸ center D4 ≃* V4 := (QuotientGroup.quotientMulEquivOfEq phi_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective phi phi_surj)
  have hab : ∀ a b : D4 ⧸ center D4, Commute a b := fun a b => e.injective (by
    rw [map_mul, map_mul, mul_comm])
  have hne : (r 1 * sr 0 : D4) ≠ sr 0 * r 1 := by decide
  have h2 : (r 2 : D4) ∈ center D4 := by rw [mem_center_iff]; decide
  have h3 : (r 1 * sr 0 : D4) = sr 0 * r 1 * r 2 := by decide
  refine ⟨⟨e⟩, hab, hne, ?_, h3, h2, fun h => hne (h D4 hab (r 1) (sr 0))⟩
  rw [h3]
  exact QuotientGroup.mk_mul_of_mem _ h2

/-! ## The dihedral group of order 16 -/

/-- `grp.pgroups.false-abelian-index-p-gives-class-two.witness`. -/
theorem abelian_index_p :
    Nat.card (DihedralGroup 8) = 2 ^ 4 ∧
    (∀ a ∈ zpowers (r 1 : DihedralGroup 8), ∀ b ∈ zpowers (r 1 : DihedralGroup 8), Commute a b) ∧
    (zpowers (r 1 : DihedralGroup 8)).index = 2 ∧
    ⁅(r 1 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ = r 2 ∧
    (sr 0 * r 2 * (sr 0)⁻¹ : DihedralGroup 8) = (r 2)⁻¹ ∧
    ((r 2 : DihedralGroup 8))⁻¹ ≠ r 2 ∧
    (r 2 : DihedralGroup 8) ∉ center (DihedralGroup 8) ∧
    Group.IsNilpotent (DihedralGroup 8) ∧ ¬ Group.nilpotencyClass (DihedralGroup 8) ≤ 2 ∧
    ¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (∃ A : Subgroup G, (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧ A.index = p) →
      ∀ [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 2 := by
  have hcard : Nat.card (DihedralGroup 8) = 2 ^ 4 := by rw [DihedralGroup.nat_card]; rfl
  have hab : ∀ a ∈ zpowers (r 1 : DihedralGroup 8), ∀ b ∈ zpowers (r 1 : DihedralGroup 8),
      Commute a b := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩
    exact Commute.zpow_zpow (Commute.refl _) m n
  have hidx : (zpowers (r 1 : DihedralGroup 8)).index = 2 := by
    have := (zpowers (r 1 : DihedralGroup 8)).card_mul_index
    rw [Nat.card_zpowers, orderOf_r_one, hcard] at this
    omega
  have hc : ⁅(r 1 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ = r 2 := by decide
  have hnc : (r 2 : DihedralGroup 8) ∉ center (DihedralGroup 8) := by
    rw [mem_center_iff]
    intro h
    exact absurd (h (sr 0)) (by decide)
  have hp : IsPGroup 2 (DihedralGroup 8) := IsPGroup.of_card hcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent (DihedralGroup 8) := hp.isNilpotent
  have hcl : ¬ Group.nilpotencyClass (DihedralGroup 8) ≤ 2 := by
    intro h
    rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le] at h
    have h1 : (r 2 : DihedralGroup 8) ∈ lowerCentralSeries (⊤ : Subgroup (DihedralGroup 8)) 1 := by
      rw [← hc]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    have h2 : ⁅(r 2 : DihedralGroup 8), (sr 0 : DihedralGroup 8)⁆ ∈
        lowerCentralSeries (⊤ : Subgroup (DihedralGroup 8)) 2 :=
      commutator_mem_commutator h1 (mem_top _)
    rw [h, mem_bot] at h2
    exact absurd h2 (by decide)
  refine ⟨hcard, hab, hidx, hc, by decide, by decide, hnc, hnil, hcl, fun h => ?_⟩
  exact hcl (h 2 Nat.prime_two (DihedralGroup 8) hp ⟨_, hab, hidx⟩)

/-! ## `Q₈` -/

abbrev Q8 := QuaternionGroup 2

/-- `grp.pgroups.false-all-proper-subgroups-cyclic.witness`. -/
theorem all_proper_cyclic :
    Nat.card Q8 = 2 ^ 3 ∧ (∃ a b : Q8, ¬ Commute a b) ∧
    (∀ H : Subgroup Q8, H ≠ ⊤ →
      (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4) ∧ IsCyclic H) ∧
    (∀ x : Q8, orderOf x = 2 ↔ x = QuaternionGroup.a 2) ∧
    (QuaternionGroup.a 2 : Q8) ∈ center Q8 ∧
    (∀ c g : Q8, c ∈ center Q8 → orderOf c = 2 → orderOf g = 2 → g ∈ zpowers c) ∧
    ¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (∃ a b : G, ¬ Commute a b) → ∃ H : Subgroup G, H ≠ ⊤ ∧ ¬ IsCyclic H := by
  have hcard : Nat.card Q8 = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have hnc : ∃ a b : Q8, ¬ Commute a b := by
    unfold Commute SemiconjBy; decide
  have hsq : ∀ x : Q8, x ^ 2 = 1 → x = 1 ∨ x = QuaternionGroup.a 2 := by decide
  have h2 : ∀ x : Q8, orderOf x = 2 ↔ x = QuaternionGroup.a 2 := fun x => by
    constructor
    · intro h
      have h1 := pow_orderOf_eq_one x
      rw [h] at h1
      rcases hsq x h1 with rfl | h'
      · simp at h
      · exact h'
    · rintro rfl
      exact orderOf_eq_prime (by decide) (by decide)
  have hproper : ∀ H : Subgroup Q8, H ≠ ⊤ →
      (Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4) ∧ IsCyclic H := by
    intro H hH
    have hd : Nat.card H ∣ 2 ^ 3 := hcard ▸ card_subgroup_dvd_card H
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hk3 : k ≠ 3 := by
      rintro rfl
      exact hH (eq_top_of_card_eq _ (hk'.trans hcard.symm))
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have h1 : H = ⊥ := eq_bot_of_card_eq _ hk'
      refine ⟨Or.inl hk', ?_⟩
      subst h1; infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨Or.inr (Or.inl hk'), isCyclic_of_prime_card (p := 2) hk'⟩
    · refine ⟨Or.inr (Or.inr hk'), ?_⟩
      have : ∃ x ∈ H, x ^ 2 ≠ 1 := by
        by_contra hcon
        push Not at hcon
        have hsub : (H : Set Q8) ⊆ {1, QuaternionGroup.a 2} := fun x hx => by
          rcases hsq x (hcon x hx) with rfl | rfl <;> simp
        have h := Set.ncard_le_ncard hsub
        rw [← Nat.card_coe_set_eq] at h
        have h' : Nat.card H ≤ 2 := h.trans ((Set.ncard_insert_le _ _).trans (by simp))
        rw [hk'] at h'
        omega
      obtain ⟨x, hx, hx2⟩ := this
      have h4 : orderOf x = 4 := by
        have hx4 : ∀ x : Q8, x ^ 4 = 1 := by decide
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) hx2 (hx4 x)
      refine isCyclic_of_orderOf_eq_card (⟨x, hx⟩ : H) ?_
      rw [orderOf_mk, h4, hk']; rfl
  have hz : (QuaternionGroup.a 2 : Q8) ∈ center Q8 := by rw [mem_center_iff]; decide
  refine ⟨hcard, hnc, hproper, h2, hz, fun c g _ hc hg => ?_, fun h => ?_⟩
  · rw [(h2 g).1 hg, (h2 c).1 hc]
    exact mem_zpowers _
  · obtain ⟨H, hH, hn⟩ := h 2 Nat.prime_two Q8 (IsPGroup.of_card hcard) hnc
    exact hn (hproper H hH).2

/-! ## Automorphisms of `D₄` -/

theorem aut_eq_affine (α : MulAut D4) : ∃ u b, α = affine u b := by
  obtain ⟨b, hb⟩ := image_sr α 0
  have hu : ∃ u : (ZMod 4)ˣ, α (r 1) = r (u : ZMod 4) := by
    rcases image_r α with h | h
    · exact ⟨1, h⟩
    · exact ⟨-1, h⟩
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, b, ext_D4 ?_ ?_⟩
  · rw [hu]; exact congrArg r (mul_one _).symm
  · rw [hb]; exact congrArg sr (by rw [mul_zero, zero_add])

/-- `D₄` inside the dihedral group of order 16, as `⟨r², s⟩`. -/
def iota : D4 →* DihedralGroup 8 where
  toFun
    | r i => r (2 * (i.val : ZMod 8))
    | sr i => sr (2 * (i.val : ZMod 8))
  map_one' := by decide
  map_mul' := by decide

/-- `grp.pgroups.false-all-automorphisms-of-d4-inner.witness`; `affine 1 1` is `f_{1,3}`. -/
theorem d4_outer :
    affine 1 1 (r 1) = r 1 ∧ affine 1 1 (sr 0) = sr 0 * r 1 ∧ (sr 0 * r 1 : D4) = r 3 * sr 0 ∧
    {x : D4 | IsConj (sr 0) x} = {sr 0, r 2 * sr 0} ∧ ¬ IsConj (sr 0 : D4) (r 3 * sr 0) ∧
    (∀ g : D4, MulAut.conj g ≠ affine 1 1) ∧
    Nat.card (MulAut D4) = 8 ∧ Nat.card (MulAut.conj : D4 →* MulAut D4).range = 4 ∧
    (MulAut.conj : D4 →* MulAut D4).ker = center D4 ∧
    (∀ g : D4, g ∈ center D4 ↔ g = 1 ∨ g = r 2) ∧
    ¬ Function.Injective (MulAut.conj : D4 →* MulAut D4) ∧
    Nonempty (D4 ≃* MulAut D4) ∧
    Function.Injective iota ∧
    (∀ f : MulAut D4, (∀ g : D4, MulAut.conj g ≠ f) →
      ∃ h : DihedralGroup 8, ∀ x, iota (f x) = h * iota x * h⁻¹) ∧
    ¬ ∀ f : MulAut D4, ∃ g : D4, MulAut.conj g = f := by
  have hcls : ∀ x : D4, (∃ c : D4, c * sr 0 * c⁻¹ = x) ↔ x = sr 0 ∨ x = r 2 * sr 0 := by decide
  have hcl : {x : D4 | IsConj (sr 0) x} = {sr 0, r 2 * sr 0} := by
    ext x
    rw [Set.mem_ofPred_eq, isConj_iff, hcls x]
    rfl
  have hnot : ¬ IsConj (sr 0 : D4) (r 3 * sr 0) := by
    rw [isConj_iff, hcls]; decide
  have h11 : affine 1 1 (sr 0) = (r 3 * sr 0 : D4) := by
    change sr ((1 : ZMod 4) * 0 + 1) = r 3 * sr 0
    decide
  have hout : ∀ g : D4, MulAut.conj g ≠ affine 1 1 := fun g h => by
    refine hnot (isConj_iff.2 ⟨g, ?_⟩)
    rw [← h11, ← h, MulAut.conj_apply]
  have hker : (MulAut.conj : D4 →* MulAut D4).ker = center D4 := by
    ext g
    rw [MonoidHom.mem_ker, mem_center_iff, MulEquiv.ext_iff]
    refine forall_congr' fun x => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]
  have hz : ∀ g : D4, g ∈ center D4 ↔ g = 1 ∨ g = r 2 := fun g => by
    rw [mem_center_iff]; revert g; decide
  have hin : Nat.card (MulAut.conj : D4 →* MulAut D4).range = 4 := by
    have h2 : Nat.card (center D4) = 2 := by rw [Nat.card_eq_fintype_card]; decide
    have h4 := (center D4).card_mul_index
    rw [h2, DihedralGroup.nat_card] at h4
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
      (MulAut.conj : D4 →* MulAut D4)).toEquiv,
      Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv, ← index_eq_card]
    omega
  refine ⟨rfl, ?_, by decide, hcl, hnot, hout, card_aut_D4, hin, hker, hz, ?_, ?_, ?_, ?_,
    fun h => ?_⟩
  · rw [h11]; decide
  · intro hi
    have : (r 2 : D4) = 1 := by
      refine hi ?_
      rw [map_one, ← MonoidHom.mem_ker, hker, hz]; exact Or.inr rfl
    exact absurd this (by decide)
  · exact ⟨d4_acts_on_the_square_of_reflections.1.some.symm⟩
  · have key : ∀ x y : D4, iota x = iota y → x = y := by decide
    exact fun x y h => key x y h
  · intro f hf
    obtain ⟨u, b, rfl⟩ := aut_eq_affine f
    have key : ∀ (u : (ZMod 4)ˣ) (b : ZMod 4), (∃ g : D4, ∀ x, g * x * g⁻¹ = affine u b x) ∨
        ∃ h : DihedralGroup 8, ∀ x, iota (affine u b x) = h * iota x * h⁻¹ := by
      unfold affine; decide
    rcases key u b with ⟨g, hg⟩ | h
    · exact absurd (MulEquiv.ext fun x => (MulAut.conj_apply g x).trans (hg x)) (hf g)
    · exact h
  · obtain ⟨g, hg⟩ := h (affine 1 1)
    exact hout g hg

/-! ## Two groups with automorphism group `D₄` -/

/-- `grp.pgroups.false-aut-determines-group.witness`. -/
theorem aut_determines :
    Nat.card D4 = 8 ∧ Nat.card A = 8 ∧
    Nonempty (MulAut D4 ≃* D4) ∧ Nonempty (D4 ≃* MulAut A) ∧
    (∀ a b : A, Commute a b) ∧ (¬ ∀ a b : D4, Commute a b) ∧ IsEmpty (D4 ≃* A) ∧
    -- the action on the four reflections
    ((∀ (α : MulAut D4) i, ∃ j, α (sr i) = sr j) ∧
      (∀ α β : MulAut D4, (∀ i, α (sr i) = β (sr i)) → α = β) ∧
      (∀ σ : Equiv.Perm (ZMod 4), (∀ i, σ (i + 2) = σ i + 2) →
        ∃ α : MulAut D4, ∀ i, α (sr i) = sr (σ i)) ∧
      Subgroup.closure (Set.range (sr : ZMod 4 → D4)) = ⊤) ∧
    -- the action on the four elements of order four
    ((∀ g : A, orderOf g = 4 ↔ ∃ i, g = cornerA i) ∧ Function.Injective cornerA ∧
      (∀ α β : MulAut A, (∀ i, α (cornerA i) = β (cornerA i)) → α = β) ∧
      (∀ σ : Equiv.Perm (ZMod 4), (∀ i, σ (i + 2) = σ i + 2) →
        ∃ α : MulAut A, ∀ i, α (cornerA i) = cornerA (σ i)) ∧
      Subgroup.closure (Set.range cornerA) = ⊤) ∧
    Nonempty ((MulAut.conj : D4 →* MulAut D4).range ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (MulAut.conj : A →* MulAut A).range = ⊥ ∧
    ¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      Nonempty (MulAut G ≃* MulAut H) → Nonempty (G ≃* H) := by
  have h8 : Nat.card D4 = 8 := DihedralGroup.nat_card
  have hA : Nat.card A = 8 := by rw [Nat.card_eq_fintype_card]; rfl
  obtain ⟨e1⟩ := d4_acts_on_the_square_of_reflections.1
  obtain ⟨e2⟩ := c4_times_c2_acts_on_a_square
  have hAc : ∀ a b : A, Commute a b := fun a b => mul_comm a b
  have hD : ¬ ∀ a b : D4, Commute a b := fun h => absurd (h (r 1) (sr 0)).eq (by decide)
  have hne : IsEmpty (D4 ≃* A) := ⟨fun e => hD fun a b => e.injective (by
    rw [map_mul, map_mul]; exact hAc _ _)⟩
  have hsr : Subgroup.closure (Set.range (sr : ZMod 4 → D4)) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    have h (i : ZMod 4) : (sr i : D4) ∈ Subgroup.closure (Set.range (sr : ZMod 4 → D4)) :=
      subset_closure ⟨i, rfl⟩
    rcases g with i | i
    · have : (r i : D4) = sr 0 * sr i := by rw [sr_mul_sr, sub_zero]
      rw [this]; exact mul_mem (h 0) (h i)
    · exact h i
  have hco : Subgroup.closure (Set.range cornerA) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    have h (i) : cornerA i ∈ Subgroup.closure (Set.range cornerA) := subset_closure ⟨i, rfl⟩
    have hx : x ∈ Subgroup.closure (Set.range cornerA) := h 0
    have hy : y ∈ Subgroup.closure (Set.range cornerA) := by
      have : y = cornerA 1 * (cornerA 0)⁻¹ := by decide
      rw [this]; exact mul_mem (h 1) (inv_mem (h 0))
    rw [← normal_form g]
    exact mul_mem (pow_mem hx _) (pow_mem hy _)
  refine ⟨h8, hA, ⟨e1⟩, ⟨e2.symm⟩, hAc, hD, hne,
    ⟨image_sr, ?_, ?_, hsr⟩, ⟨?_, by decide, ?_, ?_, hco⟩,
    (d4_acts_on_the_square_of_reflections.2.2.1), ?_, fun h => ?_⟩
  · intro α β h
    refine ext_D4 ?_ (h 0)
    have : (r 1 : D4) = sr 0 * sr 1 := by decide
    rw [this, map_mul, map_mul, h, h]
  · intro σ hσ
    have key : ∀ σ : Equiv.Perm (ZMod 4), (∀ i, σ (i + 2) = σ i + 2) →
        ∃ (u : (ZMod 4)ˣ) (b : ZMod 4), ∀ i, (u : ZMod 4) * i + b = σ i := by decide
    obtain ⟨u, b, h⟩ := key σ hσ
    exact ⟨affine u b, fun i => congrArg sr (h i)⟩
  · intro g
    have h4 : ∀ g : A, g ^ 4 = 1 := by decide
    have h : ∀ g : A, g ^ 2 ≠ 1 ↔ ∃ j, g = cornerA j := by decide
    rw [← h]
    constructor
    · intro ho hc
      have := orderOf_dvd_of_pow_eq_one hc
      rw [ho] at this
      omega
    · intro h2
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 (h4 g)
  · intro α β h
    refine MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense hco ?_)
    rintro _ ⟨i, rfl⟩
    exact h i
  · intro σ hσ
    have key : ∀ σ : Equiv.Perm (ZMod 4), (∀ i, σ (i + 2) = σ i + 2) →
        Good (cornerA (σ 0), cornerA (σ 1) * (cornerA (σ 0))⁻¹) := by
      unfold Good; decide
    obtain ⟨α, h1, h2⟩ := exists_aut _ (key σ hσ)
    have c0 : cornerA 0 = x := by decide
    have c1 : cornerA 1 = y * x := by decide
    have c2 : ∀ i, cornerA (i + 2) = (cornerA i)⁻¹ := by decide
    have a0 : α (cornerA 0) = cornerA (σ 0) := by rw [c0, h1]
    have a1 : α (cornerA 1) = cornerA (σ 1) := by
      rw [c1, map_mul, h1, h2, inv_mul_cancel_right]
    have step : ∀ i, α (cornerA i) = cornerA (σ i) → α (cornerA (i + 2)) = cornerA (σ (i + 2)) :=
      fun i hi => by rw [c2, map_inv, hi, hσ, c2]
    refine ⟨α, fun i => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by revert i; decide
    rcases this with rfl | rfl | rfl | rfl
    exacts [a0, a1, step 0 a0, step 1 a1]
  · rw [MonoidHom.range_eq_bot_iff]
    refine MonoidHom.ext fun g => MulEquiv.ext fun z => ?_
    change g * z * g⁻¹ = z
    rw [mul_comm g, mul_inv_cancel_right]
  · exact hne.false (h D4 A (h8.trans hA.symm) ⟨e1.trans e2.symm⟩).some

/-! ## The map to the Frattini quotient -/

/-- `ρ : Aut(G) → Aut(G/Φ(G))`. -/
def rho (G : Type*) [Group G] : MulAut G →* MulAut (G ⧸ frattini G) where
  toFun α := QuotientGroup.congr (frattini G) (frattini G) α
    (characteristic_iff_map_eq.1 inferInstance α)
  map_one' := by
    ext z
    induction z using QuotientGroup.induction_on
    rfl
  map_mul' α β := by
    ext z
    induction z using QuotientGroup.induction_on
    rfl

theorem rho_mk {G : Type*} [Group G] (α : MulAut G) (g : G) :
    rho G α (QuotientGroup.mk g) = QuotientGroup.mk (α g) := rfl

theorem coatom_of_index_two {G : Type*} [Group G] [Finite G] (K : Subgroup G) (h : K.index = 2) :
    IsCoatom K := by
  refine ⟨fun hK => by rw [hK, index_top] at h; omega, fun L hL => ?_⟩
  have h1 := relIndex_mul_index hL.le
  rw [h] at h1
  have h2 : K.relIndex L ≠ 1 := fun e => hL.not_ge (relIndex_eq_one.1 e)
  have h3 : L.index ∣ 2 := ⟨K.relIndex L, by rw [← h1, mul_comm]⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h4 | h4
  · exact index_eq_one.1 h4
  · rw [h4] at h1
    exact absurd (by omega : K.relIndex L = 1) h2

theorem frattini_le_ker {G : Type*} [Group G] [Finite G] (f : G →* Multiplicative (ZMod 2))
    (hf : Function.Surjective f) : frattini G ≤ f.ker := by
  refine frattini_le_coatom (coatom_of_index_two _ ?_)
  rw [index_ker, MonoidHom.range_eq_top.2 hf, card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

theorem central_sq_mem_frattini {G : Type*} [Group G] (g : G) (hz : g ^ 2 ∈ center G)
    (h4 : (g ^ 2) ^ 2 = 1) : g ^ 2 ∈ frattini G := by
  simp only [frattini, Order.radical, mem_iInf]
  intro M hM
  by_contra hc
  have htop : M ⊔ zpowers (g ^ 2) = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hc ?_)
    rw [h]; exact Subgroup.mem_sup_right (mem_zpowers _)
  have : (zpowers (g ^ 2)).Normal := ⟨fun n hn h => by
    have hn' : n ∈ center G := (zpowers_le.2 hz) hn
    rw [mem_center_iff.1 hn' h, mul_inv_cancel_right]; exact hn⟩
  have hg : g ∈ (M : Set G) * (zpowers (g ^ 2) : Set G) := by
    rw [← mul_normal, htop]; trivial
  obtain ⟨m, hm, w, hw, hmw⟩ := hg
  have hwc : w ∈ center G := (zpowers_le.2 hz) hw
  have hw2 : w ^ 2 = 1 := by
    obtain ⟨n, rfl⟩ := hw
    change ((g ^ 2) ^ n) ^ 2 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h4, one_zpow]
  apply hc
  have : g ^ 2 = m ^ 2 := by
    conv_lhs => rw [← hmw]
    change (m * w) ^ 2 = m ^ 2
    rw [Commute.mul_pow (mem_center_iff.1 hwc m), hw2, mul_one]
  rw [this]; exact pow_mem hm 2

theorem frattini_D4 : frattini D4 = phi.ker := by
  apply le_antisymm
  · intro g hg
    have h1 := frattini_le_ker ((AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative.comp phi)
      (by unfold Function.Surjective; decide) hg
    have h2 := frattini_le_ker ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative.comp phi)
      (by unfold Function.Surjective; decide) hg
    exact MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (Prod.ext h1 h2))
  · intro g hg
    have key : ∀ g : D4, phi g = 1 → g = 1 ∨ g = r 1 ^ 2 := by decide
    rcases key g hg with rfl | rfl
    · exact one_mem _
    · exact central_sq_mem_frattini _ (by rw [mem_center_iff]; decide) (by decide)

theorem mk_eq_iff (x y : D4) :
    (QuotientGroup.mk x : D4 ⧸ frattini D4) = QuotientGroup.mk y ↔ phi x = phi y := by
  rw [QuotientGroup.eq, frattini_D4, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

/-! The same for `C₄ × C₂`. -/

def psi : A →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  MonoidHom.prodMap (par.toAddMonoidHom.toMultiplicative) (MonoidHom.id _)

theorem frattini_A : frattini A = psi.ker := by
  apply le_antisymm
  · intro g hg
    have h1 := frattini_le_ker ((MonoidHom.fst _ _).comp psi)
      (by unfold Function.Surjective; decide) hg
    have h2 := frattini_le_ker ((MonoidHom.snd _ _).comp psi)
      (by unfold Function.Surjective; decide) hg
    exact MonoidHom.mem_ker.2 (Prod.ext h1 h2)
  · intro g hg
    have key : ∀ g : A, psi g = 1 → g = 1 ∨ g = x ^ 2 := by decide
    rcases key g hg with rfl | rfl
    · exact one_mem _
    · exact central_sq_mem_frattini _
        (mem_center_iff.2 fun h => mul_comm _ _) (by decide)

theorem card_range_rho_A : Nat.card (rho A).range = 2 := by
  have mk_eq : ∀ a b : A, (QuotientGroup.mk a : A ⧸ frattini A) = QuotientGroup.mk b
      ↔ psi a = psi b := fun a b => by
    rw [QuotientGroup.eq, frattini_A, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  have ext2 : ∀ α β : MulAut A, psi (α x) = psi (β x) → psi (α y) = psi (β y) →
      rho A α = rho A β := by
    intro α β hx hy
    ext z
    induction z using QuotientGroup.induction_on with
    | _ g =>
      rw [rho_mk, rho_mk, mk_eq, ← normal_form g, map_mul α, map_mul β, map_pow α, map_pow α,
        map_pow β, map_pow β, map_mul psi, map_mul psi, map_pow psi, map_pow psi, map_pow psi,
        map_pow psi, hx, hy]
  have hgood : Good (x * y, y) := by unfold Good; decide
  obtain ⟨β, h1, h2⟩ := exists_aut _ hgood
  have hne : rho A β ≠ 1 := fun h => by
    have := DFunLike.congr_fun h (QuotientGroup.mk x)
    rw [rho_mk, MulAut.one_apply, mk_eq, h1] at this
    exact absurd this (by decide)
  have hall : ∀ α : MulAut A, rho A α = 1 ∨ rho A α = rho A β := by
    intro α
    have hg : Good (α x, α y) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← map_pow]; exact (map_ne_one_iff α α.injective).2 (by decide)
      · rw [← map_pow, show y ^ 2 = 1 by decide, map_one]
      · exact (map_ne_one_iff α α.injective).2 (by decide)
      · rw [← map_pow]; exact α.injective.ne (by decide)
    have key : ∀ u v : A, Good (u, v) →
        (psi u = psi x ∨ psi u = psi (x * y)) ∧ psi v = psi y := by
      unfold Good; decide
    obtain ⟨hu, hv⟩ := key _ _ hg
    rcases hu with hu | hu
    · left
      rw [← map_one (rho A)]
      exact ext2 _ _ hu hv
    · right
      exact ext2 _ _ (by rw [h1, hu]) (by rw [h2, hv])
  have hs : ((rho A).range : Set (MulAut (A ⧸ frattini A))) = {1, rho A β} := by
    ext f
    constructor
    · rintro ⟨α, rfl⟩
      rcases hall α with h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨β, rfl⟩
  change Nat.card ((rho A).range : Set (MulAut (A ⧸ frattini A))) = 2
  rw [Nat.card_coe_set_eq, hs, Set.ncard_pair (Ne.symm hne)]

theorem card_range_rho_D4 : Nat.card (rho D4).range = 2 := by
  have hne : rho D4 (affine 1 1) ≠ 1 := fun h => by
    have := DFunLike.congr_fun h (QuotientGroup.mk (sr 0))
    rw [rho_mk, MulAut.one_apply, mk_eq_iff] at this
    change phi (sr ((1 : ZMod 4) * 0 + 1)) = phi (sr 0) at this
    exact absurd this (by decide)
  have hall : ∀ α : MulAut D4, rho D4 α = 1 ∨ rho D4 α = rho D4 (affine 1 1) := by
    intro α
    obtain ⟨u, b, rfl⟩ := aut_eq_affine α
    have key : ∀ (u : (ZMod 4)ˣ) (b : ZMod 4), (∀ g, phi (affine u b g) = phi g) ∨
        ∀ g, phi (affine u b g) = phi (affine 1 1 g) := by
      unfold affine; decide
    rcases key u b with h | h
    · left
      ext z
      induction z using QuotientGroup.induction_on with
      | _ g => rw [rho_mk, MulAut.one_apply, mk_eq_iff, h]
    · right
      ext z
      induction z using QuotientGroup.induction_on with
      | _ g => rw [rho_mk, rho_mk, mk_eq_iff, h]
  have hs : ((rho D4).range : Set (MulAut (D4 ⧸ frattini D4))) = {1, rho D4 (affine 1 1)} := by
    ext f
    constructor
    · rintro ⟨α, rfl⟩
      rcases hall α with h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨_, rfl⟩
  change Nat.card ((rho D4).range : Set (MulAut (D4 ⧸ frattini D4))) = 2
  rw [Nat.card_coe_set_eq, hs, Set.ncard_pair (Ne.symm hne)]

noncomputable def eV : D4 ⧸ frattini D4 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  ((QuotientGroup.quotientMulEquivOfEq frattini_D4).trans
    (QuotientGroup.quotientKerEquivOfSurjective phi phi_surj)).trans
      (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))

theorem eV_mk (g : D4) : eV (QuotientGroup.mk g) =
    MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2) (phi g) := rfl

/-- The linear map of `D₄/Φ` that exchanges the classes of `r` and `s`. -/
noncomputable def tau : MulAut (D4 ⧸ frattini D4) :=
  eV.trans (MulEquiv.prodComm.trans eV.symm)

theorem gen_iff (a b : D4) : Subgroup.closure {a, b} = ⊤ ↔ ¬ Commute a b := by
  constructor
  · intro h hab
    have hc : ∀ z ∈ Subgroup.closure {a, b}, ∀ w ∈ Subgroup.closure {a, b}, z * w = w * z := by
      have := isMulCommutative_closure (G := D4) (k := {a, b}) (by
        rintro z (rfl | rfl) w (rfl | rfl) _
        exacts [Commute.refl _, hab, hab.symm, Commute.refl _])
      intro z hz w hw
      exact congrArg Subtype.val (this.is_comm.comm ⟨z, hz⟩ ⟨w, hw⟩)
    rw [h] at hc
    exact absurd (hc (r 1) (mem_top _) (sr 0) (mem_top _)) (by decide)
  · intro h
    have key : ∀ a b : D4, a * b ≠ b * a →
        ∀ g : D4, ∃ i j k : Fin 4, g = a ^ (i : ℕ) * b ^ (j : ℕ) * (a * b) ^ (k : ℕ) := by
      decide +kernel
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨i, j, k, rfl⟩ := key a b h g
    have ha : a ∈ Subgroup.closure {a, b} := subset_closure (by simp)
    have hb : b ∈ Subgroup.closure {a, b} := subset_closure (by simp)
    exact mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (pow_mem (mul_mem ha hb) _)

/-- A rotation. -/
def Rot (g : D4) : Prop := ∃ i, g = r i

instance : DecidablePred Rot := fun g => inferInstanceAs (Decidable (∃ i, g = r i))

/-- `grp.pgroups.false-aut-maps-onto-gl.witness`. -/
theorem aut_maps_onto_gl :
    Nat.card (rho D4).range = 2 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    Nat.card (MulAut (D4 ⧸ frattini D4)) = 6 ∧
    Nonempty (D4 ⧸ frattini D4 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    tau (QuotientGroup.mk (r 1)) = QuotientGroup.mk (sr 0) ∧
    tau (QuotientGroup.mk (sr 0)) = QuotientGroup.mk (r 1) ∧
    (∀ g : D4, (QuotientGroup.mk g : D4 ⧸ frattini D4) = QuotientGroup.mk (r 1) ↔
      g = r 1 ∨ g = r 3) ∧
    (∀ g : D4, (QuotientGroup.mk g : D4 ⧸ frattini D4) = QuotientGroup.mk (sr 0) ↔
      g = sr 0 ∨ g = r 2 * sr 0) ∧
    orderOf (r 1 : D4) = 4 ∧ orderOf (r 3 : D4) = 4 ∧ orderOf (sr 0 : D4) = 2 ∧
    orderOf (r 2 * sr 0 : D4) = 2 ∧
    (∀ α : MulAut D4, rho D4 α ≠ tau) ∧
    Nat.card (rho A).range = 2 ∧
    Subgroup.closure {(sr 0 : D4), r 1} = ⊤ ∧ (sr 0 : D4) ^ 2 = 1 ∧ (r 1 : D4) ^ 2 ≠ 1 ∧
    (¬ ∃ f : D4 →* D4, f (r 1) = sr 0 ∧ f (sr 0) = r 1) ∧
    Nat.card {w : D4 × D4 // Subgroup.closure {w.1, w.2} = ⊤} = 24 ∧ Nat.card (MulAut D4) = 8 ∧
    (∀ a b c d : D4, Subgroup.closure {a, b} = ⊤ → Subgroup.closure {c, d} = ⊤ →
      ((∃ α : MulAut D4, α a = c ∧ α b = d) ↔ (Rot a ↔ Rot c) ∧ (Rot b ↔ Rot d))) ∧
    (∀ a b : D4, Subgroup.closure {a, b} = ⊤ → ¬ (Rot a ∧ Rot b)) ∧
    Subgroup.closure {(r 1 : D4), sr 0} = ⊤ ∧ Subgroup.closure {(sr 0 : D4), sr 1} = ⊤ ∧
    ¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      Function.Surjective (rho G) := by
  have hGL : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]; rfl
  have hV : Nat.card (MulAut (D4 ⧸ frattini D4)) = 6 := by
    rw [Nat.card_congr (MulAut.congr eV).toEquiv,
      (cyclic_and_rank_two.{0} Nat.prime_two).2.2.1]
    rfl
  have t1 : tau (QuotientGroup.mk (r 1)) = QuotientGroup.mk (sr 0) := by
    apply eV.injective
    change eV (eV.symm (MulEquiv.prodComm (eV (QuotientGroup.mk (r 1))))) = _
    rw [eV.apply_symm_apply, eV_mk, eV_mk]; decide
  have t2 : tau (QuotientGroup.mk (sr 0)) = QuotientGroup.mk (r 1) := by
    apply eV.injective
    change eV (eV.symm (MulEquiv.prodComm (eV (QuotientGroup.mk (sr 0))))) = _
    rw [eV.apply_symm_apply, eV_mk, eV_mk]; decide
  have hnt : ∀ α : MulAut D4, rho D4 α ≠ tau := fun α h => by
    have := DFunLike.congr_fun h (QuotientGroup.mk (r 1))
    rw [t1, rho_mk, mk_eq_iff] at this
    have key : ∀ g : D4, (g = r 1 ∨ g = r 3) → phi g ≠ phi (sr 0) := by decide
    exact key _ (image_r α) this
  have ho : ∀ g : D4, g ^ 2 ≠ 1 → g ^ 4 = 1 → orderOf g = 4 := fun g h2 h4 =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  have ho2 : ∀ g : D4, g ≠ 1 → g ^ 2 = 1 → orderOf g = 2 := fun g h1 h2 => orderOf_eq_prime h2 h1
  have hcnt : Nat.card {w : D4 × D4 // Subgroup.closure {w.1, w.2} = ⊤} = 24 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun w : D4 × D4 => w.1 * w.2 ≠ w.2 * w.1) fun w => gen_iff w.1 w.2),
      Nat.card_eq_fintype_card]
    decide
  have horb : ∀ a b c d : D4, Subgroup.closure {a, b} = ⊤ → Subgroup.closure {c, d} = ⊤ →
      ((∃ α : MulAut D4, α a = c ∧ α b = d) ↔ (Rot a ↔ Rot c) ∧ (Rot b ↔ Rot d)) := by
    intro a b c d h1 h2
    constructor
    · rintro ⟨α, rfl, rfl⟩
      obtain ⟨u, k, rfl⟩ := aut_eq_affine α
      have key : ∀ (u : (ZMod 4)ˣ) (k : ZMod 4) (g : D4), Rot g ↔ Rot (affine u k g) := by
        unfold affine; decide
      exact ⟨key u k a, key u k b⟩
    · intro h
      have key : ∀ a b c d : D4, a * b ≠ b * a → c * d ≠ d * c → (Rot a ↔ Rot c) →
          (Rot b ↔ Rot d) → ∃ (u : (ZMod 4)ˣ) (k : ZMod 4), affine u k a = c ∧ affine u k b = d := by
        unfold affine; decide +kernel
      obtain ⟨u, k, hk⟩ := key a b c d ((gen_iff a b).1 h1) ((gen_iff c d).1 h2) h.1 h.2
      exact ⟨affine u k, hk⟩
  have hrr : ∀ a b : D4, Subgroup.closure {a, b} = ⊤ → ¬ (Rot a ∧ Rot b) := by
    rintro a b h ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    refine (gen_iff _ _).1 h ?_
    change r i * r j = r j * r i
    rw [r_mul_r, r_mul_r, add_comm]
  have hg : ∀ a b : D4, a * b ≠ b * a → Subgroup.closure {a, b} = ⊤ := fun a b h => (gen_iff a b).2 h
  refine ⟨card_range_rho_D4, hGL, hV, ⟨eV⟩, t1, t2, ?_, ?_,
    ho _ (by decide) (by decide), ho _ (by decide) (by decide),
    ho2 _ (by decide) (by decide), ho2 _ (by decide) (by decide), hnt, card_range_rho_A,
    hg _ _ (by decide), by decide, by decide, ?_, hcnt, card_aut_D4, horb, hrr,
    hg _ _ (by decide), hg _ _ (by decide), fun h => ?_⟩
  · intro g
    rw [mk_eq_iff]; revert g; decide
  · intro g
    rw [mk_eq_iff]; revert g; decide
  · rintro ⟨f, h1, h2⟩
    have := congrArg f (show (sr 0 : D4) ^ 2 = 1 by decide)
    rw [map_pow, h2, map_one] at this
    exact absurd this (by decide)
  · have hp : IsPGroup 2 D4 := IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
    obtain ⟨α, hα⟩ := h 2 Nat.prime_two D4 hp tau
    exact hnt α hα

/-! ## Non-abelian automorphism groups of abelian `p`-groups -/

def upper (p : ℕ) : GL (Fin 2) (ZMod p) where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def lower (p : ℕ) : GL (Fin 2) (ZMod p) where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `grp.pgroups.false-aut-of-abelian-is-abelian.witness`. -/
theorem aut_of_abelian :
    Nonempty (MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃* Equiv.Perm (Fin 3)) ∧
    Nonempty (MulAut A ≃* DihedralGroup 4) ∧
    (∀ p : ℕ, p.Prime →
      Nonempty (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* GL (Fin 2) (ZMod p)) ∧
      (upper p).val = !![1, 1; 0, 1] ∧ (lower p).val = !![1, 0; 1, 1] ∧
      (upper p * lower p).val = !![2, 1; 1, 1] ∧ (lower p * upper p).val = !![1, 1; 1, 2] ∧
      (2 : ZMod p) ≠ 1 ∧ ¬ Commute (upper p) (lower p) ∧
      ¬ ∀ f g : MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)), Commute f g) ∧
    ¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [CommGroup G] [Finite G], IsPGroup p G →
      ∀ f g : MulAut G, Commute f g := by
  have main : ∀ p : ℕ, p.Prime →
      Nonempty (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* GL (Fin 2) (ZMod p)) ∧
      (upper p).val = !![1, 1; 0, 1] ∧ (lower p).val = !![1, 0; 1, 1] ∧
      (upper p * lower p).val = !![2, 1; 1, 1] ∧ (lower p * upper p).val = !![1, 1; 1, 2] ∧
      (2 : ZMod p) ≠ 1 ∧ ¬ Commute (upper p) (lower p) ∧
      ¬ ∀ f g : MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)), Commute f g := by
    intro p hp
    have := Fact.mk hp
    obtain ⟨e⟩ := (cyclic_and_rank_two.{0} hp).2.1
    have h1 : (upper p * lower p).val = !![2, 1; 1, 1] := by
      change !![1, 1; 0, 1] * !![1, 0; 1, 1] = (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p))
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    have h2 : (lower p * upper p).val = !![1, 1; 1, 2] := by
      change !![1, 0; 1, 1] * !![1, 1; 0, 1] = (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p))
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    have h21 : (2 : ZMod p) ≠ 1 := fun h => by
      refine one_ne_zero (α := ZMod p) ?_
      linear_combination h
    have hnc : ¬ Commute (upper p) (lower p) := fun h => by
      have := congrArg Units.val h.eq
      rw [h1, h2] at this
      exact h21 (congrFun (congrFun this 0) 0)
    refine ⟨⟨e⟩, rfl, rfl, h1, h2, h21, hnc, fun h => hnc ?_⟩
    have := (h (e.symm (upper p)) (e.symm (lower p))).map e
    simpa using this
  refine ⟨(cyclic_and_rank_two.{0} Nat.prime_two).2.2.2 rfl, c4_times_c2_acts_on_a_square, main,
    fun h => ?_⟩
  have hp : IsPGroup 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card]; rfl)
  exact (main 2 Nat.prime_two).2.2.2.2.2.2.2 (h 2 Nat.prime_two _ hp)

/-! ## The central product `D₄ ∘ D₄` -/

/-- `(a, b, c, d, z)`, two copies of the Heisenberg group over `F₂` with a common centre. -/
def M := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

instance : DecidableEq M := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
instance : Fintype M := inferInstanceAs (Fintype (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
instance : Mul M := ⟨fun x y => (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1,
  x.2.2.2.2 + y.2.2.2.2 + x.1 * y.2.1 + x.2.2.1 * y.2.2.2.1)⟩
instance : One M := ⟨(0, 0, 0, 0, 0)⟩
instance : Inv M := ⟨fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1,
  x.2.2.2.2 + x.1 * x.2.1 + x.2.2.1 * x.2.2.2.1)⟩
instance : Group M := Group.ofLeftAxioms
  (fun a b c => by
    refine Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _)
      (Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) ?_)))
    change a.2.2.2.2 + b.2.2.2.2 + a.1 * b.2.1 + a.2.2.1 * b.2.2.2.1 + c.2.2.2.2
        + (a.1 + b.1) * c.2.1 + (a.2.2.1 + b.2.2.1) * c.2.2.2.1
      = a.2.2.2.2 + (b.2.2.2.2 + c.2.2.2.2 + b.1 * c.2.1 + b.2.2.1 * c.2.2.2.1)
        + a.1 * (b.2.1 + c.2.1) + a.2.2.1 * (b.2.2.2.1 + c.2.2.2.1)
    ring)
  (by decide) (by decide)

def z : M := (0, 0, 0, 0, 1)
def m1 : M := (1, 0, 0, 0, 0)
def m2 : M := (0, 1, 0, 0, 0)

/-- The Heisenberg coordinates of `rⁱ` and `s rⁱ`. -/
def co : D4 → ZMod 2 × ZMod 2 × ZMod 2
  | r i => (par i, par i, if i = 1 ∨ i = 2 then 1 else 0)
  | sr i => (1 + par i, par i, if i = 2 ∨ i = 3 then 1 else 0)

def pr : D4 × D4 →* M where
  toFun w := ((co w.1).1, (co w.1).2.1, (co w.2).1, (co w.2).2.1, (co w.1).2.2 + (co w.2).2.2)
  map_one' := rfl
  map_mul' := by
    have h1 : ∀ a b : D4, co (a * b) = ((co a).1 + (co b).1, (co a).2.1 + (co b).2.1,
        (co a).2.2 + (co b).2.2 + (co a).1 * (co b).2.1) := by decide
    intro u v
    rw [Prod.fst_mul, Prod.snd_mul, h1, h1]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    change _ = _ + _ + (co u.1).1 * (co v.1).2.1 + (co u.2).1 * (co v.2).2.1
    ring

theorem pr_surj : Function.Surjective pr := by
  unfold Function.Surjective; decide +kernel

/-- The diagonal centre that is factored out. -/
abbrev N : Subgroup (D4 × D4) := zpowers (r 2, r 2)

instance : N.Normal := ⟨fun n hn g => by
  have hc : (r 2, r 2) ∈ center (D4 × D4) := by
    have h : ∀ g : D4, g * r 2 = r 2 * g := by decide
    exact mem_center_iff.2 fun g => Prod.ext (h g.1) (h g.2)
  have hn' : n ∈ center (D4 × D4) := (zpowers_le.2 hc) hn
  rw [mem_center_iff.1 hn' g, mul_inv_cancel_right]; exact hn⟩

theorem ker_pr : pr.ker = N := by
  apply le_antisymm
  · intro w hw
    have key : ∀ w : D4 × D4, pr w = 1 → w = 1 ∨ w = (r 2, r 2) := by decide +kernel
    rcases key w hw with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · refine zpowers_le.2 (MonoidHom.mem_ker.2 ?_)
    decide

noncomputable def eM : (D4 × D4) ⧸ N ≃* M :=
  (QuotientGroup.quotientMulEquivOfEq ker_pr.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective pr pr_surj)

theorem M_card : Nat.card M = 32 := by rw [Nat.card_eq_fintype_card]; rfl

theorem M_center (g : M) : g ∈ center M ↔ g = 1 ∨ g = z := by
  rw [mem_center_iff]; revert g; decide +kernel

theorem M_commutator : commutator M = center M := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [M_center]
    have key : ∀ a b : M, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = z := by
      simp only [commutatorElement_def]; decide +kernel
    exact key a b
  · intro g hg
    rcases (M_center g).1 hg with rfl | rfl
    · exact one_mem _
    · have : z = ⁅m1, m2⁆ := by
        simp only [commutatorElement_def]; decide
      rw [this]; exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem M_abelian_le (B : Subgroup M) (hB : ∀ a ∈ B, ∀ b ∈ B, Commute a b) : Nat.card B ≤ 8 := by
  by_contra h
  have big : ∀ s : Finset M, s.card ≤ 4 → ∃ b ∈ B, b ∉ s := fun s hs => by
    by_contra hc
    push Not at hc
    have h1 := Set.ncard_le_ncard (show (B : Set M) ⊆ (s : Set M) from fun b hb => hc b hb)
      s.finite_toSet
    rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
    change Nat.card B ≤ s.card at h1
    omega
  obtain ⟨a, ha, ha'⟩ := big {1, z} ((Finset.card_le_two).trans (by omega))
  obtain ⟨b, hb, hb'⟩ := big {1, z, a, a * z} Finset.card_le_four
  have key : ∀ a b : M, a ∉ ({1, z} : Finset M) → a * b = b * a → b ∉ ({1, z, a, a * z} : Finset M) →
      (Finset.univ.filter fun c : M => a * c = c * a ∧ b * c = c * b).card ≤ 8 := by
    decide +kernel
  have h8 := key a b ha' (hB a ha b hb) hb'
  have h1 := Set.ncard_le_ncard
    (show (B : Set M) ⊆ ((Finset.univ.filter fun c : M => a * c = c * a ∧ b * c = c * b) : Set M)
      from fun c hc => by
        rw [Finset.coe_filter]
        exact ⟨Finset.mem_univ _, hB a ha c hc, hB b hb c hc⟩) (Finset.finite_toSet _)
  rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  change Nat.card B ≤ _ at h1
  omega

theorem M_max (B : Subgroup M) (hB : ∀ a ∈ B, ∀ b ∈ B, Commute a b)
    (hmax : ∀ C : Subgroup M, (∀ a ∈ C, ∀ b ∈ C, Commute a b) → B ≤ C → C = B) :
    Nat.card B = 8 := by
  have ext1 : ∀ c : M, (∀ a ∈ B, Commute c a) → c ∈ B := by
    intro c hc
    have hcomm : ∀ u ∈ insert c (B : Set M), ∀ v ∈ insert c (B : Set M), u * v = v * u := by
      rintro u (rfl | hu) v (rfl | hv)
      exacts [rfl, hc v hv, (hc u hu).symm, hB u hu v hv]
    have := isMulCommutative_closure (G := M) (k := insert c (B : Set M))
      (fun u hu v hv _ => hcomm u hu v hv)
    have h := hmax (Subgroup.closure (insert c (B : Set M)))
      (fun u hu v hv => congrArg Subtype.val (this.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩))
      (fun b hb => subset_closure (Or.inr hb))
    rw [← h]; exact subset_closure (Or.inl rfl)
  have hz : z ∈ B := ext1 z fun a _ => by
    have : ∀ a : M, z * a = a * z := by decide
    exact this a
  have h8 := M_abelian_le B hB
  have hd : Nat.card B ∣ 2 ^ 5 := by
    have := card_subgroup_dvd_card B
    rwa [M_card] at this
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hk3 : k ≤ 3 := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 4 ≤ k by omega)
    omega
  by_contra hne
  have h4 : Nat.card B ≤ 4 := by
    rw [hk']
    have : k ≠ 3 := fun e => hne (by rw [hk', e]; rfl)
    exact Nat.pow_le_pow_right (by omega) (show k ≤ 2 by omega)
  have : ∃ a ∈ B, (B : Set M) ⊆ ({1, z, a, a * z} : Finset M) := by
    by_cases h : ∃ a ∈ B, a ∉ ({1, z} : Finset M)
    · obtain ⟨a, ha, ha'⟩ := h
      refine ⟨a, ha, ?_⟩
      have hsub : ((({1, z, a, a * z} : Finset M)) : Set M) ⊆ (B : Set M) := by
        intro c hc
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl
        exacts [one_mem B, hz, ha, mul_mem ha hz]
      have hc4 : ∀ a : M, a ∉ ({1, z} : Finset M) → ({1, z, a, a * z} : Finset M).card = 4 := by
        decide
      have := Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_coe_finset, hc4 a ha', ← Nat.card_coe_set_eq]; exact h4) (Set.toFinite _)
      exact this.symm.subset
    · push Not at h
      refine ⟨1, one_mem _, fun b hb => ?_⟩
      have := h b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      rcases this with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
  obtain ⟨a, ha, hsub⟩ := this
  have key : ∀ a : M, ∃ c : M, a * c = c * a ∧ c ∉ ({1, z, a, a * z} : Finset M) := by
    decide +kernel
  obtain ⟨c, hac, hc⟩ := key a
  refine hc (hsub (ext1 c fun b hb => ?_))
  have hb' := hsub hb
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hb'
  have hcz : Commute c z := by
    have : ∀ a : M, a * z = z * a := by decide
    exact this c
  rcases hb' with rfl | rfl | rfl | rfl
  exacts [Commute.one_right c, hcz, hac.symm, Commute.mul_right hac.symm hcz]

/-- `grp.pgroups.false-abelian-subgroup-of-index-p.witness`: `D₄ ∘ D₄ = (D₄ × D₄)/⟨(r², r²)⟩`. -/
theorem abelian_subgroup_of_index_p :
    Nat.card ((D4 × D4) ⧸ N) = 2 ^ 5 ∧
    -- it is a central product of two copies of `D₄`
    (∃ i j : D4 →* (D4 × D4) ⧸ N, (∀ a, i a = QuotientGroup.mk (a, 1)) ∧
      (∀ b, j b = QuotientGroup.mk (1, b)) ∧ Function.Injective i ∧ Function.Injective j ∧
      (∀ a b, Commute (i a) (j b)) ∧ i (r 2) = j (r 2) ∧ i.range ⊔ j.range = ⊤) ∧
    -- extraspecial
    Nat.card (center ((D4 × D4) ⧸ N)) = 2 ∧
    commutator ((D4 × D4) ⧸ N) = center ((D4 × D4) ⧸ N) ∧
    (∀ g : (D4 × D4) ⧸ N, g ^ 2 ∈ center ((D4 × D4) ⧸ N)) ∧
    (∀ B : Subgroup ((D4 × D4) ⧸ N), (∀ a ∈ B, ∀ b ∈ B, Commute a b) →
      (∀ C : Subgroup ((D4 × D4) ⧸ N), (∀ a ∈ C, ∀ b ∈ C, Commute a b) → B ≤ C → C = B) →
      Nat.card B = 2 ^ 3) ∧
    (¬ ∃ B : Subgroup ((D4 × D4) ⧸ N), (∀ a ∈ B, ∀ b ∈ B, Commute a b) ∧ B.index = 2) ∧
    ¬ ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G], Nat.card G = p ^ 5 →
      ∃ B : Subgroup G, (∀ a ∈ B, ∀ b ∈ B, Commute a b) ∧ B.index = p := by
  have hc : Nat.card ((D4 × D4) ⧸ N) = 2 ^ 5 := by
    rw [Nat.card_congr eM.toEquiv, M_card]; rfl
  have hcen : ∀ g : (D4 × D4) ⧸ N, g ∈ center _ ↔ eM g ∈ center M := fun g => by
    rw [mem_center_iff, mem_center_iff]
    constructor
    · intro h m
      obtain ⟨k, rfl⟩ := eM.surjective m
      rw [← map_mul, ← map_mul, h]
    · intro h k
      apply eM.injective
      rw [map_mul, map_mul, h]
  have hmap : (center ((D4 × D4) ⧸ N)).map eM.toMonoidHom = center M := by
    ext m
    obtain ⟨k, rfl⟩ := eM.surjective m
    rw [← hcen]
    exact mem_map_iff_mem (show Function.Injective eM.toMonoidHom from eM.injective)
  have himg : ∀ B : Subgroup ((D4 × D4) ⧸ N), (∀ a ∈ B, ∀ b ∈ B, Commute a b) →
      ∀ a ∈ B.map eM.toMonoidHom, ∀ b ∈ B.map eM.toMonoidHom, Commute a b := by
    rintro B hB _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hB a ha b hb).map eM.toMonoidHom
  have hcardm : ∀ B : Subgroup ((D4 × D4) ⧸ N), Nat.card (B.map eM.toMonoidHom) = Nat.card B :=
    fun B => card_map_of_injective eM.injective
  have hidx : ¬ ∃ B : Subgroup ((D4 × D4) ⧸ N),
      (∀ a ∈ B, ∀ b ∈ B, Commute a b) ∧ B.index = 2 := by
    rintro ⟨B, hB, h2⟩
    have h1 := B.card_mul_index
    rw [h2, hc] at h1
    have h3 := M_abelian_le _ (himg B hB)
    rw [hcardm] at h3
    omega
  let i : D4 →* (D4 × D4) ⧸ N := (QuotientGroup.mk' N).comp (MonoidHom.inl D4 D4)
  let j : D4 →* (D4 × D4) ⧸ N := (QuotientGroup.mk' N).comp (MonoidHom.inr D4 D4)
  have hie : ∀ a, eM (i a) = pr (a, 1) := fun _ => rfl
  have hje : ∀ a, eM (j a) = pr (1, a) := fun _ => rfl
  refine ⟨hc, ⟨i, j, fun _ => rfl, fun _ => rfl, ?_, ?_, fun a b => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    hidx, fun h => ?_⟩
  · intro a b h
    have key : ∀ a b : D4, pr (a, 1) = pr (b, 1) → a = b := by decide +kernel
    exact key a b (by rw [← hie, ← hie, h])
  · intro a b h
    have key : ∀ a b : D4, pr (1, a) = pr (1, b) → a = b := by decide +kernel
    exact key a b (by rw [← hje, ← hje, h])
  · exact Commute.map (show Commute ((a, 1) : D4 × D4) (1, b) from
      Prod.ext (by simp) (by simp)) (QuotientGroup.mk' N)
  · apply eM.injective
    rw [hie, hje]; decide
  · refine eq_top_iff.2 fun g _ => ?_
    induction g using QuotientGroup.induction_on with
    | _ w =>
      have : (QuotientGroup.mk w : (D4 × D4) ⧸ N) = i w.1 * j w.2 := by
        change _ = QuotientGroup.mk ((w.1, 1) * (1, w.2))
        rw [Prod.mk_mul_mk, mul_one, one_mul]
      rw [this]
      exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ⟨_, rfl⟩)
  · rw [← card_map_of_injective (f := eM.toMonoidHom) eM.injective, hmap]
    have : (center M : Set M) = {1, z} := by
      ext g; exact M_center g
    change Nat.card (center M : Set M) = 2
    rw [Nat.card_coe_set_eq, this, Set.ncard_pair (by decide)]
  · have hcm : (commutator ((D4 × D4) ⧸ N)).map eM.toMonoidHom = commutator M := by
      rw [_root_.commutator_def, _root_.commutator_def, map_commutator,
        map_top_of_surjective eM.toMonoidHom eM.surjective]
    exact map_injective (f := eM.toMonoidHom) eM.injective
      (hcm.trans (M_commutator.trans hmap.symm))
  · intro g
    rw [hcen, map_pow, M_center]
    have : ∀ m : M, m ^ 2 = 1 ∨ m ^ 2 = z := by decide
    exact this _
  · intro B hB hmax
    rw [← hcardm B]
    refine M_max _ (himg B hB) fun C hC hle => ?_
    have h1 : B ≤ C.comap eM.toMonoidHom := map_le_iff_le_comap.1 hle
    have h2 := hmax (C.comap eM.toMonoidHom) (fun a ha b hb => eM.injective (by
      rw [map_mul, map_mul]; exact hC _ ha _ hb)) h1
    rw [← h2, map_comap_eq_self_of_surjective (show Function.Surjective eM.toMonoidHom from
      eM.surjective)]
  · exact hidx (h 2 Nat.prime_two _ hc)

end Arche.Lessons.Sol.L5.C16
