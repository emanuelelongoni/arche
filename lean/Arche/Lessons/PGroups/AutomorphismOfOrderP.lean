import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Arche.Lessons.PGroups.CentralShears
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! # An automorphism of order `p` of a finite `p`-group of order at least `p²` -/

namespace Arche.Lessons.PGroups.AutomorphismOfOrderP

open Subgroup
open Arche.Lessons.PGroups.AutOnFrattiniQuotient (ρ free_action_on_generating_tuples)

variable {G : Type*} {p : ℕ}

section Shear

variable [Group G] [Finite G]

/-- `grp.pgroups.automorphism-of-order-p.proof-shear-along-a-maximal-subgroup`: one shear
`g ↦ g z^{λ(g)}` for every finite `p`-group of order at least `p²`. -/
theorem shear_along_a_maximal_subgroup (hp : p.Prime) (hG : IsPGroup p G)
    (h2 : p ^ 2 ≤ Nat.card G) : ∃ α : MulAut G, orderOf α = p := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  have h1p : p < Nat.card G := lt_of_lt_of_le (by nlinarith [hp.two_le]) h2
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (hp.one_lt.trans h1p)
  -- a maximal subgroup `M`, normal of index `p`
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  have := hG.isNilpotent
  have hi : M.index = p := hG.isCoatom_iff_index_eq_prime.1 hM
  have hN : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  -- `λ : G → ℤ/p` with kernel `M`
  have hq : Nat.card (G ⧸ M) = p := hi
  have hz : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : G ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hq hz
  let l : G →* Multiplicative (ZMod p) := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hl (g : G) : l g = 1 ↔ g ∈ M := by
    change e (g : G ⧸ M) = 1 ↔ _
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  -- `M` is not trivial, so it contains a central `z` of order `p`
  have hM1 : M ≠ ⊥ := by
    rintro rfl
    rw [index_bot] at hi
    exact h1p.ne' hi
  obtain ⟨⟨z, hzm⟩, hz⟩ :=
    exists_prime_orderOf_dvd_card' p (PCentre.normalClasses hn M hM1).1
  rw [Subgroup.orderOf_mk] at hz
  obtain ⟨hzM, hzc⟩ := mem_inf.1 hzm
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact hp.one_lt.ne (by simpa using hz)
  have hl1 : l ≠ 1 := fun h => hM.1 (eq_top_iff.2 fun g _ => (hl g).1 (by rw [h]; rfl))
  obtain ⟨α, -, -, -, -, h⟩ := (CentralShears.powersAddTheDisplacement G hn).1 z hzc
    (by rw [← hz]; exact pow_orderOf_eq_one z) l ((hl z).2 hzM)
  exact ⟨α, h (by tauto)⟩

end Shear

section Cases

/-- The cyclic case: `g ↦ g^u` with `u = 1 + p^{n-1}`. -/
theorem cyclic_case [CommGroup G] [Finite G] [IsCyclic G] {n : ℕ} (hp : p.Prime)
    (hn : Nat.card G = p ^ n) (h2 : 2 ≤ n) :
    ∃ α : MulAut G, orderOf α = p ∧ ∀ g, α g = g ^ (1 + p ^ (n - 1)) := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hgen : ∀ y : G, y ∈ zpowers x := fun y => by
    have : zpowers x = ⊤ := by rw [← card_eq_iff_eq_top, Nat.card_zpowers, hx]
    exact this ▸ mem_top y
  rw [hn] at hx
  set q := p ^ (n - 1) with hq
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hqq : p ^ n ∣ q * q := by
    rw [hq, ← pow_add]; exact pow_dvd_pow p (by omega)
  have hpn : p ^ n = p * q := by rw [hq, ← pow_succ']; congr 1; omega
  have hu : (Nat.card G).Coprime (1 + q) := by
    rw [hn]
    refine Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left hpq).1 h))
  let α : MulAut G := MulEquiv.ofBijective (powMonoidHom (1 + q)) (powCoprime hu).bijective
  have hα (g : G) : α g = g ^ (1 + q) := rfl
  -- `u^k ≡ 1 + k p^{n-1}` modulo `p^n`
  have cong (k : ℕ) : (1 + q) ^ k ≡ 1 + k * q [MOD p ^ n] := by
    induction k with
    | zero => simpa using Nat.ModEq.refl 1
    | succ k ih =>
      rw [pow_succ]
      refine (ih.mul_right _).trans ?_
      rw [show (1 + k * q) * (1 + q) = 1 + (k + 1) * q + k * (q * q) by ring]
      simpa using (Nat.ModEq.refl (1 + (k + 1) * q)).add
        ((Nat.modEq_zero_iff_dvd.2 (hqq.mul_left k)))
  have hpow (k : ℕ) (g : G) : (α ^ k) g = g ^ (1 + q) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hα, ← pow_mul, pow_succ]
  have key (k : ℕ) : α ^ k = 1 ↔ p ∣ k := by
    have h1 : α ^ k = 1 ↔ x ^ (1 + q) ^ k = x ^ 1 := by
      rw [pow_one]
      constructor
      · intro h; rw [← hpow, h]; rfl
      · intro h
        ext g
        obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hgen g)
        rw [map_zpow, hpow, h]; rfl
    rw [h1, pow_eq_pow_iff_modEq, hx]
    constructor
    · intro h
      have h3 := Nat.ModEq.add_left_cancel' 1 (((cong k).symm.trans h : 1 + k * q ≡ 1 + 0 [MOD _]))
      rw [Nat.modEq_zero_iff_dvd, hpn] at h3
      exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos _) h3
    · intro h
      refine (cong k).trans ?_
      have : k * q ≡ 0 [MOD p ^ n] := Nat.modEq_zero_iff_dvd.2 (hpn ▸ Nat.mul_dvd_mul_right h q)
      simpa using this.add_left 1
  exact ⟨α, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key p).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one α)), hα⟩

/-- The abelian case that is not cyclic: `x₁^a b ↦ x₁^a w^a b`, with `w` of order `p` in the second
cyclic factor. -/
theorem noncyclic_case [CommGroup G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (hc : ¬ IsCyclic G) : ∃ α : MulAut G, orderOf α = p := by
  classical
  have := Fact.mk hp
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hfin (k : ι) : Finite (Multiplicative (ZMod (n k))) := by
    have : NeZero (n k) := ⟨by have := hn k; omega⟩
    infer_instance
  -- there are two factors
  have h2 : ∃ i j : ι, i ≠ j := by
    by_contra! h
    refine hc ?_
    rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i⟩⟩
    · exact isCyclic_of_surjective e.symm e.symm.surjective
    · have : Unique ι := ⟨⟨i⟩, fun j => h j i⟩
      let f := (MulEquiv.piUnique fun i => Multiplicative (ZMod (n i))).symm.trans e.symm
      exact isCyclic_of_surjective f f.surjective
  obtain ⟨i, j, hij⟩ := h2
  -- the order of each factor is divisible by `p`
  have hdvd (k : ι) : p ∣ n k := by
    let f : Multiplicative (ZMod (n k)) →* G :=
      e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (n i))) k)
    have hf : Function.Injective f := e.symm.injective.comp
      (Pi.mulSingle_injective (M := fun i => Multiplicative (ZMod (n i))) k)
    obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p)).1 (hG.of_injective f hf)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hm
    have : m ≠ 0 := by rintro rfl; exact (hn k).ne' (by simpa using hm)
    exact hm ▸ dvd_pow_self p this
  -- `w`, of order `p` in the second factor
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative (ZMod (n j))) p (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact hdvd j)
  have hwp : w ^ p = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
  -- `a ↦ w^a` is well defined modulo the order of `x₁`
  have hw0 : zmultiplesHom (ZMod (n j)) w.toAdd (n i : ℤ) = 0 := by
    obtain ⟨c, hc⟩ := hdvd i
    have : p • w.toAdd = 0 := congrArg Multiplicative.toAdd hwp
    rw [zmultiplesHom_apply, natCast_zsmul, hc, mul_comm, mul_nsmul', this, nsmul_zero]
  let χ : Multiplicative (ZMod (n i)) →* Multiplicative (ZMod (n j)) :=
    AddMonoidHom.toMultiplicative (ZMod.lift (n i) ⟨zmultiplesHom _ w.toAdd, hw0⟩)
  have hχ : χ (.ofAdd 1) = w := by
    have h1 := ZMod.lift_coe (n i) ⟨zmultiplesHom (ZMod (n j)) w.toAdd, hw0⟩ 1
    rw [Int.cast_one] at h1
    exact congrArg Multiplicative.ofAdd (h1.trans (one_zsmul _))
  have hχp (a) : χ a ^ p = 1 := by
    have h1 : a = (.ofAdd 1 : Multiplicative (ZMod (n i))) ^ a.toAdd.val := by
      have : NeZero (n i) := ⟨by have := hn i; omega⟩
      apply Multiplicative.toAdd.injective
      simp
    rw [h1, map_pow, hχ, ← pow_mul, mul_comm, pow_mul, hwp, one_pow]
  -- the displacement `δ(x₁^a b) = w^a`
  let δ : G →* G := (e.symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (n i))) j)).comp
      (χ.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom))
  have hδ (g : G) : e (δ g) = Pi.mulSingle j (χ (e g i)) := e.apply_symm_apply _
  have hδδ (g : G) : δ (δ g) = 1 := by
    apply e.injective
    rw [hδ, hδ, Pi.mulSingle_eq_of_ne hij, map_one, Pi.mulSingle_one, map_one]
  have hδp (g : G) : δ g ^ p = 1 := by
    apply e.injective
    rw [map_pow, hδ, ← Pi.mulSingle_pow, hχp, Pi.mulSingle_one, map_one]
  let α' : G →* G := MonoidHom.id G * δ
  have hα' (g : G) : α' g = g * δ g := rfl
  have hinj : Function.Injective α' := (injective_iff_map_eq_one α').2 fun g h => by
    have h1 := congrArg δ h
    rw [hα', map_mul, hδδ, mul_one, map_one] at h1
    rwa [hα', h1, mul_one] at h
  let α : MulAut G := MulEquiv.ofBijective α' (Finite.injective_iff_bijective.1 hinj)
  have hα (g : G) : α g = g * δ g := rfl
  have hpow (k : ℕ) (g : G) : (α ^ k) g = g * δ g ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, hα, map_mul, map_pow, hδδ, one_pow, mul_one, mul_assoc,
        pow_succ]
  refine ⟨α, orderOf_eq_prime (MulEquiv.ext fun g => ?_) fun h => ?_⟩
  · rw [hpow, hδp, mul_one]; rfl
  · let x := e.symm (Pi.mulSingle i (.ofAdd 1))
    have h1 : δ x = 1 := by
      have := DFunLike.congr_fun h x
      rw [hα] at this
      exact mul_eq_left.1 this
    have h2 := hδ x
    rw [h1, map_one, e.apply_symm_apply, Pi.mulSingle_eq_same, hχ] at h2
    have h3 := congrFun h2 j
    rw [Pi.mulSingle_eq_same] at h3
    rw [← h3, Pi.one_apply, orderOf_one] at hw
    exact hp.one_lt.ne hw

/-- The index of the centre of a non-abelian `p`-group is a power of `p` with exponent at least `2`. -/
theorem index_centre [Group G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (hc : ¬ ∀ a b : G, a * b = b * a) : ∃ k, 2 ≤ k ∧ (center G).index = p ^ k := by
  have := Fact.mk hp
  obtain ⟨k, hk⟩ := hG.index (center G)
  refine ⟨k, ?_, hk⟩
  by_contra! h
  have : IsCyclic (G ⧸ center G) := by
    interval_cases k
    · have := Nat.card_eq_one_iff_unique.1 (hk.trans (pow_zero p))
      have := this.1
      infer_instance
    · exact isCyclic_of_prime_card (hk.trans (pow_one p))
  have := isMulCommutative_of_isCyclic_quotient_center_self (G := G)
  exact hc fun a b => this.is_comm.comm a b

/-- `grp.pgroups.automorphism-of-order-p.proof-abelian-and-non-abelian-cases`: both parts, with
`K` the kernel of the action `ρ` of `Aut(G)` on `G/Φ(G)`. -/
theorem abelian_and_non_abelian_cases [Group G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (h2 : p ^ 2 ≤ Nat.card G) :
    ((∃ α : MulAut G, orderOf α = p) ∧ p ∣ Nat.card (MulAut G)) ∧
    ((¬ ∀ a b : G, a * b = b * a) →
      p ^ 2 ≤ Nat.card (MulAut.conj : G →* MulAut G).range ∧
      (MulAut.conj : G →* MulAut G).range ≤ (ρ G).ker ∧
      (∀ g x : G, ((MulAut.conj g x : G) : G ⧸ frattini G) = x) ∧
      p ^ 2 ∣ Nat.card (ρ G).ker ∧ p ^ 2 ∣ Nat.card (MulAut G)) := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  have hn2 : 2 ≤ n := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hn ▸ h2)
  have hinn : (MulAut.conj : G →* MulAut G).range ≤ (ρ G).ker :=
    (free_action_on_generating_tuples hp hn).inner
  -- `|Inn(G)| = [G : Z(G)]`
  have hcard : Nat.card (MulAut.conj : G →* MulAut G).range = (center G).index := by
    rw [← index_ker]
    congr 1
    ext g
    rw [MonoidHom.mem_ker, mem_center_iff, MulEquiv.ext_iff]
    exact forall_congr' fun x => by
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]
  have part1 : ∃ α : MulAut G, orderOf α = p := by
    by_cases hc : ∀ a b : G, a * b = b * a
    · let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
      by_cases hcy : IsCyclic G
      · obtain ⟨α, h, -⟩ := cyclic_case hp hn hn2
        exact ⟨α, h⟩
      · exact noncyclic_case hp hG hcy
    · obtain ⟨k, hk, hi⟩ := index_centre hp hG hc
      obtain ⟨β, hβ⟩ := exists_prime_orderOf_dvd_card'
        (G := (MulAut.conj : G →* MulAut G).range) p
        (by rw [hcard, hi]; exact dvd_pow_self p (by omega))
      exact ⟨β, by rwa [Subgroup.orderOf_coe]⟩
  refine ⟨⟨part1, ?_⟩, fun hc => ?_⟩
  · obtain ⟨α, h⟩ := part1
    exact h ▸ orderOf_dvd_natCard α
  · obtain ⟨k, hk, hi⟩ := index_centre hp hG hc
    have hd : p ^ 2 ∣ Nat.card (MulAut.conj : G →* MulAut G).range := by
      rw [hcard, hi]; exact pow_dvd_pow p hk
    have hK := hd.trans (card_dvd_of_le hinn)
    refine ⟨Nat.le_of_dvd Nat.card_pos hd, hinn, fun g x => ?_, hK,
      hK.trans (card_subgroup_dvd_card _)⟩
    exact DFunLike.congr_fun (MonoidHom.mem_ker.1 (hinn ⟨g, rfl⟩)) (x : G ⧸ frattini G)

end Cases

end Arche.Lessons.PGroups.AutomorphismOfOrderP
