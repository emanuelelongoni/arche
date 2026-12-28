import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Mathlib

/-! Certificates for the worked solutions of exercises 2 to 11 on forcing a normal Sylow
subgroup. -/

namespace Arche.Lessons.Sol.L5.C5

open Arche.Lessons.Catalogue.Sylow.ForcedOrders

/-! ## Helpers -/

lemma card_sylow {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card (S : Subgroup G) = p ^ a :=
  have : Fact p.Prime := ⟨hp⟩
  (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).1 S

lemma sylow_count {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  obtain ⟨-, -, congr, -, -, d⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.counting hG hm S
  exact ⟨d, congr⟩

/-- A Sylow subgroup whose count is `1` is normal. -/
lemma normal_of_count {G : Type*} [Group G] [Finite G] {p : ℕ}
    (h : Nat.card (Sylow p G) = 1) (S : Sylow p G) : (S : Subgroup G).Normal := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact S.normal_of_subsingleton

/-- Two normal subgroups of coprime orders: they meet in `e`, commute, and their join has the
product order. -/
lemma coprime_normals {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (h : (Nat.card H).Coprime (Nat.card K)) :
    Disjoint H K ∧ (∀ x ∈ H, ∀ y ∈ K, Commute x y) ∧
      Nat.card (H ⊔ K : Subgroup G) = Nat.card H * Nat.card K ∧
      Nonempty (H × K ≃* (H ⊔ K : Subgroup G)) := by
  have dis : Disjoint H K := by
    rw [disjoint_iff]
    exact (Subgroup.disjoint_of_coprime_natCard h).eq_bot
  have com : ∀ x ∈ H, ∀ y ∈ K, Commute x y := fun x hx y hy =>
    Subgroup.commute_of_normal_of_disjoint H K inferInstance inferInstance dis x y hx hy
  have c : ∀ (x : H) (y : K), Commute (H.subtype x) (K.subtype y) := fun x y =>
    com _ x.2 _ y.2
  let f := H.subtype.noncommCoprod K.subtype c
  have inj : Function.Injective f := by
    refine (MonoidHom.noncommCoprod_injective _ _ c).mpr
      ⟨H.subtype_injective, K.subtype_injective, ?_⟩
    rwa [Subgroup.range_subtype, Subgroup.range_subtype]
  have rng : f.range = H ⊔ K := by
    simp only [f, MonoidHom.noncommCoprod_range, Subgroup.range_subtype]
  have e : H × K ≃* (H ⊔ K : Subgroup G) :=
    (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng)
  refine ⟨dis, com, ?_, ⟨e⟩⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod]

/-! ## Exercise 2 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.02.solution` -/
theorem order_9982 :
    ((434 = 2 * 7 * 31 ∧ Nat.divisors 434 = {1, 2, 7, 14, 31, 62, 217, 434} ∧
        [1, 2, 7, 14, 31, 62, 217, 434].map (· % 23) = [1, 2, 7, 14, 8, 16, 10, 20]) ∧
      (322 = 2 * 7 * 23 ∧ Nat.divisors 322 = {1, 2, 7, 14, 23, 46, 161, 322} ∧
        [1, 2, 7, 14, 23, 46, 161, 322].map (· % 31) = [1, 2, 7, 14, 23, 15, 6, 12]) ∧
      (4991 = 7 * 23 * 31 ∧ Odd 4991) ∧
      (Nat.divisors 4991).filter (fun d => d % 2 = 1) = {1, 7, 23, 31, 161, 217, 713, 4991} ∧
      (Nat.divisors 434).filter (fun d => d % 23 = 1) = {1} ∧
      (Nat.divisors 322).filter (fun d => d % 31 = 1) = {1}) ∧
    ∀ (G : Type*) [Group G] [Finite G], Nat.card G = 9982 →
      Nat.card (Sylow 23 G) = 1 ∧ Nat.card (Sylow 31 G) = 1 ∧
      (Nat.card (Sylow 2 G) ∣ 4991 ∧ Nat.card (Sylow 2 G) % 2 = 1) ∧
      ∀ (P7 : Sylow 7 G) (P23 : Sylow 23 G) (P31 : Sylow 31 G),
        (P7 : Subgroup G).Normal ∧ (P23 : Subgroup G).Normal ∧ (P31 : Subgroup G).Normal ∧
        (P7 : Subgroup G) ⊓ (P23 : Subgroup G) = ⊥ ∧
        (P7 : Subgroup G) ⊓ (P31 : Subgroup G) = ⊥ ∧
        (P23 : Subgroup G) ⊓ (P31 : Subgroup G) = ⊥ ∧
        Nat.card ((P7 : Subgroup G) ⊔ (P23 : Subgroup G) : Subgroup G) = 161 ∧
        ((P7 : Subgroup G) ⊔ (P23 : Subgroup G)).Normal ∧
        ∃ N : Subgroup G, N = ((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) ⊔ (P31 : Subgroup G) ∧ N.Normal ∧ Nat.card N = 4991 ∧
          N.index = 2 ∧ IsCyclic N := by
  refine ⟨by decide +kernel, ?_⟩
  intro G _ _ hG
  have p7 : Nat.Prime 7 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have h7 : Nat.card G = 7 ^ 1 * 1426 := by rw [hG]; norm_num
  have h23 : Nat.card G = 23 ^ 1 * 434 := by rw [hG]; norm_num
  have h31 : Nat.card G = 31 ^ 1 * 322 := by rw [hG]; norm_num
  have h2 : Nat.card G = 2 ^ 1 * 4991 := by rw [hG]; norm_num
  have one : ∀ (p m : ℕ), p.Prime → Nat.card G = p ^ 1 * m → ¬ p ∣ m → m ≠ 0 →
      (Nat.divisors m).filter (fun d => d % p = 1) = {1} → Nat.card (Sylow p G) = 1 := by
    intro p m hp h hm h0 hf
    obtain ⟨d, c⟩ := sylow_count hp h hm
    have : Nat.card (Sylow p G) ∈ (Nat.divisors m).filter (fun d => d % p = 1) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨d, h0⟩, ?_⟩
      have := c
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hp.one_lt] at this
    rw [hf] at this
    simpa using this
  have n7 := one 7 1426 p7 h7 (by norm_num) (by norm_num) (by decide +kernel)
  have n23 := one 23 434 p23 h23 (by norm_num) (by norm_num) (by decide +kernel)
  have n31 := one 31 322 p31 h31 (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨n23, n31, ?_, ?_⟩
  · obtain ⟨d, c⟩ := sylow_count Nat.prime_two h2 (by norm_num)
    exact ⟨d, c⟩
  intro P7 P23 P31
  have N7 := normal_of_count n7 P7
  have N23 := normal_of_count n23 P23
  have N31 := normal_of_count n31 P31
  have c7 : Nat.card (P7 : Subgroup G) = 7 := by
    simpa using card_sylow p7 h7 (by norm_num) P7
  have c23 : Nat.card (P23 : Subgroup G) = 23 := by
    simpa using card_sylow p23 h23 (by norm_num) P23
  have c31 : Nat.card (P31 : Subgroup G) = 31 := by
    simpa using card_sylow p31 h31 (by norm_num) P31
  obtain ⟨-, com, card161, -⟩ :=
    coprime_normals (P7 : Subgroup G) P23 (by rw [c7, c23]; norm_num)
  rw [c7, c23] at card161
  have N161 : ((P7 : Subgroup G) ⊔ (P23 : Subgroup G)).Normal := Subgroup.sup_normal _ _
  obtain ⟨-, com', card4991, -⟩ :=
    coprime_normals ((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) P31 (by rw [card161, c31]; norm_num)
  rw [card161, c31] at card4991
  have d1 := (coprime_normals (P7 : Subgroup G) (P23 : Subgroup G)
    (by rw [c7, c23]; norm_num)).1.eq_bot
  have d2 := (coprime_normals (P7 : Subgroup G) (P31 : Subgroup G)
    (by rw [c7, c31]; norm_num)).1.eq_bot
  have d3 := (coprime_normals (P23 : Subgroup G) (P31 : Subgroup G)
    (by rw [c23, c31]; norm_num)).1.eq_bot
  refine ⟨N7, N23, N31, d1, d2, d3, card161, N161, _, rfl, Subgroup.sup_normal _ _, card4991, ?_, ?_⟩
  · have := Subgroup.card_mul_index (((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) ⊔ (P31 : Subgroup G))
    rw [card4991, hG] at this
    omega
  · have : Fact (Nat.Prime 7) := ⟨p7⟩
    have : Fact (Nat.Prime 23) := ⟨p23⟩
    have : Fact (Nat.Prime 31) := ⟨p31⟩
    have gen : ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup G), Nat.card H = p →
        ∃ x ∈ H, orderOf x = p := by
      intro p _ H hH
      have : IsCyclic H := isCyclic_of_prime_card hH
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      exact ⟨g, g.2, by rw [Subgroup.orderOf_coe, hg, hH]⟩
    obtain ⟨x, hx, ox⟩ := gen 7 _ c7
    obtain ⟨y, hy, oy⟩ := gen 23 _ c23
    obtain ⟨z, hz, oz⟩ := gen 31 _ c31
    have oxy : orderOf (x * y) = 161 := by
      rw [(com x hx y hy).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ox, oy]; norm_num),
        ox, oy]
    have mxy : x * y ∈ ((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) := Subgroup.mul_mem_sup hx hy
    have oxyz : orderOf (x * y * z) = 4991 := by
      rw [(com' _ mxy z hz).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oxy, oz]; norm_num),
        oxy, oz]
    have m : x * y * z ∈ (((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) ⊔ (P31 : Subgroup G)) := Subgroup.mul_mem_sup mxy hz
    refine isCyclic_of_orderOf_eq_card (⟨_, m⟩ : ↥(((P7 : Subgroup G) ⊔ (P23 : Subgroup G)) ⊔ (P31 : Subgroup G))) ?_
    rw [Subgroup.orderOf_mk, oxyz, card4991]

/-! ## Exercise 3 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.03.solution` -/
theorem missing_step (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (_hk : 1 ≤ k)
    (G : Type*) [Group G] [Finite G] (hG : Nat.card G = p * q ^ k) (Q : Sylow q G) :
    Nat.card (Sylow q G) ∣ p ∧ Nat.card (Sylow q G) ≡ 1 [MOD q] ∧
    (∀ d, d ∣ p ↔ d = 1 ∨ d = p) ∧ (0 < p - 1 ∧ p - 1 < q) ∧ ¬ q ∣ p - 1 ∧
    ¬ p ≡ 1 [MOD q] ∧ Nat.card (Sylow q G) = 1 ∧ (Q : Subgroup G).Normal := by
  have two := hp.two_le
  have ndv : ¬ q ∣ p := fun h => (Nat.le_of_dvd hp.pos h).not_gt hpq
  have h : Nat.card G = q ^ k * p := by rw [hG, mul_comm]
  obtain ⟨d, c⟩ := sylow_count hq h ndv
  have divs : ∀ d, d ∣ p ↔ d = 1 ∨ d = p := fun d =>
    ⟨(Nat.dvd_prime hp).mp, fun h => h.elim (fun e => e ▸ one_dvd p) (fun e => e ▸ dvd_rfl)⟩
  have nd1 : ¬ q ∣ p - 1 := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have np : ¬ p ≡ 1 [MOD q] := fun h => nd1 ((Nat.modEq_iff_dvd' (by omega)).mp h.symm)
  have one : Nat.card (Sylow q G) = 1 := by
    rcases (divs _).mp d with e | e
    · exact e
    · exact absurd (e ▸ c) np
  exact ⟨d, c, divs, ⟨by omega, by omega⟩, nd1, np, one, normal_of_count one Q⟩

/-! ## Exercise 4 -/

lemma forced_of {p a m : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hm : ¬ p ∣ m)
    (h : ∀ d, d ∣ m → d ≡ 1 [MOD p] → d = 1) : ForcedAt p (p ^ a * m) := by
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  refine ⟨Nat.mul_pos (pow_pos hp.pos a) (Nat.pos_of_ne_zero m0),
    (dvd_pow_self p ha).mul_right m, ?_⟩
  intro b k hk hpk d hd hc
  obtain rfl := cofactor_unique hp hk hm hpk
  exact h d hd hc

/-- `x.grp.sylow.forcing-a-normal-sylow.04.solution` -/
theorem divisors_and_doubling :
    (∀ p : ℕ, p.Prime → ∀ n d : ℕ, ForcedAt p n → d ∣ n → p ∣ d → ForcedAt p d) ∧
    (ForcedAt 5 15 ∧ ¬ ForcedAt 5 (2 * 15)) ∧
    ¬ (∀ p n : ℕ, p.Prime → ForcedAt p n → Odd p → ForcedAt p (2 * n)) := by
  have f15 : ForcedAt 5 15 := by
    have := forced_of (p := 5) (a := 1) (m := 3) (by norm_num) (by norm_num) (by norm_num)
      (fun d hd hc => by
        rcases (Nat.dvd_prime Nat.prime_three).mp hd with e | e
        · exact e
        · subst e; exact absurd hc (by decide))
    simpa using this
  have n30 : ¬ ForcedAt 5 (2 * 15) := fun h => by
    have := h.2.2 1 6 (by norm_num) (by norm_num) 6 dvd_rfl (by decide)
    omega
  refine ⟨?_, ⟨f15, n30⟩, fun h => n30 (h 5 15 (by norm_num) f15 (by decide))⟩
  intro p hp n d ⟨n0, _, forced⟩ hdn hpd
  have d0 : d ≠ 0 := fun e => by subst e; exact n0.ne' (zero_dvd_iff.mp hdn)
  refine ⟨Nat.pos_of_ne_zero d0, hpd, ?_⟩
  intro b k hk hpk e hek hc
  obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.ne_one
  have kn : k ∣ n := (Dvd.intro_left _ hk.symm).trans hdn
  have km : k ∣ m :=
    (Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk).symm).dvd_of_dvd_mul_left
      (hn ▸ kn)
  exact forced a m hn hm e (hek.trans km) hc

/-! ## Affine groups, for exercises 5 and 6 -/

section Affine

variable {V : Type*} [AddCommGroup V] (H : Type*) [Group H] [DistribMulAction H V]

/-- The maps `v ↦ h • v + b` with `h` in `H`. -/
def affine : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∃ h : H, ∃ b : V, ∀ v, σ v = h • v + b}
  one_mem' := ⟨1, 0, fun v => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h, b, hb⟩ ⟨k, c, hc⟩
    refine ⟨h * k, h • c + b, fun v => ?_⟩
    change σ (τ v) = (h * k) • v + (h • c + b)
    rw [hb, hc, smul_add, mul_smul, add_assoc]
  inv_mem' := by
    rintro σ ⟨h, b, hb⟩
    refine ⟨h⁻¹, -(h⁻¹ • b), fun v => ?_⟩
    change σ.symm v = h⁻¹ • v + -(h⁻¹ • b)
    rw [Equiv.symm_apply_eq, hb, smul_add, smul_neg, smul_inv_smul, smul_inv_smul,
      neg_add_cancel_right]

def mk (h : H) (b : V) : affine (V := V) H :=
  ⟨(MulAction.toPerm h).trans (Equiv.addRight b), h, b, fun _ => rfl⟩

@[simp] lemma mk_apply (h : H) (b v : V) : (mk H h b : Equiv.Perm V) v = h • v + b := rfl

lemma mk_bijective [FaithfulSMul H V] :
    Function.Bijective (fun x : H × V => mk H x.1 x.2) := by
  constructor
  · rintro ⟨h, b⟩ ⟨k, c⟩ e
    have e' : ∀ v : V, h • v + b = k • v + c := fun v =>
      congrArg (fun σ : affine (V := V) H => (σ : Equiv.Perm V) v) e
    have bc : b = c := by simpa using e' 0
    subst bc
    have : h = k := eq_of_smul_eq_smul (α := V) fun v => add_right_cancel (e' v)
    rw [this]
  · rintro ⟨σ, h, b, hb⟩
    exact ⟨(h, b), Subtype.ext (Equiv.ext fun v => (hb v).symm)⟩

lemma card_affine [FaithfulSMul H V] :
    Nat.card (affine (V := V) H) = Nat.card H * Nat.card V := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ (mk_bijective (V := V) H))).symm

def linearHom : H →* affine (V := V) H where
  toFun h := mk H h 0
  map_one' := Subtype.ext (Equiv.ext fun v => by simp)
  map_mul' h k := Subtype.ext (Equiv.ext fun v => by
    change (mk (V := V) H (h * k) 0 : Equiv.Perm V) v
      = (mk (V := V) H h 0 : Equiv.Perm V) ((mk (V := V) H k 0 : Equiv.Perm V) v)
    simp [mul_smul])

def transHom : Multiplicative V →* affine (V := V) H where
  toFun b := mk H 1 b.toAdd
  map_one' := Subtype.ext (Equiv.ext fun v => by simp)
  map_mul' b c := Subtype.ext (Equiv.ext fun v => by
    change (mk H 1 (b * c).toAdd : Equiv.Perm V) v
      = (mk H 1 b.toAdd : Equiv.Perm V) ((mk H 1 c.toAdd : Equiv.Perm V) v)
    simp [add_assoc, add_comm b.toAdd])

lemma linear_inj [FaithfulSMul H V] : Function.Injective (linearHom (V := V) H) := fun h k e => by
  have := (mk_bijective (V := V) H).1 (a₁ := (h, 0)) (a₂ := (k, 0)) e
  exact congrArg Prod.fst this

lemma trans_inj [FaithfulSMul H V] : Function.Injective (transHom (V := V) H) := fun h k e => by
  have := (mk_bijective (V := V) H).1 (a₁ := (1, h.toAdd)) (a₂ := (1, k.toAdd)) e
  exact congrArg Prod.snd this

lemma trans_normal [FaithfulSMul H V] : (transHom (V := V) H).range.Normal := by
  constructor
  rintro _ ⟨b, rfl⟩ g
  obtain ⟨⟨h, c⟩, rfl⟩ := (mk_bijective (V := V) H).2 g
  refine ⟨Multiplicative.ofAdd (h • b.toAdd), ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine Subtype.ext (Equiv.ext fun v => ?_)
  change (mk H 1 (h • b.toAdd) : Equiv.Perm V) ((mk H h c : Equiv.Perm V) v)
      = (mk H h c : Equiv.Perm V) ((mk H 1 b.toAdd : Equiv.Perm V) v)
  simp [smul_add, add_assoc, add_comm c]

/-- Conjugating `v ↦ h • v` by the translation by `b` gives `v ↦ h • (v - b) + b`. -/
lemma conj_linear (h : H) (b v : V) :
    ((transHom H (.ofAdd b) * linearHom H h * (transHom H (.ofAdd b))⁻¹ : affine (V := V) H) :
      Equiv.Perm V) v = h • (v - b) + b := by
  have e : ((transHom (V := V) H (.ofAdd b))⁻¹ : affine (V := V) H) = transHom H (.ofAdd (-b)) := by
    rw [← map_inv]; rfl
  rw [e]
  change (mk H 1 b : Equiv.Perm V) ((mk (V := V) H h 0 : Equiv.Perm V) ((mk H 1 (-b) : Equiv.Perm V) v)) = _
  simp [sub_eq_add_neg]

lemma linear_not_normal (h : H) (b : V) (hb : h • b ≠ b) :
    ¬ (linearHom (V := V) H).range.Normal := by
  intro n
  obtain ⟨k, hk⟩ := n.conj_mem _ ⟨h, rfl⟩ (transHom H (.ofAdd b))
  have := congrArg (fun σ : affine (V := V) H => (σ : Equiv.Perm V) 0) hk
  simp only [conj_linear, zero_sub, smul_neg] at this
  change k • (0 : V) + 0 = _ at this
  rw [smul_zero, add_zero, neg_add_eq_sub] at this
  exact hb (sub_eq_zero.mp this.symm).symm

lemma card_range_linear [FaithfulSMul H V] :
    Nat.card (linearHom (V := V) H).range = Nat.card H :=
  (Nat.card_congr (MonoidHom.ofInjective (linear_inj (V := V) H)).toEquiv).symm

lemma card_range_trans [FaithfulSMul H V] :
    Nat.card (transHom (V := V) H).range = Nat.card V :=
  (Nat.card_congr (MonoidHom.ofInjective (trans_inj (V := V) H)).toEquiv).symm

/-- When `H` has prime order `p` prime to the order of `V` and moves some point, the linear maps
form a Sylow `p`-subgroup that is not normal, and there is more than one. -/
lemma affine_facts [FaithfulSMul H V] [Finite H] [Finite V] (p : ℕ) (hp : p.Prime)
    (hH : Nat.card H = p) (hV : ¬ p ∣ Nat.card V) (h : H) (b : V) (hb : h • b ≠ b) :
    (∃ S : Sylow p (affine (V := V) H),
      (S : Subgroup (affine (V := V) H)) = (linearHom H).range) ∧
    ¬ (linearHom (V := V) H).range.Normal ∧
    Nat.card (Sylow p (affine (V := V) H)) ∣ Nat.card V ∧
    Nat.card (Sylow p (affine (V := V) H)) ≡ 1 [MOD p] ∧
    Nat.card (Sylow p (affine (V := V) H)) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (affine (V := V) H) := Finite.of_surjective _ (mk_bijective (V := V) H).2
  have hG : Nat.card (affine (V := V) H) = p ^ 1 * Nat.card V := by rw [card_affine, hH, pow_one]
  have nn := linear_not_normal H h b hb
  have pg : IsPGroup p (linearHom (V := V) H).range :=
    IsPGroup.of_card (n := 1) (by rw [card_range_linear, hH, pow_one])
  obtain ⟨S, hS⟩ := pg.exists_le_sylow
  have eS : (linearHom H).range = (S : Subgroup (affine (V := V) H)) := by
    refine Subgroup.eq_of_le_of_card_ge hS ?_
    rw [card_sylow hp hG hV S, card_range_linear, hH, pow_one]
  obtain ⟨d, c⟩ := sylow_count hp hG hV
  exact ⟨⟨S, eS.symm⟩, nn, d, c, fun one => nn (eS ▸ normal_of_count one S)⟩

end Affine

/-! ## Exercise 5 -/

open Polynomial in
lemma irreducible_quartic : Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  have deg : (X ^ 4 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  have mon : (X ^ 4 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have ne1 : (X ^ 4 + X + 1 : (ZMod 2)[X]) ≠ 1 := fun h => by
    rw [h, natDegree_one] at deg
    omega
  rw [mon.irreducible_iff_natDegree']
  refine ⟨ne1, fun f g hf hg e hmem => ?_⟩
  rw [deg, Finset.mem_Ioc] at hmem
  have z2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    simpa using this
  have dvd : g ∣ X ^ 4 + X + 1 := ⟨f, by rw [← e, mul_comm]⟩
  -- a divisor `g` cannot leave a non-zero remainder of smaller degree
  have key : ∀ q r : (ZMod 2)[X], X ^ 4 + X + 1 = g * q + r → r ≠ 0 → r.natDegree < g.natDegree →
      False := by
    intro q r h r0 hr
    have : g ∣ r := (dvd_add_right (dvd_mul_right g q)).mp (h ▸ dvd)
    exact (natDegree_le_of_dvd this r0).not_gt hr
  have X1 : (X : (ZMod 2)[X]) + 1 ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp at this
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with d | d
  · have eg := hg.eq_X_add_C d
    rcases z2 (g.coeff 0) with c | c <;> rw [c] at eg
    · rw [map_zero, add_zero] at eg
      exact key (X ^ 3 + 1) 1 (by rw [eg]; ring) one_ne_zero (by rw [natDegree_one, d]; omega)
    · rw [map_one] at eg
      refine key (X ^ 3 + X ^ 2 + X) 1 ?_ one_ne_zero (by rw [natDegree_one, d]; omega)
      rw [eg]; linear_combination (-(X ^ 3 + X ^ 2) : (ZMod 2)[X]) * two
  · have eg : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      conv_lhs => rw [g.as_sum_range_C_mul_X_pow, d]
      have lead : g.coeff 2 = 1 := by
        have := hg.coeff_natDegree
        rwa [d] at this
      simp [Finset.sum_range_succ, lead]
      ring
    have dX : (X : (ZMod 2)[X]).natDegree < g.natDegree := by rw [natDegree_X, d]; omega
    have dX1 : (X + 1 : (ZMod 2)[X]).natDegree < g.natDegree := by
      have : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
      omega
    have d1 : (1 : (ZMod 2)[X]).natDegree < g.natDegree := by rw [natDegree_one, d]; omega
    rcases z2 (g.coeff 1) with b | b <;> rcases z2 (g.coeff 0) with c | c <;>
      rw [b, c] at eg <;> simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at eg
    · refine key (X ^ 2) (X + 1) ?_ X1 dX1
      rw [eg]; ring
    · refine key (X ^ 2 + 1) X ?_ X_ne_zero dX
      rw [eg]; linear_combination (-(X ^ 2) : (ZMod 2)[X]) * two
    · refine key (X ^ 2 + X + 1) (1) ?_ one_ne_zero d1
      rw [eg]; linear_combination (-(X ^ 3 + X ^ 2) : (ZMod 2)[X]) * two
    · refine key (X ^ 2 + X) 1 ?_ one_ne_zero d1
      rw [eg]; linear_combination (-(X ^ 3 + X ^ 2) : (ZMod 2)[X]) * two

/-- `x.grp.sylow.forcing-a-normal-sylow.05.solution` -/
theorem order_80 :
    (80 = 5 * 16 ∧ 16 % 5 = 1 ∧ (Nat.divisors 16).filter (fun d => d % 5 = 1) = {1, 16}) ∧
    Irreducible (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (ζ : Fˣ), Nat.card F = 16 ∧ orderOf ζ = 5 ∧ Nat.card Fˣ = 15 ∧ IsCyclic Fˣ ∧
      ∃ G : Subgroup (Equiv.Perm F),
        (∀ σ, σ ∈ G ↔ ∃ u ∈ Subgroup.zpowers ζ, ∃ b : F, ∀ x, σ x = (u : F) * x + b) ∧
        Nat.card G = 80 ∧
        ∃ P T : Subgroup G,
          (∀ σ : G, σ ∈ P ↔ ∃ u ∈ Subgroup.zpowers ζ, ∀ x, (σ : Equiv.Perm F) x = (u : F) * x) ∧
          (∀ σ : G, σ ∈ T ↔ ∃ b : F, ∀ x, (σ : Equiv.Perm F) x = x + b) ∧
          Nat.card P = 5 ∧ (∃ S : Sylow 5 G, (S : Subgroup G) = P) ∧ ¬ P.Normal ∧
          Nat.card (Sylow 5 G) = 16 ∧
          T.Normal ∧ Nat.card T = 16 ∧ ∃ S : Sylow 2 G, (S : Subgroup G) = T) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Nat.card G = 80 →
        ∀ S : Sylow 5 G, (S : Subgroup G).Normal) := by
  have irr := irreducible_quartic
  refine ⟨by decide, irr, ?_⟩
  have : Fact (Irreducible (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2))) := ⟨irr⟩
  have deg : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by
    compute_degree!
  have f0 := irr.ne_zero
  let F := AdjoinRoot (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2))
  let pb := AdjoinRoot.powerBasis f0
  have : Module.Finite (ZMod 2) F := pb.finite
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have cF : Nat.card F = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), pb.finrank, AdjoinRoot.powerBasis_dim, deg,
      Nat.card_zmod]
    norm_num
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have cU : Nat.card Fˣ = 15 := by rw [Nat.card_units, cF]
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) 5 (by rw [cU]; norm_num)
  let H := Subgroup.zpowers ζ
  have faith : FaithfulSMul H F := ⟨fun {u v} e => by
    have := e (1 : F)
    exact Subtype.ext (Units.ext (by simpa [Subgroup.smul_def, Units.smul_def] using this))⟩
  have cH : Nat.card H = 5 := by rw [Nat.card_zpowers, hζ]
  have mem : ∀ σ : Equiv.Perm F, σ ∈ affine (V := F) H ↔
      ∃ u ∈ Subgroup.zpowers ζ, ∃ b : F, ∀ x, σ x = (u : F) * x + b := by
    intro σ
    constructor
    · rintro ⟨⟨u, hu⟩, b, hb⟩
      exact ⟨u, hu, b, hb⟩
    · rintro ⟨u, hu, b, hb⟩
      exact ⟨⟨u, hu⟩, b, hb⟩
  have cG : Nat.card (affine (V := F) H) = 80 := by rw [card_affine, cH, cF]
  have z1 : (ζ : F) ≠ 1 := fun e => by
    have : ζ = 1 := Units.ext e
    rw [this, orderOf_one] at hζ
    omega
  let h : H := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have moved : h • (1 : F) ≠ 1 := by
    change (ζ : F) * 1 ≠ 1
    rwa [mul_one]
  obtain ⟨syl, nn, d, c, ne⟩ := affine_facts (V := F) H 5 (by norm_num) cH (by rw [cF]; norm_num) h 1 moved
  rw [cF] at d
  have n16 : Nat.card (Sylow 5 (affine (V := F) H)) = 16 := by
    have : Nat.card (Sylow 5 (affine (V := F) H)) ∈ (Nat.divisors 16).filter (fun d => d % 5 = 1) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
    rw [show (Nat.divisors 16).filter (fun d => d % 5 = 1) = {1, 16} by decide] at this
    simpa [ne] using this
  have Tn := trans_normal (V := F) H
  have cT : Nat.card (transHom (V := F) H).range = 16 := by rw [card_range_trans, cF]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have sT : ∃ S : Sylow 2 (affine (V := F) H), (S : Subgroup (affine (V := F) H)) = (transHom (V := F) H).range := by
    have pg : IsPGroup 2 (transHom (V := F) H).range := IsPGroup.of_card (n := 4) (by rw [cT]; norm_num)
    obtain ⟨S, hS⟩ := pg.exists_le_sylow
    refine ⟨S, (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
    rw [card_sylow (a := 4) (m := 5) Nat.prime_two (by rw [cG]; norm_num) (by norm_num) S, cT]
    norm_num
  refine ⟨⟨F, inferInstance, inferInstance, ζ, cF, hζ, cU, inferInstance, affine (V := F) H, mem, cG,
    (linearHom (V := F) H).range, (transHom (V := F) H).range, ?_, ?_, by rw [card_range_linear, cH], syl, nn,
    n16, Tn, cT, sT⟩, ?_⟩
  · intro σ
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      exact ⟨u, hu, fun x => add_zero _⟩
    · rintro ⟨u, hu, hx⟩
      refine ⟨⟨u, hu⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
      rw [hx]
      exact add_zero _
  · intro σ
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b.toAdd, fun x => by
        change (1 : Subgroup.zpowers ζ) • x + b.toAdd = _
        rw [one_smul]⟩
    · rintro ⟨b, hb⟩
      refine ⟨.ofAdd b, Subtype.ext (Equiv.ext fun x => ?_)⟩
      change (1 : Subgroup.zpowers ζ) • x + b = _
      rw [one_smul, hb]
  · intro all
    obtain ⟨S, hS⟩ := syl
    exact nn (hS ▸ all (affine (V := F) H) cG S)

/-! ## Exercise 6 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.06.solution` -/
theorem order_75_example :
    ∃ A : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5),
      (∀ v, A v = (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)).mulVec v) ∧
      Matrix.trace (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 ∧
      Matrix.det (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 ∧
      Matrix.det ((!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) - 1) = 3 ∧
      (3 : ZMod 5) ≠ 0 ∧
      (∀ v, A (A v) + A v + v = 0) ∧ orderOf A = 3 ∧ (∀ v, A v = v ↔ v = 0) ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 2 → ZMod 5)),
        (∀ σ, σ ∈ G ↔ ∃ i : Fin 3, ∃ b, ∀ v, σ v = (A ^ (i : ℕ)) v + b) ∧
        Nat.card G = 75 ∧
        ∃ P : Subgroup G,
          (∀ σ : G, σ ∈ P ↔ ∃ i : Fin 3, ∀ v, (σ : Equiv.Perm (Fin 2 → ZMod 5)) v
            = (A ^ (i : ℕ)) v) ∧
          Nat.card P = 3 ∧ (∃ S : Sylow 3 G, (S : Subgroup G) = P) ∧ ¬ P.Normal ∧
          Nat.card (Sylow 3 G) = 25 ∧ ∀ S : Sylow 3 G, ¬ (S : Subgroup G).Normal := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![0, -1; 1, -1]
  have cube : ∀ v : Fin 2 → ZMod 5, M.mulVec (M.mulVec (M.mulVec v)) = v := by
    unfold M; decide +kernel
  let A : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
    { M.mulVecLin with
      invFun := fun v => M.mulVec (M.mulVec v)
      left_inv := cube
      right_inv := cube }
  have quad : ∀ v, A (A v) + A v + v = 0 := by
    change ∀ v, M.mulVec (M.mulVec v) + M.mulVec v + v = 0
    unfold M; decide +kernel
  have fix : ∀ v, A v = v ↔ v = 0 := by
    change ∀ v, M.mulVec v = v ↔ v = 0
    unfold M; decide +kernel
  have A3 : A ^ 3 = 1 := LinearEquiv.ext cube
  have A1 : A ≠ 1 := fun e => by
    have h1 : A (fun _ => 1) = (fun _ => 1) := by rw [e]; rfl
    exact absurd (congrFun ((fix _).mp h1) 0) (show (1 : ZMod 5) ≠ 0 by decide)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have oA : orderOf A = 3 := orderOf_eq_prime A3 A1
  let H : Subgroup ((Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) := Subgroup.zpowers A
  have cH : Nat.card H = 3 := by rw [Nat.card_zpowers, oA]
  have memH : ∀ k, k ∈ H ↔ ∃ i : Fin 3, k = A ^ (i : ℕ) := by
    intro k
    have fin : IsOfFinOrder A := orderOf_pos_iff.mp (by omega)
    change k ∈ Subgroup.zpowers A ↔ _
    rw [← fin.mem_powers_iff_mem_zpowers, fin.mem_powers_iff_mem_range_orderOf, oA]
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.2, rfl⟩
  have cV : Nat.card (Fin 2 → ZMod 5) = 25 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  have cG : Nat.card (affine (V := Fin 2 → ZMod 5) H) = 75 := by rw [card_affine, cH, cV]
  have fA : IsOfFinOrder A := orderOf_pos_iff.mp (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let h : H := ⟨A, Subgroup.mem_zpowers A⟩
  have moved : h • (fun _ => 1 : Fin 2 → ZMod 5) ≠ (fun _ => 1) := fun e =>
    absurd (congrFun ((fix _).mp e) 0) (show (1 : ZMod 5) ≠ 0 by decide)
  obtain ⟨syl, nn, d, c, ne⟩ :=
    affine_facts (V := Fin 2 → ZMod 5) H 3 Nat.prime_three cH (by rw [cV]; norm_num) h _ moved
  rw [cV] at d
  have n25 : Nat.card (Sylow 3 (affine (V := Fin 2 → ZMod 5) H)) = 25 := by
    have : Nat.card (Sylow 3 (affine (V := Fin 2 → ZMod 5) H)) ∈ (Nat.divisors 25).filter (fun d => d % 3 = 1) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
    rw [show (Nat.divisors 25).filter (fun d => d % 3 = 1) = {1, 25} by decide] at this
    simpa [ne] using this
  refine ⟨A, fun v => rfl, by decide, by decide, by decide, by decide, quad, oA, fix,
    affine (V := Fin 2 → ZMod 5) H, ?_, cG, (linearHom (V := Fin 2 → ZMod 5) H).range, ?_, by rw [card_range_linear, cH], syl, nn, n25, ?_⟩
  · intro σ
    constructor
    · rintro ⟨⟨k, hk⟩, b, hb⟩
      obtain ⟨i, rfl⟩ := (memH k).mp hk
      exact ⟨i, b, hb⟩
    · rintro ⟨i, b, hb⟩
      exact ⟨⟨A ^ (i : ℕ), (memH _).mpr ⟨i, rfl⟩⟩, b, hb⟩
  · intro σ
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨i, rfl⟩ := (memH k).mp hk
      exact ⟨i, fun v => add_zero _⟩
    · rintro ⟨i, hi⟩
      refine ⟨⟨A ^ (i : ℕ), (memH _).mpr ⟨i, rfl⟩⟩, Subtype.ext (Equiv.ext fun v => ?_)⟩
      rw [hi]
      exact add_zero _
  · intro S n
    have := Sylow.unique_of_normal S n
    rw [Nat.card_unique] at n25
    omega

/-! ## Exercise 7 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.07.solution` -/
theorem order_75_cyclic (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 75)
    (P : Sylow 5 G) (cyc : IsCyclic (P : Subgroup G)) :
    (P : Subgroup G).Normal ∧ Nat.card (MulAut (P : Subgroup G)) = 20 ∧
    (P : Subgroup G) ≤ Subgroup.center G ∧ (∀ a b : G, a * b = b * a) ∧ IsCyclic G ∧
    Nonempty (G ≃* Multiplicative (ZMod 25) × Multiplicative (ZMod 3)) := by
  have p5 : Nat.Prime 5 := by norm_num
  have h5 : Nat.card G = 5 ^ 2 * 3 := by rw [hG]; norm_num
  have n1 : Nat.card (Sylow 5 G) = 1 := by
    obtain ⟨d, c⟩ := sylow_count p5 h5 (by norm_num)
    rcases (Nat.dvd_prime Nat.prime_three).mp d with e | e
    · exact e
    · rw [e] at c; exact absurd c (by decide)
  have N := normal_of_count n1 P
  have cP : Nat.card (P : Subgroup G) = 25 := by
    rw [card_sylow p5 h5 (by norm_num) P]; norm_num
  have cA : Nat.card (MulAut (P : Subgroup G)) = 20 := by
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (P : Subgroup G)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, cP]
    decide
  have idx : (P : Subgroup G).index = 3 := by
    have := Subgroup.card_mul_index (P : Subgroup G)
    rw [cP, hG] at this; omega
  let c : G →* MulAut (P : Subgroup G) := MulAut.conjNormal
  have le : (P : Subgroup G) ≤ c.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    refine MulEquiv.ext fun y => Subtype.ext ?_
    change x * (y : G) * x⁻¹ = (y : G)
    have : IsMulCommutative (P : Subgroup G) :=
      ⟨⟨fun a b => by
        let := IsCyclic.commGroup (α := (P : Subgroup G))
        exact mul_comm a b⟩⟩
    have e : x * (y : G) = y * x :=
      congrArg Subtype.val (this.is_comm.comm (⟨x, hx⟩ : (P : Subgroup G)) y)
    rw [e, mul_inv_cancel_right]
  have top : c.ker = ⊤ := by
    have d3 : Nat.card c.range ∣ 3 := by
      rw [← Subgroup.index_ker, ← idx]
      exact Subgroup.index_dvd_of_le le
    have d20 : Nat.card c.range ∣ 20 := cA ▸ c.range.card_subgroup_dvd_card
    have : Nat.card c.range = 1 := Nat.dvd_one.mp (Nat.dvd_gcd d3 d20)
    rw [← Subgroup.index_eq_one, Subgroup.index_ker, this]
  have cen : (P : Subgroup G) ≤ Subgroup.center G := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have g1 : c g = 1 := MonoidHom.mem_ker.mp (top ▸ Subgroup.mem_top g)
    have e := DFunLike.congr_fun g1 (⟨x, hx⟩ : (P : Subgroup G))
    have e' : g * x * g⁻¹ = x := congrArg Subtype.val e
    calc g * x = g * x * g⁻¹ * g := by group
      _ = x * g := by rw [e']
  have zc : IsCyclic (G ⧸ Subgroup.center G) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have d : (Subgroup.center G).index ∣ 3 := idx ▸ Subgroup.index_dvd_of_le cen
    rw [Subgroup.index_eq_card] at d
    rcases (Nat.dvd_prime Nat.prime_three).mp d with e | e
    · have := (Nat.card_eq_one_iff_unique.mp e).1
      infer_instance
    · exact isCyclic_of_prime_card e
  have com : ∀ a b : G, a * b = b * a := by
    intro a b
    exact (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk'])).mul_comm a b
  have cycG : IsCyclic G := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (P : Subgroup G))
    have ox : orderOf (g : G) = 25 := by rw [Subgroup.orderOf_coe, hg, cP]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨y, oy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
    refine isCyclic_of_orderOf_eq_card ((g : G) * y) ?_
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (com _ _) (by rw [ox, oy]; norm_num),
      ox, oy, hG]
  refine ⟨N, cA, cen, com, cycG, ⟨?_⟩⟩
  have e1 : Multiplicative (ZMod 75) ≃* G := hG ▸ zmodCyclicMulEquiv cycG
  have e2 : Multiplicative (ZMod 75) ≃* Multiplicative (ZMod 25) × Multiplicative (ZMod 3) :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder (m := 25) (n := 3)
      (by norm_num)).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)
  exact e1.symm.trans e2

/-! ## Exercise 8 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.08.solution` -/
theorem order_45_abelian (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 45) :
    (∀ (P3 : Sylow 3 G) (P5 : Sylow 5 G),
      (P3 : Subgroup G).Normal ∧ (P5 : Subgroup G).Normal ∧
      Nat.card (P3 : Subgroup G) = 9 ∧ Nat.card (P5 : Subgroup G) = 5 ∧
      (P3 : Subgroup G) ⊓ P5 = ⊥ ∧ (P3 : Subgroup G) ⊔ P5 = ⊤ ∧
      Nonempty (G ≃* ↥(P3 : Subgroup G) × ↥(P5 : Subgroup G))) ∧
    ∀ a b : G, a * b = b * a := by
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have h3 : Nat.card G = 3 ^ 2 * 5 := by rw [hG]; norm_num
  have h5 : Nat.card G = 5 ^ 1 * 9 := by rw [hG]; norm_num
  have n3 : Nat.card (Sylow 3 G) = 1 := by
    obtain ⟨d, c⟩ := sylow_count p3 h3 (by norm_num)
    rcases (Nat.dvd_prime p5).mp d with e | e
    · exact e
    · rw [e] at c; exact absurd c (by decide)
  have n5 : Nat.card (Sylow 5 G) = 1 := by
    obtain ⟨d, c⟩ := sylow_count p5 h5 (by norm_num)
    have : Nat.card (Sylow 5 G) ∈ (Nat.divisors 9).filter (fun d => d % 5 = 1) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
    rw [show (Nat.divisors 9).filter (fun d => d % 5 = 1) = {1} by decide] at this
    simpa using this
  have main : ∀ (P3 : Sylow 3 G) (P5 : Sylow 5 G),
      (P3 : Subgroup G).Normal ∧ (P5 : Subgroup G).Normal ∧
      Nat.card (P3 : Subgroup G) = 9 ∧ Nat.card (P5 : Subgroup G) = 5 ∧
      (P3 : Subgroup G) ⊓ P5 = ⊥ ∧ (P3 : Subgroup G) ⊔ P5 = ⊤ ∧
      Nonempty (G ≃* ↥(P3 : Subgroup G) × ↥(P5 : Subgroup G)) := by
    intro P3 P5
    have N3 := normal_of_count n3 P3
    have N5 := normal_of_count n5 P5
    have c3 : Nat.card (P3 : Subgroup G) = 9 := by
      rw [card_sylow p3 h3 (by norm_num) P3]; norm_num
    have c5 : Nat.card (P5 : Subgroup G) = 5 := by
      rw [card_sylow p5 h5 (by norm_num) P5]; norm_num
    obtain ⟨dis, -, card, ⟨e⟩⟩ :=
      coprime_normals (P3 : Subgroup G) P5 (by rw [c3, c5]; norm_num)
    have top : (P3 : Subgroup G) ⊔ P5 = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [card, c3, c5, hG])
    exact ⟨N3, N5, c3, c5, dis.eq_bot, top,
      ⟨(e.trans ((MulEquiv.subgroupCongr top).trans Subgroup.topEquiv)).symm⟩⟩
  refine ⟨main, fun a b => ?_⟩
  obtain ⟨P3⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨P5⟩ := Sylow.nonempty (p := 5) (G := G)
  obtain ⟨-, -, c3, c5, -, -, ⟨e⟩⟩ := main P3 P5
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  have : Fact (Nat.Prime 5) := ⟨p5⟩
  have : IsCyclic (P5 : Subgroup G) := isCyclic_of_prime_card c5
  let := IsCyclic.commGroup (α := (P5 : Subgroup G))
  have com3 : ∀ x y : (P3 : Subgroup G), x * y = y * x := fun x y =>
    (IsPGroup.commGroupOfCardEqPrimeSq (p := 3) (G := (P3 : Subgroup G))
      (by rw [c3]; norm_num)).mul_comm x y
  apply e.injective
  rw [map_mul, map_mul]
  exact Prod.ext (com3 _ _) (mul_comm _ _)

/-! ## Exercises 9 and 11 -/

abbrev A4 := alternatingGroup (Fin 4)

lemma card_A4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

lemma two_threes : ∃ T U : Subgroup A4, Nat.card T = 3 ∧ Nat.card U = 3 ∧ T ≠ U := by
  let c : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let d : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have oc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
  have od : orderOf d = 3 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨Subgroup.zpowers c, Subgroup.zpowers d, by rw [Nat.card_zpowers, oc],
    by rw [Nat.card_zpowers, od], fun e => ?_⟩
  have m : d ∈ Subgroup.zpowers c := e ▸ Subgroup.mem_zpowers d
  have fin : IsOfFinOrder c := orderOf_pos_iff.mp (by omega)
  rw [← fin.mem_powers_iff_mem_zpowers, fin.mem_powers_iff_mem_range_orderOf, oc] at m
  obtain ⟨i, hi, e'⟩ := Finset.mem_image.mp m
  rw [Finset.mem_range] at hi
  interval_cases i <;> revert e' <;> decide

/-- A subgroup of order `3` in `A₄` has trivial core: it is not the only one, so not normal. -/
lemma core_A4 (T : Subgroup A4) (hT : Nat.card T = 3) : T.normalCore = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have d : Nat.card T.normalCore ∣ 3 := hT ▸ Subgroup.card_dvd_of_le T.normalCore_le
  rcases (Nat.dvd_prime Nat.prime_three).mp d with e | e
  · exact Subgroup.card_eq_one.mp e
  · exfalso
    have eq : T.normalCore = T :=
      Subgroup.eq_of_le_of_card_ge T.normalCore_le (by rw [e, hT])
    have N : T.Normal := eq ▸ T.normalCore_normal
    have h12 : Nat.card A4 = 3 ^ 1 * 4 := by rw [card_A4]; norm_num
    have only : ∀ U : Subgroup A4, Nat.card U = 3 → U = T := by
      intro U hU
      have pg : ∀ W : Subgroup A4, Nat.card W = 3 → IsPGroup 3 W := fun W hW =>
        IsPGroup.of_card (n := 1) (by rw [hW, pow_one])
      have syl : ∀ W : Subgroup A4, Nat.card W = 3 → ∃ S : Sylow 3 A4, (S : Subgroup A4) = W := by
        intro W hW
        obtain ⟨S, hS⟩ := (pg W hW).exists_le_sylow
        refine ⟨S, (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
        rw [card_sylow Nat.prime_three h12 (by norm_num) S, hW, pow_one]
      obtain ⟨S, hS⟩ := syl T hT
      obtain ⟨R, hR⟩ := syl U hU
      have : (S : Subgroup A4).Normal := hS ▸ N
      have := Sylow.unique_of_normal S this
      rw [← hS, ← hR, Subsingleton.elim R S]
    obtain ⟨U, W, hU, hW, ne⟩ := two_threes
    exact ne ((only U hU).trans (only W hW).symm)

/-- The Sylow `3`-subgroups of `B × A₄`, for a group `B` of order `3 ^ k`. -/
lemma product_A4 (B : Type*) [Group B] [Finite B] (k : ℕ) (hB : Nat.card B = 3 ^ k) :
    Nat.card {T : Subgroup A4 // Nat.card T = 3} = 4 ∧
    Nat.card (Sylow 3 (B × A4)) = 4 ∧
    ∀ S : Sylow 3 (B × A4),
      (∃ T : Subgroup A4, Nat.card T = 3 ∧ (S : Subgroup (B × A4)) = (⊤ : Subgroup B).prod T) ∧
      (S : Subgroup (B × A4)).normalCore = (⊤ : Subgroup B).prod ⊥ ∧
      Nat.card (S : Subgroup (B × A4)).normalCore = 3 ^ k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p3 := Nat.prime_three
  have h12 : Nat.card A4 = 3 ^ 1 * 4 := by rw [card_A4]; norm_num
  have hG : Nat.card (B × A4) = 3 ^ (k + 1) * 4 := by
    rw [Nat.card_prod, hB, card_A4, pow_succ]; ring
  have cprod : ∀ T : Subgroup A4, Nat.card ((⊤ : Subgroup B).prod T) = 3 ^ k * Nat.card T := by
    intro T
    rw [Nat.card_congr ((⊤ : Subgroup B).prodEquiv T).toEquiv, Nat.card_prod,
      Subgroup.card_top, hB]
  have syl : ∀ T : Subgroup A4, Nat.card T = 3 →
      ∃ S : Sylow 3 (B × A4), (S : Subgroup (B × A4)) = (⊤ : Subgroup B).prod T := by
    intro T hT
    have pg : IsPGroup 3 ((⊤ : Subgroup B).prod T) :=
      IsPGroup.of_card (n := k + 1) (by rw [cprod, hT, pow_succ])
    obtain ⟨S, hS⟩ := pg.exists_le_sylow
    refine ⟨S, (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
    rw [card_sylow p3 hG (by norm_num) S, cprod, hT, pow_succ]
  have shape : ∀ S : Sylow 3 (B × A4),
      ∃ T : Subgroup A4, Nat.card T = 3 ∧ (S : Subgroup (B × A4)) = (⊤ : Subgroup B).prod T := by
    intro S
    have N : ((⊤ : Subgroup B).prod (⊥ : Subgroup A4)).Normal := Subgroup.prod_normal _ _
    have pg : IsPGroup 3 ((⊤ : Subgroup B).prod (⊥ : Subgroup A4)) :=
      IsPGroup.of_card (n := k) (by rw [cprod, Subgroup.card_bot, mul_one])
    obtain ⟨R, hR⟩ := pg.exists_le_sylow
    have le : (⊤ : Subgroup B).prod (⊥ : Subgroup A4) ≤ (S : Subgroup (B × A4)) := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (B × A4) R S
      intro x hx
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      refine hR ?_
      have := N.conj_mem x hx g⁻¹
      rw [inv_inv] at this
      simpa [MulAut.smul_def, MulAut.conj_inv_apply] using this
    let T : Subgroup A4 := (S : Subgroup (B × A4)).map (MonoidHom.snd B A4)
    have eq : (S : Subgroup (B × A4)) = (⊤ : Subgroup B).prod T := by
      ext ⟨b, a⟩
      constructor
      · intro h
        exact ⟨Subgroup.mem_top _, (b, a), h, rfl⟩
      · rintro ⟨-, ⟨b', a'⟩, h, rfl : a' = a⟩
        have m : (b * b'⁻¹, (1 : A4)) ∈ (S : Subgroup (B × A4)) :=
          le ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩
        simpa using (S : Subgroup (B × A4)).mul_mem m h
    refine ⟨T, ?_, eq⟩
    have c := card_sylow p3 hG (by norm_num) S
    rw [eq, cprod, pow_succ] at c
    exact Nat.eq_of_mul_eq_mul_left (pow_pos p3.pos k) c
  have core : ∀ T : Subgroup A4, Nat.card T = 3 →
      ((⊤ : Subgroup B).prod T).normalCore = (⊤ : Subgroup B).prod ⊥ := by
    intro T hT
    apply le_antisymm
    · intro x hx
      refine ⟨Subgroup.mem_top _, ?_⟩
      have : x.2 ∈ T.normalCore := fun g => by
        have := hx (1, g)
        exact (Subgroup.mem_prod.mp this).2
      rwa [core_A4 T hT] at this
    · have : ((⊤ : Subgroup B).prod (⊥ : Subgroup A4)).Normal := Subgroup.prod_normal _ _
      exact Subgroup.normal_le_normalCore.mpr (Subgroup.prod_mono le_rfl bot_le)
  have nA : Nat.card (Sylow 3 A4) = 4 ∧ Nat.card {T : Subgroup A4 // Nat.card T = 3} = 4 := by
    have eqv : Sylow 3 A4 ≃ {T : Subgroup A4 // Nat.card T = 3} := by
      refine Equiv.ofBijective (fun S => ⟨S, by
        rw [card_sylow p3 h12 (by norm_num) S, pow_one]⟩) ⟨fun S R e => ?_, fun T => ?_⟩
      · exact Sylow.ext (congrArg Subtype.val e)
      · have pg : IsPGroup 3 T.1 := IsPGroup.of_card (n := 1) (by rw [T.2, pow_one])
        obtain ⟨S, hS⟩ := pg.exists_le_sylow
        refine ⟨S, Subtype.ext (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
        rw [card_sylow p3 h12 (by norm_num) S, T.2, pow_one]
    have four : Nat.card (Sylow 3 A4) = 4 := by
      obtain ⟨d, c⟩ := sylow_count p3 h12 (by norm_num)
      have : Nat.card (Sylow 3 A4) ∈ (Nat.divisors 4).filter (fun d => d % 3 = 1) := by
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨d, by norm_num⟩, c⟩
      rw [show (Nat.divisors 4).filter (fun d => d % 3 = 1) = {1, 4} by decide,
        Finset.mem_insert, Finset.mem_singleton] at this
      refine this.resolve_left fun one => ?_
      have := (Nat.card_eq_one_iff_unique.mp one).1
      have := eqv.symm.subsingleton
      obtain ⟨T, U, hT, hU, ne⟩ := two_threes
      exact ne (congrArg Subtype.val (Subsingleton.elim
        (⟨T, hT⟩ : {T : Subgroup A4 // Nat.card T = 3}) ⟨U, hU⟩))
    exact ⟨four, (Nat.card_congr eqv).symm.trans four⟩
  have nG : Nat.card (Sylow 3 (B × A4)) = 4 := by
    refine Eq.trans ?_ nA.2
    symm
    have key : ∀ T U : Subgroup A4,
        (⊤ : Subgroup B).prod T = (⊤ : Subgroup B).prod U → T = U := by
      intro T U e
      ext a
      have := SetLike.ext_iff.mp e (1, a)
      simpa [Subgroup.mem_prod] using this
    refine Nat.card_congr (Equiv.ofBijective (fun T => Classical.choose (syl T.1 T.2))
      ⟨fun T U e => ?_, fun S => ?_⟩)
    · apply Subtype.ext
      apply key
      rw [← Classical.choose_spec (syl T.1 T.2), ← Classical.choose_spec (syl U.1 U.2)]
      exact congrArg (fun S : Sylow 3 (B × A4) => (S : Subgroup (B × A4))) e
    · obtain ⟨T, hT, e⟩ := shape S
      exact ⟨⟨T, hT⟩, Sylow.ext ((Classical.choose_spec (syl T hT)).trans e.symm)⟩
  refine ⟨nA.2, nG, fun S => ?_⟩
  obtain ⟨T, hT, e⟩ := shape S
  have ec : (S : Subgroup (B × A4)).normalCore = (⊤ : Subgroup B).prod ⊥ := by
    rw [e, core T hT]
  exact ⟨⟨T, hT, e⟩, ec, by rw [ec, cprod, Subgroup.card_bot, mul_one]⟩

/-- The bound for the core of a Sylow `3`-subgroup of index `4`. -/
lemma core_bound {G : Type*} [Group G] [Finite G] (S : Subgroup G) (hS : S.index = 4) :
    (MulAction.toPermHom G (G ⧸ S)).ker = S.normalCore ∧
    S.normalCore.index ∣ 24 ∧ S.normalCore.index ∣ Nat.card G := by
  have k : (MulAction.toPermHom G (G ⧸ S)).ker = S.normalCore :=
    (Subgroup.normalCore_eq_ker S).symm
  refine ⟨k, ?_, Subgroup.index_dvd_card _⟩
  rw [← k, Subgroup.index_ker]
  have c : Nat.card (Equiv.Perm (G ⧸ S)) = 24 := by
    rw [Nat.card_perm, ← Subgroup.index_eq_card, hS]; decide
  exact c ▸ Subgroup.card_subgroup_dvd_card _

/-- `x.grp.sylow.forcing-a-normal-sylow.09.solution` -/
theorem order_36_flaw :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 36 →
      (∀ (N : Subgroup G) [N.Normal], IsPGroup 3 N → ∀ S : Sylow 3 G, N ≤ S) ∧
      (∀ S : Sylow 3 G, Nat.card (S : Subgroup G) = 9 ∧ (S : Subgroup G).index = 4 ∧
        ∃ K : Subgroup G, K = (MulAction.toPermHom G (G ⧸ (S : Subgroup G))).ker ∧
          K = (S : Subgroup G).normalCore ∧ K ≤ S ∧ K.Normal ∧
          K.index ∣ 24 ∧ K.index ∣ 36 ∧ K.index ∣ 12 ∧ 3 ≤ Nat.card K ∧ K ≠ ⊥ ∧
          (Nat.card K = 3 ∨ Nat.card K = 9)) ∧
      (∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9)) ∧ ¬ IsSimpleGroup G) ∧
    (Nat.card (Multiplicative (ZMod 3) × A4) = 36 ∧
      Nat.card {T : Subgroup A4 // Nat.card T = 3} = 4 ∧
      Nat.card (Sylow 3 (Multiplicative (ZMod 3) × A4)) = 4 ∧
      ∀ S : Sylow 3 (Multiplicative (ZMod 3) × A4),
        (∃ T : Subgroup A4, Nat.card T = 3 ∧
          (S : Subgroup (Multiplicative (ZMod 3) × A4))
            = (⊤ : Subgroup (Multiplicative (ZMod 3))).prod T) ∧
        (S : Subgroup (Multiplicative (ZMod 3) × A4)).normalCore
          = (⊤ : Subgroup (Multiplicative (ZMod 3))).prod ⊥ ∧
        Nat.card (S : Subgroup (Multiplicative (ZMod 3) × A4)).normalCore = 3 ∧
        (S : Subgroup (Multiplicative (ZMod 3) × A4)).normalCore ≠ S ∧
        ¬ (S : Subgroup (Multiplicative (ZMod 3) × A4)).Normal) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p3 := Nat.prime_three
  constructor
  · intro G _ _ hG
    have h3 : Nat.card G = 3 ^ 2 * 4 := by rw [hG]; norm_num
    have part : ∀ S : Sylow 3 G, Nat.card (S : Subgroup G) = 9 ∧ (S : Subgroup G).index = 4 ∧
        ∃ K : Subgroup G, K = (MulAction.toPermHom G (G ⧸ (S : Subgroup G))).ker ∧
          K = (S : Subgroup G).normalCore ∧ K ≤ S ∧ K.Normal ∧
          K.index ∣ 24 ∧ K.index ∣ 36 ∧ K.index ∣ 12 ∧ 3 ≤ Nat.card K ∧ K ≠ ⊥ ∧
          (Nat.card K = 3 ∨ Nat.card K = 9) := by
      intro S
      have c9 : Nat.card (S : Subgroup G) = 9 := by
        rw [card_sylow p3 h3 (by norm_num) S]; norm_num
      have i4 : (S : Subgroup G).index = 4 := by
        have := Subgroup.card_mul_index (S : Subgroup G)
        rw [c9, hG] at this; omega
      obtain ⟨k, d24, d36⟩ := core_bound (S : Subgroup G) i4
      rw [hG] at d36
      have d12 : (S : Subgroup G).normalCore.index ∣ 12 := by
        have := Nat.dvd_gcd d24 d36
        rwa [show Nat.gcd 24 36 = 12 by decide] at this
      have m := Subgroup.card_mul_index (S : Subgroup G).normalCore
      rw [hG] at m
      have le12 := Nat.le_of_dvd (by norm_num) d12
      have ge : 3 ≤ Nat.card (S : Subgroup G).normalCore := by
        by_contra h
        have := Nat.mul_le_mul (show Nat.card (S : Subgroup G).normalCore ≤ 2 by omega) le12
        omega
      have d9 : Nat.card (S : Subgroup G).normalCore ∣ 3 ^ 2 := by
        have := Subgroup.card_dvd_of_le (S : Subgroup G).normalCore_le
        rwa [c9] at this
      have or : Nat.card (S : Subgroup G).normalCore = 3 ∨
          Nat.card (S : Subgroup G).normalCore = 9 := by
        obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow p3).mp d9
        interval_cases i
        · omega
        · left; simpa using e
        · right; simpa using e
      refine ⟨c9, i4, _, k.symm, rfl, Subgroup.normalCore_le _, Subgroup.normalCore_normal _,
        d24, d36, d12, ge, fun e => ?_, or⟩
      rw [e, Subgroup.card_bot] at ge
      omega
    obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := G)
    obtain ⟨-, -, K, -, -, -, KN, -, -, -, -, -, or⟩ := part S
    refine ⟨fun N _ hN R => ?_, part, ⟨K, KN, or⟩, fun simple => ?_⟩
    · obtain ⟨Q, hQ⟩ := hN.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q R
      intro x hx
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      refine hQ ?_
      have := (inferInstance : N.Normal).conj_mem x hx g⁻¹
      rw [inv_inv] at this
      simpa [MulAut.smul_def, MulAut.conj_inv_apply] using this
    · have := KN
      rcases simple.eq_bot_or_eq_top_of_normal K with e | e
      · rw [e, Subgroup.card_bot] at or; omega
      · rw [e, Subgroup.card_top, hG] at or; omega
  · have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 ^ 1 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]
    obtain ⟨a, b, all⟩ := product_A4 (Multiplicative (ZMod 3)) 1 c3
    have cG : Nat.card (Multiplicative (ZMod 3) × A4) = 36 := by
      rw [Nat.card_prod, c3, card_A4]; norm_num
    refine ⟨cG, a, b, fun S => ?_⟩
    obtain ⟨s, core, cc⟩ := all S
    have c9 : Nat.card (S : Subgroup (Multiplicative (ZMod 3) × A4)) = 9 := by
      rw [card_sylow (a := 2) (m := 4) p3 (by rw [cG]; norm_num) (by norm_num) S]; norm_num
    refine ⟨s, core, by simpa using cc, fun e => ?_, fun n => ?_⟩
    · rw [e, c9] at cc; norm_num at cc
    · have := Sylow.unique_of_normal S n
      rw [Nat.card_unique] at b
      omega

/-! ## Exercise 10 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.10.solution` -/
theorem lines_in_order :
    (∀ (p a m : ℕ), p.Prime → 1 ≤ a → 1 ≤ m → m < p →
      ∀ (G : Type*) [Group G] [Finite G], Nat.card G = p ^ a * m → ∀ S : Sylow p G,
        -- B
        Nat.card (G ⧸ (S : Subgroup G)) = m ∧
        -- F
        (∃ φ : G →* Equiv.Perm (Fin m), φ.ker = (S : Subgroup G).normalCore) ∧
        (S : Subgroup G).normalCore ≤ S ∧ (S : Subgroup G).normalCore.Normal ∧
        -- G
        (S : Subgroup G).normalCore.index ∣ m.factorial ∧
        -- A
        ¬ p ∣ m.factorial ∧ ¬ p ∣ (S : Subgroup G).normalCore.index ∧
        -- E
        p ^ a ∣ Nat.card (S : Subgroup G).normalCore ∧
        -- D
        (S : Subgroup G).normalCore = S ∧ (S : Subgroup G).Normal ∧
        -- H
        (S : Subgroup G).normalCore.index = m ∧ Nat.card (Sylow p G) = 1 ∧
        ((S : Subgroup G).normalCore.index = Nat.card (Sylow p G) ↔ m = 1) ∧
        (m = 1 → (S : Subgroup G) = ⊤)) ∧
    -- C fails for `m = 4`, `p = 7`
    (Nat.Prime 7 ∧ 4 < 7 ∧ ¬ 4 ∣ 7 - 1) := by
  refine ⟨?_, by norm_num, by norm_num, by decide⟩
  intro p a m hp ha hm1 hmp G _ _ hG S
  have : Fact p.Prime := ⟨hp⟩
  have pm : ¬ p ∣ m := fun d => (Nat.le_of_dvd hm1 d).not_gt hmp
  have cS := card_sylow hp hG pm S
  have iS : (S : Subgroup G).index = m := by
    have := Subgroup.card_mul_index (S : Subgroup G)
    rw [cS, hG] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) this
  have cQ : Nat.card (G ⧸ (S : Subgroup G)) = m := by rw [← Subgroup.index_eq_card, iS]
  let e : G ⧸ (S : Subgroup G) ≃ Fin m := Finite.equivFinOfCardEq cQ
  let φ : G →* Equiv.Perm (Fin m) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ (S : Subgroup G)))
  have kφ : φ.ker = (S : Subgroup G).normalCore := by
    rw [Subgroup.normalCore_eq_ker]
    exact MonoidHom.ker_mulEquiv_comp _ e.permCongrHom
  have dvd : (S : Subgroup G).normalCore.index ∣ m.factorial := by
    rw [← kφ, Subgroup.index_ker]
    have c : Nat.card (Equiv.Perm (Fin m)) = m.factorial := by
      rw [Nat.card_perm, Nat.card_fin]
    exact c ▸ Subgroup.card_subgroup_dvd_card _
  have nf : ¬ p ∣ m.factorial := fun h => (hp.dvd_factorial.mp h).not_gt hmp
  have ni : ¬ p ∣ (S : Subgroup G).normalCore.index := fun h => nf (h.trans dvd)
  have paK : p ^ a ∣ Nat.card (S : Subgroup G).normalCore := by
    have h : p ^ a ∣ Nat.card (S : Subgroup G).normalCore * (S : Subgroup G).normalCore.index := by
      rw [Subgroup.card_mul_index, hG]; exact dvd_mul_right _ _
    exact (Nat.Coprime.pow_left a
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr ni)).dvd_of_dvd_mul_right h
  have eq : (S : Subgroup G).normalCore = S :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.normalCore_le _)
      (cS ▸ Nat.le_of_dvd Nat.card_pos paK)
  have N : (S : Subgroup G).Normal := eq ▸ Subgroup.normalCore_normal _
  have one : Nat.card (Sylow p G) = 1 := by
    have := Sylow.unique_of_normal S N
    exact Nat.card_unique
  have iK : (S : Subgroup G).normalCore.index = m := by rw [eq, iS]
  refine ⟨cQ, ⟨φ, kφ⟩, Subgroup.normalCore_le _, Subgroup.normalCore_normal _, dvd, nf, ni, paK,
    eq, N, iK, one, by rw [iK, one], fun h => ?_⟩
  rw [← Subgroup.index_eq_one, iS, h]

/-! ## Exercise 11 -/

/-- `x.grp.sylow.forcing-a-normal-sylow.11.solution` -/
theorem core_of_order_108 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 108 →
      (∀ S : Sylow 3 G, Nat.card (S : Subgroup G) = 27 ∧ (S : Subgroup G).index = 4 ∧
        (S : Subgroup G).normalCore.index ∣ 12 ∧
        (Nat.card (S : Subgroup G).normalCore = 9 ∨
          Nat.card (S : Subgroup G).normalCore = 27)) ∧
      ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 9 ∨ Nat.card N = 27)) ∧
    (Nat.card (Multiplicative (ZMod 108)) = 108 ∧
      ∀ S : Sylow 3 (Multiplicative (ZMod 108)),
        (S : Subgroup (Multiplicative (ZMod 108))).normalCore = S ∧
        Nat.card (S : Subgroup (Multiplicative (ZMod 108))).normalCore = 27) ∧
    (Nat.card ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4) = 108 ∧
      Nat.card (Sylow 3 ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4)) = 4 ∧
      ∀ S : Sylow 3 ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4),
        (∃ T : Subgroup A4, Nat.card T = 3 ∧
          (S : Subgroup ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4))
            = (⊤ : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))).prod T) ∧
        (S : Subgroup ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4)).normalCore
          = (⊤ : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))).prod ⊥ ∧
        Nat.card
          (S : Subgroup ((Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) × A4)).normalCore
          = 9) ∧
    (¬ ForcedAt 2 108 ∧ ¬ ForcedAt 3 108) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p3 := Nat.prime_three
  have gen : ∀ (G : Type _) [Group G] [Finite G], Nat.card G = 108 →
      ∀ S : Sylow 3 G, Nat.card (S : Subgroup G) = 27 ∧ (S : Subgroup G).index = 4 ∧
        (S : Subgroup G).normalCore.index ∣ 12 ∧
        (Nat.card (S : Subgroup G).normalCore = 9 ∨
          Nat.card (S : Subgroup G).normalCore = 27) := by
    intro G _ _ hG S
    have h3 : Nat.card G = 3 ^ 3 * 4 := by rw [hG]; norm_num
    have c27 : Nat.card (S : Subgroup G) = 27 := by
      rw [card_sylow p3 h3 (by norm_num) S]; norm_num
    have i4 : (S : Subgroup G).index = 4 := by
      have := Subgroup.card_mul_index (S : Subgroup G)
      rw [c27, hG] at this; omega
    obtain ⟨-, d24, d108⟩ := core_bound (S : Subgroup G) i4
    rw [hG] at d108
    have d12 : (S : Subgroup G).normalCore.index ∣ 12 := by
      have := Nat.dvd_gcd d24 d108
      rwa [show Nat.gcd 24 108 = 12 by decide] at this
    have m := Subgroup.card_mul_index (S : Subgroup G).normalCore
    rw [hG] at m
    have le12 := Nat.le_of_dvd (by norm_num) d12
    have ge : 9 ≤ Nat.card (S : Subgroup G).normalCore := by
      by_contra h
      have := Nat.mul_le_mul (show Nat.card (S : Subgroup G).normalCore ≤ 8 by omega) le12
      omega
    have d27 : Nat.card (S : Subgroup G).normalCore ∣ 3 ^ 3 := by
      have := Subgroup.card_dvd_of_le (S : Subgroup G).normalCore_le
      rwa [c27] at this
    refine ⟨c27, i4, d12, ?_⟩
    obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow p3).mp d27
    interval_cases i
    · omega
    · rw [pow_one] at e; omega
    · left; simpa using e
    · right; simpa using e
  refine ⟨fun G _ _ hG => ⟨gen G hG, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := G)
    exact ⟨_, Subgroup.normalCore_normal _, (gen G hG S).2.2.2⟩
  · have c : Nat.card (Multiplicative (ZMod 108)) = 108 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    refine ⟨c, fun S => ?_⟩
    have e : (S : Subgroup (Multiplicative (ZMod 108))).normalCore = S :=
      Subgroup.normalCore_eq_self _
    refine ⟨e, ?_⟩
    rw [e, card_sylow (a := 3) (m := 4) p3 (by rw [c]; norm_num) (by norm_num) S]
    norm_num
  · have c9 : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 ^ 2 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_two]
    obtain ⟨-, b, all⟩ := product_A4 (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) 2 c9
    refine ⟨by rw [Nat.card_prod, c9, card_A4]; norm_num, b, fun S => ?_⟩
    obtain ⟨s, core, cc⟩ := all S
    exact ⟨s, core, by rw [cc]; norm_num⟩
  · constructor
    · intro h
      have := h.2.2 2 27 (by norm_num) (by norm_num) 3 (by norm_num) (by decide)
      omega
    · intro h
      have := h.2.2 3 4 (by norm_num) (by norm_num) 4 dvd_rfl (by decide)
      omega

end Arche.Lessons.Sol.L5.C5
