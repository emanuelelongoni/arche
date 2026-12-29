import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder
import Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups
import Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrder168
import Mathlib

/-! Certificates for the worked solutions of exercises 12 and 14 to 16 on forcing a normal Sylow
subgroup, and 1 to 6 on the absence of simple groups below order 60. -/

namespace Arche.Lessons.Sol.L5.C6

open Arche.Lessons.Catalogue.Sylow.ForcedOrders Subgroup

universe u

open scoped Pointwise

/-! ## Helpers -/

lemma sylow_facts {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card (S : Subgroup G) = p ^ a ∧ Nat.card (Sylow p G) ∣ m ∧
      Nat.card (Sylow p G) % p = 1 ∧
      Nat.card (Sylow p G) = (normalizer ((S : Subgroup G) : Set G)).index ∧
      (S : Subgroup G).index = m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, -, congr, -, i, d⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.counting hG hm S
  refine ⟨(Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).1 S, d, ?_, n, i⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at congr
  exact congr

lemma sylow_count {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  exact ⟨(sylow_facts hp hG hm S).2.1, (sylow_facts hp hG hm S).2.2.1⟩

lemma normal_of_count {G : Type*} [Group G] [Finite G] {p : ℕ}
    (h : Nat.card (Sylow p G) = 1) (S : Sylow p G) : (S : Subgroup G).Normal := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact S.normal_of_subsingleton

lemma count_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) (h : (S : Subgroup G).Normal) : Nat.card (Sylow p G) = 1 := by
  have := Sylow.unique_of_normal S h
  exact Nat.card_unique

/-- When the order has `p` to the first power, the elements of order `p` count the Sylow
subgroups. -/
lemma elements_count {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    {x : G | orderOf x = p}.ncard = (p - 1) * Nat.card (Sylow p G) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.count hp]
  congr 1
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun S : Sylow p G => (⟨(S : Subgroup G),
      (Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.sylow_iff hp h1 h2 _).mp ⟨S, rfl⟩⟩ :
        {H : Subgroup G // Nat.card H = p})) ⟨?_, ?_⟩)
  · intro S T h
    exact Sylow.ext (congrArg Subtype.val h)
  · rintro ⟨H, hH⟩
    obtain ⟨S, hS⟩ :=
      (Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.sylow_iff hp h1 h2 H).mpr hH
    exact ⟨S, Subtype.ext hS⟩

/-- A normal subgroup of index prime to `p` with one Sylow `p`-subgroup forces one in the group. -/
lemma count_of_normal_subgroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (hi : ¬ p ∣ H.index) (h : Nat.card (Sylow p H) = 1) :
    Nat.card (Sylow p G) = 1 := by
  have le : ∀ P : Sylow p G, (P : Subgroup G) ≤ H := by
    intro P x hx
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
    have hk' : x ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    have d1 : orderOf (x : G ⧸ H) ∣ p ^ k := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← QuotientGroup.mk_pow, hk', QuotientGroup.mk_one]
    have d2 : orderOf (x : G ⧸ H) ∣ H.index := orderOf_dvd_natCard _
    have cop : Nat.Coprime (p ^ k) H.index :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hi)
    have := Nat.dvd_gcd d1 d2
    rw [cop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff x).mp this
  have := (Nat.card_eq_one_iff_unique.mp h).1
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => ?_⟩, inferInstance⟩
  have e : P.subtype (le P) = Q.subtype (le Q) := Subsingleton.elim _ _
  exact Sylow.subtype_injective e

lemma forced_of {p a m n : ℕ} (hp : p.Prime) (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (ha : 1 ≤ a)
    (hm0 : 0 < m) (h : ∀ d ∈ m.divisors, d % p = 1 → d = 1) : ForcedAt p n := by
  refine ⟨hn ▸ Nat.mul_pos (pow_pos hp.pos _) hm0,
    hn ▸ (dvd_pow_self p (by omega)).mul_right m, fun b k hk hpk d hd hc => ?_⟩
  obtain rfl := cofactor_unique hp (hn.symm.trans hk) hm hpk
  refine h d (Nat.mem_divisors.mpr ⟨hd, by omega⟩) ?_
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hc

lemma one_of_divisors {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (hm0 : 0 < m)
    (h : ∀ d ∈ m.divisors, d % p = 1 → d = 1) : Nat.card (Sylow p G) = 1 := by
  obtain ⟨d, c⟩ := sylow_count hp hG hm
  exact h _ (Nat.mem_divisors.mpr ⟨d, by omega⟩) c

/-! ## A semidirect product in which the Sylow `p`-subgroup is not normal -/

lemma left_conj {N K : Type*} [Group N] [Group K] (φ : K →* MulAut N) (n : N) (g : K) :
    (SemidirectProduct.inl n * SemidirectProduct.inr g * (SemidirectProduct.inl n)⁻¹ :
      N ⋊[φ] K).left = n * φ g n⁻¹ := by
  simp [← map_inv]

/-- For a finite field `F` with `p` dividing `|F| - 1`, a group of order `|F| * p ^ a * c` none of
whose Sylow `p`-subgroups is normal. -/
lemma field_construction (F : Type) [Field F] [Finite F] {p a c : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hc : 0 < c) (hpF : p ∣ Nat.card F - 1) (hpc : ¬ p ∣ c) (hpF' : ¬ p ∣ Nat.card F) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = Nat.card F * p ^ a * c ∧ ∀ Q : Sylow p G, ¬ (Q : Subgroup G).Normal := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero c := ⟨hc.ne'⟩
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) p (by rwa [Nat.card_units])
  have hζn : ζ ^ p ^ a = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hζ]
    exact dvd_pow_self p (by omega)
  let α : Fˣ →* MulAut (Multiplicative F) :=
    { toFun := fun u => AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv F u)
      map_one' := by
        apply MulEquiv.ext
        intro x
        change Multiplicative.ofAdd ((1 : Fˣ) • x.toAdd) = x
        simp
      map_mul' := by
        intro u v
        apply MulEquiv.ext
        intro x
        change Multiplicative.ofAdd ((u * v) • x.toAdd) =
          Multiplicative.ofAdd (u • v • x.toAdd)
        rw [mul_smul] }
  let f : Multiplicative (ZMod (p ^ a)) →* Fˣ :=
    { toFun := fun i => ζ ^ i.toAdd.val
      map_one' := by simp
      map_mul' := by
        intro i j
        change ζ ^ (i.toAdd + j.toAdd).val = _
        rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζn] }
  let φ : Multiplicative (ZMod (p ^ a)) →* MulAut (Multiplicative F) := α.comp f
  let H := Multiplicative F ⋊[φ] Multiplicative (ZMod (p ^ a))
  have : Finite H := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let G := H × Multiplicative (ZMod c)
  have cm : ∀ n, Nat.card (Multiplicative (ZMod n)) = n := fun n => by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have cG : Nat.card G = Nat.card F * p ^ a * c := by
    rw [Nat.card_prod, SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, cm, cm]
  refine ⟨G, inferInstance, inferInstance, cG, ?_⟩
  let ι : Multiplicative (ZMod (p ^ a)) →* G :=
    (MonoidHom.inl H (Multiplicative (ZMod c))).comp SemidirectProduct.inr
  have ιinj : Function.Injective ι := fun x y h =>
    SemidirectProduct.inr_injective (congrArg Prod.fst h)
  have cP : Nat.card ι.range = p ^ a := by
    rw [← Nat.card_congr (MonoidHom.ofInjective ιinj).toEquiv, cm]
  have hpG : ¬ p ∣ Nat.card F * c := fun h =>
    (hp.dvd_mul.mp h).elim hpF' hpc
  have cG' : Nat.card G = p ^ a * (Nat.card F * c) := by rw [cG]; ring
  obtain ⟨P, hP⟩ := (IsPGroup.of_card cP).exists_le_sylow
  have eP : ι.range = P := by
    refine eq_of_le_of_card_ge hP (le_of_eq ?_)
    rw [cP]
    exact (sylow_facts hp cG' hpG P).1
  intro Q hQ
  have one := count_of_normal Q hQ
  have hN : (ι.range).Normal := eP ▸ normal_of_count one P
  let g : Multiplicative (ZMod (p ^ a)) := Multiplicative.ofAdd 1
  have hfg : f g = ζ := by
    change ζ ^ (1 : ZMod (p ^ a)).val = ζ
    have : Fact (1 < p ^ a) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    rw [ZMod.val_one, pow_one]
  let x : G := (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)), 1)
  obtain ⟨y, hy⟩ := hN.conj_mem (ι g) ⟨g, rfl⟩ x
  have h1 := congrArg Prod.fst hy
  have hl : (1 : Multiplicative F) = Multiplicative.ofAdd (1 : F) *
      φ g (Multiplicative.ofAdd (1 : F))⁻¹ :=
    (congrArg SemidirectProduct.left h1).trans
      (left_conj φ (Multiplicative.ofAdd (1 : F)) g)
  have h2 := congrArg Multiplicative.toAdd hl
  have h3 : (0 : F) = 1 + (f g : F) * (-1) := h2
  rw [hfg] at h3
  have : ζ = 1 := Units.ext (by rw [Units.val_one]; linear_combination h3)
  rw [this, orderOf_one] at hζ
  exact hp.one_lt.ne hζ

/-! ## Forcing a normal Sylow subgroup -/

/-- Two elements of order dividing `2` whose product has order `3` cannot both lie in a normal
subgroup of order `16`. -/
lemma no_normal_sixteen {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 48)
    (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : orderOf (x * y) = 3)
    (N : Subgroup G) (hN : N.Normal) : Nat.card N ≠ 16 := by
  intro h16
  have hi : N.index = 3 := by
    have := N.card_mul_index
    rw [h16, hG] at this
    omega
  have mem : ∀ z : G, z ^ 2 = 1 → z ∈ N := by
    intro z hz
    have d1 : orderOf (z : G ⧸ N) ∣ 2 := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← QuotientGroup.mk_pow, hz, QuotientGroup.mk_one]
    have d2 : orderOf (z : G ⧸ N) ∣ 3 := by
      have : Nat.card (G ⧸ N) = 3 := hi
      exact this ▸ orderOf_dvd_natCard _
    have := Nat.dvd_gcd d1 d2
    rw [show Nat.gcd 2 3 = 1 from rfl, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff z).mp this
  have m := N.mul_mem (mem x hx) (mem y hy)
  have := orderOf_dvd_natCard N m
  rw [hxy, h16] at this
  omega

lemma order48 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 48)
    (no : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 16) :
    Nat.card (Sylow 2 G) = 3 ∧
    ∃ K : Subgroup G, K = (⨅ P : Sylow 2 G, (P : Subgroup G)) ∧ K.Normal ∧ Nat.card K = 8 ∧
      ∃ ψ : G →* Equiv.Perm (Fin 3), Function.Surjective ψ ∧ ψ.ker = K := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨p2⟩
  have hG' : Nat.card G = 2 ^ 4 * 3 := by rw [hG]; norm_num
  have facts := fun P : Sylow 2 G => sylow_facts p2 hG' (by norm_num) P
  have n3 : Nat.card (Sylow 2 G) = 3 := by
    obtain ⟨d, c⟩ := sylow_count p2 hG' (by norm_num)
    rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
    · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      exact absurd ⟨(P : Subgroup G), normal_of_count h P, (facts P).1⟩ no
    · exact h
  refine ⟨n3, ?_⟩
  have e : Sylow 2 G ≃ Fin 3 := Finite.equivFinOfCardEq n3
  obtain ⟨ψ, -, -, -, hker, hn, -, -, -⟩ :=
    Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups.few_sylow_subgroups (G := G) (p := 2)
      (by norm_num : 1 < 3) e
  have self : ∀ P : Sylow 2 G, normalizer ((P : Subgroup G) : Set G) = P := by
    intro P
    have i : (normalizer ((P : Subgroup G) : Set G)).index = 3 :=
      (facts P).2.2.2.1.symm.trans n3
    have c := (normalizer ((P : Subgroup G) : Set G)).card_mul_index
    rw [i, hG] at c
    refine (eq_of_le_of_card_ge le_normalizer ?_).symm
    rw [(facts P).1]
    omega
  have hK : ψ.ker = ⨅ P : Sylow 2 G, (P : Subgroup G) := by
    rw [hker]
    exact iInf_congr self
  have d3 : 3 ∣ ψ.ker.index := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have i : (normalizer ((P : Subgroup G) : Set G)).index = 3 :=
      (facts P).2.2.2.1.symm.trans n3
    have le : ψ.ker ≤ normalizer ((P : Subgroup G) : Set G) :=
      hker.le.trans (iInf_le (fun P : Sylow 2 G => normalizer ((P : Subgroup G) : Set G)) P)
    have := index_dvd_of_le le
    rwa [i] at this
  have c3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have d6 : ψ.ker.index ∣ 6 := by
    rw [index_ker, ← c3]
    exact card_subgroup_dvd_card _
  have le8 : Nat.card ψ.ker ≤ 8 := by
    have : 1 < Nat.card (Sylow 2 G) := by omega
    have := Finite.one_lt_card_iff_nontrivial.mp this
    obtain ⟨P, Q, ne⟩ := exists_pair_ne (Sylow 2 G)
    have le : ψ.ker ≤ (P : Subgroup G) ⊓ Q := by
      rw [hK]
      exact le_inf (iInf_le _ P) (iInf_le _ Q)
    have d : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ∣ 2 ^ 4 :=
      (facts P).1 ▸ card_dvd_of_le inf_le_left
    obtain ⟨k, hk, ek⟩ := (Nat.dvd_prime_pow p2).mp d
    have hk4 : k ≠ 4 := by
      intro h
      have e1 : (P : Subgroup G) ⊓ Q = P :=
        eq_of_le_of_card_ge inf_le_left (by rw [ek, h, (facts P).1])
      have e2 : (P : Subgroup G) = Q :=
        eq_of_le_of_card_ge (inf_eq_left.mp e1) (by rw [(facts P).1, (facts Q).1])
      exact ne (Sylow.ext e2)
    have h3 : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ≤ 2 ^ 3 := by
      rw [ek]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (card_le_of_le le).trans h3
  have prod := ψ.ker.card_mul_index
  rw [hG] at prod
  have i6 : ψ.ker.index = 6 := by
    have := Nat.le_of_dvd (by norm_num) d6
    have h0 : ψ.ker.index ≠ 3 := by
      intro h
      rw [h] at prod
      omega
    obtain ⟨t, ht⟩ := d3
    have : t ≤ 2 := by omega
    have : t ≠ 0 := by
      intro h
      rw [h, mul_zero] at ht
      rw [ht, mul_zero] at prod
      omega
    omega
  have c8 : Nat.card ψ.ker = 8 := by
    rw [i6] at prod
    omega
  refine ⟨ψ.ker, hK, hn, c8, ψ, ?_, rfl⟩
  have : ψ.range = ⊤ := by
    apply eq_top_of_card_eq
    rw [← index_ker, i6, c3]
  exact MonoidHom.range_eq_top.mp this

lemma gl23_cube : ((!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![1, 0; 0, -1]) ^ 3
    = 1 := by decide

lemma gl23_ne : (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![1, 0; 0, -1] ≠ 1 := by
  decide

/-- `x.grp.sylow.forcing-a-normal-sylow.12.solution`. -/
theorem order_48 :
    (∀ (G : Type u) [Group G], Nat.card G = 48 →
      (∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 16 ∨ Nat.card N = 8)) ∧
      ((¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 16) →
        Nat.card (Sylow 2 G) = 3 ∧
        ∃ (K : Subgroup G) (_ : K.Normal),
          K = (⨅ P : Sylow 2 G, (P : Subgroup G)) ∧ Nat.card K = 8 ∧
          Nonempty (G ⧸ K ≃* Equiv.Perm (Fin 3)))) ∧
    (Nat.card (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)) = 48 ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) = 3 ∧
      Nat.card (⨅ P : Sylow 2 (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)),
        (P : Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :
        Subgroup (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) = 8) ∧
    (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧
      Nat.card (Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) = 3 ∧
      Nat.card (⨅ P : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
        (P : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) :
        Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) = 8) := by
  have ex : ∀ (G : Type) [Group G] [Finite G], Nat.card G = 48 → ∀ x y : G, x ^ 2 = 1 →
      y ^ 2 = 1 → orderOf (x * y) = 3 → Nat.card G = 48 ∧ Nat.card (Sylow 2 G) = 3 ∧
        Nat.card (⨅ P : Sylow 2 G, (P : Subgroup G) : Subgroup G) = 8 := by
    intro G _ _ hG x y hx hy hxy
    obtain ⟨n3, K, hK, -, c8, -⟩ := order48 hG (fun ⟨N, hN, h⟩ =>
      no_normal_sixteen hG x y hx hy hxy N hN h)
    exact ⟨hG, n3, hK ▸ c8⟩
  refine ⟨fun G _ hG => ?_, ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    constructor
    · by_cases h : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 16
      · obtain ⟨N, hN, c⟩ := h
        exact ⟨N, hN, Or.inl c⟩
      · obtain ⟨-, K, -, hK, c, -⟩ := order48 hG h
        exact ⟨K, hK, Or.inr c⟩
    · intro no
      obtain ⟨n3, K, hK, hn, c, ψ, surj, ker⟩ := order48 hG no
      refine ⟨n3, K, hn, hK, c, ⟨?_⟩⟩
      subst ker
      exact QuotientGroup.quotientKerEquivOfSurjective ψ surj
  · refine ex _ ?_ (Equiv.swap 0 1, 1) (Equiv.swap 1 2, 1) ?_ ?_ ?_
    · rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rfl
    · exact Prod.ext (by decide) (by simp)
    · exact Prod.ext (by decide) (by simp)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (Prod.ext (by decide) (by simp))
        (fun h => absurd (congrArg Prod.fst h) (by decide))
  · have c : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [Matrix.card_GL_field]
      simp [Fin.prod_univ_two]
    let x : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, -1]
        (by rw [Matrix.det_fin_two_of]; decide)
    let y : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1]
        (by rw [Matrix.det_fin_two_of]; decide)
    refine ex _ c x y ?_ ?_ ?_
    · apply Units.ext
      change (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 2 = 1
      decide
    · apply Units.ext
      change (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ^ 2 = 1
      decide
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine orderOf_eq_prime ?_ (fun h => ?_)
      · apply Units.ext
        change ((!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![1, 0; 0, -1]) ^ 3 = 1
        exact gl23_cube
      · exact gl23_ne (congrArg Units.val h)

/-- `x.grp.sylow.forcing-a-normal-sylow.16.solution`. -/
theorem forced_iff :
    (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b →
      ((∀ (G : Type u) [Group G], Nat.card G = p ^ a * q ^ b →
          ∃ P : Sylow p G, (P : Subgroup G).Normal) ↔ ForcedAt p (p ^ a * q ^ b))) ∧
    (¬ ForcedAt 5 (5 ^ 1 * 6) ∧ ¬ 5 ∣ 6 ∧ ∀ (G : Type u) [Group G], Nat.card G = 5 ^ 1 * 6 →
      ∃ P : Sylow 5 G, (P : Subgroup G).Normal) := by
  constructor
  · intro p q a b hp hq ne ha hb
    have : Fact p.Prime := ⟨hp⟩
    have hpq : ¬ p ∣ q ^ b := fun h =>
      ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    constructor
    · intro all
      by_contra nf
      have : ∃ d, d ∣ q ^ b ∧ d % p = 1 ∧ d ≠ 1 := by
        by_contra none
        refine nf (forced_of hp rfl hpq ha (pow_pos hq.pos _) (fun d hd hc => ?_))
        by_contra h
        exact none ⟨d, Nat.dvd_of_mem_divisors hd, hc, h⟩
      obtain ⟨d, hd, hc, h1⟩ := this
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd
      have j0 : j ≠ 0 := by
        rintro rfl
        exact h1 (pow_zero q)
      have : Fact q.Prime := ⟨hq⟩
      have cF : Nat.card (GaloisField q j) = q ^ j := GaloisField.card q j j0
      have dv : p ∣ q ^ j - 1 := by
        have := Nat.div_add_mod (q ^ j) p
        rw [hc] at this
        exact ⟨q ^ j / p, by omega⟩
      have hpqj : ∀ k, ¬ p ∣ q ^ k := fun k h =>
        ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
      obtain ⟨G, _, _, cG, nn⟩ := field_construction (GaloisField q j) (p := p) (a := a)
        (c := q ^ (b - j)) hp ha (pow_pos hq.pos _) (cF ▸ dv) (hpqj _) (cF ▸ hpqj _)
      have cG' : Nat.card G = p ^ a * q ^ b := by
        have e : q ^ j * q ^ (b - j) = q ^ b := by
          rw [← pow_add]
          congr 1
          omega
        rw [cG, cF, ← e]
        ring
      have : Finite (ULift.{u} G) := inferInstance
      obtain ⟨P, hP⟩ := all (ULift.{u} G)
        ((Nat.card_congr MulEquiv.ulift.toEquiv).trans cG')
      have one := count_of_normal P hP
      have c2 : Nat.card (Sylow p G) = 1 := by
        have e : Nat.card (ULift.{u} G) = p ^ a * q ^ b :=
          (Nat.card_congr MulEquiv.ulift.toEquiv).trans cG'
        obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
        have cS := (sylow_facts hp cG' hpq S).1
        let T : Subgroup (ULift.{u} G) := (S : Subgroup G).comap MulEquiv.ulift.toMonoidHom
        have hn : (P : Subgroup (ULift.{u} G)).map MulEquiv.ulift.toMonoidHom = S := by
          have : ((P : Subgroup (ULift.{u} G)).map MulEquiv.ulift.toMonoidHom).Normal :=
            hP.map _ MulEquiv.ulift.surjective
          have cM : Nat.card ((P : Subgroup (ULift.{u} G)).map MulEquiv.ulift.toMonoidHom) =
              p ^ a := by
            rw [← (sylow_facts hp e hpq P).1]
            exact (Nat.card_congr (equivMapOfInjective _ _ MulEquiv.ulift.injective).toEquiv).symm
          obtain ⟨R, hR⟩ := (IsPGroup.of_card cM).exists_le_sylow
          have eR : (P : Subgroup (ULift.{u} G)).map MulEquiv.ulift.toMonoidHom = R :=
            eq_of_le_of_card_ge hR (by rw [cM, (sylow_facts hp cG' hpq R).1])
          have nR : (R : Subgroup G).Normal := eR ▸ this
          have := Sylow.unique_of_normal R nR
          rw [eR, Subsingleton.elim R S]
        have nS : (S : Subgroup G).Normal := hn ▸ hP.map _ MulEquiv.ulift.surjective
        exact count_of_normal S nS
      obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
      exact nn S (normal_of_count c2 S)
    · intro forced G _ hG
      have : Finite G := Nat.finite_of_card_ne_zero (by
        rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne')
      obtain ⟨-, all⟩ := forced_means_normal hp hG hpq (hG ▸ forced)
      obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
      exact ⟨S, (all S).1⟩
  · refine ⟨fun h => ?_, by norm_num, fun G _ hG => ?_⟩
    · have := h.2.2 1 6 rfl (by norm_num) 6 dvd_rfl (by decide)
      omega
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
    have p5 : Nat.Prime 5 := by norm_num
    have : Fact (Nat.Prime 5) := ⟨p5⟩
    obtain ⟨H, h2, hn, -, -⟩ := Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd.by_parity
      (G := G) (k := 15) (by rw [hG]; norm_num) (by decide)
    have := hn
    have i2 : H.index = 2 := (h2 H).mpr rfl
    have cH : Nat.card H = 5 ^ 1 * 3 := by
      have := H.card_mul_index
      rw [i2, hG] at this
      omega
    have one : Nat.card (Sylow 5 H) = 1 :=
      one_of_divisors p5 cH (by norm_num) (by norm_num) (by decide)
    have := count_of_normal_subgroup H (by rw [i2]; norm_num) one
    obtain ⟨S⟩ := Sylow.nonempty (p := 5) (G := G)
    exact ⟨S, normal_of_count this S⟩

/-! ## Orders `p ^ k * (4 * p + 1)` -/

lemma abelian_count {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card (Sylow p G) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  exact count_of_normal S inferInstance

lemma card_cyclic (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

lemma ncard_order {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} (hp : p.Prime) :
    {x : G | orderOf x = p}.ncard =
      (Finset.univ.filter (fun x : G => x ^ p = 1 ∧ x ≠ 1)).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [orderOf_eq_prime_iff]

lemma allowed_odd (p d : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (d ∣ 4 * p + 1 ∧ d % p = 1) ↔ d = 1 ∨ d = 4 * p + 1 := by
  have p2 := hp.two_le
  have p3 : 3 ≤ p := by omega
  have top : (4 * p + 1) % p = 1 := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hp.one_lt]
  constructor
  · rintro ⟨⟨e, he⟩, hd⟩
    by_contra h
    rw [not_or] at h
    have he1 : e ≠ 1 := by
      rintro rfl
      rw [mul_one] at he
      exact h.2 he.symm
    have hem : e % p = 1 := by
      have := congrArg (· % p) he
      simp only [top] at this
      rw [Nat.mul_mod, hd, one_mul, Nat.mod_mod] at this
      exact this.symm
    have big : ∀ x, x % p = 1 → x ≠ 1 → p + 1 ≤ x := by
      intro x hx x1
      by_contra h
      rcases Nat.lt_or_ge x p with l | l
      · rw [Nat.mod_eq_of_lt l] at hx
        exact x1 hx
      · have : x = p := by omega
        rw [this, Nat.mod_self] at hx
        omega
    have := Nat.mul_le_mul (big d hd h.1) (big e hem he1)
    rw [← he] at this
    nlinarith
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, Nat.mod_eq_of_lt hp.one_lt⟩
    · exact ⟨dvd_rfl, top⟩

lemma not_dvd_top (p : ℕ) (hp : p.Prime) : ¬ p ∣ 4 * p + 1 := by
  intro h
  have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_left p 4)).mp h
  exact hp.ne_one (Nat.dvd_one.mp this)

/-- When `4 p + 1 = q` is prime there is a group of order `p q` with `q` Sylow `p`-subgroups. -/
lemma nonabelian_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ∣ q - 1) (ne : p ≠ q) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = p * q ∧ Nat.card (Sylow p G) = q ∧
      ¬ ∀ x y : G, x * y = y * x := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have npq : ¬ p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  obtain ⟨G, _, _, cG, nn⟩ := field_construction (ZMod q) (p := p) (a := 1) (c := 1) hp le_rfl
    one_pos (by rwa [Nat.card_zmod]) (by rw [Nat.dvd_one]; exact hp.ne_one)
    (by rwa [Nat.card_zmod])
  have cG' : Nat.card G = p ^ 1 * q := by rw [cG, Nat.card_zmod]; ring
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  have ne1 : Nat.card (Sylow p G) ≠ 1 := fun h => nn S (normal_of_count h S)
  have nq : Nat.card (Sylow p G) = q :=
    ((Nat.dvd_prime hq).mp (sylow_count hp cG' npq).1).resolve_left ne1
  refine ⟨G, inferInstance, inferInstance, by rw [cG', pow_one], nq, fun comm => ?_⟩
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  exact ne1 (abelian_count hp)

lemma order105 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 105) :
    (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21) ∧
    (Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15) ∧
    (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 7 G) = 1) ∧
    (∀ (P : Sylow 5 G) (R : Sylow 7 G),
      ((P : Subgroup G) ⊔ R).Normal ∧ Nat.card ((P : Subgroup G) ⊔ R : Subgroup G) = 35 ∧
      ((P : Subgroup G) ⊔ R).index = 3 ∧ IsCyclic ((P : Subgroup G) ⊔ R : Subgroup G) ∧
      Nat.card (Sylow 5 ((P : Subgroup G) ⊔ R : Subgroup G)) = 1) ∧
    Nat.card (Sylow 5 G) = 1 := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨p5⟩
  have : Fact (Nat.Prime 7) := ⟨p7⟩
  have h5 : Nat.card G = 5 ^ 1 * 21 := by rw [hG]; norm_num
  have h7 : Nat.card G = 7 ^ 1 * 15 := by rw [hG]; norm_num
  have v : ∀ d ∈ Nat.divisors 21, d % 5 = 1 → d = 1 ∨ d = 21 := by decide
  have w : ∀ d ∈ Nat.divisors 15, d % 7 = 1 → d = 1 ∨ d = 15 := by decide
  have n5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21 := by
    obtain ⟨d, c⟩ := sylow_count p5 h5 (by norm_num)
    exact v _ (Nat.mem_divisors.mpr ⟨d, by norm_num⟩) c
  have n7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 := by
    obtain ⟨d, c⟩ := sylow_count p7 h7 (by norm_num)
    exact w _ (Nat.mem_divisors.mpr ⟨d, by norm_num⟩) c
  have one : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 7 G) = 1 := by
    by_contra h
    rw [not_or] at h
    have a := elements_count (G := G) p5 (by rw [hG]; norm_num) (by rw [hG]; norm_num)
    have b := elements_count (G := G) p7 (by rw [hG]; norm_num) (by rw [hG]; norm_num)
    rw [n5.resolve_left h.1] at a
    rw [n7.resolve_left h.2] at b
    have dis : Disjoint {x : G | orderOf x = 5} {x : G | orderOf x = 7} := by
      rw [Set.disjoint_left]
      intro x hx hy
      have : (5 : ℕ) = 7 := hx.symm.trans hy
      omega
    have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ({x : G | orderOf x = 5} ∪ {x : G | orderOf x = 7})
    omega
  have c5 : ∀ P : Sylow 5 G, Nat.card (P : Subgroup G) = 5 := fun P =>
    (sylow_facts p5 h5 (by norm_num) P).1.trans (pow_one 5)
  have c7 : ∀ R : Sylow 7 G, Nat.card (R : Subgroup G) = 7 := fun R =>
    (sylow_facts p7 h7 (by norm_num) R).1.trans (pow_one 7)
  have main : ∀ (P : Sylow 5 G) (R : Sylow 7 G),
      ((P : Subgroup G) ⊔ R).Normal ∧ Nat.card ((P : Subgroup G) ⊔ R : Subgroup G) = 35 ∧
      ((P : Subgroup G) ⊔ R).index = 3 ∧ IsCyclic ((P : Subgroup G) ⊔ R : Subgroup G) ∧
      Nat.card (Sylow 5 ((P : Subgroup G) ⊔ R : Subgroup G)) = 1 := by
    intro P R
    set H : Subgroup G := (P : Subgroup G) ⊔ R with hH
    have cop : Nat.Coprime (Nat.card (P : Subgroup G)) (Nat.card (R : Subgroup G)) := by
      rw [c5, c7]
      decide
    have dis : Disjoint (P : Subgroup G) R := disjoint_of_coprime_natCard cop
    have cH : Nat.card H = 35 := by
      have inj := mul_injective_of_disjoint dis
      have img : Set.range (fun g : ↥(P : Subgroup G) × ↥(R : Subgroup G) => (g.1 : G) * g.2) =
          (H : Set G) := by
        have e : Set.range (fun g : ↥(P : Subgroup G) × ↥(R : Subgroup G) => (g.1 : G) * g.2) =
            (P : Set G) * (R : Set G) := by
          ext x
          constructor
          · rintro ⟨⟨a, b⟩, rfl⟩
            exact Set.mul_mem_mul a.2 b.2
          · rintro ⟨a, ha, b, hb, rfl⟩
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        rw [e, hH]
        rcases one with h | h
        · have := normal_of_count h P
          exact (normal_mul (P : Subgroup G) R).symm
        · have := normal_of_count h R
          exact (mul_normal (P : Subgroup G) R).symm
      have := Nat.card_range_of_injective inj
      rw [img, Nat.card_prod, c5, c7] at this
      exact this
    have iH : H.index = 3 := by
      have := H.card_mul_index
      rw [cH, hG] at this
      omega
    have nH : H.Normal := by
      apply normal_of_index_eq_minFac_card
      rw [iH, hG]
      norm_num
    have e35 : Nat.card H = 5 ^ 1 * 7 := by rw [cH]; norm_num
    have e35' : Nat.card H = 7 ^ 1 * 5 := by rw [cH]; norm_num
    have m5 : Nat.card (Sylow 5 H) = 1 :=
      one_of_divisors p5 e35 (by norm_num) (by norm_num) (by decide)
    have m7 : Nat.card (Sylow 7 H) = 1 :=
      one_of_divisors p7 e35' (by norm_num) (by norm_num) (by decide)
    refine ⟨nH, cH, iH, ?_, m5⟩
    obtain ⟨A⟩ := Sylow.nonempty (p := 5) (G := H)
    obtain ⟨B⟩ := Sylow.nonempty (p := 7) (G := H)
    have nA := normal_of_count m5 A
    have nB := normal_of_count m7 B
    have cA : Nat.card (A : Subgroup H) = 5 :=
      (sylow_facts p5 e35 (by norm_num) A).1.trans (pow_one 5)
    have cB : Nat.card (B : Subgroup H) = 7 :=
      (sylow_facts p7 e35' (by norm_num) B).1.trans (pow_one 7)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := (A : Subgroup H)) 5 (by rw [cA])
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := (B : Subgroup H)) 7 (by rw [cB])
    have hx' : orderOf (x : H) = 5 := (Subgroup.orderOf_coe x).trans hx
    have hy' : orderOf (y : H) = 7 := (Subgroup.orderOf_coe y).trans hy
    have dAB : Disjoint (A : Subgroup H) B := by
      refine disjoint_of_coprime_natCard ?_
      rw [cA, cB]
      decide
    have com : Commute (x : H) (y : H) := commute_of_normal_of_disjoint _ _ nA nB dAB _ _ x.2 y.2
    have o : orderOf ((x : H) * y) = 35 := by
      rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; decide), hx', hy']
    exact isCyclic_of_orderOf_eq_card _ (o.trans cH.symm)
  refine ⟨n5, n7, one, main, ?_⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
  obtain ⟨R⟩ := Sylow.nonempty (p := 7) (G := G)
  obtain ⟨nH, -, iH, -, m⟩ := main P R
  have := nH
  exact count_of_normal_subgroup _ (by rw [iH]; norm_num) m

/-- `x.grp.sylow.forcing-a-normal-sylow.14.solution`. -/
theorem four_p_plus_one :
    -- (a)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 4 * p + 1 ∧
      (p ≠ 2 → ∀ d, (d ∣ 4 * p + 1 ∧ d % p = 1) ↔ d = 1 ∨ d = 4 * p + 1) ∧
      (Nat.divisors 9).filter (fun d => d % 2 = 1) = {1, 3, 9} ∧
      ∀ k, 1 ≤ k → ∀ (G : Type u) [Group G], Nat.card G = p ^ k * (4 * p + 1) →
        Nat.card (Sylow p G) ∣ 4 * p + 1 ∧ Nat.card (Sylow p G) % p = 1) ∧
    -- (b)
    (Nat.card (Multiplicative (ZMod 18)) = 18 ∧
      Nat.card (Sylow 2 (Multiplicative (ZMod 18))) = 1 ∧
      Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) = 18 ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3))) = 3 ∧
      Nat.card (DihedralGroup 9) = 18 ∧ Nat.card (Sylow 2 (DihedralGroup 9)) = 9) ∧
    -- (c)
    (Nat.card (Multiplicative (ZMod 39)) = 39 ∧
      Nat.card (Sylow 3 (Multiplicative (ZMod 39))) = 1 ∧
      ∃ (G : Type) (_ : Group G), Nat.card G = 39 ∧ Nat.card (Sylow 3 G) = 13) ∧
    -- (d)
    (∀ (G : Type u) [Group G], Nat.card G = 105 →
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21) ∧
      (Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15) ∧
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 7 G) = 1) ∧
      (∀ (P : Sylow 5 G) (R : Sylow 7 G),
        ((P : Subgroup G) ⊔ R).Normal ∧ Nat.card ((P : Subgroup G) ⊔ R : Subgroup G) = 35 ∧
        ((P : Subgroup G) ⊔ R).index = 3 ∧ IsCyclic ((P : Subgroup G) ⊔ R : Subgroup G) ∧
        Nat.card (Sylow 5 ((P : Subgroup G) ⊔ R : Subgroup G)) = 1) ∧
      Nat.card (Sylow 5 G) = 1) ∧
    -- (e)
    (Nat.card (Multiplicative (ZMod 105)) = 105 ∧
      Nat.card (Sylow 5 (Multiplicative (ZMod 105))) = 1 ∧ ¬ Nat.Prime (4 * 5 + 1) ∧
      ∀ p : ℕ, p.Prime → (4 * p + 1).Prime →
        ∃ (G : Type) (_ : Group G), Nat.card G = p * (4 * p + 1) ∧
          Nat.card (Sylow p G) = 4 * p + 1 ∧ ¬ ∀ x y : G, x * y = y * x) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have pq : ∀ p : ℕ, p.Prime → (4 * p + 1).Prime →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = p * (4 * p + 1) ∧
        Nat.card (Sylow p G) = 4 * p + 1 ∧ ¬ ∀ x y : G, x * y = y * x := by
    intro p hp hq
    refine nonabelian_pq p _ hp hq ?_ (by omega)
    rw [Nat.add_sub_cancel]
    exact dvd_mul_left p 4
  refine ⟨?_, ?_, ?_, fun G _ hG => ?_, ?_⟩
  · intro p hp
    refine ⟨not_dvd_top p hp, fun h d => allowed_odd p d hp h, by decide, fun k _ G _ hG => ?_⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos _) (by omega)).ne')
    exact sylow_count hp hG (not_dvd_top p hp)
  · have c1 : Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) = 18 := by
      rw [Nat.card_prod, card_cyclic, Nat.card_eq_fintype_card, Fintype.card_perm]
      rfl
    have c2 : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card
    refine ⟨card_cyclic _, abelian_count p2, c1, ?_, c2, ?_⟩
    · have h := elements_count (G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)) p2
        (by rw [c1]; norm_num) (by rw [c1]; norm_num)
      rw [ncard_order p2] at h
      have e : (Finset.univ.filter (fun x : Equiv.Perm (Fin 3) × Multiplicative (ZMod 3) =>
          x ^ 2 = 1 ∧ x ≠ 1)).card = 3 := by decide
      omega
    · have h := elements_count (G := DihedralGroup 9) p2
        (by rw [c2]; norm_num) (by rw [c2]; norm_num)
      rw [ncard_order p2] at h
      have e : (Finset.univ.filter (fun x : DihedralGroup 9 => x ^ 2 = 1 ∧ x ≠ 1)).card = 9 := by
        decide
      omega
  · refine ⟨card_cyclic _, abelian_count p3, ?_⟩
    obtain ⟨G, _, _, c, n, -⟩ := nonabelian_pq 3 13 p3 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨G, inferInstance, c, n⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact order105 hG
  · refine ⟨card_cyclic _, abelian_count p5, by norm_num, fun p hp hq => ?_⟩
    obtain ⟨G, _, _, h⟩ := pq p hp hq
    exact ⟨G, inferInstance, h⟩

/-! ## Forced at no prime -/

lemma prime_power_normal {G : Type*} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have h := (sylow_facts (m := 1) hp (by rw [hG, mul_one])
    (by rw [Nat.dvd_one]; exact hp.ne_one) P).1
  have : (P : Subgroup G) = ⊤ := eq_top_of_card_eq _ (h.trans hG.symm)
  rw [this]
  infer_instance

lemma order_twelve {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12)
    (h3 : Nat.card (Sylow 3 G) ≠ 1) :
    Nat.card (Sylow 3 G) = 4 ∧ Nat.card (Sylow 2 G) = 1 := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have h12 : Nat.card G = 3 ^ 1 * 4 := by rw [hG]; norm_num
  have h12' : Nat.card G = 2 ^ 2 * 3 := by rw [hG]; norm_num
  have v : ∀ d ∈ Nat.divisors 4, d % 3 = 1 → d = 1 ∨ d = 4 := by decide
  have n3 : Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨d, c⟩ := sylow_count p3 h12 (by norm_num)
    exact (v _ (Nat.mem_divisors.mpr ⟨d, by norm_num⟩) c).resolve_left h3
  refine ⟨n3, ?_⟩
  have e := elements_count (G := G) p3 (by rw [hG]; norm_num) (by rw [hG]; norm_num)
  rw [n3] at e
  have compl : ({x : G | orderOf x = 3}ᶜ).ncard = 4 := by
    have := Set.ncard_add_ncard_compl {x : G | orderOf x = 3}
    omega
  have each : ∀ P : Sylow 2 G, ((P : Subgroup G) : Set G) = {x : G | orderOf x = 3}ᶜ := by
    intro P
    have cP := (sylow_facts p2 h12' (by norm_num) P).1
    refine Set.eq_of_subset_of_ncard_le (fun x hx h => ?_) ?_ (Set.toFinite _)
    · have d := orderOf_dvd_natCard (P : Subgroup G) hx
      have h' : orderOf x = 3 := h
      rw [h', cP] at d
      omega
    · have : ((P : Subgroup G) : Set G).ncard = Nat.card (P : Subgroup G) :=
        (Nat.card_coe_set_eq _).symm
      rw [this, cP, compl]
      norm_num
  obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := G)
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => Sylow.ext ?_⟩, ⟨S⟩⟩
  exact SetLike.coe_injective ((each P).trans (each Q).symm)

lemma below_24 {G : Type*} [Group G] (n : ℕ) (h1 : 1 < n) (h2 : n < 24)
    (hG : Nat.card G = n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have pp : ∀ p a : ℕ, p.Prime → 1 ≤ a → n = p ^ a →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal := by
    intro p a hp ha e
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    exact ⟨p, hp, e ▸ dvd_pow_self p (by omega), P, prime_power_normal hp (hG.trans e) P⟩
  have fc : ∀ p a m : ℕ, p.Prime → 1 ≤ a → n = p ^ a * m → ¬ p ∣ m → 0 < m →
      (∀ d ∈ m.divisors, d % p = 1 → d = 1) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal := by
    intro p a m hp ha e hm hm0 h
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    exact ⟨p, hp, e ▸ (dvd_pow_self p (by omega)).mul_right m, P,
      normal_of_count (one_of_divisors hp (hG.trans e) hm hm0 h) P⟩
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have h12 : n = 12 →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal := by
    intro e
    by_cases h3 : Nat.card (Sylow 3 G) = 1
    · obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
      exact ⟨3, p3, by omega, P, normal_of_count h3 P⟩
    · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      exact ⟨2, p2, by omega, P, normal_of_count (order_twelve (hG.trans e) h3).2 P⟩
  interval_cases n
  · exact pp 2 1 p2 le_rfl (by norm_num)
  · exact pp 3 1 p3 le_rfl (by norm_num)
  · exact pp 2 2 p2 (by norm_num) (by norm_num)
  · exact pp 5 1 p5 le_rfl (by norm_num)
  · exact fc 3 1 2 p3 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact pp 7 1 p7 le_rfl (by norm_num)
  · exact pp 2 3 p2 (by norm_num) (by norm_num)
  · exact pp 3 2 p3 (by norm_num) (by norm_num)
  · exact fc 5 1 2 p5 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact pp 11 1 p11 le_rfl (by norm_num)
  · exact h12 rfl
  · exact pp 13 1 p13 le_rfl (by norm_num)
  · exact fc 7 1 2 p7 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact fc 5 1 3 p5 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact pp 2 4 p2 (by norm_num) (by norm_num)
  · exact pp 17 1 p17 le_rfl (by norm_num)
  · exact fc 3 2 2 p3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact pp 19 1 p19 le_rfl (by norm_num)
  · exact fc 5 1 4 p5 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact fc 7 1 3 p7 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact fc 11 1 2 p11 le_rfl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact pp 23 1 p23 le_rfl (by norm_num)

/-- The dihedral group of order `8` as the stabiliser of a splitting of four points into two
pairs, given by the involution `τ` that swaps the points of each pair. -/
lemma pairing_stabiliser (c s τ : Equiv.Perm (Fin 4))
    (f : DihedralGroup 4 → Equiv.Perm (Fin 4))
    (hf : ∀ i, f (.r i) = c ^ i.val ∧ f (.sr i) = s * c ^ i.val)
    (hmul : (∀ i j : ZMod 4, c ^ (i + j).val = c ^ i.val * c ^ j.val) ∧
      (∀ i j : ZMod 4, s * c ^ (j - i).val = c ^ i.val * (s * c ^ j.val)) ∧
      (∀ i j : ZMod 4, s * c ^ (i + j).val = s * c ^ i.val * c ^ j.val) ∧
      (∀ i j : ZMod 4, c ^ (j - i).val = s * c ^ i.val * (s * c ^ j.val)))
    (hinj : Function.Injective f) (hτ : ∀ a, f a * τ = τ * f a)
    (hc : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ * τ = τ * σ)).card = 8) :
    Nat.card (centralizer {τ}) = 8 ∧ Nonempty (centralizer {τ} ≃* DihedralGroup 4) := by
  have mem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ centralizer {τ} ↔ σ * τ = τ * σ := by
    intro σ
    rw [mem_centralizer_iff]
    simp [eq_comm]
  have card : Nat.card (centralizer {τ}) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact hc
  let g : DihedralGroup 4 →* centralizer {τ} :=
    MonoidHom.mk' (fun a => ⟨f a, (mem _).mpr (hτ a)⟩) (by
      intro a b
      apply Subtype.ext
      change f (a * b) = f a * f b
      cases a with
      | r i =>
        cases b with
        | r j => rw [DihedralGroup.r_mul_r, (hf _).1, (hf _).1, (hf _).1]; exact hmul.1 i j
        | sr j => rw [DihedralGroup.r_mul_sr, (hf _).2, (hf _).1, (hf _).2]; exact hmul.2.1 i j
      | sr i =>
        cases b with
        | r j => rw [DihedralGroup.sr_mul_r, (hf _).2, (hf _).2, (hf _).1]; exact hmul.2.2.1 i j
        | sr j => rw [DihedralGroup.sr_mul_sr, (hf _).1, (hf _).2, (hf _).2]
                  exact hmul.2.2.2 i j)
  have ginj : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
  have bij : Function.Bijective g := by
    refine (Nat.bijective_iff_injective_and_card g).mpr ⟨ginj, ?_⟩
    rw [card, DihedralGroup.nat_card]
  exact ⟨card, ⟨(MulEquiv.ofBijective g bij).symm⟩⟩

/-- The three involutions of the three splittings of four points into two pairs. -/
def pairings : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2]

def rot : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2]

def refl : Fin 3 → Equiv.Perm (Fin 4) := ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3]

def dmap (k : Fin 3) : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | .r i => rot k ^ i.val
  | .sr i => refl k * rot k ^ i.val

lemma stabilisers (k : Fin 3) : Nat.card (centralizer {pairings k}) = 8 ∧
    Nonempty (centralizer {pairings k} ≃* DihedralGroup 4) := by
  refine pairing_stabiliser (rot k) (refl k) (pairings k) (dmap k) (fun _ => ⟨rfl, rfl⟩)
    ?_ ?_ ?_ ?_
  · revert k; decide
  · unfold Function.Injective; revert k; decide
  · revert k; decide
  · revert k; decide

lemma s4_facts :
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
    Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 ∧
    (∀ P : Sylow 3 (Equiv.Perm (Fin 4)), ∃ x : Equiv.Perm (Fin 4),
      x.IsThreeCycle ∧ (P : Subgroup (Equiv.Perm (Fin 4))) = zpowers x) ∧
    Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3 ∧
    (∀ k, Nat.card (centralizer {pairings k}) = 8 ∧
      Nonempty (centralizer {pairings k} ≃* DihedralGroup 4)) ∧
    (∀ P : Sylow 2 (Equiv.Perm (Fin 4)), ∃ k,
      (P : Subgroup (Equiv.Perm (Fin 4))) = centralizer {pairings k}) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 2) := ⟨p2⟩
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  have c24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have h3 : Nat.card (Equiv.Perm (Fin 4)) = 3 ^ 1 * 8 := by rw [c24]; norm_num
  have h2 : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by rw [c24]; norm_num
  have n3 : Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 := by
    have h := elements_count (G := Equiv.Perm (Fin 4)) p3
      (by rw [c24]; norm_num) (by rw [c24]; norm_num)
    rw [ncard_order p3] at h
    have e : (Finset.univ.filter (fun x : Equiv.Perm (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1)).card = 8 := by
      decide
    omega
  have inj : Function.Injective (fun k => centralizer {pairings k}) := by
    intro i j h
    have mem : ∀ i j : Fin 3, (∀ σ : Equiv.Perm (Fin 4),
        σ * pairings i = pairings i * σ ↔ σ * pairings j = pairings j * σ) → i = j := by decide
    refine mem i j (fun σ => ?_)
    have := SetLike.ext_iff.mp h σ
    simpa [mem_centralizer_iff, eq_comm] using this
  have syl : ∀ k, ∃ S : Sylow 2 (Equiv.Perm (Fin 4)),
      (S : Subgroup (Equiv.Perm (Fin 4))) = centralizer {pairings k} := by
    intro k
    have c : Nat.card (centralizer {pairings k}) = 2 ^ 3 := (stabilisers k).1
    obtain ⟨S, hS⟩ := (IsPGroup.of_card c).exists_le_sylow
    exact ⟨S, (eq_of_le_of_card_ge hS (by rw [c, (sylow_facts p2 h2 (by norm_num) S).1])).symm⟩
  choose S hS using syl
  have Sinj : Function.Injective S := by
    intro i j h
    refine inj (show centralizer {pairings i} = centralizer {pairings j} from ?_)
    rw [← hS i, ← hS j, h]
  have n2 : Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3 := by
    have le := Nat.card_le_card_of_injective S Sinj
    rw [Nat.card_fin] at le
    have d := Nat.le_of_dvd (by norm_num) (sylow_count p2 h2 (by norm_num)).1
    omega
  refine ⟨c24, n3, fun P => ?_, n2, stabilisers, fun P => ?_⟩
  · have cP : Nat.card (P : Subgroup (Equiv.Perm (Fin 4))) = 3 :=
      (sylow_facts p3 h3 (by norm_num) P).1.trans (pow_one 3)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card'
      (G := (P : Subgroup (Equiv.Perm (Fin 4)))) 3 (by rw [cP])
    have hx' : orderOf (x : Equiv.Perm (Fin 4)) = 3 := (Subgroup.orderOf_coe x).trans hx
    have three : ∀ y : Equiv.Perm (Fin 4), y ^ 3 = 1 → y ≠ 1 → y.supportFinset.card = 3 := by decide
    have := (orderOf_eq_prime_iff.mp hx')
    refine ⟨x, card_supportFinset_eq_three_iff.mp (three _ this.1 this.2), ?_⟩
    refine (eq_of_le_of_card_ge (zpowers_le.mpr x.2) ?_).symm
    rw [cP, Nat.card_zpowers, hx']
  · have bij : Function.Bijective S :=
      (Nat.bijective_iff_injective_and_card S).mpr ⟨Sinj, by rw [n2, Nat.card_fin]⟩
    obtain ⟨k, hk⟩ := bij.2 P
    exact ⟨k, hk ▸ hS k⟩

lemma s4_none (p : ℕ) (hp : p.Prime) (hd : p ∣ 24) (P : Sylow p (Equiv.Perm (Fin 4))) :
    ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have one := count_of_normal P h
  have : p ∣ 2 ^ 3 * 3 := hd
  rcases hp.dvd_mul.mp this with d | d
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)
    rw [s4_facts.2.2.2.1] at one
    omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d
    rw [s4_facts.2.1] at one
    omega

/-- `x.grp.sylow.forcing-a-normal-sylow.15.solution`. -/
theorem smallest_unforced :
    -- (a)
    (IsLeast {n : ℕ | 1 < n ∧ ¬ IsPrimePow n ∧ ∀ p : ℕ, p.Prime → p ∣ n → ¬ ForcedAt p n} 12 ∧
      ForcedAt 3 6 ∧ ForcedAt 5 10) ∧
    -- (b)
    IsLeast {n : ℕ | 1 < n ∧ ∃ (G : Type) (_ : Group G), Nat.card G = n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → ∀ P : Sylow p G, ¬ (P : Subgroup G).Normal} 24 ∧
    (∀ (G : Type u) [Group G] (n : ℕ), 1 < n → n < 24 → Nat.card G = n →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ P : Sylow p G, (P : Subgroup G).Normal) ∧
    -- the example
    (Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4 ∧
      (∀ P : Sylow 3 (Equiv.Perm (Fin 4)), ∃ x : Equiv.Perm (Fin 4),
        x.IsThreeCycle ∧ (P : Subgroup (Equiv.Perm (Fin 4))) = zpowers x) ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3 ∧
      (∀ k, Nat.card (centralizer {pairings k}) = 8 ∧
        Nonempty (centralizer {pairings k} ≃* DihedralGroup 4)) ∧
      (∀ P : Sylow 2 (Equiv.Perm (Fin 4)), ∃ k,
        (P : Subgroup (Equiv.Perm (Fin 4))) = centralizer {pairings k}) ∧
      ∀ p : ℕ, p.Prime → p ∣ 24 → ∀ P : Sylow p (Equiv.Perm (Fin 4)),
        ¬ (P : Subgroup (Equiv.Perm (Fin 4))).Normal) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  have f6 : ForcedAt 3 6 :=
    forced_of (a := 1) (m := 2) p3 (by norm_num) (by norm_num) le_rfl (by norm_num) (by decide)
  have f10 : ForcedAt 5 10 :=
    forced_of (a := 1) (m := 2) p5 (by norm_num) (by norm_num) le_rfl (by norm_num) (by decide)
  refine ⟨⟨⟨⟨by norm_num, ?_, ?_⟩, ?_⟩, f6, f10⟩, ⟨?_, ?_⟩,
    fun G _ n h1 h2 hG => below_24 n h1 h2 hG, ?_⟩
  · intro h
    obtain ⟨p, k, hp, -, e⟩ := (isPrimePow_nat_iff 12).mp h
    have a : (2 : ℕ) ∣ p ^ k := by rw [e]; norm_num
    have b : (3 : ℕ) ∣ p ^ k := by rw [e]; norm_num
    have a' := (Nat.prime_dvd_prime_iff_eq p2 hp).mp (p2.dvd_of_dvd_pow a)
    have b' := (Nat.prime_dvd_prime_iff_eq p3 hp).mp (p3.dvd_of_dvd_pow b)
    omega
  · intro p hp hd h
    have : p ∣ 2 ^ 2 * 3 := hd
    rcases hp.dvd_mul.mp this with d | d
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp p2).mp (hp.dvd_of_dvd_pow d)
      have := h.2.2 2 3 (by norm_num) (by norm_num) 3 dvd_rfl (by decide)
      omega
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp p3).mp d
      have := h.2.2 1 4 (by norm_num) (by norm_num) 4 dvd_rfl (by decide)
      omega
  · rintro n ⟨h1, hn, hf⟩
    by_contra lt
    have pp : ∀ p k : ℕ, p.Prime → 0 < k → p ^ k = n → False := fun p k hp hk e =>
      hn ((isPrimePow_nat_iff n).mpr ⟨p, k, hp, hk, e⟩)
    have p7 : Nat.Prime 7 := by norm_num
    have p11 : Nat.Prime 11 := by norm_num
    have : n < 12 := by omega
    interval_cases n
    · exact pp 2 1 p2 one_pos (by norm_num)
    · exact pp 3 1 p3 one_pos (by norm_num)
    · exact pp 2 2 p2 (by norm_num) (by norm_num)
    · exact pp 5 1 p5 one_pos (by norm_num)
    · exact hf 3 p3 (by norm_num) f6
    · exact pp 7 1 p7 one_pos (by norm_num)
    · exact pp 2 3 p2 (by norm_num) (by norm_num)
    · exact pp 3 2 p3 (by norm_num) (by norm_num)
    · exact hf 5 p5 (by norm_num) f10
    · exact pp 11 1 p11 one_pos (by norm_num)
  · exact ⟨by norm_num, Equiv.Perm (Fin 4), inferInstance, s4_facts.1, s4_none⟩
  · rintro n ⟨h1, G, _, hG, none⟩
    by_contra lt
    obtain ⟨p, hp, hd, P, hP⟩ := below_24 (G := G) n h1 (by omega) hG
    exact none p hp hd P hP
  · obtain ⟨a, b, c, d, e, f⟩ := s4_facts
    exact ⟨a, b, c, d, e, f, s4_none⟩

/-! ## No simple group below order `60` -/

lemma not_simple_of_normal {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal) (h1 : N ≠ ⊥)
    (h2 : N ≠ ⊤) : ¬ IsSimpleGroup G := fun _ =>
  (hN.eq_bot_or_eq_top).elim h1 h2

/-- `x.grp.sylow.no-simple-below-60.01.solution`. -/
theorem order_72 :
    (Nat.divisors 9).filter (fun d => d % 2 = 1) = {1, 3, 9} ∧
    (Nat.divisors 8).filter (fun d => d % 3 = 1) = {1, 4} ∧
    ∀ (G : Type u) [Group G], Nat.card G = 72 →
      Nat.card (Sylow 2 G) ∈ ({1, 3, 9} : Finset ℕ) ∧
      Nat.card (Sylow 3 G) ∈ ({1, 4} : Finset ℕ) ∧
      (Nat.card (Sylow 3 G) = 1 → ∀ P : Sylow 3 G,
        (P : Subgroup G).Normal ∧ Nat.card (P : Subgroup G) = 9) ∧
      (Nat.card (Sylow 3 G) = 4 → ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊤ ∧ K ≠ ⊥ ∧
        K.index ∣ 24 ∧ 3 ≤ Nat.card K) ∧
      ¬ IsSimpleGroup G := by
  have d9 : (Nat.divisors 9).filter (fun d => d % 2 = 1) = {1, 3, 9} := by decide
  have d8 : (Nat.divisors 8).filter (fun d => d % 3 = 1) = {1, 4} := by decide
  refine ⟨d9, d8, fun G _ hG => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 3) := ⟨p3⟩
  have h2 : Nat.card G = 2 ^ 3 * 9 := by rw [hG]; norm_num
  have h3 : Nat.card G = 3 ^ 2 * 8 := by rw [hG]; norm_num
  have n2 : Nat.card (Sylow 2 G) ∈ ({1, 3, 9} : Finset ℕ) := by
    obtain ⟨d, c⟩ := sylow_count p2 h2 (by norm_num)
    rw [← d9, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨d, by norm_num⟩, c⟩
  have n3 : Nat.card (Sylow 3 G) ∈ ({1, 4} : Finset ℕ) := by
    obtain ⟨d, c⟩ := sylow_count p3 h3 (by norm_num)
    rw [← d8, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨d, by norm_num⟩, c⟩
  have c9 : ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 9 := fun P =>
    (sylow_facts p3 h3 (by norm_num) P).1
  have one : Nat.card (Sylow 3 G) = 1 → ∀ P : Sylow 3 G,
      (P : Subgroup G).Normal ∧ Nat.card (P : Subgroup G) = 9 :=
    fun h P => ⟨normal_of_count h P, c9 P⟩
  have four : Nat.card (Sylow 3 G) = 4 → ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊤ ∧ K ≠ ⊥ ∧
      K.index ∣ 24 ∧ 3 ≤ Nat.card K := by
    intro h
    obtain ⟨ψ, -, -, -, -, hn, htop, -, -⟩ :=
      Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups.few_sylow_subgroups (G := G) (p := 3)
        (by norm_num : 1 < 4) (Finite.equivFinOfCardEq h)
    have c24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := s4_facts.1
    have d : ψ.ker.index ∣ 24 := by
      rw [index_ker, ← c24]
      exact card_subgroup_dvd_card _
    have prod := ψ.ker.card_mul_index
    rw [hG] at prod
    have le := Nat.le_of_dvd (by norm_num) d
    have big : 3 ≤ Nat.card ψ.ker := by
      have := Nat.mul_le_mul_left (Nat.card ψ.ker) le
      omega
    refine ⟨ψ.ker, hn, htop, fun hb => ?_, d, big⟩
    rw [hb, card_bot] at big
    omega
  refine ⟨n2, n3, one, four, ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at n3
  rcases n3 with h | h
  · obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
    refine not_simple_of_normal _ (one h P).1 (fun e => ?_) (fun e => ?_)
    · have := c9 P
      rw [e, card_bot] at this
      omega
    · have := c9 P
      rw [e, card_top, hG] at this
      omega
  · obtain ⟨K, hn, ht, hb, -⟩ := four h
    exact not_simple_of_normal K hn hb ht

/-- `x.grp.sylow.no-simple-below-60.02.solution`. -/
theorem order_90 :
    (∀ (G : Type u) [Group G], Nat.card G = 90 →
      (∃ H : Subgroup G, H.Normal ∧ Nat.card H = 45 ∧ H.index = 2 ∧
        ∀ x : G, x ∈ H ↔ Odd (orderOf x)) ∧
      Nat.card (Sylow 2 G) ∈ ({1, 3, 5, 9, 15, 45} : Finset ℕ) ∧
      Nat.card (Sylow 3 G) ∈ ({1, 10} : Finset ℕ) ∧
      Nat.card (Sylow 5 G) ∈ ({1, 6} : Finset ℕ)) ∧
    (¬ ForcedAt 2 90 ∧ ¬ ForcedAt 3 90 ∧ ¬ ForcedAt 5 90) ∧
    -- the factorial tests are passed at 2, 3 and 5
    ((9 ∈ Nat.divisors 45 ∧ 9 % 2 = 1 ∧ 90 ∣ Nat.factorial 9 / 2 ∧ 2 ∣ Nat.factorial 44) ∧
      (10 ∈ Nat.divisors 10 ∧ 10 % 3 = 1 ∧ 90 ∣ Nat.factorial 10 / 2 ∧ 9 ∣ Nat.factorial 9) ∧
      (6 ∈ Nat.divisors 18 ∧ 6 % 5 = 1 ∧ 90 ∣ Nat.factorial 6 / 2 ∧ 5 ∣ Nat.factorial 17)) := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have p3 : Nat.Prime 3 := Nat.prime_three
  have p5 : Nat.Prime 5 := by norm_num
  refine ⟨fun G _ hG => ?_, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, by decide⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨H, h2, hn, hodd, -⟩ := Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd.by_parity
      (G := G) (k := 45) (by rw [hG]) (by decide)
    have i2 : H.index = 2 := (h2 H).mpr rfl
    have cH : Nat.card H = 45 := by
      have := H.card_mul_index
      rw [i2, hG] at this
      omega
    have d45 : (Nat.divisors 45).filter (fun d => d % 2 = 1) = {1, 3, 5, 9, 15, 45} := by decide
    have d10 : (Nat.divisors 10).filter (fun d => d % 3 = 1) = {1, 10} := by decide
    have d18 : (Nat.divisors 18).filter (fun d => d % 5 = 1) = {1, 6} := by decide
    refine ⟨⟨H, hn, cH, i2, hodd⟩, ?_, ?_, ?_⟩
    · obtain ⟨d, c⟩ := sylow_count (p := 2) (a := 1) (m := 45) (G := G) p2
        (by rw [hG]; norm_num) (by norm_num)
      rw [← d45, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
    · obtain ⟨d, c⟩ := sylow_count (p := 3) (a := 2) (m := 10) (G := G) p3
        (by rw [hG]; norm_num) (by norm_num)
      rw [← d10, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
    · obtain ⟨d, c⟩ := sylow_count (p := 5) (a := 1) (m := 18) (G := G) p5
        (by rw [hG]; norm_num) (by norm_num)
      rw [← d18, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨d, by norm_num⟩, c⟩
  · have := h.2.2 1 45 (by norm_num) (by norm_num) 3 (by norm_num) (by decide)
    omega
  · have := h.2.2 2 10 (by norm_num) (by norm_num) 10 dvd_rfl (by decide)
    omega
  · have := h.2.2 1 18 (by norm_num) (by norm_num) 6 (by norm_num) (by decide)
    omega

/-- `x.grp.sylow.no-simple-below-60.03.solution`: points `0, 1, 2` stand for `1, 2, 3`. -/
theorem s3_on_cosets :
    let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 1)
    (¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧ H.index = 3 ∧
    (∀ g, g ∈ H ↔ g 2 = 2) ∧
    Function.Injective (MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ H)) ∧
    (∃ e : (Equiv.Perm (Fin 3) ⧸ H) ≃ Fin 3, (∀ (g : Equiv.Perm (Fin 3)) x, e (g • x) = g (e x)) ∧
      ∀ g : Equiv.Perm (Fin 3), e (g : Equiv.Perm (Fin 3) ⧸ H) = g 2) ∧
    Equiv.swap (0 : Fin 3) 1 • (Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3) ⧸ H) =
      (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) ∧
    Equiv.swap (0 : Fin 3) 1 • (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3) ⧸ H) =
      (Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) ∧
    Equiv.swap (0 : Fin 3) 1 • ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H) =
      ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H) ∧
    (∃ s : Equiv.Perm (Fin 3) →* ℤˣ,
      (∀ (g : Equiv.Perm (Fin 3)) [DecidableEq (Equiv.Perm (Fin 3) ⧸ H)]
        [Fintype (Equiv.Perm (Fin 3) ⧸ H)],
        s g = Equiv.Perm.sign
          (MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ H) g)) ∧
      s (Equiv.swap 0 1) = -1 ∧ s.ker = alternatingGroup (Fin 3)) ∧
    (alternatingGroup (Fin 3)).Normal ∧ (alternatingGroup (Fin 3)).index = 2 ∧
    ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) := by
  intro H
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have o2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have cH : Nat.card H = 2 := by rw [Nat.card_zpowers, o2]
  have stab : H = MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    refine eq_of_le_of_card_ge ?_ (le_of_eq ?_)
    · rw [zpowers_le, MulAction.mem_stabilizer_iff]
      decide
    · rw [cH, Nat.card_eq_fintype_card]
      decide
  have mem : ∀ g, g ∈ H ↔ g 2 = 2 := fun g => by
    rw [stab, MulAction.mem_stabilizer_iff]
    rfl
  have iH : H.index = 3 := by
    have := H.card_mul_index
    rw [cH, c6] at this
    omega
  let f : (Equiv.Perm (Fin 3) ⧸ H) → Fin 3 :=
    Quotient.lift (fun g : Equiv.Perm (Fin 3) => g 2) (by
      intro a b h
      have h' := (mem _).mp (QuotientGroup.leftRel_apply.mp h)
      have := congrArg a h'
      simpa [Equiv.Perm.mul_apply] using this.symm)
  have fmk : ∀ g : Equiv.Perm (Fin 3), f (g : Equiv.Perm (Fin 3) ⧸ H) = g 2 := fun _ => rfl
  have finj : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    intro h
    rw [fmk, fmk] at h
    rw [QuotientGroup.eq, mem, Equiv.Perm.mul_apply, ← h]
    exact a.symm_apply_apply 2
  have fsurj : Function.Surjective f := by
    intro i
    have : ∀ i : Fin 3, ∃ g : Equiv.Perm (Fin 3), g 2 = i := by decide
    obtain ⟨g, hg⟩ := this i
    exact ⟨(g : Equiv.Perm (Fin 3) ⧸ H), hg⟩
  let e := Equiv.ofBijective f ⟨finj, fsurj⟩
  have equi : ∀ (g : Equiv.Perm (Fin 3)) x, e (g • x) = g (e x) := by
    intro g x
    induction x using QuotientGroup.induction_on with | H a => rfl
  have faithful : Function.Injective
      (MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ H)) := by
    refine (injective_iff_map_eq_one _).mpr (fun g hg => Equiv.ext (fun i => ?_))
    obtain ⟨x, rfl⟩ := e.surjective i
    have : g • x = x := Equiv.congr_fun hg x
    rw [← equi, this, Equiv.Perm.one_apply]
  have act : ∀ (g a b : Equiv.Perm (Fin 3)), g (a 2) = b 2 →
      g • (a : Equiv.Perm (Fin 3) ⧸ H) = (b : Equiv.Perm (Fin 3) ⧸ H) := by
    intro g a b h
    apply finj
    exact (equi g (a : Equiv.Perm (Fin 3) ⧸ H)).trans h
  have sgn : ∀ (g : Equiv.Perm (Fin 3)) [DecidableEq (Equiv.Perm (Fin 3) ⧸ H)]
      [Fintype (Equiv.Perm (Fin 3) ⧸ H)],
      Equiv.Perm.sign g = Equiv.Perm.sign
        (MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ H) g) := by
    intro g _ _
    have : e.permCongr (MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ H) g)
        = g := by
      apply Equiv.ext
      intro i
      rw [Equiv.permCongr_apply]
      change e (g • e.symm i) = g i
      rw [equi, e.apply_symm_apply]
    conv_lhs => rw [← this]
    rw [Equiv.Perm.sign_permCongr]
  have nA : (alternatingGroup (Fin 3)).Normal := inferInstance
  have iA : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  refine ⟨?_, iH, mem, faithful, ⟨e, equi, fmk⟩, act _ _ _ (by decide), act _ _ _ (by decide),
    act _ _ _ (by decide), ⟨Equiv.Perm.sign, sgn, by decide, ?_⟩, nA, iA, ?_⟩
  · intro h
    exact absurd (h (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
  · rw [alternatingGroup_eq_sign_ker]
  · refine not_simple_of_normal _ nA (fun h => ?_) (fun h => ?_)
    · rw [h, index_bot, c6] at iA
      omega
    · rw [h, index_top] at iA
      omega

/-- `x.grp.sylow.no-simple-below-60.04.solution`. -/
theorem order_168 :
    (Nat.divisors 24).filter (fun d => d % 7 = 1) = {1, 8} ∧
    (Nat.divisors 56).filter (fun d => d % 3 = 1) = {1, 4, 7, 28} ∧
    (Nat.divisors 21).filter (fun d => d % 2 = 1) = {1, 3, 7, 21} ∧
    (168 ∣ Nat.factorial 8 / 2 ∧ Nat.factorial 8 / 2 = 20160 ∧
      Nat.factorial 4 / 2 = 12 ∧ 12 < 168 ∧ Nat.factorial 7 / 2 = 2520 ∧ 2520 = 15 * 168 ∧
      Nat.factorial 7 / 2 ∣ Nat.factorial 28 / 2 ∧ Nat.factorial 3 / 2 = 3 ∧
      168 ∣ Nat.factorial 28 / 2 ∧ 168 ∣ Nat.factorial 21 / 2) ∧
    ∀ (G : Type u) [Group G] [IsSimpleGroup G], Nat.card G = 168 →
      (¬ ∀ x y : G, x * y = y * x) ∧
      (1 < Nat.card (Sylow 2 G) ∧ 1 < Nat.card (Sylow 3 G) ∧ 1 < Nat.card (Sylow 7 G)) ∧
      Nat.card (Sylow 7 G) = 8 ∧
      (Nat.card (Sylow 3 G) = 7 ∨ Nat.card (Sylow 3 G) = 28) ∧
      (Nat.card (Sylow 2 G) = 7 ∨ Nat.card (Sylow 2 G) = 21) := by
  refine ⟨by decide, by decide, by decide, by decide, fun G _ _ hG => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := G)
  obtain ⟨-, ⟨n7, -, -⟩, -, n3, n2⟩ :=
    Arche.Lessons.Catalogue.Sylow.SimpleOfOrder168.factorialsAndEightPoints G hG P
  refine ⟨fun comm => ?_, ⟨by omega, by omega, by omega⟩, n7, n3, n2⟩
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  have := abelian_count (G := G) (p := 7) (by norm_num)
  omega

/-- `x.grp.sylow.no-simple-below-60.05.solution`. -/
theorem missing_step (G : Type u) [Group G] (hG : Nat.card G = 48)
    (_hn : Nat.card (Sylow 2 G) = 3) (P Q : Sylow 2 G) (ne : P ≠ Q)
    (hD : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) = 8) :
    let D : Subgroup G := (P : Subgroup G) ⊓ Q
    let M : Subgroup G := normalizer (D : Set G)
    (P : Subgroup G) ≤ M ∧ (Q : Subgroup G) ≤ M ∧ 16 ∣ Nat.card M ∧ Nat.card M ∣ 48 ∧
      1 < Nat.card (Sylow 2 M) ∧ Nat.card (Sylow 2 M) ∣ (P : Subgroup G).relIndex M ∧
      (P : Subgroup G).relIndex M ∣ (P : Subgroup G).index ∧ (P : Subgroup G).index = 3 ∧
      (P : Subgroup G).relIndex M = 3 ∧ Nat.card M = 48 ∧ M = ⊤ ∧ D.Normal ∧
      Nat.card D = 8 := by
  intro D M
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have p2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨p2⟩
  have h2 : Nat.card G = 2 ^ 4 * 3 := by rw [hG]; norm_num
  have cS := fun S : Sylow 2 G => (sylow_facts p2 h2 (by norm_num) S).1
  have iP : (P : Subgroup G).index = 3 := (sylow_facts p2 h2 (by norm_num) P).2.2.2.2
  have into : ∀ S : Sylow 2 G, D ≤ S → (S : Subgroup G) ≤ M := by
    intro S hS
    have i : (D.subgroupOf S).index = 2 := by
      have c := (D.subgroupOf (S : Subgroup G)).card_mul_index
      have e : Nat.card (D.subgroupOf (S : Subgroup G)) = 8 :=
        (Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv).trans hD
      rw [e, cS S] at c
      omega
    exact (normal_subgroupOf_iff_le_normalizer hS).mp (normal_of_index_eq_two i)
  have hPM : (P : Subgroup G) ≤ M := into P inf_le_left
  have hQM : (Q : Subgroup G) ≤ M := into Q inf_le_right
  have d16 : 16 ∣ Nat.card M := by
    have := card_dvd_of_le hPM
    rwa [cS P] at this
  have d48 : Nat.card M ∣ 48 := hG ▸ card_subgroup_dvd_card M
  set t := (P : Subgroup G).relIndex M with ht
  have td : t ∣ (P : Subgroup G).index := relIndex_dvd_index_of_le hPM
  have cM : Nat.card M = 2 ^ 4 * t := by
    have c := ((P : Subgroup G).subgroupOf M).card_mul_index
    have e : Nat.card ((P : Subgroup G).subgroupOf M) = 2 ^ 4 :=
      (Nat.card_congr (subgroupOfEquivOfLe hPM).toEquiv).trans (cS P)
    rw [e] at c
    exact c.symm
  have t3 : t ∣ 3 := iP ▸ td
  have todd : ¬ 2 ∣ t := fun h => by
    have := Nat.dvd_trans h t3
    omega
  have many : 1 < Nat.card (Sylow 2 M) := by
    have : Nontrivial (Sylow 2 M) := by
      refine ⟨P.subtype hPM, Q.subtype hQM, fun h => ne ?_⟩
      exact Sylow.subtype_injective h
    exact Finite.one_lt_card
  have md : Nat.card (Sylow 2 M) ∣ t := (sylow_count p2 cM todd).1
  have t_eq : t = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp t3 with h | h
    · rw [h, Nat.dvd_one] at md
      omega
    · exact h
  have c48 : Nat.card M = 48 := by rw [cM, t_eq]; norm_num
  have top : M = ⊤ := eq_top_of_card_eq _ (c48.trans hG.symm)
  exact ⟨hPM, hQM, d16, d48, many, md, td, iP, t_eq, c48, top,
    normalizer_eq_top_iff.mp top, hD⟩

/-- `x.grp.sylow.no-simple-below-60.06.solution`. -/
theorem order_lines :
    (∀ (G : Type u) [Group G] [IsSimpleGroup G] (p k m : ℕ), p.Prime → Nat.card G = p ^ k * m →
      ¬ p ∣ m → 1 < m →
      (∃ S : Sylow p G, Nat.card (S : Subgroup G) = p ^ k ∧ (S : Subgroup G).index = m ∧
        (MulAction.toPermHom G (G ⧸ (S : Subgroup G))).ker ≤ S ∧ (S : Subgroup G) ≠ ⊤ ∧
        Function.Injective (MulAction.toPermHom G (G ⧸ (S : Subgroup G)))) ∧
      p ^ k * m ∣ m.factorial ∧ m.factorial = m * (m - 1).factorial ∧
      p ^ k ∣ (m - 1).factorial) ∧
    -- line G is unjustified
    (IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      Nat.card (alternatingGroup (Fin 5)) = 5 ^ 1 * 12 ∧ ¬ 5 ∣ 12 ∧
      Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 ∧
      ∀ P : Sylow 5 (alternatingGroup (Fin 5)),
        normalizer ((P : Subgroup (alternatingGroup (Fin 5))) : Set (alternatingGroup (Fin 5)))
          ≠ (P : Subgroup (alternatingGroup (Fin 5)))) ∧
    -- line H is false
    (¬ 3 ∣ 4 ∧ 3 ∣ 3 ∧ 3 ∈ Finset.Icc 1 4 ∧ 3 ∣ Nat.factorial 4) := by
  refine ⟨?_, ?_, by decide⟩
  · intro G _ _ p k m hp hG hm h1
    have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos _) (by omega)).ne')
    obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
    have facts := sylow_facts hp hG hm S
    have cS := facts.1
    have iS : (S : Subgroup G).index = m := facts.2.2.2.2
    have le : (MulAction.toPermHom G (G ⧸ (S : Subgroup G))).ker ≤ S := by
      rw [← normalCore_eq_ker]
      exact normalCore_le _
    have top : (S : Subgroup G) ≠ ⊤ := by
      intro h
      rw [h, index_top] at iS
      omega
    have inj : Function.Injective (MulAction.toPermHom G (G ⧸ (S : Subgroup G))) := by
      rw [← MonoidHom.ker_eq_bot_iff]
      refine (MonoidHom.normal_ker _).eq_bot_or_eq_top.resolve_right (fun h => top ?_)
      exact top_le_iff.mp (h ▸ le)
    have c : Nat.card (Equiv.Perm (G ⧸ (S : Subgroup G))) = m.factorial := by
      rw [Nat.card_perm, show Nat.card (G ⧸ (S : Subgroup G)) = m from iS]
    have dv : p ^ k * m ∣ m.factorial := by
      rw [← hG, ← c]
      exact card_dvd_of_injective _ inj
    have split : m.factorial = m * (m - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    refine ⟨⟨S, cS, iS, le, top, inj⟩, dv, split, ?_⟩
    rw [split, mul_comm (p ^ k)] at dv
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) dv
  · have p5 : Nat.Prime 5 := by norm_num
    have : Fact (Nat.Prime 5) := ⟨p5⟩
    have c60 : Nat.card (alternatingGroup (Fin 5)) = 5 ^ 1 * 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have n6 : Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 := by
      have h := elements_count (G := alternatingGroup (Fin 5)) p5
        (by rw [c60]; norm_num) (by rw [c60]; norm_num)
      rw [ncard_order p5] at h
      have e : (Finset.univ.filter
          (fun x : alternatingGroup (Fin 5) => x ^ 5 = 1 ∧ x ≠ 1)).card = 24 := by
        decide +kernel
      omega
    refine ⟨alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]), c60, by norm_num, n6,
      fun P h => ?_⟩
    have f := sylow_facts p5 c60 (by norm_num) P
    have i := f.2.2.2.1
    rw [h, f.2.2.2.2, n6] at i
    omega

end Arche.Lessons.Sol.L5.C6
