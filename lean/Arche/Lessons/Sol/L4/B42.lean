import Mathlib
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral
import Arche.Lessons.GroupProofs.ProductsDirect1.CoprimeProduct
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos
import Arche.Lessons.GroupProofs.ProductsSemidirect2.GeneralisedDihedral
import Arche.Lessons.Products.Holomorph

/-!
Witnesses for false claims about products, semidirect products and holomorphs.
-/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L4.B42

open Equiv Subgroup DihedralGroup SemidirectProduct
open Arche.Lessons.Products.Holomorph (HolomorphGroup)

abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-! ### C4 over C2 -/

/-- `grp.products.false-cyclic-quotient-splits.witness` -/
theorem cyclicQuotient :
    let N : Subgroup (C 4) := zpowers (Multiplicative.ofAdd 2)
    N.Normal ∧ N.index = 2 ∧ IsCyclic (C 4 ⧸ N) ∧ (¬ ∃ H : Subgroup (C 4), N.IsComplement' H) ∧
    (∀ H : Subgroup (C 4), Nat.card H = 2 → H = N) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 → ∀ M : Subgroup G, M = ⊥ ∨ M = ⊤) ∧
    (∀ x : C 4, (QuotientGroup.mk x : C 4 ⧸ N) = QuotientGroup.mk (Multiplicative.ofAdd 1) →
      (x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3) ∧ orderOf x = 4) ∧
    (¬ ∃ s : C 4 ⧸ N →* C 4, ∀ q, (QuotientGroup.mk (s q) : C 4 ⧸ N) = q) ∧
    ¬ (∀ (G : Type) [Group G] (M : Subgroup G) [M.Normal],
        IsCyclic (G ⧸ M) ∨ M.index.Prime → ∃ H : Subgroup G, M.IsComplement' H) := by
  intro N
  have hN : N.Normal := inferInstance
  have o2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have cN : Nat.card N = 2 := by rw [Nat.card_zpowers, o2]
  have c4 : Nat.card (C 4) = 4 := by simp
  have idx : N.index = 2 := by
    have := N.card_mul_index
    rw [cN, c4] at this; omega
  have cyc : IsCyclic (C 4 ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have mem : ∀ y : C 4, y ^ 2 = 1 → y ∈ N := by
    have : ∀ y : C 4, y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by decide
    intro y hy
    rcases this y hy with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact mem_zpowers _
  have uniq : ∀ H : Subgroup (C 4), Nat.card H = 2 → H = N := by
    intro H hH
    apply Subgroup.eq_of_le_of_card_ge
    · intro y hy
      apply mem
      have : (⟨y, hy⟩ : H) ^ 2 = 1 := by rw [← hH]; exact pow_card_eq_one'
      exact congrArg Subtype.val this
    · omega
  have noc : ¬ ∃ H : Subgroup (C 4), N.IsComplement' H := by
    rintro ⟨H, hH⟩
    have := hH.card_mul
    rw [cN, c4] at this
    have e := uniq H (by omega)
    have d := hH.disjoint
    rw [e, disjoint_self] at d
    rw [d] at cN
    simp at cN
  have pre : ∀ x : C 4, (QuotientGroup.mk x : C 4 ⧸ N) = QuotientGroup.mk (Multiplicative.ofAdd 1) →
      (x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 3) ∧ orderOf x = 4 := by
    intro x hx
    rw [QuotientGroup.eq] at hx
    have hx' : x⁻¹ * Multiplicative.ofAdd 1 = 1 ∨
        x⁻¹ * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 := by
      have key : ∀ y ∈ N, y = 1 ∨ y = Multiplicative.ofAdd 2 := by
        intro y hy
        have h2 : (⟨y, hy⟩ : N) ^ 2 = 1 := by rw [← cN]; exact pow_card_eq_one'
        have : ∀ z : C 4, z ^ 2 = 1 → z = 1 ∨ z = Multiplicative.ofAdd 2 := by decide
        exact this y (congrArg Subtype.val h2)
      exact key _ hx
    have dec : ∀ z : C 4, z⁻¹ * Multiplicative.ofAdd 1 = 1 ∨
        z⁻¹ * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 →
        (z = Multiplicative.ofAdd 1 ∨ z = Multiplicative.ofAdd 3) ∧ z ^ 4 = 1 ∧ z ^ 2 ≠ 1 := by
      decide
    obtain ⟨h1, h4, h2⟩ := dec x hx'
    refine ⟨h1, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  refine ⟨hN, idx, cyc, noc, uniq, ?_, pre, ?_, ?_⟩
  · intro G _ _ h M
    have hd : Nat.card M ∣ Nat.card G := M.card_subgroup_dvd_card
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hM : 0 < Nat.card M := Nat.card_pos
    have : Nat.card M = 1 ∨ Nat.card M = Nat.card G := by
      have hle := Nat.le_of_dvd hpos hd
      interval_cases hg : Nat.card G <;> interval_cases hm : Nat.card M <;> omega
    rcases this with h1 | h1
    · exact Or.inl (M.eq_bot_of_card_eq h1)
    · exact Or.inr (M.eq_top_of_card_eq h1)
  · rintro ⟨s, hs⟩
    apply noc
    have h := hs (QuotientGroup.mk (Multiplicative.ofAdd 1))
    have o4 := (pre _ h).2
    have : (s (QuotientGroup.mk (Multiplicative.ofAdd 1))) ^ 2 = 1 := by
      rw [← map_pow]
      have : (QuotientGroup.mk (Multiplicative.ofAdd 1) : C 4 ⧸ N) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact mem _ (by decide)
      rw [this, map_one]
    have := orderOf_dvd_of_pow_eq_one this
    rw [o4] at this
    omega
  · intro h
    exact noc (h (C 4) N (Or.inl cyc))

/-! ### D_{2n} is not D_n × C2 -/

def parity (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n × C 2 where
  toFun
    | r k => (r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) k),
        Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) k))
    | sr k => (sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) k),
        Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) k))
  map_one' := by
    change (r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) 0),
      Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) 0)) = 1
    rw [map_zero, map_zero]; rfl
  map_mul' x y := by
    have neg : ∀ a b : ZMod 2, b - a = a + b := by decide
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, Prod.mk_mul_mk, ← ofAdd_add, map_add,
        map_sub, neg]

lemma odd_iso (n : ℕ) (hn : Odd n) : Nonempty (DihedralGroup (2 * n) ≃* DihedralGroup n × C 2) := by
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  have : NeZero n := ⟨h0⟩
  have co : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have inj : Function.Injective (parity n) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have key : ∀ k : ZMod (2 * n), ZMod.castHom (dvd_mul_left n 2) (ZMod n) k = 0 →
        ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) k = 0 → k = 0 := by
      intro k h1 h2
      apply (ZMod.chineseRemainder co).injective
      have e : ∀ z : ZMod (2 * n), ZMod.chineseRemainder co z =
          (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) z,
            ZMod.castHom (dvd_mul_left n 2) (ZMod n) z) := by
        intro z
        have : (ZMod.chineseRemainder co).toRingHom =
            (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)).prod
              (ZMod.castHom (dvd_mul_left n 2) (ZMod n)) := Subsingleton.elim _ _
        exact DFunLike.congr_fun this z
      rw [map_zero, e, h1, h2]; rfl
    rcases x with k | k
    · have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      change r _ = r 0 at h1
      have := key k (r.inj h1) h2
      rw [this]; rfl
    · have h1 := congrArg Prod.fst hx
      change sr _ = r 0 at h1
      cases h1
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨MulEquiv.ofBijective (parity n) ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩)⟩
  rw [Nat.card_prod, DihedralGroup.nat_card, DihedralGroup.nat_card]
  simp; ring

lemma center_card_even (m : ℕ) (h : Even m) (h2 : m ≠ 2) (h0 : m ≠ 0) :
    Nat.card (center (DihedralGroup m)) = 2 := by
  have : NeZero m := ⟨h0⟩
  rw [center_eq_closure_of_even_ne_two h h2, Nat.card_zpowers, DihedralGroup.orderOf_r,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k, hk⟩ := h
  have hk' : m / 2 = k := by omega
  have hm : m = k * 2 := by omega
  rw [hk']
  have : Nat.gcd m k = k := Nat.gcd_eq_right ⟨2, hm⟩
  rw [this, hm, Nat.mul_div_cancel_left]
  omega

lemma klein_of (G : Type*) [Group G] (h4 : Nat.card G = 4) (h : ∀ x : G, x * x = 1) :
    Nonempty (G ≃* C 2 × C 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have k1 : IsKleinFour G := by
    refine ⟨h4, ?_⟩
    have hd : Monoid.exponent G ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by rw [pow_two]; exact h x
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · have : Subsingleton G := Monoid.exp_eq_one_iff.mp h1
      have : Nat.card G = 1 := Nat.card_of_subsingleton (1 : G)
      omega
    · exact h1
  have k2 : IsKleinFour (C 2 × C 2) := by
    refine ⟨by simp, ?_⟩
    have hd : Monoid.exponent (C 2 × C 2) ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · have : Subsingleton (C 2 × C 2) := Monoid.exp_eq_one_iff.mp h1
      exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ZMod 2), (1 : C 2)) 1) (by decide)
    · exact h1
  exact IsKleinFour.nonempty_mulEquiv

/-- `grp.products.false-d2n-is-dn-times-c2.witness` -/
theorem dTwoN :
    (¬ ∀ x y : DihedralGroup 4, x * y = y * x) ∧
    (Nonempty (DihedralGroup 2 ≃* C 2 × C 2)) ∧
    (∀ x y : DihedralGroup 2 × C 2, x * y = y * x) ∧
    (¬ Nonempty (DihedralGroup (2 * 2) ≃* DihedralGroup 2 × C 2)) ∧
    (∀ n : ℕ, Odd n → Nonempty (DihedralGroup (2 * n) ≃* DihedralGroup n × C 2)) ∧
    (∀ n : ℕ, Even n → n ≠ 0 →
      (r (n : ZMod (2 * n)) : DihedralGroup (2 * n)) ∈
          Subgroup.closure {r 2, sr 0} ⊓ zpowers (r (n : ZMod (2 * n))) ∧
      (r (n : ZMod (2 * n)) : DihedralGroup (2 * n)) ≠ 1 ∧
      Nat.card (center (DihedralGroup (2 * n))) = 2 ∧
      Nonempty (center (DihedralGroup n × C 2) ≃* center (DihedralGroup n) × C 2) ∧
      (4 ≤ n → Nat.card (center (DihedralGroup n × C 2)) = 4) ∧
      (n = 2 → Nat.card (center (DihedralGroup n × C 2)) = 8) ∧
      ¬ Nonempty (DihedralGroup (2 * n) ≃* DihedralGroup n × C 2)) ∧
    ¬ (∀ n : ℕ, 1 ≤ n → Nonempty (DihedralGroup (2 * n) ≃* DihedralGroup n × C 2)) := by
  have prodC : ∀ n : ℕ, Nonempty (center (DihedralGroup n × C 2) ≃* center (DihedralGroup n) × C 2) := by
    intro n
    have e : center (DihedralGroup n × C 2) = (center (DihedralGroup n)).prod ⊤ := by
      rw [Subgroup.center_prod, CommGroup.center_eq_top]
    exact ⟨(MulEquiv.subgroupCongr e).trans ((Subgroup.prodEquiv _ _).trans
      (MulEquiv.prodCongr (MulEquiv.refl _) Subgroup.topEquiv))⟩
  have main : ∀ n : ℕ, Even n → n ≠ 0 →
      (r (n : ZMod (2 * n)) : DihedralGroup (2 * n)) ∈
          Subgroup.closure {r 2, sr 0} ⊓ zpowers (r (n : ZMod (2 * n))) ∧
      (r (n : ZMod (2 * n)) : DihedralGroup (2 * n)) ≠ 1 ∧
      Nat.card (center (DihedralGroup (2 * n))) = 2 ∧
      Nonempty (center (DihedralGroup n × C 2) ≃* center (DihedralGroup n) × C 2) ∧
      (4 ≤ n → Nat.card (center (DihedralGroup n × C 2)) = 4) ∧
      (n = 2 → Nat.card (center (DihedralGroup n × C 2)) = 8) ∧
      ¬ Nonempty (DihedralGroup (2 * n) ≃* DihedralGroup n × C 2) := by
    intro n he h0
    have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    have c2 : Nat.card (center (DihedralGroup (2 * n))) = 2 :=
      center_card_even _ (even_two_mul n) (by omega) (by omega)
    have cp : Nat.card (center (DihedralGroup n × C 2)) =
        Nat.card (center (DihedralGroup n)) * 2 := by
      obtain ⟨e⟩ := prodC n
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]; simp
    have c4 : 4 ≤ n → Nat.card (center (DihedralGroup n × C 2)) = 4 := by
      intro h
      rw [cp, center_card_even n he (by omega) h0]
    have c8 : n = 2 → Nat.card (center (DihedralGroup n × C 2)) = 8 := by
      intro h
      subst h
      rw [cp]
      have : center (DihedralGroup 2) = ⊤ := by
        have comm : ∀ x g : DihedralGroup 2, g * x = x * g := by decide
        rw [eq_top_iff]
        intro x _
        rw [mem_center_iff]
        exact comm x
      rw [this, Subgroup.card_top, DihedralGroup.nat_card]
    refine ⟨⟨?_, mem_zpowers _⟩, ?_, c2, prodC n, c4, c8, ?_⟩
    · obtain ⟨k, hk⟩ := he
      have e : (r (n : ZMod (2 * n)) : DihedralGroup (2 * n)) = (r 2) ^ k := by
        rw [r_pow]
        congr 1
        have : n = 2 * k := by omega
        conv_lhs => rw [show ((n : ℕ) : ZMod (2 * n)) = ((2 * k : ℕ) : ZMod (2 * n)) by
          exact congrArg _ this]
        push_cast; ring
      rw [e]
      exact pow_mem (subset_closure (Set.mem_insert _ _)) _
    · intro h
      have h' : ((n : ℕ) : ZMod (2 * n)) = 0 := r.inj h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by omega) h'
      omega
    · rintro ⟨f⟩
      have e : Nat.card (center (DihedralGroup (2 * n))) =
          Nat.card (center (DihedralGroup n × C 2)) :=
        Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun x =>
          (MulEquivClass.apply_mem_center_iff f).symm)
      rcases eq_or_lt_of_le hn2 with h | h
      · have := c8 h.symm; omega
      · have : 4 ≤ n := by
          obtain ⟨k, hk⟩ := he
          omega
        have := c4 this; omega
  refine ⟨?_, ?_, ?_, (main 2 (by decide) (by decide)).2.2.2.2.2.2, odd_iso, main,
    fun h => (main 2 (by decide) (by decide)).2.2.2.2.2.2 (h 2 (by omega))⟩
  · exact fun h => absurd (h (r 1) (sr 0)) (by decide)
  · exact klein_of _ (by rw [DihedralGroup.nat_card]) (by decide)
  · decide

/-! ### D_3 -/

def smallIso (n : ℕ) (h : ∀ i : ZMod n, -i = i) : DihedralGroup n ≃* C n × C 2 where
  toFun
    | r i => (Multiplicative.ofAdd i, 1)
    | sr i => (Multiplicative.ofAdd i, Multiplicative.ofAdd 1)
  invFun p := if p.2 = 1 then r p.1.toAdd else sr p.1.toAdd
  left_inv x := by
    have : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases x with i | i <;> simp [this]
  right_inv p := by
    have two : ∀ x : C 2, x ≠ 1 → Multiplicative.ofAdd 1 = x := by decide
    rcases p with ⟨a, b⟩
    by_cases hb : b = 1
    · simp [hb]
    · simp [hb, two b hb]
  map_mul' x y := by
    have sub : ∀ a b : ZMod n, b - a = a + b := fun a b => by
      rw [sub_eq_add_neg, h, add_comm]
    have add : ∀ a b : ZMod n, a - b = a + b := fun a b => by rw [sub_eq_add_neg, h]
    have uu : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, Prod.mk_mul_mk, ← ofAdd_add, sub, add,
        mul_one, one_mul, uu] <;> rfl

/-- `grp.products.false-dihedral-is-direct.witness` -/
theorem dThree :
    (∀ n : ℕ, (sr 0 : DihedralGroup n) * r 1 = (r 1)⁻¹ * sr 0) ∧
    (∀ n : ℕ, (r 1 : DihedralGroup n)⁻¹ = r 1 → (r 1 : DihedralGroup n) ^ 2 = 1) ∧
    (∀ x y : C 3 × C 2, x * y = y * x) ∧
    (∀ n : ℕ, 3 ≤ n →
      (r 1 : DihedralGroup n)⁻¹ ≠ r 1 ∧
      (sr 0 : DihedralGroup n) * r 1 ≠ r 1 * sr 0 ∧
      (r 1 : DihedralGroup n) * sr 0 * (r 1)⁻¹ = (r 1) ^ 2 * sr 0 ∧
      (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ 1 ∧ (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ sr 0 ∧
      ¬ (zpowers (sr 0 : DihedralGroup n)).Normal ∧
      (zpowers (r 1 : DihedralGroup n)).Normal ∧
      (zpowers (r 1 : DihedralGroup n)).IsComplement' (zpowers (sr 0)) ∧
      ¬ Nonempty (DihedralGroup n ≃* C n × C 2)) ∧
    Nonempty (DihedralGroup 1 ≃* C 1 × C 2) ∧ Nonempty (DihedralGroup 2 ≃* C 2 × C 2) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → Nonempty (DihedralGroup n ≃* C n × C 2)) := by
  have rel : ∀ n : ℕ, (sr 0 : DihedralGroup n) * r 1 = (r 1)⁻¹ * sr 0 := by
    intro n
    rw [inv_r, r_mul_sr, sr_mul_r]
    simp
  have big : ∀ n : ℕ, 3 ≤ n →
      (r 1 : DihedralGroup n)⁻¹ ≠ r 1 ∧
      (sr 0 : DihedralGroup n) * r 1 ≠ r 1 * sr 0 ∧
      (r 1 : DihedralGroup n) * sr 0 * (r 1)⁻¹ = (r 1) ^ 2 * sr 0 ∧
      (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ 1 ∧ (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ sr 0 ∧
      ¬ (zpowers (sr 0 : DihedralGroup n)).Normal ∧
      (zpowers (r 1 : DihedralGroup n)).Normal ∧
      (zpowers (r 1 : DihedralGroup n)).IsComplement' (zpowers (sr 0)) ∧
      ¬ Nonempty (DihedralGroup n ≃* C n × C 2) := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    have r2 : (r 1 : DihedralGroup n) ^ 2 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [DihedralGroup.orderOf_r_one] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    have inv : (r 1 : DihedralGroup n)⁻¹ ≠ r 1 := by
      intro h
      apply r2
      rw [pow_two]
      nth_rewrite 1 [← h]
      exact inv_mul_cancel _
    have nc : (sr 0 : DihedralGroup n) * r 1 ≠ r 1 * sr 0 := by
      intro h
      rw [rel] at h
      exact inv (mul_right_cancel h)
    have conj : (r 1 : DihedralGroup n) * sr 0 * (r 1)⁻¹ = (r 1) ^ 2 * sr 0 := by
      rw [inv_r, r_mul_sr, sr_mul_r, r_one_pow, r_mul_sr]
      congr 1
      push_cast; ring
    have ne1 : (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ 1 := by
      rw [r_one_pow, r_mul_sr]
      intro h
      cases h
    have ne2 : (r 1 : DihedralGroup n) ^ 2 * sr 0 ≠ sr 0 :=
      fun h => r2 (mul_eq_right.mp h)
    have os : orderOf (sr 0 : DihedralGroup n) = 2 := orderOf_sr _
    have mem : ∀ x ∈ zpowers (sr 0 : DihedralGroup n), x = 1 ∨ x = sr 0 := by
      intro x hx
      obtain ⟨k, hk⟩ := hx
      change (sr 0 : DihedralGroup n) ^ k = x at hk
      rw [← zpow_mod_orderOf, os] at hk
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h] at hk
      · exact Or.inl hk.symm
      · exact Or.inr hk.symm
    have nn : ¬ (zpowers (sr 0 : DihedralGroup n)).Normal := by
      intro h
      have := h.conj_mem _ (mem_zpowers _) (r 1)
      rw [conj] at this
      rcases mem _ this with h | h
      · exact ne1 h
      · exact ne2 h
    have cr : Nat.card (zpowers (r 1 : DihedralGroup n)) = n := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    have cs : Nat.card (zpowers (sr 0 : DihedralGroup n)) = 2 := by
      rw [Nat.card_zpowers, os]
    have nr : (zpowers (r 1 : DihedralGroup n)).Normal := by
      apply Subgroup.normal_of_index_eq_two
      have := (zpowers (r 1 : DihedralGroup n)).card_mul_index
      rw [cr, DihedralGroup.nat_card, mul_comm 2] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have comp : (zpowers (r 1 : DihedralGroup n)).IsComplement' (zpowers (sr 0)) := by
      apply Subgroup.isComplement'_of_card_mul_and_disjoint
      · rw [cr, cs, DihedralGroup.nat_card, mul_comm]
      · rw [Subgroup.disjoint_def]
        intro x h1 h2
        rcases mem x h2 with h | h
        · exact h
        · rw [h] at h1
          obtain ⟨k, hk⟩ := h1
          change (r 1 : DihedralGroup n) ^ k = sr 0 at hk
          rw [r_one_zpow] at hk
          cases hk
    refine ⟨inv, nc, conj, ne1, ne2, nn, nr, comp, ?_⟩
    rintro ⟨f⟩
    apply nc
    apply f.injective
    rw [map_mul, map_mul, mul_comm]
  have i1 : Nonempty (DihedralGroup 1 ≃* C 1 × C 2) := ⟨smallIso 1 (by decide)⟩
  have i2 : Nonempty (DihedralGroup 2 ≃* C 2 × C 2) := ⟨smallIso 2 (by decide)⟩
  refine ⟨rel, ?_, by decide, big, i1, i2, ?_⟩
  · intro n h
    rw [pow_two]
    nth_rewrite 1 [← h]
    exact inv_mul_cancel _
  · intro h
    exact (big 3 le_rfl).2.2.2.2.2.2.2.2 (h 3 (by omega))

/-! ### S_4 -/

open Arche.Lessons.CertFour.PermSmall.Shared Arche.Lessons.CertFour.PermSmall.NormalS4

abbrev S4 := Perm (Fin 4)

lemma no_semidirect (N K : Type) [Group N] [Group K]
    (hN : (IsCyclic N ∧ Nat.card N = 4) ∨ Nat.card N = 6) (φ : K →* MulAut N) :
    ¬ Nonempty (S4 ≃* N ⋊[φ] K) := by
  rintro ⟨e⟩
  let f : N →* S4 := e.symm.toMonoidHom.comp inl
  have finj : Function.Injective f := e.symm.injective.comp inl_injective
  have nor : f.range.Normal := by
    have : (inl : N →* N ⋊[φ] K).range.Normal := by
      rw [range_inl_eq_ker_rightHom]; infer_instance
    have h := this.map e.symm.toMonoidHom e.symm.surjective
    rwa [MonoidHom.map_range] at h
  have card : Nat.card f.range = Nat.card N :=
    (Nat.card_congr (MonoidHom.ofInjective finj).toEquiv).symm
  have cases := (Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate.1 f.range).mp nor
  have c1 : Nat.card (⊥ : Subgroup S4) = 1 := Subgroup.card_bot
  have c2 := card_V
  have c3 := card_A4
  have c4 : Nat.card (⊤ : Subgroup S4) = 24 := by rw [Subgroup.card_top]; exact card_S4
  rcases hN with ⟨cyc, h4⟩ | h6
  · rcases cases with h | h | h | h
    · rw [h, c1] at card; omega
    · have ex : ∀ x : V, x ^ 2 = 1 := by
        intro x
        apply Subtype.ext
        change x.val ^ 2 = 1
        rcases mem_V.mp x.property with h|h|h|h <;> rw [h] <;> decide
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
      have hm : f g ∈ V := h ▸ ⟨g, rfl⟩
      have h2 : f g ^ 2 = 1 := congrArg Subtype.val (ex ⟨f g, hm⟩)
      have : g ^ 2 = 1 := finj (by rw [map_pow, h2, map_one])
      have := orderOf_dvd_of_pow_eq_one this
      rw [hg, h4] at this
      omega
    · rw [h, c3] at card; omega
    · rw [h, c4] at card; omega
  · rcases cases with h | h | h | h
    · rw [h, c1] at card; omega
    · rw [h, c2] at card; omega
    · rw [h, c3] at card; omega
    · rw [h, c4] at card; omega

/-- `grp.products.false-exact-factorisation-is-semidirect.witness`. Points 1..4 are `0..3`. -/
theorem exactFactorisation :
    let c : S4 := finRotate 4
    let Cy : Subgroup S4 := zpowers c
    let P : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)
    (c 3 = 0 ∧ (c ^ 2) 3 = 1 ∧ (c ^ 3) 3 = 2) ∧ Cy ⊓ P = ⊥ ∧
    Nat.card Cy * Nat.card P = 24 ∧ Cy.IsComplement' P ∧
    (swap 0 1 * c * swap 0 1 ∉ Cy) ∧ ¬ Cy.Normal ∧ ¬ P.Normal ∧
    (∀ g : S4, P.map (MulAut.conj g).toMonoidHom = MulAction.stabilizer S4 (g 3)) ∧
    (∃ k ∈ P, ∃ h ∈ Cy, k * h * k⁻¹ ∉ Cy) ∧
    (∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) ∧
    (∀ φ : Perm (Fin 3) →* MulAut (C 4), ¬ Nonempty (S4 ≃* C 4 ⋊[φ] Perm (Fin 3))) ∧
    (∀ φ : C 4 →* MulAut (Perm (Fin 3)), ¬ Nonempty (S4 ≃* Perm (Fin 3) ⋊[φ] C 4)) ∧
    (∀ φ : P →* MulAut Cy, ¬ Nonempty (S4 ≃* Cy ⋊[φ] P)) ∧
    (∀ φ : Cy →* MulAut P, ¬ Nonempty (S4 ≃* P ⋊[φ] Cy)) ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G), H.IsComplement' K →
      (∃ φ : K →* MulAut H, Nonempty (G ≃* H ⋊[φ] K)) ∨
      (∃ φ : H →* MulAut K, Nonempty (G ≃* K ⋊[φ] H))) := by
  intro c Cy P
  have oc : orderOf c = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have cC : Nat.card Cy = 4 := by rw [Nat.card_zpowers, oc]
  have cP : Nat.card P = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have mem : ∀ x ∈ Cy, x = 1 ∨ x = c ∨ x = c ^ 2 ∨ x = c ^ 3 := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    change c ^ k = x at hk
    rw [← zpow_mod_orderOf, oc] at hk
    have h1 := Int.emod_nonneg k (show (4:ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos k (show (0:ℤ) < 4 by omega)
    change c ^ (k % (4:ℤ)) = x at hk
    generalize k % (4:ℤ) = m at hk h1 h2
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · left; rw [← hk]; rfl
    · right; left; rw [← hk, zpow_one]
    · right; right; left; rw [← hk]; rfl
    · right; right; right; rw [← hk]; rfl
  have inter : Cy ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h3 : x 3 = 3 := hx.2
    rcases mem x hx.1 with h | h | h | h
    · exact h
    · rw [h] at h3; exact absurd h3 (by decide)
    · rw [h] at h3; exact absurd h3 (by decide)
    · rw [h] at h3; exact absurd h3 (by decide)
  have comp : Cy.IsComplement' P := by
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [cC, cP, card_S4]
    · exact disjoint_iff.mpr inter
  have nin : swap 0 1 * c * swap 0 1 ∉ Cy := by
    intro h
    rcases mem _ h with h | h | h | h <;> revert h <;> decide
  have nC : ¬ Cy.Normal := by
    intro h
    have := h.conj_mem c (mem_zpowers _) (swap 0 1)
    rw [swap_inv] at this
    exact nin this
  have conjP : ∀ g : S4, P.map (MulAut.conj g).toMonoidHom = MulAction.stabilizer S4 (g 3) :=
    fun g => (MulAction.stabilizer_smul_eq_stabilizer_map_conj g (3 : Fin 4)).symm
  have nP : ¬ P.Normal := by
    intro h
    have : swap 1 2 ∈ P := by change swap (1 : Fin 4) 2 3 = 3; decide
    have := h.conj_mem _ this (swap 1 3)
    have no : ¬ ((Equiv.swap 1 3 : S4) * Equiv.swap 1 2 * (Equiv.swap 1 3 : S4)⁻¹) ∈ P := by
      change ¬ (((Equiv.swap 1 3 : S4) * Equiv.swap 1 2 * (Equiv.swap 1 3 : S4)⁻¹ : S4)) (3 : Fin 4) = 3
      decide
    exact no this
  refine ⟨by decide, inter, by rw [cC, cP], comp, nin, nC, nP, conjP, ?_,
    Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate.1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨swap 0 1, ?_, c, mem_zpowers _, ?_⟩
    · change swap (0 : Fin 4) 1 3 = 3; decide
    · rwa [swap_inv]
  · exact fun φ => no_semidirect _ _ (Or.inl ⟨inferInstance, by simp⟩) φ
  · exact fun φ => no_semidirect _ _ (Or.inr (by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl)) φ
  · exact fun φ => no_semidirect _ _ (Or.inl ⟨inferInstance, cC⟩) φ
  · exact fun φ => no_semidirect _ _ (Or.inr cP) φ
  · intro h
    rcases h S4 Cy P comp with ⟨φ, e⟩ | ⟨φ, e⟩
    · exact no_semidirect _ _ (Or.inl ⟨inferInstance, cC⟩) φ e
    · exact no_semidirect _ _ (Or.inr cP) φ e

/-! ### The second factor is not determined -/

lemma factor_form (G H : Type*) [Group G] [Group H] (L : Subgroup (G × H))
    (e : G × L ≃* G × H) (he : ∀ (g : G) (l : L), e (g, l) = (g, 1) * (l : G × H)) :
    (∃ f : H →* center G, ∀ p : G × H, p ∈ L ↔ p.1 = (f p.2 : G)) ∧ Nonempty (L ≃* H) := by
  have comm : ∀ (l : L) (g : G), (l : G × H) * (g, 1) = (g, 1) * (l : G × H) := by
    intro l g
    have h := map_mul e (1, l) (g, 1)
    rw [Prod.mk_mul_mk, one_mul, mul_one, he, he, he] at h
    have o : ((1 : G), (1 : H)) = 1 := rfl
    rw [o, one_mul, OneMemClass.coe_one, mul_one] at h
    exact h.symm
  have trivial : ∀ x : G, ((x, 1) : G × H) ∈ L → x = 1 := by
    intro x hx
    have h : e (x⁻¹, ⟨(x, 1), hx⟩) = e 1 := by
      rw [he, map_one]
      simp
    exact inv_eq_one.mp (congrArg Prod.fst (e.injective h))
  have ex : ∀ h : H, ∃ g : G, ((g, h) : G × H) ∈ L := by
    intro h
    obtain ⟨⟨g, l⟩, hl⟩ := e.surjective (1, h)
    rw [he] at hl
    have h2 : (l : G × H).2 = h := by simpa using congrArg Prod.snd hl
    exact ⟨(l : G × H).1, by rw [← h2]; exact l.2⟩
  have uniq : ∀ (g g' : G) (h : H), ((g, h) : G × H) ∈ L → (g', h) ∈ L → g = g' := by
    intro g g' h h1 h2
    have := L.mul_mem h1 (L.inv_mem h2)
    rw [Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel] at this
    exact mul_inv_eq_one.mp (trivial _ this)
  choose f hf using ex
  have cen : ∀ h, f h ∈ center G := by
    intro h
    rw [mem_center_iff]
    intro g
    exact (congrArg Prod.fst (comm ⟨(f h, h), hf h⟩ g)).symm
  let F : H →* center G := MonoidHom.mk' (fun h => ⟨f h, cen h⟩) fun a b =>
    Subtype.ext (uniq _ _ (a * b) (hf _) (L.mul_mem (hf a) (hf b)))
  have mem : ∀ p : G × H, p ∈ L ↔ p.1 = (F p.2 : G) := by
    intro p
    constructor
    · intro hp
      exact uniq _ _ p.2 hp (hf _)
    · intro hp
      have : p = (f p.2, p.2) := Prod.ext hp rfl
      rw [this]; exact hf _
  refine ⟨⟨F, mem⟩, ⟨MulEquiv.ofBijective ((MonoidHom.snd G H).comp L.subtype) ⟨?_, ?_⟩⟩⟩
  · intro a b hab
    change (a : G × H).2 = (b : G × H).2 at hab
    apply Subtype.ext
    refine Prod.ext ?_ hab
    rw [(mem _).mp a.2, (mem _).mp b.2, hab]
  · intro h
    exact ⟨⟨(f h, h), hf h⟩, rfl⟩

/-- `grp.products.false-factor-unique-as-subgroup.witness` -/
theorem factorUnique :
    let a : C 2 := Multiplicative.ofAdd 1
    let L : Subgroup (C 2 × C 2) := ((MonoidHom.id (C 2)).prod (MonoidHom.id (C 2))).range
    (∀ p, p ∈ L ↔ p = (1, 1) ∨ p = (a, a)) ∧
    (∃ e : C 2 × L ≃* C 2 × C 2, (∀ (g : C 2) (l : L), e (g, l) = (g, 1) * (l : C 2 × C 2)) ∧
      L ≠ (⊥ : Subgroup (C 2)).prod ⊤) ∧
    (∃ e : C 2 × (⊥ : Subgroup (C 2)).prod (⊤ : Subgroup (C 2)) ≃* C 2 × C 2,
      ∀ g l, e (g, l) = (g, 1) * (l : C 2 × C 2)) ∧
    (∀ (G H : Type) [Group G] [Group H] (M : Subgroup (G × H)) (e : G × M ≃* G × H),
      (∀ (g : G) (l : M), e (g, l) = (g, 1) * (l : G × H)) →
      (∃ f : H →* center G, ∀ p : G × H, p ∈ M ↔ p.1 = (f p.2 : G)) ∧ Nonempty (M ≃* H)) ∧
    center (C 2) = ⊤ ∧ Nat.card (center (C 2)) = 2 ∧
    (∀ f : C 2 →* center (C 2), f = 1 ∨ ∀ h, (f h : C 2) = h) ∧
    (∃ f : C 2 →* center (C 2), ∀ h, (f h : C 2) = h) ∧
    ¬ (∀ (M : Subgroup (C 2 × C 2)) (e : C 2 × M ≃* C 2 × C 2),
      (∀ (g : C 2) (l : M), e (g, l) = (g, 1) * (l : C 2 × C 2)) →
      M = (⊥ : Subgroup (C 2)).prod ⊤) := by
  intro a L
  have two : ∀ x : C 2, x = 1 ∨ x = a := by decide
  have memL : ∀ p, p ∈ L ↔ p = (1, 1) ∨ p = (a, a) := by
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      rcases two x with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact one_mem L
      · exact ⟨a, rfl⟩
  have build : ∀ M : Subgroup (C 2 × C 2), Nat.card M = 2 → (∀ x : C 2, (x, 1) ∈ M → x = 1) →
      ∃ e : C 2 × M ≃* C 2 × C 2, ∀ g l, e (g, l) = (g, 1) * (l : C 2 × C 2) := by
    intro M cM triv
    let μ : C 2 × M →* C 2 × C 2 :=
      MonoidHom.mk' (fun x => (x.1, 1) * (x.2 : C 2 × C 2)) (by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        rw [show ((x.1 * y.1, 1) : C 2 × C 2) = (x.1, 1) * (y.1, 1) by simp]
        exact mul_mul_mul_comm _ _ _ _)
    have inj : Function.Injective μ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨g, l⟩ h
      change (g, 1) * (l : C 2 × C 2) = 1 at h
      have h2 : (l : C 2 × C 2).2 = 1 := by simpa using congrArg Prod.snd h
      have hl : ((l : C 2 × C 2).1, (1 : C 2)) ∈ M := by rw [← h2]; exact l.2
      have h1 := triv _ hl
      have l1 : l = 1 := Subtype.ext (Prod.ext h1 h2)
      have g1 : g = 1 := by
        have := congrArg Prod.fst h
        rwa [Prod.fst_mul, h1, mul_one] at this
      rw [l1, g1]; rfl
    have bij : Function.Bijective μ :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, by
        rw [Nat.card_prod, Nat.card_prod, cM]; simp⟩
    exact ⟨MulEquiv.ofBijective μ bij, fun _ _ => rfl⟩
  have c2 : Nat.card (C 2) = 2 := by simp
  have cL : Nat.card L = 2 := by
    exact (Nat.card_congr (MonoidHom.ofInjective (f := (MonoidHom.id (C 2)).prod (MonoidHom.id (C 2)))
      (fun x y h => congrArg Prod.fst h)).toEquiv).symm.trans c2
  have ane : a ≠ 1 := by decide
  have neL : L ≠ (⊥ : Subgroup (C 2)).prod ⊤ := by
    intro h
    have : (a, a) ∈ L := (memL _).mpr (Or.inr rfl)
    rw [h] at this
    exact ane this.1
  have trivL : ∀ x : C 2, (x, 1) ∈ L → x = 1 := by
    intro x hx
    rcases (memL _).mp hx with h | h
    · exact congrArg Prod.fst h
    · exact absurd (congrArg Prod.snd h).symm ane
  obtain ⟨e, he⟩ := build L cL trivL
  have cz : center (C 2) = ⊤ := CommGroup.center_eq_top
  refine ⟨memL, ⟨e, he, neL⟩, ?_, ?_, cz, by rw [cz, Subgroup.card_top, c2], ?_, ?_, ?_⟩
  · apply build
    · exact (Nat.card_congr (((Subgroup.prodEquiv _ _).toEquiv.trans
        (Equiv.uniqueProd _ _)).trans Subgroup.topEquiv.toEquiv)).trans c2
    · intro x hx
      exact hx.1
  · intro G H _ _ M e he
    exact factor_form G H M e he
  · intro f
    rcases two (f a : C 2) with h | h
    · left
      refine MonoidHom.ext fun x => ?_
      rcases two x with rfl | rfl
      · simp
      · simpa using h
    · right
      intro x
      rcases two x with rfl | rfl
      · simp
      · exact h
  · refine ⟨(MonoidHom.id (C 2)).codRestrict (center (C 2)) (fun x => by rw [cz]; trivial), ?_⟩
    intro h
    rfl
  · intro h
    exact neL (h L e he)

/-! ### Generalised dihedral groups -/

open Arche.Lessons.Products.SemidirectFamilies
open Arche.Lessons.GroupProofs.ProductsSemidirect2.GeneralisedDihedral

/-- `grp.products.false-generalised-dihedral-nonabelian.witness` -/
theorem genDihedral :
    Nonempty (FamilyDihedral (C 2) ≃* C 2 × C 2) ∧
    (∀ x y : FamilyDihedral (C 2 × C 2), x * y = y * x) ∧
    Nat.card (FamilyDihedral (C 2 × C 2)) = 8 ∧
    (∀ (A : Type) [CommGroup A],
      ((∀ a : A, a⁻¹ = a) ↔ ∀ a : A, a ^ 2 = 1) ∧
      ((∀ a : A, a ^ 2 = 1) → ∀ j a, familyInversionAction A j a = a) ∧
      (∀ a : A, a⁻¹ = a → out 1 * inA a * (out (1 : A))⁻¹ = inA a)) ∧
    ¬ (∀ (A : Type) [CommGroup A] [Nontrivial A],
      ¬ ∀ x y : FamilyDihedral A, x * y = y * x) := by
  have card : ∀ (A : Type) [CommGroup A], Nat.card (FamilyDihedral A) = Nat.card A * 2 := by
    intro A _
    rw [SemidirectProduct.card]; simp
  have ab2 : ∀ x y : FamilyDihedral (C 2), x * y = y * x :=
    (abelian_iff (A := C 2)).mpr (by decide)
  have sq : ∀ x : FamilyDihedral (C 2), x * x = 1 := by
    intro x
    rcases cases_mem x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have : ∀ a : C 2, a * a = 1 := by decide
      rw [inA_mul, this]; rfl
    · exact out_sq a
  refine ⟨klein_of _ (by rw [card]; simp) sq, (abelian_iff (A := C 2 × C 2)).mpr (by decide),
    by rw [card]; simp, ?_, ?_⟩
  · intro A _
    refine ⟨forall_congr' fun a => by rw [pow_two, inv_eq_iff_mul_eq_one], ?_, ?_⟩
    · intro h j a
      have ha : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← pow_two]; exact h a
      rcases Arche.Lessons.Products.SemidirectFamilies.familySignTwoElements j with hj | hj
      · rw [hj, map_one]; rfl
      · rw [hj, act_sign, ha]
    · intro a ha
      rw [out_conj, ha]
  · intro h
    have : Nontrivial (C 2) := ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩⟩
    exact h (C 2) ab2

/-! ### Goursat quotient -/

/-- `grp.products.false-goursat-quotient-is-a-common-quotient.witness` -/
theorem goursat :
    let c : Perm (Fin 3) := finRotate 3
    let g : C 3 := Multiplicative.ofAdd 1
    let L : Subgroup (Perm (Fin 3) × C 3) := zpowers (c, g)
    let A := L.map (MonoidHom.fst _ _)
    let A0 := (L.comap (MonoidHom.inl (Perm (Fin 3)) (C 3))).subgroupOf A
    (∀ p, p ∈ L ↔ p = 1 ∨ p = (c, g) ∨ p = (c ^ 2, g ^ 2)) ∧
    A = alternatingGroup (Fin 3) ∧
    L.comap (MonoidHom.inl (Perm (Fin 3)) (C 3)) = ⊥ ∧
    L.map (MonoidHom.snd _ _) = ⊤ ∧
    L.comap (MonoidHom.inr (Perm (Fin 3)) (C 3)) = ⊥ ∧
    (∃ θ : A ≃* C 3, ∀ p, p ∈ L ↔ ∃ x : A, p = ((x : Perm (Fin 3)), θ x)) ∧
    (∃ _ : A0.Normal, Nonempty (A ⧸ A0 ≃* C 3)) ∧
    (∀ (N : Subgroup (Perm (Fin 3))) [N.Normal],
      Nat.card (Perm (Fin 3) ⧸ N) = 1 ∨ Nat.card (Perm (Fin 3) ⧸ N) = 2 ∨
        Nat.card (Perm (Fin 3) ⧸ N) = 6) ∧
    (¬ ∃ (N : Subgroup (Perm (Fin 3))) (_ : N.Normal), Nonempty (Perm (Fin 3) ⧸ N ≃* C 3)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (M : Subgroup (G × H))
        [((M.comap (MonoidHom.inl G H)).subgroupOf (M.map (MonoidHom.fst G H))).Normal],
        (∃ (N : Subgroup G) (_ : N.Normal), Nonempty (G ⧸ N ≃* M.map (MonoidHom.fst G H) ⧸
          (M.comap (MonoidHom.inl G H)).subgroupOf (M.map (MonoidHom.fst G H)))) ∧
        (∃ (N : Subgroup H) (_ : N.Normal), Nonempty (H ⧸ N ≃* M.map (MonoidHom.fst G H) ⧸
          (M.comap (MonoidHom.inl G H)).subgroupOf (M.map (MonoidHom.fst G H))))) := by
  intro c g L A A0
  have op : orderOf (c, g) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have memL : ∀ p, p ∈ L ↔ p = 1 ∨ p = (c, g) ∨ p = (c ^ 2, g ^ 2) := by
    intro p
    constructor
    · rintro ⟨k, hk⟩
      change (c, g) ^ k = p at hk
      rw [← zpow_mod_orderOf, op] at hk
      have h1 := Int.emod_nonneg k (show (3:ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos k (show (0:ℤ) < 3 by omega)
      change (c, g) ^ (k % (3:ℤ)) = p at hk
      generalize k % (3:ℤ) = m at hk h1 h2
      have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; rw [← hk]; rfl
      · right; left; rw [← hk, zpow_one]
      · right; right; rw [← hk]; rfl
    · rintro (rfl | rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
      · exact pow_mem (mem_zpowers (c, g)) 2
  have inj : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q := by
    intro p hp q hq h
    have d1 : (1 : Perm (Fin 3)) ≠ c ∧ (1 : Perm (Fin 3)) ≠ c ^ 2 ∧ c ≠ c ^ 2 := by decide
    rcases (memL p).mp hp with rfl | rfl | rfl <;> rcases (memL q).mp hq with rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd h d1.1
      | exact absurd h.symm d1.1
      | exact absurd h d1.2.1
      | exact absurd h.symm d1.2.1
      | exact absurd h d1.2.2
      | exact absurd h.symm d1.2.2
  have injr : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p = q := by
    intro p hp q hq h
    have d1 : (1 : C 3) ≠ g ∧ (1 : C 3) ≠ g ^ 2 ∧ g ≠ g ^ 2 := by decide
    rcases (memL p).mp hp with rfl | rfl | rfl <;> rcases (memL q).mp hq with rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd h d1.1
      | exact absurd h.symm d1.1
      | exact absurd h d1.2.1
      | exact absurd h.symm d1.2.1
      | exact absurd h d1.2.2
      | exact absurd h.symm d1.2.2
  have k1 : L.comap (MonoidHom.inl (Perm (Fin 3)) (C 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Prod.fst (injr (x, 1) hx 1 (one_mem _) rfl)
  have k2 : L.comap (MonoidHom.inr (Perm (Fin 3)) (C 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Prod.snd (inj (1, x) hx 1 (one_mem _) rfl)
  have s2 : L.map (MonoidHom.snd _ _) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : ∀ x : C 3, x = 1 ∨ x = g ∨ x = g ^ 2 := by decide
    rcases this x with rfl | h | h
    · exact one_mem _
    · exact ⟨(c, g), mem_zpowers _, h.symm⟩
    · exact ⟨(c, g) ^ 2, pow_mem (mem_zpowers (c, g)) 2, h.symm⟩
  have ea : A = zpowers c := MonoidHom.map_zpowers _ _
  have oc : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have eA : A = alternatingGroup (Fin 3) := by
    rw [ea]
    apply Subgroup.eq_of_le_of_card_ge
    · rw [zpowers_le, Perm.mem_alternatingGroup]; decide
    · rw [Nat.card_zpowers, oc, Nat.card_eq_fintype_card]
      decide
  let π : L →* A := (MonoidHom.fst _ _).subgroupMap L
  have πb : Function.Bijective π := by
    refine ⟨?_, (MonoidHom.fst _ _).subgroupMap_surjective L⟩
    intro p q h
    exact Subtype.ext (inj p p.2 q q.2 (congrArg Subtype.val h))
  let σ : L →* C 3 := (MonoidHom.snd _ _).comp L.subtype
  have σb : Function.Bijective σ := by
    refine ⟨fun p q h => Subtype.ext (injr p p.2 q q.2 h), ?_⟩
    intro y
    have : y ∈ L.map (MonoidHom.snd _ _) := by rw [s2]; trivial
    obtain ⟨p, hp, h⟩ := this
    exact ⟨⟨p, hp⟩, h⟩
  let θ : A ≃* C 3 := (MulEquiv.ofBijective π πb).symm.trans (MulEquiv.ofBijective σ σb)
  have θπ : ∀ p : L, θ (π p) = (p : Perm (Fin 3) × C 3).2 := by
    intro p
    have : (MulEquiv.ofBijective π πb).symm (π p) = p :=
      (MulEquiv.ofBijective π πb).symm_apply_apply p
    change σ ((MulEquiv.ofBijective π πb).symm (π p)) = _
    rw [this]; rfl
  have graph : ∀ p, p ∈ L ↔ ∃ x : A, p = ((x : Perm (Fin 3)), θ x) := by
    intro p
    constructor
    · intro hp
      refine ⟨π ⟨p, hp⟩, ?_⟩
      rw [θπ]; rfl
    · rintro ⟨x, rfl⟩
      obtain ⟨q, rfl⟩ := πb.2 x
      rw [θπ]
      exact q.2
  have a0 : A0 = ⊥ := by
    change (L.comap (MonoidHom.inl _ _)).subgroupOf A = ⊥
    rw [k1, Subgroup.bot_subgroupOf]
  have n0 : A0.Normal := by rw [a0]; infer_instance
  have q0 : Nonempty (A ⧸ A0 ≃* C 3) :=
    ⟨((QuotientGroup.quotientMulEquivOfEq a0).trans QuotientGroup.quotientBot).trans θ⟩
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have quo : ∀ (N : Subgroup (Perm (Fin 3))) [N.Normal],
      Nat.card (Perm (Fin 3) ⧸ N) = 1 ∨ Nat.card (Perm (Fin 3) ⧸ N) = 2 ∨
        Nat.card (Perm (Fin 3) ⧸ N) = 6 := by
    intro N hN
    have h := N.card_eq_card_quotient_mul_card_subgroup
    rw [c3] at h
    have n2 : Nat.card N ≠ 2 := by
      intro h2
      obtain ⟨y, hy, uni⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h2
      have cen : ∀ t : Perm (Fin 3), t * y.val * t⁻¹ = y.val := by
        intro t
        have m := hN.conj_mem y.val y.2 t
        have := uni ⟨_, m⟩ (by
          intro h1
          have h1' : t * y.val * t⁻¹ = 1 := congrArg Subtype.val h1
          exact hy (Subtype.ext (conj_eq_one_iff.mp h1')))
        exact congrArg Subtype.val this
      have triv : ∀ z : Perm (Fin 3), (∀ t : Perm (Fin 3), t * z * t⁻¹ = z) → z = 1 := by decide
      exact hy (Subtype.ext (triv _ cen))
    have d : Nat.card N ∣ 6 := ⟨Nat.card (Perm (Fin 3) ⧸ N), by rw [mul_comm]; exact h⟩
    have le := Nat.le_of_dvd (by omega) d
    have n4 : Nat.card N ≠ 4 := by intro h4; rw [h4] at d; omega
    have n5 : Nat.card N ≠ 5 := by intro h5; rw [h5] at d; omega
    have n0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have : Nat.card N = 1 ∨ Nat.card N = 3 ∨ Nat.card N = 6 := by omega
    rcases this with h1 | h1 | h1 <;> rw [h1] at h <;> omega
  have noq : ¬ ∃ (N : Subgroup (Perm (Fin 3))) (_ : N.Normal),
      Nonempty (Perm (Fin 3) ⧸ N ≃* C 3) := by
    rintro ⟨N, hN, ⟨f⟩⟩
    have := quo N
    rw [Nat.card_congr f.toEquiv] at this
    simp at this
  refine ⟨memL, eA, k1, s2, k2, ⟨θ, graph⟩, ⟨n0, q0⟩, quo, noq, ?_⟩
  intro h
  obtain ⟨e⟩ := q0
  obtain ⟨⟨N, hN, ⟨f⟩⟩, _⟩ := @h (Perm (Fin 3)) (C 3) _ _ L n0
  exact noq ⟨N, hN, ⟨f.trans e⟩⟩

/-! ### Holomorphs -/

lemma mem_center_hol (G : Type*) [Group G] (z : HolomorphGroup G) :
    z ∈ center (HolomorphGroup G) ↔ z.right = 1 ∧ ∀ a : MulAut G, a z.left = z.left := by
  constructor
  · intro h
    rw [mem_center_iff] at h
    have fix : ∀ b : MulAut G, b z.left = z.left := by
      intro b
      have := congrArg SemidirectProduct.left (h (inr b))
      simpa [SemidirectProduct.mul_left] using this
    refine ⟨?_, fix⟩
    have cen : ∀ x : G, x * z.left = z.left * x := by
      intro x
      have := fix (MulAut.conj x)
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
      exact this
    ext x
    have := congrArg SemidirectProduct.left (h (inl x))
    simp only [SemidirectProduct.mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
      MonoidHom.id_apply] at this
    rw [cen] at this
    exact (mul_left_cancel this).symm
  · rintro ⟨h1, h2⟩
    rw [mem_center_iff]
    intro g
    have cen : ∀ x : G, x * z.left = z.left * x := by
      intro x
      have := h2 (MulAut.conj x)
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
      exact this
    ext : 1
    · simp only [SemidirectProduct.mul_left, h1, map_one, MulAut.one_apply, MonoidHom.id_apply]
      rw [h2, cen]
    · simp [h1]

lemma involution_center (G : Type*) [Group G] (h : ∃! z : G, orderOf z = 2) :
    center (HolomorphGroup G) ≠ ⊥ := by
  obtain ⟨z, hz, uni⟩ := h
  intro e
  have : (inl z : HolomorphGroup G) ∈ center (HolomorphGroup G) := by
    rw [mem_center_hol]
    refine ⟨right_inl _, fun a => ?_⟩
    rw [left_inl]
    exact uni _ ((MulEquiv.orderOf_eq a z).trans hz)
  rw [e, mem_bot] at this
  have z1 : z = 1 := inl_injective (this.trans (map_one _).symm)
  rw [z1, orderOf_one] at hz
  omega

lemma cyclic_unique (k : ℕ) (hk : k ≠ 0) : ∃! z : C (2 * k), orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have o : ∀ z : C (2 * k), orderOf z = 2 ↔ z ^ 2 = 1 ∧ z ≠ 1 := fun z => orderOf_eq_prime_iff
  have val : (k : ZMod (2 * k)).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨Multiplicative.ofAdd (k : ZMod (2 * k)), (o _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self]; rfl
  · intro h
    have h' : (k : ZMod (2 * k)) = 0 := h
    rw [h', ZMod.val_zero] at val
    exact hk val.symm
  · intro y hy
    obtain ⟨h2, h1⟩ := (o y).mp hy
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective y
    have h2' : (2 : ℕ) • x = 0 := h2
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2'
    have dv : k ∣ x.val := Nat.dvd_of_mul_dvd_mul_left two_pos h2'
    obtain ⟨m, hm⟩ := dv
    have lt := ZMod.val_lt x
    rw [hm] at lt
    have m2 : m < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2 k] at lt)
    have x0 : x ≠ 0 := fun h => h1 (by rw [h]; rfl)
    have m1 : m = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp m2 with h | h
      · have : m = 0 := by omega
        rw [this, mul_zero] at hm
        exact absurd ((ZMod.val_eq_zero x).mp hm) x0
      · exact h
    rw [m1, mul_one] at hm
    congr 1
    exact ZMod.val_injective _ (hm.trans val.symm)

lemma quaternion_unique (n : ℕ) [NeZero n] : ∃! z : QuaternionGroup n, orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o : ∀ z : QuaternionGroup n, orderOf z = 2 ↔ z ^ 2 = 1 ∧ z ≠ 1 :=
    fun z => orderOf_eq_prime_iff
  have n0 : n ≠ 0 := NeZero.ne n
  have val : (n : ZMod (2 * n)).val = n := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have nz : (n : ZMod (2 * n)) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at val
    exact n0 val.symm
  refine ⟨.a (n : ZMod (2 * n)), (o _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [pow_two, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]; rfl
  · intro h
    exact nz (QuaternionGroup.a.inj h)
  · intro y hy
    rcases y with i | i
    · obtain ⟨h2, h1⟩ := (o _).mp hy
      rw [pow_two, QuaternionGroup.a_mul_a] at h2
      have h2' : i + i = 0 := QuaternionGroup.a.inj h2
      rw [← two_mul, ← ZMod.natCast_zmod_val i, ← Nat.cast_ofNat (R := ZMod (2 * n)),
        ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2'
      have dv : n ∣ i.val := Nat.dvd_of_mul_dvd_mul_left two_pos h2'
      obtain ⟨m, hm⟩ := dv
      have lt := ZMod.val_lt i
      rw [hm] at lt
      have m2 : m < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2 n] at lt)
      have i0 : i ≠ 0 := fun h => h1 (by rw [h]; rfl)
      have m1 : m = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp m2 with h | h
        · have : m = 0 := by omega
          rw [this, mul_zero] at hm
          exact absurd ((ZMod.val_eq_zero i).mp hm) i0
        · exact h
      rw [m1, mul_one] at hm
      congr 1
      exact ZMod.val_injective _ (hm.trans val.symm)
    · rw [QuaternionGroup.orderOf_xa] at hy
      omega

instance : Subsingleton (MulAut (C 2)) := ⟨fun a b => by
  have two : ∀ x : C 2, x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have key : ∀ f : MulAut (C 2), f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
    intro f
    rcases two (f (Multiplicative.ofAdd 1)) with h | h
    · rw [← map_one f] at h
      exact absurd (f.injective h) (by decide)
    · exact h
  refine MulEquiv.ext fun x => ?_
  rcases two x with rfl | rfl
  · rw [map_one, map_one]
  · rw [key, key]⟩

def holTwo : HolomorphGroup (C 2) ≃* C 2 where
  toFun z := z.left
  invFun x := inl x
  left_inv z := SemidirectProduct.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' x y := by
    rw [SemidirectProduct.mul_left, Subsingleton.elim ((MonoidHom.id _) x.right) 1]
    rfl

lemma holFour : (∃ f : HolomorphGroup (C 4) ≃* DihedralGroup 4,
      f (inl (Multiplicative.ofAdd 1)) = r 1) ∧ Nat.card (HolomorphGroup (C 4)) = 8 := by
  have cA : Nat.card (MulAut (C 4)) = 2 := by
    rw [IsCyclic.card_mulAut]
    have : Nat.card (C 4) = 4 := by simp
    rw [this]; decide
  have c8 : Nat.card (HolomorphGroup (C 4)) = 8 := by
    rw [SemidirectProduct.card, cA]; simp
  refine ⟨?_, c8⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ρ : HolomorphGroup (C 4) := inl (Multiplicative.ofAdd 1)
  let σ : HolomorphGroup (C 4) := inr (MulEquiv.inv (C 4))
  have hr : orderOf ρ = 4 := by
    rw [orderOf_injective inl inl_injective]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hs : orderOf σ = 2 := by
    rw [orderOf_injective inr inr_injective]
    refine orderOf_eq_prime (MulEquiv.ext fun x => ?_) (fun h => ?_)
    · rw [pow_two]; exact inv_inv x
    · have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4))
      exact absurd this (by decide)
  have inv : σ * ρ * σ⁻¹ = ρ⁻¹ := by
    have h := SemidirectProduct.inl_aut (φ := MonoidHom.id (MulAut (C 4))) (MulEquiv.inv (C 4))
      (Multiplicative.ofAdd (1 : ZMod 4))
    rw [map_inv inr] at h
    change _ = (inl (Multiplicative.ofAdd (1 : ZMod 4)) : HolomorphGroup (C 4))⁻¹
    rw [← map_inv inl]
    exact h.symm
  obtain ⟨_, f, hf, _⟩ := Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.recognise
    (n := 4) (by omega) (by rw [c8]) hr hs inv
  exact ⟨f, hf⟩

/-- `grp.products.false-holomorph-centreless.witness` -/
theorem holCentre :
    Nonempty (HolomorphGroup (C 2) ≃* C 2) ∧ center (HolomorphGroup (C 2)) = ⊤ ∧
    Nonempty (HolomorphGroup (C 4) ≃* DihedralGroup 4) ∧
    center (HolomorphGroup (C 4)) = zpowers (inl (Multiplicative.ofAdd 2)) ∧
    Nat.card (center (HolomorphGroup (C 4))) = 2 ∧
    (∀ x : C 4, Arche.Lessons.Products.Holomorph.holAffineRepresentation (C 4)
      (inl (Multiplicative.ofAdd 2)) x = Multiplicative.ofAdd 2 * x) ∧
    (∀ (G : Type) [Group G] (z : HolomorphGroup G),
      z ∈ center (HolomorphGroup G) ↔ z.right = 1 ∧ ∀ a : MulAut G, a z.left = z.left) ∧
    (∀ (G : Type) [Group G], (∃! z : G, orderOf z = 2) → center (HolomorphGroup G) ≠ ⊥) ∧
    (∀ k : ℕ, k ≠ 0 → ∃! z : C (2 * k), orderOf z = 2) ∧
    (∀ n : ℕ, n ≠ 0 → ∃! z : QuaternionGroup n, orderOf z = 2) ∧
    (∀ n : ℕ, n ≠ 0 → (center (HolomorphGroup (C n)) = ⊥ ↔ Odd n)) ∧
    ¬ (∀ (G : Type) [Group G] [Nontrivial G], center (HolomorphGroup G) = ⊥) := by
  have top : center (HolomorphGroup (C 2)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_center_iff]
    intro y
    apply holTwo.injective
    rw [map_mul, map_mul, mul_comm]
  obtain ⟨⟨f, hf⟩, _⟩ := holFour
  have two : (inl (Multiplicative.ofAdd (2 : ZMod 4)) : HolomorphGroup (C 4)) =
      (inl (Multiplicative.ofAdd 1)) ^ 2 := by
    rw [← map_pow]; rfl
  have fz : f (inl (Multiplicative.ofAdd 2)) = r 2 := by
    rw [two, map_pow, hf, r_one_pow]; rfl
  have zD : center (DihedralGroup 4) = zpowers (r 2) :=
    center_eq_closure_of_even_ne_two (by decide) (by decide)
  have cen : center (HolomorphGroup (C 4)) = zpowers (inl (Multiplicative.ofAdd 2)) := by
    have : (zpowers (inl (Multiplicative.ofAdd 2) : HolomorphGroup (C 4))).map f.toMonoidHom =
        center (DihedralGroup 4) := by
      rw [MonoidHom.map_zpowers, zD]; exact congrArg zpowers fz
    ext x
    have key : f x ∈ center (DihedralGroup 4) ↔ x ∈ center (HolomorphGroup (C 4)) :=
      MulEquivClass.apply_mem_center_iff f
    rw [← key, ← this]
    exact Subgroup.mem_map_iff_mem (K := zpowers _) f.injective
  have cc : Nat.card (center (HolomorphGroup (C 4))) = 2 := by
    rw [cen, Nat.card_zpowers, orderOf_injective inl inl_injective]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have par : ∀ n : ℕ, n ≠ 0 → (center (HolomorphGroup (C n)) = ⊥ ↔ Odd n) := by
    intro n hn
    constructor
    · intro h
      rw [← Nat.not_even_iff_odd]
      intro ev
      obtain ⟨k, hk⟩ := ev
      obtain rfl : n = 2 * k := by omega
      exact involution_center _ (cyclic_unique k (by omega)) h
    · intro odd
      have : NeZero n := ⟨hn⟩
      rw [eq_bot_iff]
      intro z hz
      rw [mem_center_hol] at hz
      obtain ⟨h1, h2⟩ := hz
      have i : z.left⁻¹ = z.left := h2 (MulEquiv.inv (C n))
      have s : z.left ^ 2 = 1 := by
        rw [pow_two]; nth_rewrite 1 [← i]; exact inv_mul_cancel _
      have co : (Nat.card (C n)).Coprime 2 := by
        have : Nat.card (C n) = n := by simp
        rw [this]; exact Nat.coprime_two_right.mpr odd
      have l1 : z.left = 1 := (powCoprime co).injective (by simp [powCoprime, s])
      exact SemidirectProduct.ext l1 h1
  refine ⟨⟨holTwo⟩, top, ⟨f⟩, cen, cc, fun x => ?_, mem_center_hol,
    involution_center, cyclic_unique, fun n hn => ?_, par, ?_⟩
  · rw [Arche.Lessons.Products.Holomorph.holAffineApply]
    rfl
  · have : NeZero n := ⟨hn⟩
    exact quaternion_unique n
  · intro h
    have : Nontrivial (C 2) := ⟨⟨Multiplicative.ofAdd 1, 1, by decide⟩⟩
    have h2 := (par 2 (by omega)).mp (h (C 2))
    exact absurd h2 (by decide)

def pairHom (G H : Type*) [Group G] [Group H] :
    HolomorphGroup G × HolomorphGroup H →* HolomorphGroup (G × H) where
  toFun x := ⟨(x.1.left, x.2.left), MulEquiv.prodCongr x.1.right x.2.right⟩
  map_one' := SemidirectProduct.ext rfl (MulEquiv.ext fun _ => rfl)
  map_mul' _ _ := SemidirectProduct.ext rfl (MulEquiv.ext fun _ => rfl)

lemma pairHom_inj (G H : Type*) [Group G] [Group H] : Function.Injective (pairHom G H) := by
  intro x y h
  have l := congrArg SemidirectProduct.left h
  have rr := congrArg SemidirectProduct.right h
  change (x.1.left, x.2.left) = (y.1.left, y.2.left) at l
  change MulEquiv.prodCongr x.1.right x.2.right = MulEquiv.prodCongr y.1.right y.2.right at rr
  refine Prod.ext (SemidirectProduct.ext (congrArg Prod.fst l) (MulEquiv.ext fun g => ?_))
    (SemidirectProduct.ext (congrArg Prod.snd l) (MulEquiv.ext fun g => ?_))
  · exact congrArg Prod.fst (DFunLike.congr_fun rr (g, 1))
  · exact congrArg Prod.snd (DFunLike.congr_fun rr (1, g))

lemma holV : Nonempty (HolomorphGroup (C 2 × C 2) ≃* S4) ∧ Nat.card (MulAut (C 2 × C 2)) = 6 := by
  have kl : IsKleinFour (C 2 × C 2) := by
    refine ⟨by simp, ?_⟩
    have hd : Monoid.exponent (C 2 × C 2) ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · have : Subsingleton (C 2 × C 2) := Monoid.exp_eq_one_iff.mp h1
      exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ZMod 2), (1 : C 2)) 1) (by decide)
    · exact h1
  have e : MulAut (C 2 × C 2) ≃ {f : Perm (C 2 × C 2) // f 1 = 1} :=
    { toFun := fun a => ⟨a.toEquiv, map_one a⟩
      invFun := fun f => IsKleinFour.mulEquiv f.1 f.2
      left_inv := fun a => MulEquiv.ext fun _ => rfl
      right_inv := fun f => Subtype.ext (Equiv.ext fun _ => rfl) }
  have c6 : Nat.card (MulAut (C 2 × C 2)) = 6 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  refine ⟨?_, c6⟩
  have c24 : Nat.card (HolomorphGroup (C 2 × C 2)) = 24 := by
    rw [SemidirectProduct.card, c6]; simp
  have cp : Nat.card (Perm (C 2 × C 2)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have : Finite (HolomorphGroup (C 2 × C 2)) := Nat.finite_of_card_ne_zero (by omega)
  have b : Function.Bijective
      (Arche.Lessons.Products.Holomorph.holAffineRepresentation (C 2 × C 2)) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨Arche.Lessons.Products.Holomorph.holAffineRepresentationInjective _, by rw [c24, cp]⟩
  have eq : C 2 × C 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  exact ⟨(MulEquiv.ofBijective _ b).trans eq.permCongrHom⟩

/-- `grp.products.false-holomorph-of-product.witness` -/
theorem holProduct :
    Nat.card (HolomorphGroup (C 2) × HolomorphGroup (C 2)) = 4 ∧
    Nonempty (HolomorphGroup (C 2 × C 2) ≃* S4) ∧ Nat.card (HolomorphGroup (C 2 × C 2)) = 24 ∧
    (¬ Nonempty (HolomorphGroup (C 2 × C 2) ≃* HolomorphGroup (C 2) × HolomorphGroup (C 2))) ∧
    Nonempty (Perm (Fin 3) × C 2 ≃* DihedralGroup 6) ∧
    Nat.card (MulAut (Perm (Fin 3) × C 2)) = 12 ∧
    Nat.card (HolomorphGroup (Perm (Fin 3) × C 2)) = 144 ∧
    Nat.card (HolomorphGroup (Perm (Fin 3))) = 36 ∧ Nat.card (HolomorphGroup (C 2)) = 2 ∧
    Nat.card (HolomorphGroup (Perm (Fin 3)) × HolomorphGroup (C 2)) = 72 ∧
    (¬ Nonempty (HolomorphGroup (Perm (Fin 3) × C 2) ≃*
      HolomorphGroup (Perm (Fin 3)) × HolomorphGroup (C 2))) ∧
    (∀ (G H : Type) [Group G] [Group H], ∃ ι : HolomorphGroup G × HolomorphGroup H →*
      HolomorphGroup (G × H), Function.Injective ι ∧
      ∀ x, (ι x).left = (x.1.left, x.2.left) ∧
        (ι x).right = MulEquiv.prodCongr x.1.right x.2.right) ∧
    Nat.card (MulAut (C 2 × C 2)) = 6 ∧
    (∀ α β : MulAut (C 2), MulEquiv.prodCongr α β = MulEquiv.refl (C 2 × C 2)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], (Nat.card G).Coprime (Nat.card H) →
      (∀ σ : MulAut (G × H), ∃ (α : MulAut G) (β : MulAut H), σ = MulEquiv.prodCongr α β) ∧
      Nonempty (HolomorphGroup (G × H) ≃* HolomorphGroup G × HolomorphGroup H)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H],
      Nonempty (HolomorphGroup (G × H) ≃* HolomorphGroup G × HolomorphGroup H)) := by
  have h2 : Nat.card (HolomorphGroup (C 2)) = 2 := by
    rw [Nat.card_congr holTwo.toEquiv]; simp
  have a1 : Nat.card (HolomorphGroup (C 2) × HolomorphGroup (C 2)) = 4 := by
    rw [Nat.card_prod, h2]
  obtain ⟨⟨eV⟩, c6⟩ := holV
  have a2 : Nat.card (HolomorphGroup (C 2 × C 2)) = 24 := by
    rw [SemidirectProduct.card, c6]; simp
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have d3 : Nonempty (Perm (Fin 3) ≃* DihedralGroup 3) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨_, f, _⟩ := Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.recognise
      (G := Perm (Fin 3)) (n := 3) le_rfl (by rw [c3]) (ρ := finRotate 3) (σ := swap 0 1)
      (orderOf_eq_prime (by decide) (by decide)) (orderOf_eq_prime (by decide) (by decide))
      (by decide)
    exact ⟨f⟩
  obtain ⟨e3⟩ := d3
  obtain ⟨e6⟩ := odd_iso 3 (by decide)
  let w : Perm (Fin 3) × C 2 ≃* DihedralGroup 6 :=
    (MulEquiv.prodCongr e3 (MulEquiv.refl _)).trans e6.symm
  have m6 : Nat.card (MulAut (DihedralGroup 6)) = 12 := by
    rw [Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos.count (n := 6) (by omega)]
    decide
  have m3 : Nat.card (MulAut (Perm (Fin 3))) = 6 := by
    rw [Nat.card_congr (MulAut.congr e3).toEquiv,
      Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos.count (n := 3) le_rfl]
    decide
  have a3 : Nat.card (MulAut (Perm (Fin 3) × C 2)) = 12 := by
    rw [Nat.card_congr (MulAut.congr w).toEquiv, m6]
  have a4 : Nat.card (HolomorphGroup (Perm (Fin 3) × C 2)) = 144 := by
    rw [SemidirectProduct.card, a3, Nat.card_prod, c3]; simp
  have a5 : Nat.card (HolomorphGroup (Perm (Fin 3))) = 36 := by
    rw [SemidirectProduct.card, m3, c3]
  have a6 : Nat.card (HolomorphGroup (Perm (Fin 3)) × HolomorphGroup (C 2)) = 72 := by
    rw [Nat.card_prod, a5, h2]
  have nf : ¬ (∀ (G H : Type) [Group G] [Group H],
      Nonempty (HolomorphGroup (G × H) ≃* HolomorphGroup G × HolomorphGroup H)) := by
    intro h
    obtain ⟨f⟩ := h (C 2) (C 2)
    have := Nat.card_congr f.toEquiv
    omega
  refine ⟨a1, ⟨eV⟩, a2, ?_, ⟨w⟩, a3, a4, a5, h2, a6, ?_, ?_, c6, ?_, ?_, nf⟩
  · rintro ⟨f⟩
    have := Nat.card_congr f.toEquiv
    omega
  · rintro ⟨f⟩
    have := Nat.card_congr f.toEquiv
    omega
  · intro G H _ _
    exact ⟨pairHom G H, pairHom_inj G H, fun _ => ⟨rfl, rfl⟩⟩
  · intro α β
    rw [Subsingleton.elim α (MulEquiv.refl _), Subsingleton.elim β (MulEquiv.refl _)]
    rfl
  · intro G H _ _ _ _ co
    obtain ⟨_, _, split, _⟩ :=
      Arche.Lessons.GroupProofs.ProductsDirect1.CoprimeProduct.coprime_product (G := G) (H := H) co
    have s : ∀ σ : MulAut (G × H), ∃ (α : MulAut G) (β : MulAut H),
        σ = MulEquiv.prodCongr α β := by
      intro σ
      obtain ⟨α, β, h⟩ := split σ
      exact ⟨α, β, MulEquiv.ext fun x => h x.1 x.2⟩
    refine ⟨s, ⟨(MulEquiv.ofBijective (pairHom G H) ⟨pairHom_inj G H, ?_⟩).symm⟩⟩
    intro z
    obtain ⟨α, β, h⟩ := s z.right
    exact ⟨(⟨z.left.1, α⟩, ⟨z.left.2, β⟩), SemidirectProduct.ext rfl h.symm⟩

/-! ### Maps out of a product -/

/-- `grp.products.false-homs-out-are-pairs.witness`. Points 1, 2, 3 are `0, 1, 2`. -/
theorem homsOut :
    let u : C 2 := Multiplicative.ofAdd 1
    let x : Perm (Fin 3) := swap 0 1
    let y : Perm (Fin 3) := swap 0 2
    ∃ α β : C 2 →* Perm (Fin 3), α u = x ∧ β u = y ∧
      x * y ≠ y * x ∧ x * y = finRotate 3 * finRotate 3 ∧ y * x = finRotate 3 ∧
      orderOf (x * y) = 3 ∧ orderOf ((u, u) : C 2 × C 2) = 2 ∧
      (¬ ∃ φ : C 2 × C 2 →* Perm (Fin 3), (∀ g, φ (g, 1) = α g) ∧ ∀ h, φ (1, h) = β h) ∧
      ¬ (∀ (G H K : Type) [Group G] [Group H] [Group K] (a : G →* K) (b : H →* K),
        ∃ φ : G × H →* K, (∀ g, φ (g, 1) = a g) ∧ ∀ h, φ (1, h) = b h) := by
  intro u x y
  have two : ∀ z : C 2, z = 1 ∨ z = u := by decide
  have mk : ∀ t : Perm (Fin 3), t * t = 1 → ∃ f : C 2 →* Perm (Fin 3), f u = t := by
    intro t ht
    have un : u ≠ 1 := by decide
    have uu : u * u = 1 := by decide
    refine ⟨MonoidHom.mk' (fun z => if z = 1 then 1 else t) ?_, by
      change (if u = 1 then 1 else t) = t
      rw [if_neg un]⟩
    intro a b
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> simp [un, uu, ht]
  obtain ⟨α, hα⟩ := mk x (swap_mul_self _ _)
  obtain ⟨β, hβ⟩ := mk y (swap_mul_self _ _)
  have o3 : orderOf (x * y) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf ((u, u) : C 2 × C 2) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have no : ¬ ∃ φ : C 2 × C 2 →* Perm (Fin 3), (∀ g, φ (g, 1) = α g) ∧ ∀ h, φ (1, h) = β h := by
    rintro ⟨φ, h1, h2⟩
    have e : φ (u, u) = x * y := by
      rw [show ((u, u) : C 2 × C 2) = (u, 1) * (1, u) by simp, map_mul, h1, h2, hα, hβ]
    have := orderOf_map_dvd φ (u, u)
    rw [e, o3, o2] at this
    omega
  refine ⟨α, β, hα, hβ, by decide, by decide, by decide, o3, o2, no, ?_⟩
  intro h
  exact no (h (C 2) (C 2) (Perm (Fin 3)) α β)

/-! ### Q_8 with an inner action -/

abbrev Q8 := QuaternionGroup 2

lemma c2two : ∀ z : C 2, z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
lemma c2ne : (Multiplicative.ofAdd (1 : ZMod 2) : C 2) ≠ 1 := by decide
lemma c2mul : (Multiplicative.ofAdd (1 : ZMod 2) : C 2) * Multiplicative.ofAdd 1 = 1 := by decide
lemma q8c2count : Fintype.card {x : Q8 × C 2 // x ^ 2 = 1 ∧ x ≠ 1} = 3 := by decide

lemma inner_trivial_center (N H : Type*) [Group N] [Group H] (φ : H →* MulAut N)
    (hz : center N = ⊥) (inner : ∀ h, ∃ n : N, φ h = MulAut.conj n) :
    Nonempty (N ⋊[φ] H ≃* N × H) := by
  choose t ht using inner
  have cinj : Function.Injective (MulAut.conj : N →* MulAut N) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have : a ∈ center N := by
      rw [mem_center_iff]
      intro g
      have := DFunLike.congr_fun ha g
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    rwa [hz, mem_bot] at this
  have tmul : ∀ a b, t (a * b) = t a * t b := fun a b =>
    cinj (by rw [map_mul, ← ht, ← ht, ← ht, map_mul])
  refine ⟨MulEquiv.symm
    { toFun := fun p => ⟨p.1 * (t p.2)⁻¹, p.2⟩
      invFun := fun z => (z.left * t z.right, z.right)
      left_inv := fun p => by simp
      right_inv := fun z => by ext <;> simp
      map_mul' := fun p q => ?_ }⟩
  ext : 1
  · change p.1 * q.1 * (t (p.2 * q.2))⁻¹ = p.1 * (t p.2)⁻¹ * φ p.2 (q.1 * (t q.2)⁻¹)
    rw [ht, MulAut.conj_apply, tmul]
    group
  · rfl

/-- `grp.products.false-inner-action-gives-direct-product.witness`. Here `i = a 1`, `-1 = a 2`,
`-i = a 3`, `j = xa 0`, `k = xa 1` up to sign. -/
theorem innerAction :
    let i : Q8 := .a 1
    let u : C 2 := Multiplicative.ofAdd 1
    ∃ φ : C 2 →* MulAut Q8, φ u = MulAut.conj i ∧ (∀ h, ∃ n : Q8, φ h = MulAut.conj n) ∧
      MulAut.conj i * MulAut.conj i = 1 ∧ (QuaternionGroup.a 2 : Q8) ∈ center Q8 ∧
      (∀ q : Q8, (⟨q, u⟩ : Q8 ⋊[φ] C 2) ^ 2 = ⟨q * (i * q * i⁻¹), 1⟩) ∧
      (∀ q : Q8, i * q * i⁻¹ = q⁻¹ ↔ q ≠ .a 1 ∧ q ≠ .a 3) ∧
      Nat.card {x : Q8 ⋊[φ] C 2 // orderOf x = 2 ∧ x.right ≠ 1} = 6 ∧
      (∀ x : Q8 ⋊[φ] C 2, x.right = 1 → (orderOf x = 2 ↔ x = inl (.a 2))) ∧
      Nat.card {x : Q8 ⋊[φ] C 2 // orderOf x = 2} = 7 ∧
      Nat.card {x : Q8 × C 2 // orderOf x = 2} = 3 ∧
      (¬ Nonempty (Q8 ⋊[φ] C 2 ≃* Q8 × C 2)) ∧
      (∀ n : Q8, MulAut.conj n = MulAut.conj i ↔ n = .a 1 ∨ n = .a 3) ∧
      orderOf i = 4 ∧ orderOf (.a 3 : Q8) = 4 ∧
      (¬ ∃ t : C 2 →* Q8, MulAut.conj (t u) = MulAut.conj i) ∧
      (let w : Q8 ⋊[φ] C 2 := ⟨i⁻¹, u⟩
       (∀ q : Q8, w * inl q = inl q * w) ∧ w ^ 2 = inl (.a 2) ∧ orderOf w = 4 ∧
       (∀ x : Q8 ⋊[φ] C 2, x ∈ zpowers w ∧ x ∈ (inl : Q8 →* Q8 ⋊[φ] C 2).range ↔
          x = 1 ∨ x = inl (.a 2)) ∧
       (¬ (inl : Q8 →* Q8 ⋊[φ] C 2).range.IsComplement' (zpowers w)) ∧
       (inl : Q8 →* Q8 ⋊[φ] C 2).range ⊔ zpowers w = ⊤) ∧
      (∀ (N H : Type) [Group N] [Group H] (ψ : H →* MulAut N), center N = ⊥ →
        (∀ h, ∃ n : N, ψ h = MulAut.conj n) → Nonempty (N ⋊[ψ] H ≃* N × H)) ∧
      ¬ (∀ (N H : Type) [Group N] [Group H] (ψ : H →* MulAut N),
        (∀ h, ∃ n : N, ψ h = MulAut.conj n) → Nonempty (N ⋊[ψ] H ≃* N × H)) := by
  intro i u
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have two : ∀ z : C 2, z = 1 ∨ z = u := c2two
  have un : u ≠ 1 := c2ne
  have uu : u * u = 1 := c2mul
  have sq : MulAut.conj i * MulAut.conj i = 1 := by
    refine MulEquiv.ext fun q => ?_
    revert q
    decide
  let φ : C 2 →* MulAut Q8 := MonoidHom.mk' (fun z => if z = 1 then 1 else MulAut.conj i) (by
    intro a b
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> simp [un, uu, sq])
  have φu : φ u = MulAut.conj i := by
    change (if u = 1 then 1 else MulAut.conj i) = _
    rw [if_neg un]
  have φ1 : φ 1 = 1 := map_one φ
  have inner : ∀ h, ∃ n : Q8, φ h = MulAut.conj n := by
    intro h
    rcases two h with rfl | rfl
    · exact ⟨1, by rw [φ1, map_one]⟩
    · exact ⟨i, φu⟩
  have sqf : ∀ q : Q8, (⟨q, u⟩ : Q8 ⋊[φ] C 2) ^ 2 = ⟨q * (i * q * i⁻¹), 1⟩ := by
    intro q
    rw [pow_two]
    ext : 1
    · rw [SemidirectProduct.mul_left, φu]; rfl
    · exact uu
  have cond : ∀ q : Q8, i * q * i⁻¹ = q⁻¹ ↔ q ≠ .a 1 ∧ q ≠ .a 3 := by decide
  have ord : ∀ {G : Type} [Group G] (x : G), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
    fun x => orderOf_eq_prime_iff
  have out : ∀ q : Q8, orderOf (⟨q, u⟩ : Q8 ⋊[φ] C 2) = 2 ↔ q * (i * q * i⁻¹) = 1 := by
    intro q
    rw [ord, sqf]
    constructor
    · intro h
      exact congrArg SemidirectProduct.left h.1
    · intro h
      exact ⟨SemidirectProduct.ext h rfl, fun e => un (congrArg SemidirectProduct.right e)⟩
  have inside : ∀ x : Q8 ⋊[φ] C 2, x.right = 1 → (orderOf x = 2 ↔ x = inl (.a 2)) := by
    intro x hx
    have e : x = inl x.left := SemidirectProduct.ext rfl hx
    rw [e, orderOf_injective inl inl_injective, ord, inl_inj]
    have : ∀ q : Q8, q ^ 2 = 1 ∧ q ≠ 1 ↔ q = .a 2 := by decide
    exact this _
  have c6 : Nat.card {x : Q8 ⋊[φ] C 2 // orderOf x = 2 ∧ x.right ≠ 1} = 6 := by
    have e : {x : Q8 ⋊[φ] C 2 // orderOf x = 2 ∧ x.right ≠ 1} ≃
        {q : Q8 // q * (i * q * i⁻¹) = 1} :=
      { toFun := fun x => ⟨x.1.left, by
          have h : x.1 = ⟨x.1.left, u⟩ :=
            SemidirectProduct.ext rfl ((two x.1.right).resolve_left x.2.2)
          exact (out _).mp (h ▸ x.2.1)⟩
        invFun := fun q => ⟨⟨q.1, u⟩, (out _).mpr q.2, un⟩
        left_inv := fun x => Subtype.ext
          (SemidirectProduct.ext rfl ((two x.1.right).resolve_left x.2.2).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have c7 : Nat.card {x : Q8 ⋊[φ] C 2 // orderOf x = 2} = 7 := by
    have : Finite (Q8 ⋊[φ] C 2) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    have : Fintype {x : Q8 ⋊[φ] C 2 // orderOf x = 2} := Fintype.ofFinite _
    classical
    have split := Nat.card_congr (Equiv.sumCompl
      (fun x : {x : Q8 ⋊[φ] C 2 // orderOf x = 2} => x.1.right ≠ 1))
    rw [Nat.card_sum] at split
    have a : Nat.card {x : {x : Q8 ⋊[φ] C 2 // orderOf x = 2} // x.1.right ≠ 1} = 6 := by
      rw [← c6]
      exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun x : Q8 ⋊[φ] C 2 => orderOf x = 2) (fun x => x.right ≠ 1))
    have b : Nat.card {x : {x : Q8 ⋊[φ] C 2 // orderOf x = 2} // ¬ x.1.right ≠ 1} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      have m : orderOf (inl (.a 2) : Q8 ⋊[φ] C 2) = 2 := (inside _ (right_inl _)).mpr rfl
      refine ⟨⟨⟨inl (.a 2), m⟩, not_not.mpr (right_inl _)⟩, fun y => ?_⟩
      exact Subtype.ext (Subtype.ext ((inside _ (not_not.mp y.2)).mp y.1.2))
    omega
  have c3 : Nat.card {x : Q8 × C 2 // orderOf x = 2} = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : Q8 × C 2 => ord x),
      Nat.card_eq_fintype_card]
    exact q8c2count
  have noiso : ¬ Nonempty (Q8 ⋊[φ] C 2 ≃* Q8 × C 2) := by
    rintro ⟨f⟩
    have : Nat.card {x : Q8 ⋊[φ] C 2 // orderOf x = 2} =
        Nat.card {x : Q8 × C 2 // orderOf x = 2} :=
      Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun x => by
        change _ ↔ orderOf (f x) = 2
        rw [MulEquiv.orderOf_eq])
    omega
  have cj : ∀ n : Q8, MulAut.conj n = MulAut.conj i ↔ n = .a 1 ∨ n = .a 3 := by
    intro n
    have key : ∀ n : Q8, (∀ q, n * q * n⁻¹ = i * q * i⁻¹) ↔ n = .a 1 ∨ n = .a 3 := by decide
    rw [← key]
    exact ⟨fun h q => DFunLike.congr_fun h q, fun h => MulEquiv.ext h⟩
  have o4 : orderOf i = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have o4' : orderOf (.a 3 : Q8) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have not : ¬ ∃ t : C 2 →* Q8, MulAut.conj (t u) = MulAut.conj i := by
    rintro ⟨t, ht⟩
    have h2 : (t u) ^ 2 = 1 := by rw [← map_pow, pow_two, uu, map_one]
    rcases (cj _).mp ht with h | h <;> rw [h] at h2 <;> revert h2 <;> decide
  refine ⟨φ, φu, inner, sq, ?_, sqf, cond, c6, inside, c7, c3, noiso, cj, o4, o4', not, ?_,
    fun N H _ _ ψ => inner_trivial_center N H ψ, fun h => noiso (h Q8 (C 2) φ inner)⟩
  · rw [mem_center_iff]; decide
  intro w
  have com : ∀ q : Q8, w * inl q = inl q * w := by
    intro q
    ext : 1
    · change i⁻¹ * φ u q = q * φ 1 i⁻¹
      rw [φu, φ1, MulAut.conj_apply, MulAut.one_apply]
      group
    · change u * 1 = 1 * u
      rw [mul_one, one_mul]
  have w2 : w ^ 2 = inl (.a 2) := by
    rw [sqf]
    have : i⁻¹ * (i * i⁻¹ * i⁻¹) = .a 2 := by decide
    rw [this]; rfl
  have a2 : (.a 2 : Q8) ^ 2 = 1 := by decide
  have ow : orderOf w = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, w2]
      intro h
      have h' : (.a 2 : Q8) = 1 := inl_injective (h.trans (map_one _).symm)
      exact absurd h' (by decide)
    · change w ^ (2 * 2) = 1
      rw [pow_mul, w2, ← map_pow, a2, map_one]
  have meet : ∀ x : Q8 ⋊[φ] C 2, x ∈ zpowers w ∧ x ∈ (inl : Q8 →* Q8 ⋊[φ] C 2).range ↔
      x = 1 ∨ x = inl (.a 2) := by
    intro x
    constructor
    · rintro ⟨⟨k, hk⟩, ⟨q, hq⟩⟩
      change w ^ k = x at hk
      have xr : x.right = 1 := by rw [← hq]; exact right_inl _
      obtain ⟨m, hm⟩ := Int.even_or_odd' k
      rcases hm with rfl | rfl
      · rw [zpow_mul, show w ^ (2 : ℤ) = inl (.a 2) from w2, ← map_zpow] at hk
        have o2 : orderOf (.a 2 : Q8) = 2 := orderOf_eq_prime a2 (by decide)
        rw [← zpow_mod_orderOf, o2] at hk
        rcases Int.emod_two_eq_zero_or_one m with h | h <;> simp [h] at hk
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
      · exfalso
        rw [zpow_add, zpow_mul, show w ^ (2 : ℤ) = inl (.a 2) from w2, zpow_one, ← map_zpow] at hk
        have := congrArg SemidirectProduct.right hk
        rw [SemidirectProduct.mul_right, right_inl, one_mul, xr] at this
        exact un this
    · rintro (rfl | rfl)
      · exact ⟨one_mem _, one_mem _⟩
      · exact ⟨w2 ▸ pow_mem (mem_zpowers w) 2, ⟨_, rfl⟩⟩
  refine ⟨com, w2, ow, meet, ?_, ?_⟩
  · intro h
    have d := h.disjoint
    rw [Subgroup.disjoint_def] at d
    have m := (meet (inl (.a 2))).mpr (Or.inr rfl)
    have := d m.2 m.1
    have h' : (.a 2 : Q8) = 1 := inl_injective (this.trans (map_one _).symm)
    exact absurd h' (by decide)
  · rw [eq_top_iff]
    intro x _
    have nle : (inl : Q8 →* Q8 ⋊[φ] C 2).range ≤ inl.range ⊔ zpowers w := le_sup_left
    rcases two x.right with h | h
    · exact nle ⟨x.left, SemidirectProduct.ext rfl h.symm⟩
    · have : x = inl (x.left * i) * w := by
        ext : 1
        · change x.left = x.left * i * φ 1 i⁻¹
          rw [φ1, MulAut.one_apply, mul_inv_cancel_right]
        · change x.right = 1 * u
          rw [one_mul, h]
      rw [this]
      exact mul_mem (nle ⟨_, rfl⟩) (le_sup_right (a := (inl : Q8 →* Q8 ⋊[φ] C 2).range)
        (mem_zpowers w))

/-! ### Q_8 is not D_4 -/

/-- `grp.products.false-inverting-element-gives-dihedral.witness`. Here `i = a 1`, `j = xa 0`. -/
theorem inverting :
    let i : Q8 := .a 1
    let j : Q8 := .xa 0
    Nat.card Q8 = 2 * 4 ∧ orderOf i = 4 ∧ j ∉ zpowers i ∧ j * i * j⁻¹ = i⁻¹ ∧
    Nat.card {x : Q8 // orderOf x = 2} = 1 ∧ Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 ∧
    (¬ Nonempty (Q8 ≃* DihedralGroup 4)) ∧
    j ^ 2 = .a 2 ∧ (.a 2 : Q8) ≠ 1 ∧ orderOf j = 4 ∧
    (¬ ∃ β : C 2 →* Q8, β (Multiplicative.ofAdd 1) = j) ∧
    (∀ (G : Type) [Group G] (n : ℕ) (a b : G), n ≠ 0 → Nat.card G = 2 * n → orderOf a = n →
      b ^ 2 ∈ zpowers a) ∧
    (∀ (G : Type) [Group G] (n : ℕ) (a b : G), 3 ≤ n → Nat.card G = 2 * n → orderOf a = n →
      b ∉ zpowers a → orderOf b = 2 → b * a * b⁻¹ = a⁻¹ → Nonempty (G ≃* DihedralGroup n)) ∧
    ¬ (∀ (G : Type) [Group G] (n : ℕ) (a b : G), 3 ≤ n → Nat.card G = 2 * n → orderOf a = n →
      b ∉ zpowers a → b * a * b⁻¹ = a⁻¹ → Nonempty (G ≃* DihedralGroup n)) := by
  intro i j
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c8 : Nat.card Q8 = 2 * 4 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have oi : orderOf i = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have nj : j ∉ zpowers i := by
    rintro ⟨k, hk⟩
    change i ^ k = j at hk
    have h : Commute j i := hk ▸ (Commute.refl i).zpow_left k
    have ne : ¬ j * i = i * j := by
      change ¬ (QuaternionGroup.xa 0 : Q8) * .a 1 = .a 1 * .xa 0
      decide
    exact ne h.eq
  have conj : j * i * j⁻¹ = i⁻¹ := by decide
  have ord : ∀ {G : Type} [Group G] (x : G), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
    fun x => orderOf_eq_prime_iff
  have n1 : Nat.card {x : Q8 // orderOf x = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : Q8 => ord x), Nat.card_eq_fintype_card]
    decide
  have n5 : Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : DihedralGroup 4 => ord x),
      Nat.card_eq_fintype_card]
    decide
  have noiso : ¬ Nonempty (Q8 ≃* DihedralGroup 4) := by
    rintro ⟨f⟩
    have : Nat.card {x : Q8 // orderOf x = 2} = Nat.card {x : DihedralGroup 4 // orderOf x = 2} :=
      Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun x => by
        change _ ↔ orderOf (f x) = 2
        rw [MulEquiv.orderOf_eq])
    omega
  have j2 : j ^ 2 = .a 2 := by decide
  have oj : orderOf j = 4 := QuaternionGroup.orderOf_xa _
  refine ⟨c8, oi, nj, conj, n1, n5, noiso, j2, by decide, oj, ?_, ?_, ?_, ?_⟩
  · rintro ⟨β, hβ⟩
    have h2 : j ^ 2 = 1 := by
      rw [← hβ, ← map_pow, pow_two, c2mul, map_one]
    rw [j2] at h2
    exact absurd h2 (by decide)
  · intro G _ n a b hn card ha
    have : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [Nat.card_zpowers, ha, card, mul_comm 2] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Subgroup.sq_mem_of_index_two this b
  · intro G _ n a b hn card ha _ hb inv
    obtain ⟨_, f, _⟩ := Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral.recognise
      hn card ha hb inv
    exact ⟨f⟩
  · intro h
    exact noiso (h Q8 4 i j (by omega) c8 oi nj conj)

end Arche.Lessons.Sol.L4.B42
