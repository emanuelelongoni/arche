import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup
import Arche.Lessons.GroupProofs.ProductsDirect1.Factorwise
import Mathlib

/-!
Certificates for witnesses of false claims on homomorphisms and automorphisms.
-/

namespace Arche.Lessons.Sol.L2.B40

open Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup

/-- The four-group. -/
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

instance : IsKleinFour V where
  card_four := by
    rw [Nat.card_eq_fintype_card]; rfl
  exponent_two := by
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    refine orderOf_eq_prime ?_ hg
    revert g; decide

theorem klein (G : Type) [Group G] [IsKleinFour G] : Nonempty (G ≃* V) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four]; omega)
  obtain ⟨e⟩ : Nonempty (G ≃ V) :=
    Finite.card_eq.1 (by rw [IsKleinFour.card_four, IsKleinFour.card_four])
  exact ⟨IsKleinFour.mulEquiv (e.trans (Equiv.swap (e 1) 1)) (by simp)⟩

def a : V := Multiplicative.ofAdd (1, 0)
def b : V := Multiplicative.ofAdd (0, 1)
def c : V := Multiplicative.ofAdd (1, 1)

/-- swaps `a, b`, fixes `c` -/
def swapAB : MulAut V where
  toFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
  invFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- swaps `a, c`, fixes `b` -/
def swapAC : MulAut V where
  toFun x := Multiplicative.ofAdd (x.toAdd.1, x.toAdd.1 + x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.toAdd.1, x.toAdd.1 + x.toAdd.2)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

theorem card_aut_V : Nat.card (MulAut V) = 6 := (aut_V₄_by_the_table (V := V)).2.2.2.2.2.1

/-- On the four-group the power maps are the identity and the trivial map. -/
theorem V_zpow (k : ℤ) (x : V) : (Odd k → x ^ k = x) ∧ (Even k → x ^ k = 1) := by
  have h2 : x ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat]; revert x; decide
  constructor
  · rintro ⟨m, rfl⟩
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro ⟨m, rfl⟩
    rw [← two_mul, zpow_mul, h2, one_zpow]

theorem V_power_aut (f : MulAut V) : (∃ k : ℤ, ∀ x, f x = x ^ k) ↔ f = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Int.even_or_odd k with he | ho
    · have : f a = f 1 := by rw [map_one, hk, (V_zpow k a).2 he]
      exact absurd (f.injective this) (by decide)
    · exact MulEquiv.ext fun x => by rw [hk, (V_zpow k x).1 ho]; rfl
  · rintro rfl
    exact ⟨1, fun x => by simp⟩

/-- `grp.homs.false-aut-of-abelian-is-abelian.witness` -/
theorem aut_of_abelian_not_abelian :
    swapAB a = b ∧ swapAB b = a ∧ swapAB c = c ∧
    swapAC a = c ∧ swapAC c = a ∧ swapAC b = b ∧
    (swapAB * swapAC) a = c ∧ (swapAC * swapAB) a = b ∧
    swapAB * swapAC ≠ swapAC * swapAB ∧
    Nonempty (MulAut V ≃* Equiv.Perm (Fin 3)) ∧
    ¬ IsCyclic V ∧
    (∀ k : ℤ, ∀ x : V, (Odd k → x ^ k = x) ∧ (Even k → x ^ k = 1)) ∧
    (∀ f : MulAut V, (∃ k : ℤ, ∀ x, f x = x ^ k) ↔ f = 1) ∧
    Nat.card (MulAut V) = 6 ∧
    ¬ ∀ (G : Type) [CommGroup G], ∀ f g : MulAut G, f * g = g * f := by
  have h1 : (swapAB * swapAC) a = c := by decide
  have h2 : (swapAC * swapAB) a = b := by decide
  have hne : swapAB * swapAC ≠ swapAC * swapAB := by
    intro h
    rw [h, h2] at h1
    exact absurd h1 (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, h1, h2, hne,
    (aut_V₄_by_the_table (V := V)).2.2.2.1, IsKleinFour.not_isCyclic, V_zpow, V_power_aut,
    card_aut_V, ?_⟩
  intro h
  exact hne (h V swapAB swapAC)

/-- `grp.homs.false-aut-of-abelian-is-units.witness` -/
theorem aut_of_abelian_not_units :
    Nat.card (MulAut V) = 6 ∧ Nat.card V = 4 ∧ Nat.card (ZMod 4)ˣ = 2 ∧
    (∀ k : ℤ, ∀ x : V, (Odd k → x ^ k = x) ∧ (Even k → x ^ k = 1)) ∧
    ¬ IsCyclic V ∧
    (∀ p q : V, p ≠ 1 → q ≠ 1 → p ≠ q → ∃! f : MulAut V, f a = p ∧ f b = q) ∧
    (∀ f : MulAut V, f a ≠ 1 ∧ f b ≠ 1 ∧ f a ≠ f b) ∧
    Nat.card {pq : V × V // pq.1 ≠ 1 ∧ pq.2 ≠ 1 ∧ pq.1 ≠ pq.2} = 6 ∧
    (∀ f : MulAut V, (∃ k : ℤ, f a = a ^ k ∧ f b = b ^ k) → f = 1) ∧
    ¬ ∀ (G : Type) [CommGroup G] [Finite G], Nonempty (MulAut G ≃* (ZMod (Nat.card G))ˣ) := by
  have hV : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have hU : Nat.card (ZMod 4)ˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have gen : ∀ f g : MulAut V, f a = g a → f b = g b → f = g := by
    intro f g ha hb
    refine MulEquiv.ext fun x => ?_
    have : x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by revert x; decide
    rcases this with rfl | rfl | rfl | rfl
    · simp
    · exact ha
    · exact hb
    · rw [map_mul, map_mul, ha, hb]
  refine ⟨card_aut_V, hV, hU, V_zpow, IsKleinFour.not_isCyclic, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq hpq
    have key : ∀ p q : V, p ≠ 1 → q ≠ 1 → p ≠ q →
        let F : V → V := fun x => p ^ x.toAdd.1.val * q ^ x.toAdd.2.val
        Function.Bijective F ∧ (∀ x y, F (x * y) = F x * F y) ∧ F a = p ∧ F b = q := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    obtain ⟨hbij, hmul, ha, hb⟩ := key p q hp hq hpq
    let f : MulAut V := MulEquiv.mk' (Equiv.ofBijective _ hbij) hmul
    refine ⟨f, ⟨ha, hb⟩, fun g hg => gen g f ?_ ?_⟩
    · rw [hg.1]; exact ha.symm
    · rw [hg.2]; exact hb.symm
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · exact (map_ne_one_iff f f.injective).2 (by decide)
    · exact (map_ne_one_iff f f.injective).2 (by decide)
    · exact fun h => absurd (f.injective h) (by decide)
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro f ⟨k, ha, hb⟩
    rcases Int.even_or_odd k with he | ho
    · rw [(V_zpow k a).2 he] at ha
      exact absurd (f.injective (ha.trans (map_one f).symm)) (by decide)
    · rw [(V_zpow k a).1 ho] at ha
      rw [(V_zpow k b).1 ho] at hb
      exact gen f 1 ha hb
  · intro h
    obtain ⟨e⟩ := h V
    have := Nat.card_congr e.toEquiv
    rw [card_aut_V, hV, hU] at this
    omega

/-- `Aut (C_n)` is the group of units modulo `n` (`n = 0` is the infinite cyclic group). -/
noncomputable def autZ (n : ℕ) : MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ :=
  (IsCyclic.mulAutMulEquiv (Multiplicative (ZMod n))).trans
    (Units.mapEquiv (ZMod.ringEquivCongr (Nat.card_zmod n)).toMulEquiv)

/-- `grp.homs.false-aut-of-cyclic-is-cyclic.witness` -/
theorem aut_of_cyclic_not_cyclic :
    Nonempty (MulAut (Multiplicative (ZMod 8)) ≃* (ZMod 8)ˣ) ∧
    Nonempty ((ZMod 8)ˣ ≃* V) ∧
    ¬ IsCyclic (MulAut (Multiplicative (ZMod 8))) ∧
    (∀ n < 8, IsCyclic (MulAut (Multiplicative (ZMod n)))) ∧
    (∀ n < 15, Odd n → IsCyclic (MulAut (Multiplicative (ZMod n)))) ∧
    ¬ IsCyclic (MulAut (Multiplicative (ZMod 15))) ∧
    Nonempty ((ZMod 15)ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ∧
    (∀ u : (ZMod 15)ˣ, orderOf u = 2 ↔ (u : ZMod 15) = 4 ∨ (u : ZMod 15) = 11 ∨
      (u : ZMod 15) = 14) ∧
    ¬ ∀ (G : Type) [Group G] [IsCyclic G], IsCyclic (MulAut G) := by
  have h8 : ¬ IsCyclic (ZMod 8)ˣ := by
    rw [ZMod.isCyclic_units_iff]
    rintro (h | h | h | h | ⟨p, m, hp, ho, hm, h | h⟩)
    iterate 4 omega
    · have : p ∣ 2 ^ 3 := by
        rw [show (2 : ℕ) ^ 3 = 8 by norm_num, h]; exact dvd_pow_self p (by omega)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
      subst this; exact absurd ho (by decide)
    · have : Odd (p ^ m) := ho.pow
      rw [Nat.odd_iff] at this; omega
  have h8' : ¬ IsCyclic (MulAut (Multiplicative (ZMod 8))) := fun h =>
    h8 ((autZ 8).isCyclic.1 h)
  have cyc : ∀ n, IsCyclic (ZMod n)ˣ → IsCyclic (MulAut (Multiplicative (ZMod n))) :=
    fun n h => (autZ n).isCyclic.2 h
  have pp : ∀ p m : ℕ, p.Prime → Odd p → 1 ≤ m → IsCyclic (ZMod (p ^ m))ˣ ∧
      IsCyclic (ZMod (2 * p ^ m))ˣ := fun p m hp ho hm =>
    ⟨(ZMod.isCyclic_units_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, hp, ho, hm, Or.inl rfl⟩)))),
     (ZMod.isCyclic_units_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, hp, ho, hm, Or.inr rfl⟩))))⟩
  have small : ∀ n, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 → IsCyclic (ZMod n)ˣ := fun n h =>
    (ZMod.isCyclic_units_iff _).2 (by tauto)
  have c3 : IsCyclic (ZMod 3)ˣ := (pp 3 1 Nat.prime_three (by decide) le_rfl).1
  have c5 : IsCyclic (ZMod 5)ˣ := (pp 5 1 Nat.prime_five (by decide) le_rfl).1
  have c6 : IsCyclic (ZMod 6)ˣ := (pp 3 1 Nat.prime_three (by decide) le_rfl).2
  have c7 : IsCyclic (ZMod 7)ˣ := (pp 7 1 (by norm_num) (by decide) le_rfl).1
  have c9 : IsCyclic (ZMod 9)ˣ := (pp 3 2 Nat.prime_three (by decide) (by norm_num)).1
  have c11 : IsCyclic (ZMod 11)ˣ := (pp 11 1 (by norm_num) (by decide) le_rfl).1
  have c13 : IsCyclic (ZMod 13)ˣ := (pp 13 1 (by norm_num) (by decide) le_rfl).1
  have sq8 : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
  have h8card : Nat.card (ZMod 8)ˣ = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have : Nontrivial (ZMod 8)ˣ := ⟨⟨-1, 1, by decide⟩⟩
  have k8 : IsKleinFour (ZMod 8)ˣ :=
    { card_four := h8card
      exponent_two := by
        rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
        exact fun g hg => orderOf_eq_prime (sq8 g) hg }
  have i15 : Nonempty ((ZMod 15)ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) := by
    let F : Multiplicative (ZMod 2) × Multiplicative (ZMod 4) → (ZMod 15)ˣ := fun x =>
      (ZMod.unitOfCoprime 11 (by decide : Nat.Coprime 11 15)) ^ x.1.toAdd.val *
      (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 15)) ^ x.2.toAdd.val
    have hF : Function.Bijective F := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    have hm : ∀ x y, F (x * y) = F x * F y := by decide
    exact ⟨(MulEquiv.mk' (Equiv.ofBijective F hF) hm).symm⟩
  have n15 : ¬ IsCyclic (MulAut (Multiplicative (ZMod 15))) := by
    intro h
    have h' : IsCyclic (ZMod 15)ˣ := (autZ 15).isCyclic.1 h
    obtain ⟨g, hg⟩ := h'.exists_generator
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    have h4 : ∀ u : (ZMod 15)ˣ, u ^ 4 = 1 := by decide
    have h8c : Nat.card (ZMod 15)ˣ = 8 := by rw [Nat.card_eq_fintype_card]; decide
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (h4 g))
    omega
  refine ⟨⟨autZ 8⟩, klein _, h8', ?_, ?_, n15, i15, ?_, ?_⟩
  · intro n hn
    apply cyc
    interval_cases n
    exacts [small _ (by omega), small _ (by omega), small _ (by omega), c3, small _ (by omega),
      c5, c6, c7]
  · intro n hn ho
    apply cyc
    rw [Nat.odd_iff] at ho
    interval_cases n <;> first | omega | exact small _ (by omega)
  · intro u
    rw [orderOf_eq_prime_iff]
    revert u; decide
  · intro h
    exact h8' (h (Multiplicative (ZMod 8)))

/-- `grp.homs.false-aut-of-product.witness` -/
theorem aut_of_product :
    Nat.card (MulAut (Multiplicative (ZMod 2))) = 1 ∧
    Nat.card (MulAut (Multiplicative (ZMod 2)) × MulAut (Multiplicative (ZMod 2))) = 1 ∧
    Nat.card (MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 6 ∧
    (∃ φ : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      (∀ x y, φ (x, y) = (y, x))) ∧
    (∀ (G H : Type) [Group G] [Group H] (φ : MulAut (G × H)),
      (∃ (α : MulAut G) (β : MulAut H), ∀ g h, φ (g, h) = (α g, β h)) ↔
        (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom = Subgroup.prod ⊤ ⊥ ∧
        (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom = Subgroup.prod ⊥ ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card G).Coprime (Nat.card H) → Nonempty (MulAut (G × H) ≃* MulAut G × MulAut H)) ∧
    Nonempty (Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ∧
    ¬ ∀ (G H : Type) [Group G] [Group H], Nonempty (MulAut (G × H) ≃* MulAut G × MulAut H) := by
  have h1 : Nat.card (MulAut (Multiplicative (ZMod 2))) = 1 := by
    rw [Nat.card_congr (autZ 2).toEquiv, Nat.card_eq_fintype_card]; decide
  have h1' : Nat.card (MulAut (Multiplicative (ZMod 2)) × MulAut (Multiplicative (ZMod 2))) = 1 := by
    rw [Nat.card_prod, h1]
  have h6 : Nat.card (MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 6 := by
    rw [Nat.card_congr (MulAut.congr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm).toEquiv]
    exact card_aut_V
  refine ⟨h1, h1', h6, ⟨MulEquiv.prodComm, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro G H _ _ φ
    obtain ⟨F, hF, _, hrange, honto, _⟩ :=
      Arche.Lessons.GroupProofs.ProductsDirect1.Factorwise.automorphisms_keeping_factors
        (G := G) (H := H)
    constructor
    · rintro ⟨α, β, h⟩
      refine honto φ ⟨(α, β), ?_⟩
      ext ⟨g, k⟩ : 1
      rw [hF, h]
    · rintro ⟨e1, e2⟩
      obtain ⟨⟨α, β⟩, rfl⟩ := (hrange φ).2 ⟨e1.le, e2.le⟩
      exact ⟨α, β, hF α β⟩
  · intro G H _ _ _ _ co
    obtain ⟨F, _, _, _, _, hco⟩ :=
      Arche.Lessons.GroupProofs.ProductsDirect1.Factorwise.automorphisms_keeping_factors
        (G := G) (H := H)
    exact ⟨(MulEquiv.ofBijective F (hco inferInstance inferInstance co).2).symm⟩
  · exact ⟨(AddEquiv.toMultiplicative (ZMod.chineseRemainder
      (by decide : Nat.Coprime 2 3)).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)⟩
  · intro h
    obtain ⟨e⟩ := h (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
    have := Nat.card_congr e.toEquiv
    rw [h6, h1'] at this
    omega

open DihedralGroup in
/-- `grp.homs.false-automorphism-extends.witness` -/
theorem automorphism_does_not_extend :
    (∃ W : Subgroup (DihedralGroup 4),
      (W : Set (DihedralGroup 4)) = {1, r 2, sr 0, sr 2} ∧
      Nonempty (W ≃* V) ∧
      (∃ α : MulAut W, (∀ x : W, (x : DihedralGroup 4) = r 2 → (α x : DihedralGroup 4) = sr 0) ∧
        (∀ x : W, (x : DihedralGroup 4) = sr 0 → (α x : DihedralGroup 4) = r 2) ∧
        (∀ x : W, (x : DihedralGroup 4) = sr 2 → (α x : DihedralGroup 4) = sr 2) ∧
        ¬ ∃ f : MulAut (DihedralGroup 4), ∀ x : W, f x = (α x : DihedralGroup 4)) ∧
      ¬ ∃ K : Subgroup (DihedralGroup 4), K.Normal ∧ W ⊓ K = ⊥ ∧ W ⊔ K = ⊤) ∧
    r 2 ∈ Subgroup.center (DihedralGroup 4) ∧ sr 0 ∉ Subgroup.center (DihedralGroup 4) ∧
    (∀ f : MulAut (DihedralGroup 4), f (r 2) = r 2) ∧
    (∀ (A B : Type) [Group A] [Group B] (α : MulAut A),
      ∃ f : MulAut (A × B), ∀ w, f (w, 1) = (α w, 1)) ∧
    ¬ ∀ (G : Type) [Group G] (H : Subgroup G) (α : MulAut H),
      ∃ f : MulAut G, ∀ x : H, f x = (α x : G) := by
  have cen : r 2 ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]; decide
  have ncen : sr 0 ∉ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]; decide
  have fix : ∀ f : MulAut (DihedralGroup 4), f (r 2) = r 2 := by
    intro f
    have hc : ∀ g, g * f (r 2) = f (r 2) * g := by
      intro g
      have := congrArg f ((Subgroup.mem_center_iff.1 cen) (f.symm g))
      simpa using this
    have hne : f (r 2) ≠ 1 := (map_ne_one_iff f f.injective).2 (by decide)
    have key : ∀ z : DihedralGroup 4, (∀ g, g * z = z * g) → z ≠ 1 → z = r 2 := by decide
    exact key _ hc hne
  let φ : V →* DihedralGroup 4 := MonoidHom.mk'
    (fun x => r 2 ^ x.toAdd.1.val * sr 0 ^ x.toAdd.2.val) (by decide)
  have φinj : Function.Injective φ := by
    unfold Function.Injective; decide
  let W : Subgroup (DihedralGroup 4) := φ.range
  let ι : V ≃* W := MonoidHom.ofInjective φinj
  have ι_val : ∀ v, (ι v : DihedralGroup 4) = φ v := fun _ => rfl
  have φa : φ a = r 2 := by decide
  have φb : φ b = sr 0 := by decide
  have φc : φ c = sr 2 := by decide
  let w1 : W := ι a
  let w2 : W := ι b
  let α : MulAut W := MulAut.congr ι swapAB
  have α_ι : ∀ v, α (ι v) = ι (swapAB v) := fun v => by
    change ι (swapAB (ι.symm (ι v))) = _
    rw [MulEquiv.symm_apply_apply]
  have noext : ¬ ∃ f : MulAut (DihedralGroup 4), ∀ x : W, f x = (α x : DihedralGroup 4) := by
    rintro ⟨f, hf⟩
    have := hf w1
    rw [α_ι, ι_val, ι_val, show swapAB a = b by decide, φa, φb, fix] at this
    exact absurd this (by decide)
  have memW : ∀ x, x ∈ W ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := by
    intro x
    change (∃ v, φ v = x) ↔ _
    revert x; decide
  have pick : ∀ (x : W) (v : V), (x : DihedralGroup 4) = φ v → x = ι v := fun x v h => Subtype.ext h
  refine ⟨⟨W, ?_, ⟨ι.symm⟩, ⟨α, ?_, ?_, ?_, noext⟩, ?_⟩, cen, ncen, fix, ?_, ?_⟩
  · ext x
    exact memW x
  · intro x hx
    rw [pick x a (hx.trans φa.symm), α_ι, ι_val, show swapAB a = b by decide, φb]
  · intro x hx
    rw [pick x b (hx.trans φb.symm), α_ι, ι_val, show swapAB b = a by decide, φa]
  · intro x hx
    rw [pick x c (hx.trans φc.symm), α_ι, ι_val, show swapAB c = c by decide, φc]
  · rintro ⟨K, hK, hinf, hsup⟩
    have triv : ∀ k ∈ K, k = 1 := by
      intro k hk
      have comm : ∀ g, g * k = k * g := by
        -- conjugates of `k` stay in `K`
        intro g
        by_contra hne
        have hc : g * k * g⁻¹ * k⁻¹ ∈ K := K.mul_mem (hK.conj_mem k hk g) (K.inv_mem hk)
        have key : ∀ g k : DihedralGroup 4, g * k ≠ k * g → g * k * g⁻¹ * k⁻¹ = r 2 := by decide
        rw [key g k hne] at hc
        have : (r 2 : DihedralGroup 4) ∈ W ⊓ K := ⟨(memW _).2 (Or.inr (Or.inl rfl)), hc⟩
        rw [hinf, Subgroup.mem_bot] at this
        exact absurd this (by decide)
      have central : ∀ z : DihedralGroup 4, (∀ g, g * z = z * g) → z = 1 ∨ z = r 2 := by decide
      have kW' : k ∈ W := by
        rcases central k comm with h | h
        · exact (memW _).2 (Or.inl h)
        · exact (memW _).2 (Or.inr (Or.inl h))
      have : k ∈ W ⊓ K := ⟨kW', hk⟩
      rwa [hinf, Subgroup.mem_bot] at this
    have : K = ⊥ := (Subgroup.eq_bot_iff_forall K).2 triv
    rw [this, sup_bot_eq] at hsup
    have : (r 1 : DihedralGroup 4) ∈ W := by rw [hsup]; trivial
    have := (memW _).1 this
    exact absurd this (by decide)
  · intro A B _ _ β
    exact ⟨MulEquiv.prodCongr β (MulEquiv.refl B), fun w => rfl⟩
  · intro h
    exact noext (h (DihedralGroup 4) W α)

/-- `grp.homs.false-bijection-is-isomorphism.witness` -/
theorem bijection_not_isomorphism :
    let C := Multiplicative (ZMod 4)
    let g : C := Multiplicative.ofAdd 1
    let β : Equiv.Perm C := Equiv.swap g (g ^ 2)
    (β 1 = 1 ∧ β g = g ^ 2 ∧ β (g ^ 2) = g ∧ β (g ^ 3) = g ^ 3) ∧
    β (g * g) = g ∧ β g * β g = 1 ∧ β (g * g) ≠ β g * β g ∧
    orderOf g = 4 ∧ orderOf (g ^ 2) = 2 ∧
    (∀ e : C ≃* C, e g ≠ g ^ 2) ∧
    Nat.card {σ : Equiv.Perm C // σ 1 = 1} = 6 ∧
    (∀ σ : Equiv.Perm C, σ 1 = 1 →
      ((∃ e : C ≃* C, ⇑e = σ) ↔ σ = 1 ∨ σ = Equiv.swap g (g ^ 3))) ∧
    (1 : Equiv.Perm C) ≠ Equiv.swap g (g ^ 3) ∧
    ¬ ∀ (G H : Type) [Group G] [Group H], Nonempty (G ≃* H) →
      ∀ σ : G ≃ H, σ 1 = 1 → ∃ e : G ≃* H, ⇑e = σ := by
  intro C g β
  have o4 : orderOf g = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o2 : orderOf (g ^ 2) = 2 := by
    rw [orderOf_pow, o4]; decide
  have no : ∀ e : C ≃* C, e g ≠ g ^ 2 := by
    intro e h
    have := e.orderOf_eq g
    rw [h, o2, o4] at this
    omega
  have hne : β (g * g) ≠ β g * β g := by decide
  have iff : ∀ σ : Equiv.Perm C, σ 1 = 1 →
      ((∀ x y, σ (x * y) = σ x * σ y) ↔ σ = 1 ∨ σ = Equiv.swap g (g ^ 3)) := by
    unfold C g; decide
  refine ⟨by decide, by decide, by decide, hne, o4, o2, no, ?_, ?_, by decide, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro σ h1
    rw [← iff σ h1]
    constructor
    · rintro ⟨e, he⟩ x y
      rw [← he, map_mul]
    · intro h
      exact ⟨MulEquiv.mk' σ h, rfl⟩
  · intro h
    obtain ⟨e, he⟩ := h C C ⟨MulEquiv.refl C⟩ β (by decide)
    apply hne
    rw [← he, map_mul]

open Pointwise in
/-- `grp.homs.false-butterfly-denominator.witness` -/
theorem butterfly_denominator :
    let Z := fun n : ℤ => AddSubgroup.zmultiples n
    let A := Z 2
    let A0 := Z 8
    let B := Z 3
    let B0 := Z 12
    (A0 ≤ A ∧ B0 ≤ B) ∧
    A ⊓ B = Z 6 ∧ A0 ⊓ B = Z 24 ∧ A ⊓ B0 = Z 12 ∧
    (A0 ⊓ B) ⊔ (A ⊓ B0) = Z 12 ∧ Z 24 ⊔ Z 12 = Z 12 ∧ A0 ⊓ B0 = Z 24 ∧
    (A0 ⊓ B0).relIndex (A ⊓ B) = 4 ∧
    A0 ⊔ (A ⊓ B) = Z 2 ∧ A0 ⊔ (A ⊓ B0) = Z 4 ∧
    B0 ⊔ (A ⊓ B) = Z 6 ∧ B0 ⊔ (A0 ⊓ B) = Z 12 ∧
    (Z 4).relIndex (Z 2) = 2 ∧ (Z 12).relIndex (Z 6) = 2 ∧
    (A ⊓ B) ⊓ (A0 ⊔ (A ⊓ B0)) = Z 12 ∧
    (∀ (G : Type) [Group G] (A A0 B B0 : Subgroup G), A0 ≤ A → B0 ≤ B →
      A0 ⊓ B ≤ (A ⊓ B) ⊓ (A0 ⊔ (A ⊓ B0)) ∧ A ⊓ B0 ≤ (A ⊓ B) ⊓ (A0 ⊔ (A ⊓ B0))) ∧
    (∀ (G : Type) [Group G] (A A0 B B0 : Subgroup G), A0 ≤ A → B0 ≤ B →
      (A0.subgroupOf A).Normal → (B0.subgroupOf B).Normal → Finite (A ⊓ B : Subgroup G) →
      Nat.card ((A0 ⊓ B) ⊔ (A ⊓ B0) : Subgroup G) * Nat.card (A0 ⊓ B0 : Subgroup G) =
        Nat.card (A0 ⊓ B : Subgroup G) * Nat.card (A ⊓ B0 : Subgroup G)) ∧
    ¬ ∀ (G : Type) [Group G] (A A0 B B0 : Subgroup G), A0 ≤ A → B0 ≤ B →
      (A0.subgroupOf A).Normal → (B0.subgroupOf B).Normal →
      ((A0 ⊓ B : Subgroup G) : Set G) * ((A ⊓ B0 : Subgroup G) : Set G) =
        ((A0 ⊓ B0 : Subgroup G) : Set G) := by
  intro Z A A0 B B0
  have mem : ∀ n x : ℤ, x ∈ Z n ↔ n ∣ x := fun n x => Int.mem_zmultiples_iff
  have le : ∀ m n : ℤ, n ∣ m → Z m ≤ Z n := fun m n h x hx =>
    (mem _ _).2 (h.trans ((mem _ _).1 hx))
  have inf : ∀ m n l : ℤ, (∀ x, m ∣ x ∧ n ∣ x ↔ l ∣ x) → Z m ⊓ Z n = Z l := by
    intro m n l h
    ext x
    rw [AddSubgroup.mem_inf, mem, mem, mem, h]
  have sup : ∀ m n l u v : ℤ, l ∣ m → l ∣ n → m * u + n * v = l → Z m ⊔ Z n = Z l := by
    intro m n l u v hm hn h
    apply le_antisymm (sup_le (le _ _ hm) (le _ _ hn))
    intro x hx
    obtain ⟨k, rfl⟩ := (mem _ _).1 hx
    rw [AddSubgroup.mem_sup]
    refine ⟨m * (u * k), (mem _ _).2 (dvd_mul_right _ _), n * (v * k),
      (mem _ _).2 (dvd_mul_right _ _), ?_⟩
    rw [← h]; ring
  have i1 : A ⊓ B = Z 6 := inf _ _ _ (fun x => by omega)
  have i2 : A0 ⊓ B = Z 24 := inf _ _ _ (fun x => by omega)
  have i3 : A ⊓ B0 = Z 12 := inf _ _ _ (fun x => by omega)
  have i4 : A0 ⊓ B0 = Z 24 := inf _ _ _ (fun x => by omega)
  have s1 : Z 24 ⊔ Z 12 = Z 12 := sup _ _ _ 0 1 (by norm_num) (by norm_num) (by norm_num)
  have ri : ∀ m n : ℤ, ∀ q : ℕ, n ∣ m → n ≠ 0 → q * n.natAbs = m.natAbs →
      (Z m).relIndex (Z n) = q := by
    intro m n q h hn hq
    have := AddSubgroup.relIndex_mul_index (le _ _ h)
    simp only [Z, Int.index_zmultiples] at this ⊢
    rw [← hq] at this
    exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.2 hn) this
  have l1 : A0 ⊔ (A ⊓ B) = Z 2 := by
    rw [i1]; exact sup _ _ _ 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have l2 : A0 ⊔ (A ⊓ B0) = Z 4 := by
    rw [i3]; exact sup _ _ _ (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have l3 : B0 ⊔ (A ⊓ B) = Z 6 := by
    rw [i1]; exact sup _ _ _ 0 1 (by norm_num) (by norm_num) (by norm_num)
  have l4 : B0 ⊔ (A0 ⊓ B) = Z 12 := by
    rw [i2]; exact sup _ _ _ 1 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨le _ _ (by norm_num), le _ _ (by norm_num)⟩, i1, i2, i3, by rw [i2, i3, s1], s1, i4,
    ?_, l1, l2, l3, l4, ri 4 2 2 (by norm_num) (by norm_num) rfl,
    ri 12 6 2 (by norm_num) (by norm_num) rfl, ?_, ?_, ?_, ?_⟩
  · rw [i4, i1]; exact ri 24 6 4 (by norm_num) (by norm_num) rfl
  · rw [i1, l2]; exact inf _ _ _ (fun x => by omega)
  · intro G _ A A0 B B0 hA hB
    constructor
    · exact le_inf (inf_le_inf_right B hA) (inf_le_left.trans le_sup_left)
    · exact le_inf (inf_le_inf_left A hB) le_sup_right
  · intro G _ A A0 B B0 hA hB nA nB fin
    set C := A ⊓ B with hC
    have leH : A0 ⊓ B ≤ C := inf_le_inf_right B hA
    have leN : A ⊓ B0 ≤ C := inf_le_inf_left A hB
    set H := (A0 ⊓ B).subgroupOf C with hH
    set N := (A ⊓ B0).subgroupOf C with hN
    have : N.Normal := by
      constructor
      intro n hn x
      have hx : x.1 ∈ A ∧ x.1 ∈ B := x.2
      rw [hN, Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hn ⊢
      have h := nB.conj_mem ⟨n.1, hB hn.2⟩ (by simpa [Subgroup.mem_subgroupOf] using hn.2) ⟨x.1, hx.2⟩
      rw [Subgroup.mem_subgroupOf] at h
      exact ⟨A.mul_mem (A.mul_mem hx.1 hn.1) (A.inv_mem hx.1), h⟩
    have card : ∀ K L : Subgroup C, K ≤ L → Nat.card K * K.relIndex L = Nat.card L := by
      intro K L h
      have := Subgroup.card_mul_index (K.subgroupOf L)
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at this
    have e1 := card N (H ⊔ N) le_sup_right
    have e2 := card (H ⊓ N) H inf_le_left
    rw [Subgroup.relIndex_sup_right] at e1
    rw [Subgroup.inf_relIndex_left] at e2
    have c : ∀ K : Subgroup G, K ≤ C → Nat.card (K.subgroupOf C) = Nat.card K := fun K h =>
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
    have hs : H ⊔ N = ((A0 ⊓ B) ⊔ (A ⊓ B0)).subgroupOf C := (Subgroup.subgroupOf_sup leH leN).symm
    have hi : H ⊓ N = (A0 ⊓ B0).subgroupOf C := by
      ext x
      have hx : x.1 ∈ A ∧ x.1 ∈ B := x.2
      simp only [hH, hN, Subgroup.mem_inf, Subgroup.mem_subgroupOf]
      tauto
    have le0 : A0 ⊓ B0 ≤ C := inf_le_inf hA hB
    have cs := c _ (sup_le leH leN)
    have ci := c _ le0
    have cH := c _ leH
    have cN := c _ leN
    rw [← hs] at cs
    rw [← hi] at ci
    rw [← hH] at cH
    rw [← hN] at cN
    rw [← cs, ← ci, ← cH, ← cN, ← e1, ← e2]
    ring
  · intro h
    have key := h (Multiplicative ℤ) A.toSubgroup A0.toSubgroup B.toSubgroup B0.toSubgroup
      (le 8 2 (by norm_num)) (le 12 3 (by norm_num)) inferInstance inferInstance
    have m : Multiplicative.ofAdd (12 : ℤ) ∈
        ((A0.toSubgroup ⊓ B.toSubgroup : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) *
        ((A.toSubgroup ⊓ B0.toSubgroup : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) := by
      refine ⟨1, one_mem _, Multiplicative.ofAdd 12, ?_, one_mul _⟩
      exact ⟨(mem 2 12).2 (by norm_num), (mem 12 12).2 (by norm_num)⟩
    rw [key] at m
    have : (8 : ℤ) ∣ 12 := (mem 8 12).1 m.1
    omega

open DihedralGroup in
/-- `grp.homs.false-centreless-means-complete.witness` -/
theorem centreless_not_complete :
    Nat.card (DihedralGroup 5) = 10 ∧
    Subgroup.center (DihedralGroup 5) = ⊥ ∧
    Nat.card (MulAut.conj : DihedralGroup 5 →* MulAut (DihedralGroup 5)).range = 10 ∧
    Nat.card (MulAut (DihedralGroup 5)) = 20 ∧
    (∃ f : MulAut (DihedralGroup 5), f (r 1) = r 2 ∧ f (sr 0) = sr 0 ∧
      f ∉ (MulAut.conj : DihedralGroup 5 →* MulAut (DihedralGroup 5)).range) ∧
    ¬ ∀ (G : Type) [Group G], Subgroup.center G = ⊥ →
      ∀ f : MulAut G, f ∈ (MulAut.conj : G →* MulAut G).range := by
  have h10 : Nat.card (DihedralGroup 5) = 10 := by rw [DihedralGroup.nat_card]
  have hc : Subgroup.center (DihedralGroup 5) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    revert z; decide
  have hinj : Function.Injective (MulAut.conj : DihedralGroup 5 →* MulAut (DihedralGroup 5)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have : g ∈ Subgroup.center (DihedralGroup 5) := by
      rw [Subgroup.mem_center_iff]
      intro x
      have := DFunLike.congr_fun hg x
      rw [MulAut.conj_apply] at this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    rwa [hc, Subgroup.mem_bot] at this
  have hI : Nat.card (MulAut.conj : DihedralGroup 5 →* MulAut (DihedralGroup 5)).range = 10 := by
    rw [← h10]
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
  let F : ZMod 5 → ZMod 5 → DihedralGroup 5 → DihedralGroup 5 := fun u v x =>
    match x with
    | r i => r (u * i)
    | sr i => sr (v + u * i)
  have key : ∀ u v : ZMod 5, u ≠ 0 → (∀ x y, F u v (x * y) = F u v x * F u v y) ∧
      Function.Bijective (F u v) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide
  let T := {u : ZMod 5 // u ≠ 0} × ZMod 5
  let Φ : T → MulAut (DihedralGroup 5) := fun p =>
    MulEquiv.mk' (Equiv.ofBijective _ (key p.1.1 p.2 p.1.2).2) (key p.1.1 p.2 p.1.2).1
  have Φr : ∀ p : T, Φ p (r 1) = r p.1.1 := fun p => by
    change r (p.1.1 * 1) = _; rw [mul_one]
  have Φs : ∀ p : T, Φ p (sr 0) = sr p.2 := fun p => by
    change sr (p.2 + p.1.1 * 0) = _; rw [mul_zero, add_zero]
  have Φbij : Function.Bijective Φ := by
    constructor
    · intro p q h
      have h1 := DFunLike.congr_fun h (r 1)
      have h2 := DFunLike.congr_fun h (sr 0)
      rw [Φr, Φr] at h1
      rw [Φs, Φs] at h2
      injection h1 with h1
      injection h2 with h2
      exact Prod.ext (Subtype.ext h1) h2
    · intro f
      have pow5 : ∀ x : DihedralGroup 5, x ^ 5 = 1 → x ≠ 1 → ∃ u : ZMod 5, u ≠ 0 ∧ x = r u := by
        decide
      have sq : ∀ x : DihedralGroup 5, x ^ 2 = 1 → x ≠ 1 → ∃ v : ZMod 5, x = sr v := by
        decide
      have r5 : (r 1 : DihedralGroup 5) ^ 5 = 1 := by decide
      have s2 : (sr 0 : DihedralGroup 5) ^ 2 = 1 := by decide
      obtain ⟨u, hu, e1⟩ := pow5 (f (r 1)) (by rw [← map_pow, r5, map_one])
        ((map_ne_one_iff f f.injective).2 (by decide))
      obtain ⟨v, e2⟩ := sq (f (sr 0)) (by rw [← map_pow, s2, map_one])
        ((map_ne_one_iff f f.injective).2 (by decide))
      refine ⟨(⟨u, hu⟩, v), ?_⟩
      have er : ∀ i : ZMod 5, (r i : DihedralGroup 5) = r 1 ^ i.val := by decide
      have es : ∀ i : ZMod 5, (sr i : DihedralGroup 5) = sr 0 * r i := by decide
      have hr : ∀ i, Φ (⟨u, hu⟩, v) (r i) = f (r i) := by
        intro i
        rw [er i, map_pow, map_pow, Φr, e1]
      ext x : 1
      cases x with
      | r i => exact hr i
      | sr i => rw [es i, map_mul, map_mul, hr, Φs, e2]
  have h20 : Nat.card (MulAut (DihedralGroup 5)) = 20 := by
    rw [← Nat.card_congr (Equiv.ofBijective Φ Φbij), Nat.card_eq_fintype_card]
    decide
  have two : (2 : ZMod 5) ≠ 0 := by decide
  let f := Φ (⟨2, two⟩, 0)
  have outer : f ∉ (MulAut.conj : DihedralGroup 5 →* MulAut (DihedralGroup 5)).range := by
    rintro ⟨g, hg⟩
    have h := DFunLike.congr_fun hg (r 1)
    rw [MulAut.conj_apply] at h
    rw [show f (r 1) = r 2 from Φr _] at h
    have no : ∀ g : DihedralGroup 5, g * r 1 * g⁻¹ ≠ r 2 := by decide
    exact no g h
  refine ⟨h10, hc, hI, h20, ⟨f, Φr _, Φs _, outer⟩, ?_⟩
  intro h
  exact outer (h _ hc f)

end Arche.Lessons.Sol.L2.B40
