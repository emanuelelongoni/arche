import Arche.Lessons.Homological.BaerSum
import Arche.Lessons.Next.N9Extensions.AsMany

/-! `x.mod.glue.rules.solution`: the extensions of `ℤ/4` by `ℤ/2` and of `ℤ/2` by `ℤ/4`, the rule
`12x = a`, and the number of the extensions of `ℤ/4 ⊕ ℤ/6` by `ℤ/2`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.RulesSolution

open Function OneRule AsMany
open Arche.Lessons.Homological.BaerSum
open Arche.Lessons.ExactSequences.Extensions (represents)

/-! ### Step 1 -/

/-- With the rule `m x = 0` the extension splits: the middle group is `A ⊕ ℤ/m`. -/
theorem rule_zero {m : ℕ} (hm : 1 ≤ m) (A : Type*) [AddCommGroup A] :
    ∃ h : Rule m (0 : A) ≃ₗ[ℤ] A × ZMod m,
      (∀ b, h (incl m 0 b) = (b, 0)) ∧ ∀ y, (h y).2 = proj m 0 y := by
  let f : Rule m (0 : A) →ₗ[ℤ] A × ZMod m :=
    (Submodule.span ℤ _).liftQ (LinearMap.id.prodMap (residue m)) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact Prod.ext rfl (by simp [residue_apply]))
  obtain ⟨h₁, h₂, h₃⟩ := isExtension hm (0 : A)
  have l (b) : f (incl m 0 b) = (b, 0) := Prod.ext rfl (map_zero (residue m))
  have r (y) : (f y).2 = proj m 0 y := by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y; rfl
  have inj : Injective f := (injective_iff_map_eq_zero _).mpr fun y hy => by
    obtain ⟨b, rfl⟩ := (h₂ y).mp ((r y).symm.trans (congrArg Prod.snd hy))
    have : b = 0 := congrArg Prod.fst ((l b).symm.trans hy)
    rw [this, map_zero]
  have sur : Surjective f := by
    rintro ⟨b, c⟩
    obtain ⟨z, rfl⟩ := residue_surjective m c
    exact ⟨Submodule.mkQ _ (b, z), rfl⟩
  exact ⟨.ofBijective f ⟨inj, sur⟩, l, r⟩

/-- The middle group has `|A| m` elements. -/
theorem card_rule {m : ℕ} (hm : 1 ≤ m) {A : Type*} [AddCommGroup A] (a : A) :
    Nat.card (Rule m a) = Nat.card A * m := by
  obtain ⟨h₁, h₂, h₃⟩ := isExtension hm a
  have e₁ : A ≃ LinearMap.ker (proj m a) :=
    ((LinearEquiv.ofInjective _ h₁).trans (LinearEquiv.ofEq _ _ h₂.linearMap_ker_eq.symm)).toEquiv
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (proj m a)), ← Nat.card_congr e₁,
    Nat.card_congr ((proj m a).quotKerEquivOfSurjective h₃).toEquiv, Nat.card_zmod, mul_comm]

/-- A group of `8` elements with an element of order `8` is `ℤ/8`. -/
theorem cyclic {G : Type*} [AddCommGroup G] (hG : Nat.card G = 8) {x : G}
    (hx : addOrderOf x = 8) : Nonempty (G ≃+ ZMod 8) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card x (by rw [hx, hG])
  have e := zmodAddCyclicAddEquiv (G := G) inferInstance
  rw [hG] at e
  exact ⟨e.symm⟩

/-- `n x = 0` in `E_a` if and only if `n` is a multiple `c m` and `c a = 0`. -/
theorem multiple_new {m : ℕ} {A : Type*} [AddCommGroup A] (a : A) (n : ℕ) :
    n • new m a = 0 ↔ ∃ c : ℤ, c • a = 0 ∧ -(c * m) = n := by
  rw [← form_eq_zero, map_zero, zero_add, natCast_zsmul]

/-- With the rule `4x = 1` over `ℤ/2` the element `x` has the order `8`. -/
theorem order_two_four : addOrderOf (new 4 (1 : ZMod 2)) = 8 := by
  refine addOrderOf_eq_prime_pow (p := 2) (n := 2) ?_ ?_
  · rw [multiple_new]
    rintro ⟨c, h, h'⟩
    obtain rfl : c = -1 := by push_cast at h'; omega
    exact absurd h (by decide)
  · exact (multiple_new _ _).mpr ⟨-2, by decide, by norm_num⟩

/-- With the rule `2x = 1` over `ℤ/4` the element `x` has the order `8`. -/
theorem order_four_two : addOrderOf (new 2 (1 : ZMod 4)) = 8 := by
  refine addOrderOf_eq_prime_pow (p := 2) (n := 2) ?_ ?_
  · rw [multiple_new]
    rintro ⟨c, h, h'⟩
    obtain rfl : c = -2 := by push_cast at h'; omega
    exact absurd h (by decide)
  · exact (multiple_new _ _).mpr ⟨-4, by decide, by norm_num⟩

/-- The rules `4x = 0` and `4x = 1` over `ℤ/2`. -/
theorem two_four (E : Type*) [AddCommGroup E] (i : ZMod 2 →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod 4)
    (hi : Injective i) (ex : Exact i q) (sq : Surjective q) :
    Equivalent i q (incl 4 (0 : ZMod 2)) (proj 4 0) ∨
      Equivalent i q (incl 4 (1 : ZMod 2)) (proj 4 1) := by
  obtain ⟨a, ha⟩ := exists_rule i q hi ex sq
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain rfl | rfl := this a
  exacts [.inl ha, .inr ha]

/-- The rules `2x = a` over `ℤ/4` with `a` modulo `2`. -/
theorem four_two (E : Type*) [AddCommGroup E] (i : ZMod 4 →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod 2)
    (hi : Injective i) (ex : Exact i q) (sq : Surjective q) :
    Equivalent i q (incl 2 (0 : ZMod 4)) (proj 2 0) ∨
      Equivalent i q (incl 2 (1 : ZMod 4)) (proj 2 1) := by
  obtain ⟨a, h, h₁, h₂⟩ := exists_rule i q hi ex sq
  have move {b : ZMod 4} (hb : ∃ c : ZMod 4, a - b = ((2 : ℕ) : ℤ) • c) :
      Equivalent i q (incl 2 b) (proj 2 b) := by
    obtain ⟨g, g₁, g₂⟩ := (OneRule.equivalent_iff (by norm_num) a b).mpr hb
    exact ⟨h.trans g, fun x => (congrArg g (h₁ x)).trans (g₁ x), fun x => (g₂ _).trans (h₂ x)⟩
  have : ∀ a : ZMod 4, (∃ c : ZMod 4, a - 0 = ((2 : ℕ) : ℤ) • c) ∨
      ∃ c : ZMod 4, a - 1 = ((2 : ℕ) : ℤ) • c := by decide
  exact (this a).imp move move

/-! ### Step 2 -/

/-- For `g ≥ 1` the group `ℤ ⊕ ℤ/g` has an element of order `4` if and only if `4` divides `g`. -/
theorem order_four {g : ℕ} (hg : 0 < g) : (∃ z : ℤ × ZMod g, addOrderOf z = 4) ↔ 4 ∣ g := by
  constructor
  · rintro ⟨⟨n, c⟩, h⟩
    have h4 : 4 • ((n, c) : ℤ × ZMod g) = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero _
    have hn : 4 • n = 0 := congrArg Prod.fst h4
    obtain rfl : n = 0 := by simpa using hn
    rw [Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_left] at h
    rw [← h]
    exact addOrderOf_dvd_of_nsmul_eq_zero (by simp)
  · rintro ⟨d, rfl⟩
    refine ⟨(0, (d : ZMod (4 * d))), ?_⟩
    rw [Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_left]
    have hd : 0 < d := by omega
    rw [ZMod.addOrderOf_coe _ (by omega), Nat.gcd_eq_right (Dvd.intro_left 4 rfl),
      Nat.mul_div_cancel _ hd]

/-- Step 2: the group with the rule `12x = a` has an element of order `4` exactly if `4 ∣ a`. -/
theorem twelve (a : ℤ) : (∃ y : Rule 12 a, addOrderOf y = 4) ↔ 4 ∣ a := by
  obtain ⟨e⟩ := integers (m := 12) (by norm_num) a
  have pos : 0 < Int.gcd a 12 := Int.gcd_pos_of_ne_zero_right a (by norm_num)
  have h : (∃ y : Rule 12 a, addOrderOf y = 4) ↔ ∃ z : ℤ × ZMod (Int.gcd a 12), addOrderOf z = 4 :=
    ⟨fun ⟨y, hy⟩ => ⟨e y, (e.toAddEquiv.addOrderOf_eq y).trans hy⟩,
      fun ⟨z, hz⟩ => ⟨e.symm z, (e.symm.toAddEquiv.addOrderOf_eq z).trans hz⟩⟩
  rw [h, order_four pos]
  constructor
  · intro h
    exact (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left ..)
  · intro h
    exact Int.dvd_gcd h (by norm_num)

/-! ### Step 3 -/

/-- A homomorphism from `ℤ/n` to `ℤ/2` for an even `n` is given by the image of `1`, which can be
`0` or `1`. -/
theorem count_even {n : ℕ} (hn : 2 ∣ n) : Nat.card (ZMod n →ₗ[ℤ] ZMod 2) = 2 := by
  have b : Bijective fun f : ZMod n →ₗ[ℤ] ZMod 2 => f 1 := by
    constructor
    · intro f g h
      refine LinearMap.ext fun x => ?_
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      have (k : ZMod n →ₗ[ℤ] ZMod 2) : k (z : ZMod n) = z • k 1 := by
        rw [← map_smul]; simp
      rw [this, this]
      exact congrArg _ h
    · intro c
      refine ⟨(LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) c).toAddMonoidHom.comp
        (ZMod.castHom hn (ZMod 2)).toAddMonoidHom |>.toIntLinearMap, ?_⟩
      change (ZMod.castHom hn (ZMod 2)) 1 * c = c
      rw [map_one, one_mul]
  rw [Nat.card_congr (.ofBijective _ b), Nat.card_zmod]

/-- There are four homomorphisms from `ℤ/4 ⊕ ℤ/6` to `ℤ/2`. -/
theorem four_maps : Nat.card ((ZMod 4 × ZMod 6) →ₗ[ℤ] ZMod 2) = 4 := by
  rw [← Nat.card_congr (LinearMap.coprodEquiv ℤ (M := ZMod 4) (M₂ := ZMod 6)
    (M₃ := ZMod 2)).toEquiv, Nat.card_prod, count_even (by norm_num), count_even (by norm_num)]

/-- There are four classes of extensions of `ℤ/4 ⊕ ℤ/6` by `ℤ/2`. -/
theorem four_classes :
    Nat.card (Quotient (Extension.setoid (R := ℤ) (A := ZMod 2) (C := ZMod 4 × ZMod 6))) = 4 := by
  obtain ⟨n, σ, hσ⟩ := Module.Finite.exists_fin' ℤ (ZMod 4 × ZMod 6)
  have ex : Exact (LinearMap.ker σ).subtype σ := LinearMap.exact_subtype_ker_map σ
  have inj := (LinearMap.ker σ).subtype_injective
  obtain ⟨c, -⟩ := exists_classes (A := ZMod 2) (LinearMap.ker σ).subtype σ inj ex hσ
  have h := (as_many.{0, 0, 0, 0, 0, 0, 0, 0}.1 (A := ZMod 2) (LinearMap.ker σ).subtype σ inj ex hσ
    ⟨12, by norm_num, by decide⟩).1 inferInstance
  exact (Nat.card_congr c).trans (h.2.2.trans four_maps)

/-- `x.mod.glue.rules.solution`. (a) Every extension of `ℤ/4` by `ℤ/2` is equivalent to that of the
rule `4x = 0` or to that of `4x = 1`, and not to both. The first one splits, with the middle group
`ℤ/2 ⊕ ℤ/4`; in the second one `x` has the order `8`, and the group is `ℤ/8`. The same holds for
`ℤ/2` by `ℤ/4` with the rules `2x = 0` and `2x = 1`. (b) The group with the rule `12x = a` over `ℤ`
has an element of order `4` exactly if `4` divides `a`. (c) There are four classes of extensions of
`ℤ/4 ⊕ ℤ/6` by `ℤ/2`. -/
theorem solution :
    ((∀ (E : Type*) [AddCommGroup E] (i : ZMod 2 →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod 4),
        Injective i → Exact i q → Surjective q →
        Equivalent i q (incl 4 (0 : ZMod 2)) (proj 4 0) ∨
          Equivalent i q (incl 4 (1 : ZMod 2)) (proj 4 1)) ∧
      ¬ Equivalent (incl 4 (0 : ZMod 2)) (proj 4 0) (incl 4 (1 : ZMod 2)) (proj 4 1) ∧
      (∃ h : Rule 4 (0 : ZMod 2) ≃ₗ[ℤ] ZMod 2 × ZMod 4,
        (∀ b, h (incl 4 0 b) = (b, 0)) ∧ ∀ y, (h y).2 = proj 4 0 y) ∧
      addOrderOf (new 4 (1 : ZMod 2)) = 8 ∧ Nonempty (Rule 4 (1 : ZMod 2) ≃+ ZMod 8)) ∧
    ((∀ (E : Type*) [AddCommGroup E] (i : ZMod 4 →ₗ[ℤ] E) (q : E →ₗ[ℤ] ZMod 2),
        Injective i → Exact i q → Surjective q →
        Equivalent i q (incl 2 (0 : ZMod 4)) (proj 2 0) ∨
          Equivalent i q (incl 2 (1 : ZMod 4)) (proj 2 1)) ∧
      ¬ Equivalent (incl 2 (0 : ZMod 4)) (proj 2 0) (incl 2 (1 : ZMod 4)) (proj 2 1) ∧
      (∃ h : Rule 2 (0 : ZMod 4) ≃ₗ[ℤ] ZMod 4 × ZMod 2,
        (∀ b, h (incl 2 0 b) = (b, 0)) ∧ ∀ y, (h y).2 = proj 2 0 y) ∧
      addOrderOf (new 2 (1 : ZMod 4)) = 8 ∧ Nonempty (Rule 2 (1 : ZMod 4) ≃+ ZMod 8)) ∧
    (∀ a : ℤ, (∃ y : Rule 12 a, addOrderOf y = 4) ↔ 4 ∣ a) ∧
    Nat.card (Quotient (Extension.setoid (R := ℤ) (A := ZMod 2) (C := ZMod 4 × ZMod 6))) = 4 := by
  refine ⟨⟨two_four, ?_, rule_zero (by norm_num) _, order_two_four,
    cyclic (by rw [card_rule (by norm_num), Nat.card_zmod]) order_two_four⟩,
    ⟨four_two, ?_, rule_zero (by norm_num) _, order_four_two,
    cyclic (by rw [card_rule (by norm_num), Nat.card_zmod]) order_four_two⟩, twelve, four_classes⟩
  · rw [OneRule.equivalent_iff (by norm_num)]; decide
  · rw [OneRule.equivalent_iff (by norm_num)]; decide

end Arche.Lessons.Next.N9Extensions.RulesSolution
