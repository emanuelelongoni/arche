import Arche.Lessons.Next.N9Extensions.Characters
import Arche.Lessons.ExactSequences.CyclicExtensions
import Mathlib

/-!
# Staircases

Certificate for `x.mod.glue.staircase.solution`: the characters of `ℤ/6`, the six terms for groups of
order two, and two lifts.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Staircase

open Function Six Characters
open Arche.Lessons.ExactSequences
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)
open Arche.Lessons.ExactSequences.CyclicExtensions (times restrictMap)

/-! ### Step 1: six rules -/

/-- The homomorphism `ℤ/6 → ℚ/ℤ` that sends `k` to the class of `ak/6`. -/
def chi (a : ℤ) : ZMod 6 →ₗ[ℤ] Characters.Circle :=
  (ZMod.lift 6 ⟨zmultiplesHom Characters.Circle ((a / 6 : ℚ) : Characters.Circle), by
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := 6 • (a / 6 : ℚ))).mpr ⟨a, ?_⟩
    rw [zsmul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring⟩).toIntLinearMap

theorem chi_apply (a k : ℤ) : chi a (k : ZMod 6) = ((a * k / 6 : ℚ) : Characters.Circle) := by
  have h : chi a (k : ZMod 6) = k • ((a / 6 : ℚ) : Characters.Circle) := by
    rw [chi, AddMonoidHom.coe_toIntLinearMap, ZMod.lift_coe]
    rfl
  rw [h]
  change ((k • (a / 6 : ℚ) : ℚ) : Characters.Circle) = _
  rw [zsmul_eq_mul]
  congr 1
  ring

/-- `χ k = 0` if and only if `6` divides `ak`. -/
theorem chi_eq_zero (a k : ℤ) : chi a (k : ZMod 6) = 0 ↔ 6 ∣ a * k := by
  rw [chi_apply, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, mul_one, eq_div_iff (by norm_num : (6 : ℚ) ≠ 0)]
  constructor
  · intro h
    have h : n * 6 = a * k := by exact_mod_cast h
    rw [← h, mul_comm]
  · intro h
    rw [mul_comm]
    exact_mod_cast h.symm

theorem chi_kernel (a : ℤ) (k : ZMod 6) : chi a k = 0 ↔ (a : ZMod 6) * k = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [chi_eq_zero, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem kernel_card (a : ℤ) (n : ℕ) (h : Nat.card {k : ZMod 6 // (a : ZMod 6) * k = 0} = n) :
    Nat.card (chi a).ker = n :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun k => chi_kernel a k)).trans h

theorem order6 (c : ZMod 6) : IsOfFinAddOrder c := isOfFinAddOrder_of_finite c

/-- The middle group is `ℤ ⊕ ker χ`, and the kernel is cyclic. -/
theorem middle_group (a : ℤ) (n : ℕ) (h : Nat.card (chi a).ker = n) :
    Nonempty (middle (chi a) ≃+ ℤ × ZMod n) := by
  obtain ⟨e⟩ := (characters.{0, 0} order6).2.2.2 inferInstance (chi a)
  have : IsAddCyclic (chi a).ker :=
    isAddCyclic_of_injective (chi a).ker.subtype.toAddMonoidHom Subtype.val_injective
  subst h
  exact ⟨e.trans ((AddEquiv.refl ℤ).prodCongr (zmodAddCyclicAddEquiv this).symm)⟩

/-- The rule `6x = a` for the element `x = (a/6, 1)` over `1`. -/
theorem rule (a : ℤ) : ∃ x : middle (chi a), x.val = ((a / 6 : ℚ), 1) ∧ proj (chi a) x = 1 ∧
    6 • x = incl (chi a) a := by
  have h : ((a / 6 : ℚ), (1 : ZMod 6)) ∈ middle (chi a) := by
    rw [mem_middle]
    have := chi_apply a 1
    simpa using this.symm
  refine ⟨⟨_, h⟩, rfl, rfl, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change 6 • (a / 6 : ℚ) = (a : ℚ)
    rw [nsmul_eq_mul]
    push_cast
    ring
  · change 6 • (1 : ZMod 6) = 0
    decide

/-! ### Step 2: six terms -/

/-- `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def double : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c => 2 * (c.val : ZMod 4), map_zero' := by decide, map_add' := by decide }

/-- The reduction `ℤ/n → ℤ/2` for even `n`. -/
def red (n : ℕ) (h : 2 ∣ n) : ZMod n →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom h (ZMod 2)).toAddMonoidHom.toIntLinearMap

abbrev red4 : ZMod 4 →ₗ[ℤ] ZMod 2 := red 4 (by decide)
abbrev red8 : ZMod 8 →ₗ[ℤ] ZMod 2 := red 8 (by decide)

theorem double_injective : Injective double := by
  change ∀ a b : ZMod 2, 2 * (a.val : ZMod 4) = 2 * (b.val : ZMod 4) → a = b
  decide

theorem double_red : Exact double red4 := by
  change ∀ b : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = 0 ↔
    ∃ a : ZMod 2, 2 * (a.val : ZMod 4) = b
  decide

theorem red_surjective (n : ℕ) (h : 2 ∣ n) : Surjective (red n h) := ZMod.castHom_surjective h

/-- The projection `ℤ → ℤ/2`. -/
def mod2 : ℤ →ₗ[ℤ] ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- `Hom(ℤ/2,X)` consists of the elements that `2` kills. -/
theorem hom_card (X : Type) [AddCommGroup X] :
    Nat.card (ZMod 2 →ₗ[ℤ] X) = Nat.card {x : X // 2 • x = 0} := by
  have gen (c : ZMod 2) : c = c.val • (1 : ZMod 2) := by simp
  refine Nat.card_congr (Equiv.ofBijective
    (fun v => ⟨v 1, by rw [← map_nsmul, show 2 • (1 : ZMod 2) = 0 by decide, map_zero]⟩) ⟨?_, ?_⟩)
  · intro v w h
    have h : v 1 = w 1 := congrArg Subtype.val h
    exact LinearMap.ext fun c => by rw [gen c, map_nsmul, map_nsmul, h]
  · rintro ⟨x, hx⟩
    refine ⟨(ZMod.lift 2 ⟨zmultiplesHom X x, (natCast_zsmul x 2).trans hx⟩).toIntLinearMap, Subtype.ext ?_⟩
    have := ZMod.lift_coe 2 ⟨zmultiplesHom X x, (natCast_zsmul x 2).trans hx⟩ 1
    simpa using this

/-- `Ext(ℤ/2,X)` is `X/2X`, by `mod.exact.eg-extensions`. -/
theorem ext_card (X : Type) [AddCommGroup X] :
    Nat.card (Ext (times ℤ 2) X) = Nat.card (X ⧸ (times X 2).range) := by
  obtain ⟨-, -, -, h, -, ⟨e⟩⟩ := CyclicExtensions.formula X 2 (by decide)
  have same : restrictions (times ℤ 2) X = (restrictMap X 2).range := by
    ext u
    exact exists_congr fun v => by rw [h v]; rfl
  exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ same).trans e).toEquiv

theorem quotient_card (X : Type) [AddCommGroup X] [Finite X] (m : ℕ)
    (h₁ : Nat.card {x : X // ∃ y : X, (2 : ℤ) • y = x} = m) (h₂ : Nat.card X = m * 2) :
    Nat.card (X ⧸ (times X 2).range) = 2 := by
  have h := Submodule.card_eq_card_quotient_mul_card (times X 2).range
  have h₃ : Nat.card (times X 2).range = m := h₁
  have pos : 0 < m := by have := Nat.card_pos (α := X); omega
  rw [h₂, h₃] at h
  exact (Nat.eq_of_mul_eq_mul_left pos h).symm

/-- All six groups have two elements. -/
theorem six_cards :
    Nat.card (ZMod 2 →ₗ[ℤ] ZMod 2) = 2 ∧ Nat.card (ZMod 2 →ₗ[ℤ] ZMod 4) = 2 ∧
    Nat.card (Ext (times ℤ 2) (ZMod 2)) = 2 ∧ Nat.card (Ext (times ℤ 2) (ZMod 4)) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hom_card, Nat.card_eq_fintype_card]; decide
  · rw [hom_card, Nat.card_eq_fintype_card]; decide
  · rw [ext_card]
    exact quotient_card _ 1 (by rw [Nat.card_eq_fintype_card]; decide) (by simp)
  · rw [ext_card]
    exact quotient_card _ 2 (by rw [Nat.card_eq_fintype_card]; decide) (by simp)

/-- An injective map between groups with two elements is an isomorphism. -/
theorem bijective_of_two {X Y : Type*} (hX : Nat.card X = 2) (hY : Nat.card Y = 2) {v : X → Y}
    (h : Injective v) : Bijective v := by
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  exact h.bijective_of_nat_card_le (by omega)

/-- If the first of two maps in an exact sequence is surjective, the second is `0`. -/
theorem next_zero {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {v : X →ₗ[ℤ] Y} {w : Y →ₗ[ℤ] Z} (e : Exact v w) (h : Surjective v) : w = 0 :=
  LinearMap.ext fun y => (e y).mpr (h y)

/-- If the first of two maps in an exact sequence is `0`, the second is injective. -/
theorem next_injective {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {v : X →ₗ[ℤ] Y} {w : Y →ₗ[ℤ] Z} (e : Exact v w) (h : v = 0) : Injective w :=
  (injective_iff_map_eq_zero w).mpr fun y hy => by
    obtain ⟨x, rfl⟩ := (e y).mp hy
    rw [h, LinearMap.zero_apply]

/-- Step 2. The five maps are in turn an isomorphism, `0`, an isomorphism, `0`, an isomorphism. -/
theorem terms : ∃ δ : (ZMod 2 →ₗ[ℤ] ZMod 2) →ₗ[ℤ] Ext (times ℤ 2) (ZMod 2),
    (∀ f u, represents (times ℤ 2) mod2 (inl double red4 double_red f) (snd red4 f) u →
      δ f = cls (times ℤ 2) u) ∧
    Bijective (after (ZMod 2) double) ∧ after (ZMod 2) red4 = 0 ∧ Bijective δ ∧
    extMap (times ℤ 2) double = 0 ∧ Bijective (extMap (times ℤ 2) red4) := by
  obtain ⟨ik, ep, sp, -⟩ := CyclicExtensions.formula (ZMod 2) 2 (by decide)
  obtain ⟨-, ⟨δ, -, value, inj, e₁, e₂, e₃, e₄⟩, -⟩ :=
    six (times ℤ 2) mod2 double red4 ik ep sp double_injective double_red (red_surjective 4 _)
  obtain ⟨h2, h4, x2, x4⟩ := six_cards
  have b₁ := bijective_of_two h2 h4 inj
  have z₂ := next_zero e₁ b₁.2
  have b₃ := bijective_of_two h2 x2 (next_injective e₂ z₂)
  have z₄ := next_zero e₃ b₃.2
  exact ⟨δ, value, b₁, z₂, b₃, z₄, bijective_of_two x4 x2 (next_injective e₄ z₄)⟩

/-! ### Step 3: two lifts -/

/-- A lift of `f` would send `1` to an element of `ℤ/8` over `1` that `4` kills; the elements over `1`
are odd, and `4` times an odd number is not divisible by `8`. -/
theorem no_lift : ¬ ∃ h : ZMod 4 →ₗ[ℤ] ZMod 8, red8.comp h = red4 := by
  rintro ⟨h, hh⟩
  have above : red8 (h 1) = 1 := (DFunLike.congr_fun hh 1).trans (map_one (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)))
  have kill : 4 • h 1 = 0 := by
    rw [← map_nsmul, show 4 • (1 : ZMod 4) = 0 by decide, map_zero]
  have odd : ∀ b : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b = 1 → 4 • b ≠ 0 := by decide
  exact odd (h 1) above kill

/-- The extension of the pairs splits only if `f` can be lifted. -/
theorem lift_of_section {B C M : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup M]
    (g : B →ₗ[ℤ] C) (f : M →ₗ[ℤ] C) (s : M →ₗ[ℤ] pairs g f) (hs : ∀ x, snd g f (s x) = x) :
    ∃ h : M →ₗ[ℤ] B, g.comp h = f := by
  refine ⟨LinearMap.fst ℤ B M ∘ₗ (pairs g f).subtype ∘ₗ s, LinearMap.ext fun x => ?_⟩
  exact ((mem_pairs g f _).mp (s x).property).trans (congrArg f (hs x))

theorem subtype_exact {B C : Type*} [AddCommGroup B] [AddCommGroup C] (g : B →ₗ[ℤ] C) :
    Exact g.ker.subtype g := LinearMap.exact_subtype_ker_map g

/-- `x.mod.glue.staircase.solution`.
(a) For every integer `a` the map `k ↦ ak/6` is a homomorphism `χ : ℤ/6 → ℚ/ℤ`; `χ k = 0` if and only
if `6` divides `ak`; and `x = (a/6,1)` in `E_χ` lies over `1` and satisfies `6x = a`. For
`a = 0, 1, 2, 3` the kernels are `ℤ/6`, `0`, `{0,3}`, `{0,2,4}`, with `6, 1, 2, 3` elements, and the
middle groups `ℤ ⊕ ℤ/6`, `ℤ`, `ℤ ⊕ ℤ/2`, `ℤ ⊕ ℤ/3`.
(b) In the sequence of six terms for `M = ℤ/2` and `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` all groups have two
elements, and the maps are in turn an isomorphism, `0`, an isomorphism, `0`, an isomorphism.
(c) The reduction `ℤ/4 → ℤ/2` cannot be lifted along `ℤ/8 → ℤ/2`, and can be lifted along
`ℤ/4 → ℤ/2`. The two extensions of `ℤ/4`, by `2ℤ/8` and by `2ℤ/4`, consist of the pairs `(b,x)` with
`b ≡ x` modulo `2`; the first does not split, the second does. -/
theorem staircase :
    ((∀ a k : ℤ, chi a (k : ZMod 6) = ((a * k / 6 : ℚ) : Characters.Circle) ∧
        (chi a (k : ZMod 6) = 0 ↔ 6 ∣ a * k)) ∧
      (∀ a : ℤ, ∃ x : middle (chi a), x.val = ((a / 6 : ℚ), 1) ∧ proj (chi a) x = 1 ∧
        6 • x = incl (chi a) a) ∧
      ((∀ k, chi 0 k = 0) ∧ (∀ k, chi 1 k = 0 ↔ k = 0) ∧ (∀ k, chi 2 k = 0 ↔ k = 0 ∨ k = 3) ∧
        ∀ k, chi 3 k = 0 ↔ k = 0 ∨ k = 2 ∨ k = 4) ∧
      (Nat.card (chi 0).ker = 6 ∧ Nat.card (chi 1).ker = 1 ∧ Nat.card (chi 2).ker = 2 ∧
        Nat.card (chi 3).ker = 3) ∧
      Nonempty (middle (chi 0) ≃+ ℤ × ZMod 6) ∧ Nonempty (middle (chi 1) ≃+ ℤ) ∧
      Nonempty (middle (chi 2) ≃+ ℤ × ZMod 2) ∧ Nonempty (middle (chi 3) ≃+ ℤ × ZMod 3)) ∧
    ((Nat.card (ZMod 2 →ₗ[ℤ] ZMod 2) = 2 ∧ Nat.card (ZMod 2 →ₗ[ℤ] ZMod 4) = 2 ∧
        Nat.card (Ext (times ℤ 2) (ZMod 2)) = 2 ∧ Nat.card (Ext (times ℤ 2) (ZMod 4)) = 2) ∧
      ∃ δ : (ZMod 2 →ₗ[ℤ] ZMod 2) →ₗ[ℤ] Ext (times ℤ 2) (ZMod 2),
        (∀ f u, represents (times ℤ 2) mod2 (inl double red4 double_red f) (snd red4 f) u →
          δ f = cls (times ℤ 2) u) ∧
        Bijective (after (ZMod 2) double) ∧ after (ZMod 2) red4 = 0 ∧ Bijective δ ∧
        extMap (times ℤ 2) double = 0 ∧ Bijective (extMap (times ℤ 2) red4)) ∧
    ((¬ ∃ h : ZMod 4 →ₗ[ℤ] ZMod 8, red8.comp h = red4) ∧
      (∃ h : ZMod 4 →ₗ[ℤ] ZMod 4, red4.comp h = red4) ∧
      ((∀ (b : ZMod 8) (x : ZMod 4), (b, x) ∈ pairs red8 red4 ↔ b.val ≡ x.val [MOD 2]) ∧
        (∀ b, b ∈ red8.ker ↔ ∃ c, b = 2 * c) ∧
        Injective (inl _ red8 (subtype_exact red8) red4) ∧
        Exact (inl _ red8 (subtype_exact red8) red4) (snd red8 red4) ∧
        Surjective (snd red8 red4) ∧
        ¬ ∃ s : ZMod 4 →ₗ[ℤ] pairs red8 red4, ∀ x, snd red8 red4 (s x) = x) ∧
      ((∀ b x : ZMod 4, (b, x) ∈ pairs red4 red4 ↔ b.val ≡ x.val [MOD 2]) ∧
        (∀ b, b ∈ red4.ker ↔ ∃ c, b = 2 * c) ∧
        Injective (inl _ red4 (subtype_exact red4) red4) ∧
        Exact (inl _ red4 (subtype_exact red4) red4) (snd red4 red4) ∧
        Surjective (snd red4 red4) ∧
        ∃ s : ZMod 4 →ₗ[ℤ] pairs red4 red4, ∀ x, snd red4 red4 (s x) = x)) := by
  have c0 : Nat.card (chi 0).ker = 6 :=
    kernel_card 0 6 (by rw [Nat.card_eq_fintype_card]; decide)
  have c1 : Nat.card (chi 1).ker = 1 :=
    kernel_card 1 1 (by rw [Nat.card_eq_fintype_card]; decide)
  have c2 : Nat.card (chi 2).ker = 2 :=
    kernel_card 2 2 (by rw [Nat.card_eq_fintype_card]; decide)
  have c3 : Nat.card (chi 3).ker = 3 :=
    kernel_card 3 3 (by rw [Nat.card_eq_fintype_card]; decide)
  refine ⟨⟨fun a k => ⟨chi_apply a k, chi_eq_zero a k⟩, rule, ⟨?_, ?_, ?_, ?_⟩, ⟨c0, c1, c2, c3⟩,
    middle_group 0 6 c0, ?_, middle_group 2 2 c2, middle_group 3 3 c3⟩, ⟨six_cards, terms⟩,
    no_lift, ⟨LinearMap.id, LinearMap.comp_id _⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun k => (chi_kernel 0 k).mpr (by simp)
  · exact fun k => (chi_kernel 1 k).trans (by simp)
  · exact fun k => (chi_kernel 2 k).trans (by revert k; decide)
  · exact fun k => (chi_kernel 3 k).trans (by revert k; decide)
  · obtain ⟨e⟩ := middle_group 1 1 c1
    exact ⟨e.trans AddEquiv.prodUnique⟩
  · change ∀ (b : ZMod 8) (x : ZMod 4), ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x ↔ b.val ≡ x.val [MOD 2]
    decide
  · change ∀ b : ZMod 8, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b = 0 ↔ ∃ c, b = 2 * c
    decide
  · have e := pairs_extension red8.ker.subtype red8 Subtype.val_injective (subtype_exact red8)
      (red_surjective 8 _) red4
    exact ⟨e.1, e.2.1, e.2.2, fun ⟨s, hs⟩ => no_lift (lift_of_section red8 red4 s hs)⟩
  · change ∀ b x : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x ↔ b.val ≡ x.val [MOD 2]
    decide
  · change ∀ b : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b = 0 ↔ ∃ c, b = 2 * c
    decide
  · have e := pairs_extension red4.ker.subtype red4 Subtype.val_injective (subtype_exact red4)
      (red_surjective 4 _) red4
    -- The element `1` will do: the section is `x ↦ (x,x)`.
    exact ⟨e.1, e.2.1, e.2.2,
      (LinearMap.id.prod LinearMap.id).codRestrict _ fun _ => rfl, fun _ => rfl⟩

end Arche.Lessons.Next.N9Extensions.Staircase
