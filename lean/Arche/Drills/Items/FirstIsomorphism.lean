import Mathlib

/-! Certificates for the drills of `library/drills/grp.homs.first-isomorphism.yaml`.

`G ⧸ N` is the group of cosets of the normal subgroup `N`. For a homomorphism `f` the kernel is `f.ker`,
and the group of its values is `f.range`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.FirstIsomorphism

open scoped Pointwise

/-! ### What is left? -/

/-- The multiples of `(1, 2)` in `ℤ × ℤ`. -/
abbrev line : AddSubgroup (ℤ × ℤ) := AddSubgroup.zmultiples (1, 2)

/-- The homomorphism `(a, b) ↦ 2a - b` from `ℤ × ℤ` to `ℤ`. -/
def doubleLead : ℤ × ℤ →+ ℤ := 2 • AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

/-- Drill `grp.homs.first-isomorphism/leads-that-count-double`. The quotient of `ℤ × ℤ` by the multiples of
`(1, 2)` is isomorphic to `ℤ`. It is not isomorphic to `ℤ × ℤ`, nor to any group `C` with two elements, nor
to the product of `ℤ` with such a group. The map `(a, b) ↦ 2a - b` is a homomorphism, sends `(0, -1)` to `1`,
takes every whole number as a value, and is `0` exactly when `b = 2a`; its kernel is the subgroup of the
multiples of `(1, 2)`, and `(a, 2a) = a · (1, 2)`. -/
theorem leads_that_count_double :
    (Nonempty ((ℤ × ℤ) ⧸ line ≃+ ℤ) ∧ ¬ Nonempty ((ℤ × ℤ) ⧸ line ≃+ ℤ × ℤ) ∧
      (∀ (C : Type*) [AddGroup C], Nat.card C = 2 →
        ¬ Nonempty ((ℤ × ℤ) ⧸ line ≃+ C) ∧ ¬ Nonempty ((ℤ × ℤ) ⧸ line ≃+ ℤ × C))) ∧
    ((∀ a b : ℤ, doubleLead (a, b) = 2 * a - b) ∧ doubleLead (0, -1) = 1 ∧
      Function.Surjective doubleLead ∧ (∀ a b : ℤ, doubleLead (a, b) = 0 ↔ b = 2 * a) ∧
      (∀ a : ℤ, ((a, 2 * a) : ℤ × ℤ) = a • (1, 2)) ∧ doubleLead.ker = line) := by
  have hd : ∀ a b : ℤ, doubleLead (a, b) = 2 * a - b := fun a b => by simp [doubleLead]
  have surj : Function.Surjective doubleLead := fun m => ⟨(0, -m), by simp [hd]⟩
  have zero : ∀ a b : ℤ, doubleLead (a, b) = 0 ↔ b = 2 * a := fun a b => by rw [hd]; omega
  have mul : ∀ a : ℤ, ((a, 2 * a) : ℤ × ℤ) = a • (1, 2) := fun a => by
    ext <;> simp [mul_comm]
  have ker : doubleLead.ker = line := by
    ext ⟨a, b⟩
    rw [AddMonoidHom.mem_ker, zero, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro rfl; exact ⟨a, (mul a).symm⟩
    · rintro ⟨k, hk⟩
      rw [← mul, Prod.mk.injEq] at hk
      omega
  have iso : (ℤ × ℤ) ⧸ line ≃+ ℤ :=
    (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective doubleLead surj)
  refine ⟨⟨⟨iso⟩, ?_, fun C _ hC => ⟨?_, ?_⟩⟩, hd, by simp [hd], surj, zero, mul, ker⟩
  · rintro ⟨f⟩
    let g : ℤ ≃+ ℤ × ℤ := iso.symm.trans f
    have hg : ∀ m : ℤ, g m = m • g 1 := fun m => by rw [← map_zsmul]; simp
    obtain ⟨m, hm⟩ := g.surjective (1, 0)
    obtain ⟨n, hn⟩ := g.surjective (0, 1)
    rw [hg] at hm hn
    have a1 : m * (g 1).1 = 1 := by simpa using congrArg Prod.fst hm
    have a2 : m * (g 1).2 = 0 := by simpa using congrArg Prod.snd hm
    have b2 : n * (g 1).2 = 1 := by simpa using congrArg Prod.snd hn
    rcases mul_eq_zero.1 a2 with h | h
    · simp [h] at a1
    · simp [h] at b2
  · rintro ⟨f⟩
    have : Nat.card ℤ = 2 := (Nat.card_congr (iso.symm.trans f).toEquiv).trans hC
    simp at this
  · rintro ⟨f⟩
    let g : ℤ × C ≃+ ℤ := f.symm.trans iso
    have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨c, hc⟩ := exists_ne (0 : C)
    have h2 : 2 • c = 0 := hC ▸ card_nsmul_eq_zero'
    have h : 2 • g (0, c) = 0 := by
      rw [← map_nsmul, show 2 • ((0, c) : ℤ × C) = 0 by ext <;> simp [h2], map_zero]
    have h0 : g (0, c) = 0 := by simpa using h
    exact hc (congrArg Prod.snd ((map_eq_zero_iff g g.injective).1 h0))

/-- The circle: the complex numbers with absolute value `1`, as a subgroup of the complex numbers except `0`
under multiplication. -/
def circle : Subgroup ℂˣ where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ‖(a : ℂ)‖ = 1 at ha
    change ‖(b : ℂ)‖ = 1 at hb
    simp [ha, hb]
  inv_mem' {a} ha := by
    change ‖(a : ℂ)‖ = 1 at ha
    simp [ha]

/-- The positive real numbers, as a subgroup of the real numbers except `0` under multiplication. -/
def positives : Subgroup ℝˣ where
  carrier := {x | 0 < (x : ℝ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simpa using mul_pos ha hb
  inv_mem' {a} ha := by simpa using ha

/-- The positive real numbers, as a subgroup of the complex numbers except `0` under multiplication. -/
def positiveReals : Subgroup ℂˣ where
  carrier := {z | ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    exact ⟨r * s, mul_pos hr hs, by simp [ha, hb]⟩
  inv_mem' := by
    rintro a ⟨r, hr, ha⟩
    exact ⟨r⁻¹, inv_pos.2 hr, by simp [ha]⟩

/-- The subgroup of the positive real numbers among the complex numbers except `0` is isomorphic to the
subgroup of the positive real numbers among the real numbers except `0`: it is the same group. -/
theorem positiveReals_equiv : Nonempty (positives ≃* positiveReals) := by
  let f : positives →* ℂˣ := (Units.map (Complex.ofRealHom : ℝ →* ℂ)).comp positives.subtype
  have hf : ∀ x : positives, (f x : ℂ) = (((x : ℝˣ) : ℝ) : ℂ) := fun _ => rfl
  have inj : Function.Injective f := fun x y h => by
    have : (((x : ℝˣ) : ℝ) : ℂ) = (((y : ℝˣ) : ℝ) : ℂ) := congrArg Units.val h
    ext
    exact_mod_cast this
  have ran : f.range = positiveReals := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨((x : ℝˣ) : ℝ), x.2, hf x⟩
    · rintro ⟨r, hr, hz⟩
      exact ⟨⟨.mk0 r hr.ne', hr⟩, Units.ext hz.symm⟩
  exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr ran)⟩

/-- The direction `z ↦ z / |z|`, a homomorphism from the complex numbers except `0` to the circle. -/
noncomputable def direction : ℂˣ →* circle where
  toFun z := ⟨.mk0 ((z : ℂ) / (‖(z : ℂ)‖ : ℝ))
    (div_ne_zero z.ne_zero (by exact_mod_cast norm_ne_zero_iff.2 z.ne_zero)), by
      change ‖(z : ℂ) / (‖(z : ℂ)‖ : ℝ)‖ = 1
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.ne_zero)]⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    simp [mul_div_mul_comm]

/-- The number `i`, as a member of the group of complex numbers except `0`. -/
noncomputable def i : ℂˣ := .mk0 Complex.I Complex.I_ne_zero

/-- The square of `i` is `-1`. -/
theorem i_mul_i : i * i = -1 := by ext; simp [i]

/-- A real number except `0` whose fourth power is `1` has the square `1`. -/
theorem real_fourth_power (x : ℝˣ) (h : x ^ 4 = 1) : x ^ 2 = 1 := by
  have h' : (x : ℝ) ^ 4 = 1 := by simpa using congrArg Units.val h
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  nlinarith [sq_nonneg (x : ℝ)]

/-- Drill `grp.homs.first-isomorphism/directions-of-numbers`. The quotient of the complex numbers except `0`
by the positive real numbers is isomorphic to the circle, and neither to the group of positive real numbers
nor to the group of real numbers except `0`. The map `z ↦ z / |z|` is a homomorphism, two numbers lie in the
same coset exactly when it sends them to the same value, it sends just the positive real numbers to `1`, and
its values are the whole circle. The circle contains `i`, with `i⁴ = 1` and `i² ≠ 1`. In the other two groups
every element with the fourth power `1` has the square `1`. -/
theorem directions_of_numbers :
    (Nonempty (ℂˣ ⧸ positiveReals ≃* circle) ∧ ¬ Nonempty (ℂˣ ⧸ positiveReals ≃* positiveReals) ∧
      ¬ Nonempty (ℂˣ ⧸ positiveReals ≃* ℝˣ)) ∧
    ((∀ z : ℂˣ, ((direction z : ℂˣ) : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℝ)) ∧
      (∀ z w : ℂˣ, z • (positiveReals : Set ℂˣ) = w • (positiveReals : Set ℂˣ) ↔
        direction z = direction w) ∧
      direction.ker = positiveReals ∧ Function.Surjective direction) ∧
    ((∃ z : circle, ((z : ℂˣ) : ℂ) = Complex.I ∧ z ^ 4 = 1 ∧ z ^ 2 ≠ 1) ∧
      (∀ x : positiveReals, x ^ 4 = 1 → x ^ 2 = 1) ∧ ∀ x : ℝˣ, x ^ 4 = 1 → x ^ 2 = 1) := by
  have hd : ∀ z : ℂˣ, ((direction z : ℂˣ) : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℝ) := fun _ => rfl
  have surj : Function.Surjective direction := by
    rintro ⟨z, hz⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    refine ⟨z, ?_⟩
    ext
    rw [hd, hz']
    simp
  have ker : direction.ker = positiveReals := by
    ext z
    have h0 : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 z.ne_zero
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff, hd]
    change (z : ℂ) / (‖(z : ℂ)‖ : ℝ) = 1 ↔ ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r
    rw [div_eq_one_iff_eq h0]
    constructor
    · exact fun h => ⟨_, norm_pos_iff.2 z.ne_zero, h⟩
    · rintro ⟨r, hr, h⟩
      rw [h, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have cosets : ∀ z w : ℂˣ, z • (positiveReals : Set ℂˣ) = w • (positiveReals : Set ℂˣ) ↔
      direction z = direction w := by
    intro z w
    rw [← ker, leftCoset_eq_iff, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  have iso : ℂˣ ⧸ positiveReals ≃* circle :=
    (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective direction surj)
  have circ : ∃ z : circle, ((z : ℂˣ) : ℂ) = Complex.I ∧ z ^ 4 = 1 ∧ z ^ 2 ≠ 1 := by
    refine ⟨⟨i, by change ‖Complex.I‖ = 1; simp⟩, rfl, ?_, fun h => ?_⟩
    · ext
      change Complex.I ^ 4 = 1
      exact Complex.I_pow_four
    · have : Complex.I ^ 2 = 1 := congrArg (fun z : circle => ((z : ℂˣ) : ℂ)) h
      rw [Complex.I_sq] at this
      norm_num at this
  have pos : ∀ x : positiveReals, x ^ 4 = 1 → x ^ 2 = 1 := by
    obtain ⟨e⟩ := positiveReals_equiv
    intro x h
    have h1 : (e.symm x) ^ 4 = 1 := by rw [← map_pow, h, map_one]
    have h2 : (e.symm x) ^ 2 = 1 := Subtype.ext (real_fourth_power _ (congrArg Subtype.val h1))
    exact e.symm.injective (by rw [map_pow, h2, map_one])
  have no : ∀ (A : Type) [Group A], (∀ x : A, x ^ 4 = 1 → x ^ 2 = 1) →
      ¬ Nonempty (ℂˣ ⧸ positiveReals ≃* A) := by
    rintro A _ hA ⟨f⟩
    obtain ⟨z, -, h4, h2⟩ := circ
    let g := iso.symm.trans f
    exact h2 (g.injective (by
      rw [map_pow, map_one]
      exact hA _ (by rw [← map_pow, h4, map_one])))
  exact ⟨⟨⟨iso⟩, no _ pos, no _ real_fourth_power⟩, ⟨hd, cosets, ker, surj⟩, circ, pos,
    real_fourth_power⟩

/-- The subgroup `{1, -1}` of the real numbers except `0` under multiplication. -/
def signs : Subgroup ℝˣ where
  carrier := {1, -1}
  one_mem' := .inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

/-- `f` is given by the formula `r`, for all real numbers except `0`. -/
def GivenBy (f : ℝˣ →* ℝˣ) (r : ℝ → ℝ) : Prop := ∀ x : ℝˣ, ((f x : ℝˣ) : ℝ) = r x

/-- Drill `grp.homs.first-isomorphism/which-map-shows-it`. All maps go from the real numbers except `0` to
the same group. Among the four formulas exactly `|x|` and `x²` give a homomorphism with the kernel `{1, -1}`.
Each of these two has exactly the positive numbers as values, so the quotient by `{1, -1}` is isomorphic to
the group of positive numbers. The formula `x³` gives a homomorphism with the kernel `{1}`. The formula
`|x| + 1` gives no homomorphism, and it sends `1` to `2`. -/
theorem which_map_shows_it :
    ((∃ f, GivenBy f (fun x => |x|) ∧ f.ker = signs) ∧ (∃ f, GivenBy f (fun x => x ^ 2) ∧ f.ker = signs) ∧
      (¬ ∃ f, GivenBy f (fun x => x ^ 3) ∧ f.ker = signs) ∧
      ¬ ∃ f, GivenBy f (fun x => |x| + 1) ∧ f.ker = signs) ∧
    ((∀ f, GivenBy f (fun x => |x|) → f.range = positives) ∧
      (∀ f, GivenBy f (fun x => x ^ 2) → f.range = positives) ∧
      Nonempty (ℝˣ ⧸ signs ≃* positives)) ∧
    ((∃ f, GivenBy f (fun x => x ^ 3)) ∧ ∀ f, GivenBy f (fun x => x ^ 3) → f.ker = ⊥) ∧
    ((¬ ∃ f, GivenBy f (fun x => |x| + 1)) ∧ |(1 : ℝ)| + 1 = 2) := by
  have hs : ∀ x : ℝˣ, x ∈ signs ↔ (x : ℝ) = 1 ∨ (x : ℝ) = -1 := by
    intro x
    change x = 1 ∨ x = -1 ↔ _
    rw [Units.ext_iff, Units.ext_iff, Units.val_neg, Units.val_one]
  have hk : ∀ f r, GivenBy f r → ∀ x : ℝˣ, x ∈ f.ker ↔ r x = 1 := by
    intro f r h x
    rw [MonoidHom.mem_ker, Units.ext_iff, h x, Units.val_one]
  let f1 : ℝˣ →* ℝˣ := Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom
  have h1 : GivenBy f1 (fun x => |x|) := fun x => rfl
  have h2 : GivenBy (powMonoidHom 2) (fun x => x ^ 2) := fun x => by simp
  have h3 : GivenBy (powMonoidHom 3) (fun x => x ^ 3) := fun x => by simp
  have k1 : f1.ker = signs := by
    ext x
    rw [hk _ _ h1, hs, abs_eq zero_le_one]
  have k2 : (powMonoidHom 2 : ℝˣ →* ℝˣ).ker = signs := by
    ext x
    rw [hk _ _ h2, hs]
    simp
  have k3 : ∀ f, GivenBy f (fun x => x ^ 3) → f.ker = ⊥ := by
    intro f h
    ext x
    rw [hk _ _ h, Subgroup.mem_bot, Units.ext_iff, Units.val_one]
    exact ⟨fun e => (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective (by simpa using e),
      fun e => by simp [e]⟩
  have r1 : ∀ f, GivenBy f (fun x => |x|) → f.range = positives := by
    intro f h
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change 0 < ((f x : ℝˣ) : ℝ)
      rw [h x]
      exact abs_pos.2 x.ne_zero
    · intro hy
      exact ⟨y, by ext; rw [h y]; exact abs_of_pos hy⟩
  have r2 : ∀ f, GivenBy f (fun x => x ^ 2) → f.range = positives := by
    intro f h
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change 0 < ((f x : ℝˣ) : ℝ)
      rw [h x]
      exact sq_pos_of_ne_zero x.ne_zero
    · intro hy
      have hy' : 0 < (y : ℝ) := hy
      refine ⟨.mk0 (√(y : ℝ)) (Real.sqrt_ne_zero'.2 hy'), ?_⟩
      ext
      rw [h]
      exact Real.sq_sqrt hy'.le
  have n4 : ¬ ∃ f, GivenBy f (fun x => |x| + 1) := by
    rintro ⟨f, h⟩
    have := h 1
    rw [map_one] at this
    norm_num at this
  refine ⟨⟨⟨f1, h1, k1⟩, ⟨_, h2, k2⟩, ?_, fun ⟨f, h, _⟩ => n4 ⟨f, h⟩⟩, ⟨r1, r2, ?_⟩, ⟨⟨_, h3⟩, k3⟩, n4,
    by norm_num⟩
  · rintro ⟨f, h, k⟩
    have : (-1 : ℝˣ) ∈ (⊥ : Subgroup ℝˣ) := by
      rw [← k3 f h, k]
      exact .inr rfl
    have : (-1 : ℝ) = 1 := congrArg Units.val (Subgroup.mem_bot.1 this)
    norm_num at this
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq k1.symm).trans
      ((QuotientGroup.quotientKerEquivRange f1).trans (MulEquiv.subgroupCongr (r1 f1 h1)))⟩

/-! ### How large can it be? -/

/-- Drill `grp.homs.first-isomorphism/common-divisors`. For every homomorphism from a group with `24` elements
to a group with `36` elements, the number of values is not `8` and not `18`; it divides `24`, since it is `24`
divided by the size of the kernel, it divides `36`, and so it divides `12`. The numbers `4` and `12` do occur,
for homomorphisms between the cyclic groups `ℤ/24` and `ℤ/36`. And `8` does not divide `36`, `18` does not
divide `24`. -/
theorem common_divisors :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H), Nat.card G = 24 → Nat.card H = 36 →
      Nat.card f.range ≠ 8 ∧ Nat.card f.range ≠ 18 ∧ Nat.card f.range = 24 / Nat.card f.ker ∧
      Nat.card f.range ∣ 24 ∧ Nat.card f.range ∣ 36 ∧ Nat.card f.range ∣ 12) ∧
    (Nat.card (ZMod 24) = 24 ∧ Nat.card (ZMod 36) = 36 ∧
      (∃ f : ZMod 24 →+ ZMod 36, Nat.card f.range = 4) ∧
      ∃ f : ZMod 24 →+ ZMod 36, Nat.card f.range = 12) ∧
    (¬ 8 ∣ 36 ∧ ¬ 18 ∣ 24) := by
  refine ⟨fun G H _ _ f hG hH => ?_, ⟨by simp, by simp, ?_, ?_⟩, by norm_num, by norm_num⟩
  · have a : Nat.card f.range ∣ 24 := hG ▸ Subgroup.card_range_dvd f
    have b : Nat.card f.range ∣ 36 := hH ▸ Subgroup.card_subgroup_dvd_card f.range
    have c : Nat.card f.range * Nat.card f.ker = 24 := by
      rw [← hG, Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
    have d : 0 < Nat.card f.ker := Nat.pos_of_ne_zero fun h => by rw [h] at c; omega
    refine ⟨fun h => ?_, fun h => ?_, (Nat.div_eq_of_eq_mul_left d c.symm).symm, a, b,
      Nat.dvd_gcd a b⟩
    · rw [h] at b; norm_num at b
    · rw [h] at a; norm_num at a
  · refine ⟨ZMod.lift 24 ⟨(zmultiplesHom (ZMod 36)) 9, by decide⟩, ?_⟩
    rw [Nat.card_eq_fintype_card]
    decide
  · refine ⟨ZMod.lift 24 ⟨(zmultiplesHom (ZMod 36)) 3, by decide⟩, ?_⟩
    rw [Nat.card_eq_fintype_card]
    decide

/-- Drill `grp.homs.first-isomorphism/nothing-in-common`. Every homomorphism from a group with `15` elements
to a group with `14` elements sends everything to the identity. The number of its values divides `15` and
`14`, so it is `1`. -/
theorem nothing_in_common {G H : Type*} [Group G] [Group H] (hG : Nat.card G = 15)
    (hH : Nat.card H = 14) (f : G →* H) :
    (∀ a : G, f a = 1) ∧
      Nat.card f.range ∣ 15 ∧ Nat.card f.range ∣ 14 ∧ Nat.card f.range = 1 := by
  have a : Nat.card f.range ∣ 15 := hG ▸ Subgroup.card_range_dvd f
  have b : Nat.card f.range ∣ 14 := hH ▸ Subgroup.card_subgroup_dvd_card f.range
  have c : Nat.card f.range = 1 := Nat.dvd_one.1 (Nat.dvd_gcd a b)
  refine ⟨fun x => ?_, a, b, c⟩
  have h : f.range = ⊥ := Subgroup.card_eq_one.1 c
  exact Subgroup.mem_bot.1 (h ▸ MonoidHom.mem_range.2 ⟨x, rfl⟩)

/-- Drill `grp.homs.first-isomorphism/infinite-to-finite`. A homomorphism from an infinite group to a finite
group has an infinite kernel. For every homomorphism the cosets of the kernel correspond to the values, and
each coset corresponds to the kernel. If the target is finite, there are finitely many cosets, and if the
kernel were finite too, the whole group would be. -/
theorem infinite_to_finite {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (Infinite G → Finite H → Infinite f.ker) ∧
    Nonempty (G ⧸ f.ker ≃ Set.range f) ∧
    (∀ a : G, Nonempty ((a • (f.ker : Set G) : Set G) ≃ f.ker)) ∧
    (Finite H → Finite (G ⧸ f.ker)) ∧
    (Finite H → Finite f.ker → Finite G) := by
  have e : G ⧸ f.ker ≃ Set.range f := (QuotientGroup.quotientKerEquivRange f).toEquiv
  have q : Finite H → Finite (G ⧸ f.ker) := fun _ => Finite.of_equiv _ e.symm
  have all : Finite H → Finite f.ker → Finite G := fun h _ => by
    have := q h
    exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := f.ker)).symm
  refine ⟨fun hG hH => ?_, ⟨e⟩, fun a => ⟨Subgroup.leftCosetEquivSubgroup a⟩, q, all⟩
  by_contra h
  exact not_finite_iff_infinite.2 hG (all hH (not_infinite_iff_finite.1 h))

/-! ### What does it not say? -/

/-- For the trivial subgroup and the homomorphism that sends everything to the identity: `G/{e}` is a copy of
`G`, there is one value, and if `G` has more than one element, then `G/{e}` is not isomorphic to the group of
values. -/
theorem trivial_kernel_example (G H : Type*) [Group G] [Group H] :
    Nonempty (G ⧸ (⊥ : Subgroup G) ≃* G) ∧ Nat.card (1 : G →* H).range = 1 ∧
      (Nontrivial G → ¬ Nonempty (G ⧸ (⊥ : Subgroup G) ≃* (1 : G →* H).range)) := by
  have c : Nat.card (1 : G →* H).range = 1 := by simp [MonoidHom.range_one]
  refine ⟨⟨QuotientGroup.quotientBot⟩, c, fun _ ⟨e⟩ => ?_⟩
  have := (Nat.card_eq_one_iff_unique.1 c).1
  have : Subsingleton G := (QuotientGroup.quotientBot.symm.trans e).toEquiv.subsingleton
  exact not_subsingleton G this

/-- Drill `grp.homs.first-isomorphism/too-small-a-subgroup`. Let `N` be a normal subgroup of `G` inside the
kernel of `f`.

First part, for all groups: the first three lines are right. If `aN = bN`, then `a = bn` with `n ∈ N` and
`f(a) = f(b)f(n) = f(b)`; and there is a homomorphism `g` on `G/N` with `g(aN) = f(a)`, which reaches exactly
the values of `f`. From `g(aN) = e` one gets exactly that `a` lies in the kernel. The fifth line would follow
from the fourth. The homomorphism `g` is injective exactly when `N` is the whole kernel.

Second part: the fourth line does not follow, and neither is the result true in general.

Third part, the example: let `N = {e}` and let `f` send everything to `e`. Then `G/N` is a copy of `G`, there
is one value, and if `G` has more than one element, then `G/N` is not isomorphic to the group of values. -/
theorem too_small_a_subgroup :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal], N ≤ f.ker →
      (∀ a b : G, a • (N : Set G) = b • (N : Set G) →
        ∃ n ∈ N, a = b * n ∧ f a = f b * f n ∧ f b * f n = f b) ∧
      ∃ g : G ⧸ N →* H, (∀ a : G, g a = f a) ∧ g.range = f.range ∧
        (∀ a : G, g a = 1 ↔ a ∈ f.ker) ∧
        ((∀ a : G, g a = 1 → a • (N : Set G) = N) →
          Function.Injective g ∧ Nonempty (G ⧸ N ≃* f.range)) ∧
        (Function.Injective g ↔ N = f.ker)) ∧
    ((¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal], N ≤ f.ker →
        ∀ a : G, f a = 1 → a • (N : Set G) = N) ∧
      ¬ ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal], N ≤ f.ker →
        Nonempty (G ⧸ N ≃* f.range)) ∧
    (∀ (G H : Type*) [Group G] [Group H], Nonempty (G ⧸ (⊥ : Subgroup G) ≃* G) ∧
      Nat.card (1 : G →* H).range = 1 ∧
      (Nontrivial G → ¬ Nonempty (G ⧸ (⊥ : Subgroup G) ≃* (1 : G →* H).range))) := by
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, fun G H _ _ => trivial_kernel_example G H⟩
  · intro G H _ _ f N _ hN
    have coset : ∀ a : G, a • (N : Set G) = N ↔ (a : G ⧸ N) = 1 := by
      intro a
      rw [QuotientGroup.eq_one_iff]
      refine ⟨fun h => ?_, fun h => leftCoset_mem_leftCoset N h⟩
      have : a • (1 : G) ∈ a • (N : Set G) := Set.smul_mem_smul_set N.one_mem
      rw [h] at this
      simpa using this
    have hg : ∀ a : G, QuotientGroup.lift N f hN a = f a := fun a => rfl
    have hr : (QuotientGroup.lift N f hN).range = f.range := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    have inj : (∀ a : G, QuotientGroup.lift N f hN a = 1 → (a : G ⧸ N) = 1) →
        Function.Injective (QuotientGroup.lift N f hN) := by
      intro h
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      exact h a hq
    refine ⟨fun a b h => ?_, QuotientGroup.lift N f hN, hg, hr, fun a => ?_, fun h => ?_, ?_, ?_⟩
    · have ha : a ∈ b • (N : Set G) := h ▸ ⟨1, N.one_mem, by simp⟩
      obtain ⟨n, hn, rfl⟩ := ha
      exact ⟨n, hn, rfl, map_mul f b n, by rw [MonoidHom.mem_ker.1 (hN hn), mul_one]⟩
    · rw [hg, MonoidHom.mem_ker]
    · have i := inj fun a ha => (coset a).1 (h a ha)
      exact ⟨i, ⟨(MonoidHom.ofInjective i).trans (MulEquiv.subgroupCongr hr)⟩⟩
    · intro i
      refine le_antisymm hN fun a ha => (QuotientGroup.eq_one_iff a).1 (i ?_)
      rw [hg, map_one]
      exact ha
    · intro e
      refine inj fun a ha => (QuotientGroup.eq_one_iff a).2 ?_
      rw [e]
      exact ha
  · have := h (Multiplicative ℤ) (Multiplicative ℤ) 1 ⊥ bot_le (Multiplicative.ofAdd 1) rfl
    have m : Multiplicative.ofAdd (1 : ℤ) ∈
        Multiplicative.ofAdd (1 : ℤ) • ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) :=
      ⟨1, Subgroup.one_mem _, by simp⟩
    rw [this] at m
    exact absurd (Subgroup.mem_bot.1 m) (by decide)
  · exact (trivial_kernel_example (Multiplicative ℤ) (Multiplicative ℤ)).2.2 inferInstance (h _ _ 1 ⊥ bot_le)

/-- The numbers `1, -1, i, -i` under multiplication. -/
noncomputable def fourth : Subgroup ℂˣ where
  carrier := {1, -1, i, -i}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> simp [i_mul_i]
  inv_mem' := by
    have h : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, i_mul_i, neg_neg])
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [h]

/-- The homomorphism `z ↦ z²` on the group `1, -1, i, -i`. -/
noncomputable def square : fourth →* fourth := powMonoidHom 2

/-- Drill `grp.homs.first-isomorphism/put-together-again`. A finite group need not be isomorphic to the product
of the kernel and the group of values of a homomorphism on it, though this product always has the right number
of elements. The example is that of the explanation: on the group of `1, -1, i, -i` the kernel and the values
of `z ↦ z²` are both `{1, -1}`, every element of the product of the two is its own inverse, `i · i = -1` is not
`1`, and so the product is not isomorphic to the group. -/
theorem put_together_again :
    (¬ ∀ (G H : Type) [Group G] [Finite G] [Group H] (f : G →* H), Nonempty (G ≃* f.ker × f.range)) ∧
    (∀ (G H : Type*) [Group G] [Finite G] [Group H] (f : G →* H),
      Nat.card (f.ker × f.range) = Nat.card G) ∧
    (Finite fourth ∧ (∀ z : fourth, ((square z : fourth) : ℂˣ) = (z : ℂˣ) ^ 2) ∧
      (∀ z : fourth, z ∈ square.ker ↔ (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1) ∧
      (∀ z : fourth, z ∈ square.range ↔ (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1) ∧
      (∀ p : square.ker × square.range, p * p = 1) ∧
      (i ∈ fourth ∧ i * i = -1 ∧ (-1 : ℂˣ) ≠ 1) ∧
      ¬ Nonempty (fourth ≃* square.ker × square.range)) := by
  have fin : Finite fourth := by
    change Finite ({1, -1, i, -i} : Set ℂˣ)
    infer_instance
  have neg : (-1 : ℂˣ) ≠ 1 := fun h => by
    have : (-1 : ℂ) = 1 := congrArg Units.val h
    norm_num at this
  have hq : ∀ z : fourth, ((square z : fourth) : ℂˣ) = (z : ℂˣ) ^ 2 := fun z => rfl
  have hi : i ∈ fourth := .inr (.inr (.inl rfl))
  have hker : ∀ z : fourth, z ∈ square.ker ↔ (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1 := by
    intro z
    rw [MonoidHom.mem_ker, Subtype.ext_iff, hq, Units.ext_iff, Units.ext_iff, Units.ext_iff]
    simp
  have hran : ∀ z : fourth, z ∈ square.range ↔ (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1 := by
    intro z
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      rw [hq]
      change w ^ 2 = 1 ∨ w ^ 2 = -1
      rcases hw with rfl | rfl | rfl | rfl <;> simp [pow_two, i_mul_i]
    · rintro (h | h)
      · exact ⟨1, Subtype.ext (by rw [map_one, h]; rfl)⟩
      · exact ⟨⟨i, hi⟩, Subtype.ext (by rw [hq, h, pow_two, i_mul_i])⟩
  have own : ∀ z : fourth, (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1 → z * z = 1 := by
    intro z h
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul]
    rcases h with h | h <;> simp [h]
  have prod : ∀ p : square.ker × square.range, p * p = 1 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact Prod.ext (Subtype.ext (own a ((hker a).1 ha))) (Subtype.ext (own b ((hran b).1 hb)))
  have no : ¬ Nonempty (fourth ≃* square.ker × square.range) := by
    rintro ⟨e⟩
    have h : (⟨i, hi⟩ : fourth) * ⟨i, hi⟩ = 1 := e.injective (by rw [map_mul, prod, map_one])
    exact neg (i_mul_i.symm.trans (congrArg Subtype.val h))
  refine ⟨fun h => no (h _ _ square), fun G H _ _ _ f => ?_, fin, hq, hker, hran, prod,
    ⟨hi, i_mul_i, neg⟩, no⟩
  rw [Nat.card_prod, Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]

/-- A group `C` with two elements has two homomorphisms to `C × C` with the kernel `{e}` and with different
values: `a ↦ (a, e)` and `a ↦ (e, a)`. -/
theorem two_copies (C : Type*) [Group C] (hC : Nat.card C = 2) : ∃ f g : C →* C × C,
    (∀ a, f a = (a, 1)) ∧ (∀ a, g a = (1, a)) ∧ f.ker = ⊥ ∧ g.ker = ⊥ ∧
      Set.range f ≠ Set.range g := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  refine ⟨MonoidHom.inl C C, MonoidHom.inr C C, fun a => rfl, fun a => rfl,
    (MonoidHom.ker_eq_bot_iff _).2 fun a b h => congrArg Prod.fst h,
    (MonoidHom.ker_eq_bot_iff _).2 fun a b h => congrArg Prod.snd h, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h.subset ⟨c, rfl⟩
  exact hc (congrArg Prod.fst ha).symm

/-- Drill `grp.homs.first-isomorphism/same-kernel`. If two homomorphisms from `G` to `H` have the same
kernel, then their groups of values are isomorphic, since both are isomorphic to `G` divided by this kernel.
The values themselves need not be the same subgroup of `H`. The example works for every group `C` with two
elements: `a ↦ (a, e)` and `a ↦ (e, a)` are homomorphisms from `C` to `C × C`, both have the kernel `{e}`, and
their values differ. -/
theorem same_kernel :
    (∀ (G H : Type*) [Group G] [Group H] (f g : G →* H), f.ker = g.ker →
      Nonempty (f.range ≃* g.range) ∧
      Nonempty (G ⧸ f.ker ≃* f.range) ∧ Nonempty (G ⧸ f.ker ≃* g.range)) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f g : G →* H), f.ker = g.ker → f.range = g.range) ∧
    (∀ (C : Type*) [Group C], Nat.card C = 2 → ∃ f g : C →* C × C,
      (∀ a, f a = (a, 1)) ∧ (∀ a, g a = (1, a)) ∧ f.ker = ⊥ ∧ g.ker = ⊥ ∧
      Set.range f ≠ Set.range g) := by
  refine ⟨fun G H _ _ f g h => ?_, fun h => ?_, fun C _ hC => two_copies C hC⟩
  · have e1 := QuotientGroup.quotientKerEquivRange f
    have e2 := (QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange g)
    exact ⟨⟨e1.symm.trans e2⟩, ⟨e1⟩, ⟨e2⟩⟩
  · obtain ⟨f, g, -, -, hf, hg, hne⟩ := two_copies (Multiplicative (ZMod 2)) (by simp)
    refine hne ?_
    rw [← MonoidHom.coe_range, ← MonoidHom.coe_range, h _ _ f g (hf.trans hg.symm)]

end Arche.Drills.Items.FirstIsomorphism
