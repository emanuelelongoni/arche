import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Which groups tell all homomorphisms apart

`cat.looks.places-for-groups.proof` and `x.cat.looks.which-places.solution`. Groups lie in any universe
`u` and are written multiplicatively, so the additive group `ℤ` is `Z = ULift (Multiplicative ℤ)`. The
objects are the bundled groups `GrpCat`, and the arrows are written as homomorphisms `X →* Y`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.PlacesForGroups

universe u

/-! ### The property -/

/-- In the category of the groups with the property `C` and all homomorphisms between them, the groups
with the property `F` separate: any two different parallel arrows differ after an arrow from one of
them. -/
def Separates (C F : GrpCat.{u} → Prop) : Prop :=
  ∀ X Y : GrpCat.{u}, C X → C Y → ∀ f g : X →* Y, f ≠ g →
    ∃ S : GrpCat.{u}, F S ∧ ∃ s : S →* X, f.comp s ≠ g.comp s

/-- The object `S` separates alone. -/
def IsSeparator (C : GrpCat.{u} → Prop) (S : GrpCat.{u}) : Prop := Separates C (· = S)

/-- A separator `S` gives an arrow from `S` itself. -/
theorem IsSeparator.arrow {C : GrpCat.{u} → Prop} {S : GrpCat.{u}} (h : IsSeparator C S)
    (X Y : GrpCat.{u}) (hX : C X) (hY : C Y) (f g : X →* Y) (hfg : f ≠ g) :
    ∃ s : S →* X, f.comp s ≠ g.comp s := by
  obtain ⟨_, rfl, s, hs⟩ := h X Y hX hY f g hfg
  exact ⟨s, hs⟩

/-- Every group is allowed. -/
def All : GrpCat.{u} → Prop := fun _ => True

/-- The finite groups. -/
def Fin' : GrpCat.{u} → Prop := fun G => Finite G

/-- The integers. -/
abbrev Z : Type u := ULift.{u} (Multiplicative ℤ)

/-- The number `k` as an element of `Z`. -/
def num (k : ℤ) : Z.{u} := ⟨Multiplicative.ofAdd k⟩

/-- The integer that an element of `Z` is. -/
def value (z : Z.{u}) : ℤ := z.down.toAdd

theorem value_mul (a b : Z.{u}) : value (a * b) = value a + value b := rfl

theorem value_pow (a : Z.{u}) (n : ℕ) : value (a ^ n) = n * value a := by
  change (a.down ^ n).toAdd = _
  rw [toAdd_pow, nsmul_eq_mul]; rfl

theorem value_eq_zero {a : Z.{u}} (h : value a = 0) : a = 1 := ULift.down_injective h

/-- The identity of `ℤ` and the homomorphism that sends everything to `0` are different. -/
theorem id_ne_trivial : MonoidHom.id Z.{u} ≠ 1 := fun h =>
  one_ne_zero (α := ℤ) (congrArg value (DFunLike.congr_fun h (num 1)))

/-! ### Step 1 -/

/-- A nontrivial homomorphism to `ℤ` has the image `m ℤ` with `m ≠ 0`; divided by `m` it is onto. -/
theorem onto_of_nontrivial {S : Type u} [Group S] (s : S →* Z.{u}) (hs : s ≠ 1) :
    ∃ π : S →* Multiplicative ℤ, Function.Surjective π := by
  -- the image, as a subgroup of the integers
  let I : AddSubgroup ℤ :=
    { carrier := {k | ∃ x, value (s x) = k}
      zero_mem' := ⟨1, by rw [map_one]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, by rw [map_mul, value_mul]⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, by rw [map_inv]; rfl⟩ }
  obtain ⟨⟨m, x₀, hx₀⟩, hm⟩ := (AddSubgroup.isAddCyclic I).exists_generator
  have dvd : ∀ x, m ∣ value (s x) := fun x => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hm ⟨value (s x), x, rfl⟩)
    exact ⟨k, by simpa [mul_comm] using (congrArg Subtype.val hk).symm⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hs (MonoidHom.ext fun x => value_eq_zero (zero_dvd_iff.mp (dvd x)))
  refine ⟨MonoidHom.mk' (fun x => Multiplicative.ofAdd (value (s x) / m)) fun x y => ?_, fun k => ?_⟩
  · rw [map_mul, value_mul, Int.add_ediv_of_dvd_left (dvd x)]; rfl
  · refine ⟨x₀ ^ k.toAdd, ?_⟩
    have h : value (s (x₀ ^ k.toAdd)) = k.toAdd * m := by
      rw [map_zpow, ← hx₀]
      change ((s x₀).down ^ k.toAdd).toAdd = _
      rw [toAdd_zpow, smul_eq_mul]; rfl
    change Multiplicative.ofAdd (value (s (x₀ ^ k.toAdd)) / m) = k
    rw [h, Int.mul_ediv_cancel _ hm0]; rfl

/-- Step 1: the test pair is the identity of `ℤ` and the trivial homomorphism. -/
theorem quotient_of_separator {S : GrpCat.{u}} (h : IsSeparator All S) :
    ∃ π : S →* Multiplicative ℤ, Function.Surjective π := by
  obtain ⟨s, hs⟩ := h.arrow (.of Z) (.of Z) trivial trivial (MonoidHom.id Z) 1 id_ne_trivial
  exact onto_of_nontrivial s fun h => hs (by rw [h]; rfl)

/-! ### Step 2 -/

/-- Step 2: `t` with `π(t) = 1` is sent to an element `x` at which `f` and `g` differ. -/
theorem separator_of_quotient {S : GrpCat.{u}} (π : S →* Multiplicative ℤ)
    (hπ : Function.Surjective π) : IsSeparator All S := by
  intro G H _ _ f g hfg
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hfg
  -- `h(n) = x ^ n`
  let h : Multiplicative ℤ →* G :=
    MonoidHom.mk' (fun n => x ^ n.toAdd) fun a b => zpow_add x a.toAdd b.toAdd
  obtain ⟨t, ht⟩ := hπ (Multiplicative.ofAdd 1)
  have hh : h (π t) = x := by rw [ht]; exact zpow_one x
  refine ⟨S, rfl, h.comp π, fun e => hx ?_⟩
  have := DFunLike.congr_fun e t
  change f (h (π t)) = g (h (π t)) at this
  rwa [hh] at this

/-! ### Step 3 -/

/-- An element of finite order goes to `0`. -/
theorem finite_order_to_zero {S : Type u} [Group S] (s : S →* Z.{u}) {x : S} (hx : IsOfFinOrder x) :
    s x = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have h' : (n : ℤ) * value (s x) = 0 := by rw [← value_pow, ← map_pow, h, map_one]; rfl
  exact value_eq_zero ((mul_eq_zero.mp h').resolve_left (by exact_mod_cast hn.ne'))

/-- A group in which every element is an `n`-th power for all `n ≥ 1` has only the trivial
homomorphism to `ℤ`: each value is divisible by every `n`. -/
theorem divisible_to_zero {S : Type u} [Group S] (div : ∀ (x : S) (n : ℕ), 1 ≤ n → ∃ y, y ^ n = x)
    (s : S →* Z.{u}) : s = 1 := by
  refine MonoidHom.ext fun x => value_eq_zero ?_
  have all : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ value (s x) := fun n hn => by
    obtain ⟨y, rfl⟩ := div x n hn
    exact ⟨value (s y), by rw [map_pow, value_pow]⟩
  refine Int.eq_zero_of_abs_lt_dvd (all ((value (s x)).natAbs + 1) (by omega)) ?_
  push_cast
  exact lt_add_one _

theorem finite_to_zero {S : Type u} [Group S] [Finite S] (s : S →* Z.{u}) : s = 1 :=
  MonoidHom.ext fun x => finite_order_to_zero s (isOfFinOrder_of_finite x)

/-- `x = n (x / n)` in `ℚ`. -/
theorem rat_divisible (x : ULift.{u} (Multiplicative ℚ)) (n : ℕ) (hn : 1 ≤ n) : ∃ y, y ^ n = x := by
  refine ⟨⟨Multiplicative.ofAdd (x.down.toAdd / n)⟩, ULift.down_injective ?_⟩
  change n • (x.down.toAdd / n) = x.down.toAdd
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast (by omega : n ≠ 0))]

/-! ### Step 4 -/

/-- The order of the image divides `|S|` and `p`, so it is `1`. -/
theorem trivial_of_prime {S C : Type u} [Group S] [Group C] {p : ℕ} (prime : p.Prime)
    (hpS : ¬ p ∣ Nat.card S) (hC : Nat.card C = p) (s : S →* C) : s = 1 := by
  have d₁ : Nat.card s.range ∣ Nat.card S := Subgroup.card_range_dvd s
  have d₂ : Nat.card s.range ∣ p := hC ▸ Subgroup.card_subgroup_dvd_card s.range
  have one : Nat.card s.range = 1 :=
    (prime.eq_one_or_self_of_dvd _ d₂).resolve_right fun e => hpS (e ▸ d₁)
  exact MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp one)

/-- A prime number `p` that does not divide `|S|` gives a pair that `S` confuses. -/
theorem no_finite_separator (S : GrpCat.{u}) (hS : Fin' S) : ¬ IsSeparator Fin' S := by
  intro h
  have : Finite S := hS
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (Nat.card S + 1)
  have hpS : ¬ p ∣ Nat.card S := fun d => by
    have := Nat.le_of_dvd Nat.card_pos d
    omega
  have : Fact p.Prime := ⟨prime⟩
  let C : Type u := ULift.{u} (Multiplicative (ZMod p))
  have cardC : Nat.card C = p := by
    rw [Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd), Nat.card_zmod]
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [cardC]; exact prime.ne_zero)
  have ne : MonoidHom.id C ≠ 1 := fun e =>
    one_ne_zero (α := ZMod p) (congrArg (fun z : C => z.down.toAdd)
      (DFunLike.congr_fun e (⟨Multiplicative.ofAdd 1⟩ : C)))
  obtain ⟨s, hs⟩ := h.arrow (.of C) (.of C) ‹Finite C› ‹Finite C› (MonoidHom.id C) 1 ne
  have triv := trivial_of_prime prime hpS cardC s
  exact hs (by rw [triv]; rfl)

/-- The class of `1` in `ℤ/n`, with `n` the order of `x`, goes to `x`. -/
theorem finite_cyclic_separate : Separates.{u} Fin' fun S => Finite S ∧ IsCyclic S := by
  intro G H hG _ f g hfg
  have : Finite G := hG
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hfg
  let n := orderOf x
  have : NeZero n := ⟨(orderOf_pos x).ne'⟩
  -- the class of `k` goes to `x ^ k`
  let c : ZMod n →+ Additive G := ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    change x ^ (n : ℤ) = 1
    rw [zpow_natCast, pow_orderOf_eq_one]⟩
  have hc : ∀ k : ℤ, c (k : ZMod n) = Additive.ofMul (x ^ k) := fun k => ZMod.lift_coe n _ k
  let s : ULift.{u} (Multiplicative (ZMod n)) →* G :=
    (AddMonoidHom.toMultiplicativeLeft c).comp MulEquiv.ulift.toMonoidHom
  have hs : s ⟨Multiplicative.ofAdd 1⟩ = x := by
    have := hc 1
    rw [Int.cast_one, zpow_one] at this
    exact this
  refine ⟨.of (ULift.{u} (Multiplicative (ZMod n))), ⟨?_, ?_⟩, s, fun e => hx ?_⟩
  · exact inferInstanceAs (Finite (ULift (Multiplicative (ZMod n))))
  · exact isCyclic_of_surjective (MulEquiv.ulift.symm : Multiplicative (ZMod n) ≃* _)
      MulEquiv.ulift.symm.surjective
  · have := DFunLike.congr_fun e (⟨Multiplicative.ofAdd 1⟩ : ULift.{u} (Multiplicative (ZMod n)))
    change f (s _) = g (s _) at this
    rwa [hs] at this

/-- `cat.looks.places-for-groups.proof`. (a) A group is a separator of the category of groups exactly
if it has a surjective homomorphism onto `ℤ`. (b) All finite groups together do not separate, and `ℚ`
is not a separator. (c) Among the finite groups no object is a separator, and the finite cyclic groups
together separate. -/
theorem places_for_groups :
    (∀ S : GrpCat.{u}, IsSeparator All S ↔
      ∃ π : S →* Multiplicative ℤ, Function.Surjective π) ∧
    (¬ Separates.{u} All Fin' ∧
      ¬ IsSeparator All (GrpCat.of (ULift.{u} (Multiplicative ℚ)))) ∧
    ((∀ S : GrpCat.{u}, Fin' S → ¬ IsSeparator Fin' S) ∧
      Separates.{u} Fin' fun S => Finite S ∧ IsCyclic S) := by
  refine ⟨fun S => ⟨quotient_of_separator, fun ⟨π, h⟩ => separator_of_quotient π h⟩,
    ⟨fun h => ?_, fun h => ?_⟩, no_finite_separator, finite_cyclic_separate⟩
  · obtain ⟨S, hS, s, hs⟩ := h (.of Z) (.of Z) trivial trivial (MonoidHom.id Z) 1 id_ne_trivial
    have : Finite S := hS
    exact hs (by rw [finite_to_zero s]; rfl)
  · obtain ⟨s, hs⟩ := h.arrow (.of Z) (.of Z) trivial trivial (MonoidHom.id Z) 1 id_ne_trivial
    exact hs (by rw [divisible_to_zero rat_divisible s]; rfl)

/-! ### Six groups -/

/-- `S` confuses the pair `id, 0` of homomorphisms `ℤ → ℤ`, which are different. -/
def Confuses (S : Type) [Group S] : Prop :=
  MonoidHom.id Z.{0} ≠ 1 ∧ ∀ s : S →* Z.{0}, (MonoidHom.id Z).comp s = (1 : Z →* Z).comp s

theorem confuses {S : Type} [Group S] (h : ∀ s : S →* Z.{0}, s = 1) : Confuses S :=
  ⟨id_ne_trivial, fun s => by rw [h s]; rfl⟩

theorem not_separator {S : Type} [Group S] (h : Confuses S) : ¬ IsSeparator All (GrpCat.of S) := by
  intro sep
  obtain ⟨s, hs⟩ := sep.arrow (.of Z) (.of Z) trivial trivial (MonoidHom.id Z) 1 h.1
  exact hs (h.2 s)

/-- The group `⟨a, b ∣ b² = (ab)² = 1⟩`, with `a` the letter `0` and `b` the letter `1`. -/
abbrev Rel : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 1 ^ 2, (FreeGroup.of 0 * FreeGroup.of 1) ^ 2}

/-- (e): the exponent of `2` is a homomorphism from the nonzero rational numbers to `ℤ`. -/
noncomputable def exponent : ℚˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun q => Multiplicative.ofAdd (padicValRat 2 q)) fun q r => by
    rw [Units.val_mul, padicValRat.mul q.ne_zero r.ne_zero]; rfl

/-- The exponent of `± 2^k a / b` with odd integers `a` and `b` (the sign belongs to `a`) is `k`. -/
theorem exponent_eq (q : ℚˣ) (k a b : ℤ) (ha : Odd a) (hb : Odd b)
    (h : (q : ℚ) = 2 ^ k * (a / b)) : (exponent q).toAdd = k := by
  have a0 : (a : ℚ) ≠ 0 := by rintro e; rw [Int.cast_eq_zero.mp e] at ha; simp at ha
  have b0 : (b : ℚ) ≠ 0 := by rintro e; rw [Int.cast_eq_zero.mp e] at hb; simp at hb
  have odd0 : ∀ c : ℤ, Odd c → padicValRat 2 (c : ℚ) = 0 := fun c hc => by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd, Nat.cast_zero]
    exact_mod_cast (Int.not_even_iff_odd.mpr hc) ∘ even_iff_two_dvd.mpr
  change padicValRat 2 (q : ℚ) = k
  rw [h, padicValRat.mul (zpow_ne_zero _ two_ne_zero) (div_ne_zero a0 b0), padicValRat.div a0 b0,
    odd0 a ha, odd0 b hb, padicValRat.zpow]
  have := padicValRat.self (p := 2) one_lt_two
  push_cast at this
  rw [this]; ring

/-- `x.cat.looks.which-places.solution`. The groups (b), (c), (e) are separators of the category of
groups. The groups (a), (d), (f) are not: the identity of `ℤ` and the trivial homomorphism are
different, and agree after every homomorphism from the group. -/
theorem which_places :
    (IsSeparator All (GrpCat.of (Multiplicative ℤ × Multiplicative (ZMod 2))) ∧
      IsSeparator All (GrpCat.of (FreeGroup (Fin 2))) ∧
      IsSeparator All (GrpCat.of ℚˣ)) ∧
    ((¬ IsSeparator All (GrpCat.of (Equiv.Perm (Fin 3))) ∧ Confuses (Equiv.Perm (Fin 3))) ∧
      (¬ IsSeparator All (GrpCat.of (Multiplicative ℝ)) ∧ Confuses (Multiplicative ℝ)) ∧
      (¬ IsSeparator All (GrpCat.of (PresentedGroup Rel)) ∧ Confuses (PresentedGroup Rel))) := by
  have bad : ∀ {S : Type} [Group S], (∀ s : S →* Z.{0}, s = 1) →
      ¬ IsSeparator All (GrpCat.of S) ∧ Confuses S :=
    fun h => ⟨not_separator (confuses h), confuses h⟩
  refine ⟨⟨?_, ?_, ?_⟩, bad fun s => finite_to_zero s, bad ?_, bad ?_⟩
  · -- `(n, c) ↦ n`
    exact (places_for_groups.1 _).mpr ⟨MonoidHom.fst _ _, Prod.fst_surjective⟩
  · -- one letter to `1`, the other to `0`
    let π : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
    refine (places_for_groups.1 _).mpr ⟨π, fun k => ⟨FreeGroup.of 0 ^ k.toAdd, ?_⟩⟩
    have h : π (FreeGroup.of 0) = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
    rw [map_zpow, h, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
  · -- the exponent of `2`, and `2` goes to `1`
    refine (places_for_groups.1 _).mpr
      ⟨exponent, fun k => ⟨Units.mk0 2 two_ne_zero ^ k.toAdd, ?_⟩⟩
    refine Multiplicative.toAdd.injective (exponent_eq _ _ 1 1 odd_one odd_one ?_)
    simp
  · -- (d)
    refine divisible_to_zero fun x n hn => ⟨Multiplicative.ofAdd (x.toAdd / n), ?_⟩
    change n • (x.toAdd / n) = x.toAdd
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast (by omega : n ≠ 0))]
  · -- (f): `b` and `ab` have finite order, and `a = (ab) b⁻¹`
    intro s
    let a : PresentedGroup Rel := .of 0
    let b : PresentedGroup Rel := .of 1
    have hb : b ^ 2 = 1 := PresentedGroup.one_of_mem (rels := Rel) (x := FreeGroup.of 1 ^ 2) (by simp)
    have hab : (a * b) ^ 2 = 1 := PresentedGroup.one_of_mem (rels := Rel)
      (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 2) (by simp)
    have sb : s b = 1 :=
      finite_order_to_zero s (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hb⟩)
    have sab : s (a * b) = 1 :=
      finite_order_to_zero s (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hab⟩)
    have sa : s a = 1 := by
      rw [show a = a * b * b⁻¹ by group, map_mul, map_inv, sab, sb, inv_one, mul_one]
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · exact sa
    · exact sb

end Arche.Lessons.Next.N6Looks.PlacesForGroups
