import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.InAndOut

/-!
Certificates for the drills of
`library/drills/dev.grp.products.product-universal-property.in-and-out.yaml`.

`S₃` is `Equiv.Perm (Fin 3)`, with the things `0, 1, 2` in place of `1, 2, 3`, and its products are
read from right to left. The residues modulo `n` under addition, written as a multiplicative group,
are `C n = Multiplicative (ZMod n)`, and the integers are `Multiplicative ℤ`.
-/

/-- The group of the permutations of three things. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The residues modulo `n` under addition, written as a multiplicative group. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The map respects multiplication. -/
def Respects {G K : Type*} [Group G] [Group K] (f : G → K) : Prop := ∀ x y, f (x * y) = f x * f y

/-- `S₃` is not abelian. -/
theorem s3_not_comm : ¬ ∀ x y : S3, x * y = y * x := by decide

/-! ### Orders in a square -/

section Orders

variable {G : Type*} [Group G]

theorem order_six_iff (x : G) : orderOf x = 6 ↔ x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := by
  constructor
  · intro h
    refine ⟨h ▸ pow_orderOf_eq_one x, fun h2 => ?_, fun h3 => ?_⟩
    · have := orderOf_dvd_of_pow_eq_one h2; rw [h] at this; omega
    · have := orderOf_dvd_of_pow_eq_one h3; rw [h] at this; omega
  · rintro ⟨h6, h2, h3⟩
    have d := orderOf_dvd_of_pow_eq_one h6
    have n2 : ¬ orderOf x ∣ 2 := fun h => h2 (orderOf_dvd_iff_pow_eq_one.1 h)
    have n3 : ¬ orderOf x ∣ 3 := fun h => h3 (orderOf_dvd_iff_pow_eq_one.1 h)
    have le := Nat.le_of_dvd (by norm_num) d
    generalize orderOf x = n at *
    interval_cases n <;> omega

theorem order_two_iff (x : G) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  orderOf_eq_prime_iff

theorem order_three_iff (x : G) : orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime_iff

end Orders

/-- `orders-in-a-square`: `S₃` has `3` elements of order `2` and `2` of order `3`, and `S₃ × S₃` has
`15` elements of order `2`, `8` of order `3`, `12` of order `6` and none of order `4`. There are
`16` pairs with the square `e` and `9` with the third power `e`. A pair has order `6` exactly when
one entry has order `2` and the other has order `3`. The numbers and the identity give all `36`
pairs. -/
theorem orders_in_a_square :
    Nat.card {x : S3 // orderOf x = 2} = 3 ∧ Nat.card {x : S3 // orderOf x = 3} = 2 ∧
    Nat.card {p : S3 × S3 // orderOf p = 2} = 15 ∧
    Nat.card {p : S3 × S3 // orderOf p = 3} = 8 ∧
    Nat.card {p : S3 × S3 // orderOf p = 6} = 12 ∧
    Nat.card {p : S3 × S3 // orderOf p = 4} = 0 ∧
    Nat.card {p : S3 × S3 // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} = 4 * 4 ∧
    Nat.card {p : S3 × S3 // p.1 ^ 3 = 1 ∧ p.2 ^ 3 = 1} = 3 * 3 ∧
    (∀ p : S3 × S3, orderOf p = 6 ↔
      (orderOf p.1 = 2 ∧ orderOf p.2 = 3) ∨ (orderOf p.1 = 3 ∧ orderOf p.2 = 2)) ∧
    Nat.card (S3 × S3) = 15 + 8 + 12 + 1 := by
  have four : ∀ p : S3 × S3, orderOf p ≠ 4 := fun p h => by
    have h6 : p ^ 6 = 1 := Prod.ext ((by decide : ∀ x : S3, x ^ 6 = 1) p.1)
      ((by decide : ∀ x : S3, x ^ 6 = 1) p.2)
    have := orderOf_dvd_of_pow_eq_one h6
    rw [h] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [order_two_iff, Nat.card_eq_fintype_card]; decide
  · simp only [order_three_iff, Nat.card_eq_fintype_card]; decide
  · simp only [order_two_iff, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [order_three_iff, Nat.card_eq_fintype_card]; decide +kernel
  · simp only [order_six_iff, Nat.card_eq_fintype_card]; decide +kernel
  · have : IsEmpty {p : S3 × S3 // orderOf p = 4} := ⟨fun p => four p.1 p.2⟩
    exact Nat.card_of_isEmpty
  · simp only [Nat.card_eq_fintype_card]; decide +kernel
  · simp only [Nat.card_eq_fintype_card]; decide +kernel
  · simp only [order_six_iff, order_two_iff, order_three_iff]; decide +kernel
  · simp only [Nat.card_eq_fintype_card]; decide +kernel

/-! ### Maps into a product -/

/-- `which-pairs-of-maps`: for every group `G` the maps to `(g, g)`, to `(g, e)` and to
`(g, a g a⁻¹)`, for each `a`, are homomorphisms. The maps to `(g, g⁻¹)` and to `(g, g²)` are
homomorphisms exactly when `G` is abelian, and `S₃` is not. In general a map into a product is a
homomorphism exactly when both entries are. -/
theorem which_pairs_of_maps :
    (∀ (G : Type*) [Group G],
      Respects (fun g : G => (g, g)) ∧
      Respects (fun g : G => (g, (1 : G))) ∧
      (∀ a : G, Respects fun g : G => (g, a * g * a⁻¹)) ∧
      (Respects (fun g : G => (g, g⁻¹)) ↔ ∀ x y : G, x * y = y * x) ∧
      (Respects (fun g : G => (g, g ^ 2)) ↔ ∀ x y : G, x * y = y * x)) ∧
    ¬ Respects (fun g : S3 => (g, g⁻¹)) ∧
    ¬ Respects (fun g : S3 => (g, g ^ 2)) ∧
    (∀ (K G H : Type*) [Group K] [Group G] [Group H] (α : K → G) (β : K → H),
      Respects (fun k => (α k, β k)) ↔ Respects α ∧ Respects β) := by
  have inv : ∀ (G : Type _) [Group G],
      Respects (fun g : G => (g, g⁻¹)) ↔ ∀ x y : G, x * y = y * x := fun G _ => by
    constructor
    · intro h x y
      have := congrArg Prod.snd (h x y)
      simp only [Prod.snd_mul, mul_inv_rev] at this
      have := congrArg (·⁻¹) this
      simpa using this
    · intro h x y
      refine Prod.ext rfl ?_
      change (x * y)⁻¹ = x⁻¹ * y⁻¹
      rw [mul_inv_rev, h]
  have sq : ∀ (G : Type _) [Group G],
      Respects (fun g : G => (g, g ^ 2)) ↔ ∀ x y : G, x * y = y * x := fun G _ => by
    constructor
    · intro h x y
      have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := congrArg Prod.snd (h x y)
      rw [pow_two, pow_two, pow_two, mul_assoc, mul_assoc, mul_left_cancel_iff, ← mul_assoc,
        ← mul_assoc, mul_right_cancel_iff] at this
      exact this.symm
    · intro h x y
      exact Prod.ext rfl ((show Commute x y from h x y).mul_pow 2)
  refine ⟨fun G _ => ⟨fun _ _ => rfl, fun _ _ => Prod.ext rfl (mul_one 1).symm,
    fun a x y => Prod.ext rfl (by simp [mul_assoc]), inv G, sq G⟩, ?_, ?_, ?_⟩
  · unfold Respects; decide
  · unfold Respects; decide
  · intro K G H _ _ _ α β
    exact ⟨fun h => ⟨fun x y => congrArg Prod.fst (h x y), fun x y => congrArg Prod.snd (h x y)⟩,
      fun h x y => Prod.ext (h.1 x y) (h.2 x y)⟩

/-! ### A product known by its maps -/

universe u v w

/-- For every group `K` (in one universe) and all homomorphisms `α` and `β` from `K` to `G` and to
`H` there is exactly one homomorphism `ψ` from `K` to `P` with `q₁ ∘ ψ = α` and `q₂ ∘ ψ = β`. -/
def ReceivesPairs {P : Type u} {G H : Type v} [Group P] [Group G] [Group H]
    (q₁ : P →* G) (q₂ : P →* H) : Prop :=
  ∀ (K : Type w) [Group K] (α : K →* G) (β : K →* H),
    ∃! ψ : K →* P, q₁.comp ψ = α ∧ q₂.comp ψ = β

section Property

variable {P : Type u} {G H : Type v} [Group P] [Group G] [Group H]

/-- If `x ↦ (q₁ x, q₂ x)` is bijective, the property holds, for the groups `K` of each universe. -/
theorem receives_of_bijective {q₁ : P →* G} {q₂ : P →* H}
    (h : Function.Bijective (q₁.prod q₂)) : ReceivesPairs.{u, v, w} q₁ q₂ := by
  intro K _ α β
  let e := MulEquiv.ofBijective (q₁.prod q₂) h
  have he : ∀ k, (q₁.prod q₂) (e.symm (α k, β k)) = (α k, β k) := fun k => e.apply_symm_apply _
  refine ⟨e.symm.toMonoidHom.comp (α.prod β), ⟨?_, ?_⟩, ?_⟩
  · ext k; exact congrArg Prod.fst (he k)
  · ext k; exact congrArg Prod.snd (he k)
  · rintro ψ ⟨h1, h2⟩
    ext k
    apply h.1
    refine Eq.trans ?_ (he k).symm
    exact Prod.ext (DFunLike.congr_fun h1 k) (DFunLike.congr_fun h2 k)

/-- If the property holds, for the groups of one universe, then `x ↦ (q₁ x, q₂ x)` is bijective. The
integers are enough to see it. -/
theorem bijective_of_receives {q₁ : P →* G} {q₂ : P →* H}
    (h : ReceivesPairs.{u, v, w} q₁ q₂) : Function.Bijective (q₁.prod q₂) := by
  let down : ULift.{w} (Multiplicative ℤ) →* Multiplicative ℤ := MulEquiv.ulift.toMonoidHom
  let one : ULift.{w} (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1⟩
  have pw : ∀ {X : Type _} [Group X] (x : X), ((zpowersHom X x).comp down) one = x := by
    intro X _ x
    change x ^ (1 : ℤ) = x
    exact zpow_one x
  have pw' : ∀ {X : Type v} [Group X] (x : X), ((zpowersHom X x).comp down) one = x := by
    intro X _ x
    change x ^ (1 : ℤ) = x
    exact zpow_one x
  constructor
  · intro x y hxy
    have h1 : q₁ x = q₁ y := congrArg Prod.fst hxy
    have h2 : q₂ x = q₂ y := congrArg Prod.snd hxy
    obtain ⟨ψ, -, uniq⟩ := h _ (q₁.comp ((zpowersHom P x).comp down))
      (q₂.comp ((zpowersHom P x).comp down))
    have a := uniq ((zpowersHom P x).comp down) ⟨rfl, rfl⟩
    have b := uniq ((zpowersHom P y).comp down) ⟨by
      ext k
      change q₁ (y ^ k.down.toAdd) = q₁ (x ^ k.down.toAdd)
      rw [map_zpow, map_zpow, h1], by
      ext k
      change q₂ (y ^ k.down.toAdd) = q₂ (x ^ k.down.toAdd)
      rw [map_zpow, map_zpow, h2]⟩
    rw [← pw x, ← pw y, a, b]
  · rintro ⟨g, k⟩
    obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := h _ ((zpowersHom G g).comp down) ((zpowersHom H k).comp down)
    refine ⟨ψ one, Prod.ext ?_ ?_⟩
    · exact (DFunLike.congr_fun h1 one).trans (pw' g)
    · exact (DFunLike.congr_fun h2 one).trans (pw' k)

end Property

/-- `x ↦ c x`, from the residues modulo `n` to the residues modulo `m`, where `m` divides `n`. -/
def red (n m : ℕ) (h : m ∣ n) (c : ZMod m) : C n →* C m :=
  AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulLeft c).comp (ZMod.castHom h (ZMod m)).toAddMonoidHom)

/-- On the residue of an integer `x` the map `red` gives the residue of `c x`. -/
theorem red_int (n m : ℕ) (h : m ∣ n) (c x : ℤ) :
    red n m h c (Multiplicative.ofAdd (x : ZMod n)) =
      Multiplicative.ofAdd ((c * x : ℤ) : ZMod m) := by
  change Multiplicative.ofAdd ((c : ZMod m) * ZMod.castHom h (ZMod m) (x : ZMod n)) = _
  rw [map_intCast, Int.cast_mul]

/-- `0` for the even and `1` for the odd permutations of three things. -/
def parity : S3 →* C 2 where
  toFun σ := if Equiv.Perm.sign σ = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  map_one' := by decide
  map_mul' := by decide

/-- `known-by-its-maps`: the property holds, for the groups `K` of every universe, for the residues
modulo `6` with `x, x` and with `x, 2x`. It fails for the residues modulo `12`, for the residues
modulo `2` and for `S₃` with the maps of the drill, already for groups `K` in `Type`. In general it
holds exactly when `x ↦ (q₁ x, q₂ x)` is bijective, and then this is an isomorphism. Modulo `12`
the element `6` goes to `0` under both maps, and exactly two homomorphisms from `C 2` become
constant under both. In the last two groups no element goes to `(0, 1)`, and no homomorphism from
`C 3` has the identity as its second entry. -/
theorem known_by_its_maps :
    ReceivesPairs.{0, 0, w} (red 6 2 (by norm_num) 1) (red 6 3 (by norm_num) 1) ∧
    ReceivesPairs.{0, 0, w} (red 6 2 (by norm_num) 1) (red 6 3 (by norm_num) 2) ∧
    ¬ ReceivesPairs.{0, 0, 0} (red 12 2 (by norm_num) 1) (red 12 3 (by norm_num) 1) ∧
    ¬ ReceivesPairs.{0, 0, 0} (MonoidHom.id (C 2)) (1 : C 2 →* C 3) ∧
    ¬ ReceivesPairs.{0, 0, 0} parity (1 : S3 →* C 3) ∧
    (∀ (P : Type u) (G H : Type v) [Group P] [Group G] [Group H] (q₁ : P →* G) (q₂ : P →* H),
      (ReceivesPairs.{u, v, w} q₁ q₂ ↔ Function.Bijective fun x => (q₁ x, q₂ x)) ∧
      Respects fun x => (q₁ x, q₂ x)) ∧
    (∀ (n m : ℕ) (h : m ∣ n) (c x : ℤ), red n m h c (Multiplicative.ofAdd (x : ZMod n)) =
      Multiplicative.ofAdd ((c * x : ℤ) : ZMod m)) ∧
    (∀ σ : S3, parity σ = Multiplicative.ofAdd 0 ↔ Equiv.Perm.sign σ = 1) ∧
    (red 12 2 (by norm_num) 1 (Multiplicative.ofAdd 6) = 1 ∧
      red 12 3 (by norm_num) 1 (Multiplicative.ofAdd 6) = 1) ∧
    (∃ ψ : C 2 →* C 12, ψ ≠ 1 ∧ ∀ ψ' : C 2 →* C 12,
      ((red 12 2 (by norm_num) 1).comp ψ' = 1 ∧ (red 12 3 (by norm_num) 1).comp ψ' = 1) ↔
        ψ' = 1 ∨ ψ' = ψ) ∧
    (¬ ∃ ψ : C 3 →* C 2, (MonoidHom.id (C 2)).comp ψ = 1 ∧
      (1 : C 2 →* C 3).comp ψ = MonoidHom.id (C 3)) ∧
    (¬ ∃ ψ : C 3 →* S3, parity.comp ψ = 1 ∧ (1 : S3 →* C 3).comp ψ = MonoidHom.id (C 3)) := by
  have none : ∀ (P : Type) [Group P], ¬ (1 : P →* C 3).comp (1 : C 3 →* P) = MonoidHom.id (C 3) :=
    fun P _ h => absurd (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) (by
      change ¬ (1 : C 3) = Multiplicative.ofAdd 1; decide)
  have none' : ∀ (P : Type) [Group P] (ψ : C 3 →* P),
      ¬ (1 : P →* C 3).comp ψ = MonoidHom.id (C 3) :=
    fun P _ ψ h => none P (by rw [← h]; rfl)
  refine ⟨receives_of_bijective (by decide), receives_of_bijective (by decide), fun h => ?_,
    fun h => ?_, fun h => ?_, fun P G H _ _ _ q₁ q₂ =>
      ⟨⟨fun h => bijective_of_receives h, fun h => receives_of_bijective h⟩, fun x y => ?_⟩,
    red_int, by decide, ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact absurd (bijective_of_receives h).1 (by decide)
  · obtain ⟨ψ, ⟨-, h2⟩, -⟩ := h (C 3) 1 (MonoidHom.id _)
    exact none' _ ψ h2
  · obtain ⟨ψ, ⟨-, h2⟩, -⟩ := h (C 3) 1 (MonoidHom.id _)
    exact none' _ ψ h2
  · simp only [map_mul, Prod.mk_mul_mk]
  · let ψ : C 2 →* C 12 :=
      { toFun := fun x => if x = 1 then 1 else Multiplicative.ofAdd 6
        map_one' := by decide
        map_mul' := by decide }
    have two : ∀ f g : C 2 →* C 12,
        f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1) → f = g := fun f g h => by
      refine DFunLike.ext f g fun x => ?_
      rcases (by decide : ∀ x : C 2, x = 1 ∨ x = Multiplicative.ofAdd 1) x with rfl | rfl
      · rw [map_one, map_one]
      · rw [h]
    refine ⟨ψ, fun h => absurd (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) (by decide),
      fun ψ' => ⟨fun h => ?_, ?_⟩⟩
    · have key : ∀ x : C 12, red 12 2 (by norm_num) 1 x = 1 → red 12 3 (by norm_num) 1 x = 1 →
          x = 1 ∨ x = Multiplicative.ofAdd 6 := by decide
      rcases key (ψ' (Multiplicative.ofAdd 1)) (DFunLike.congr_fun h.1 _)
        (DFunLike.congr_fun h.2 _) with e | e
      · exact Or.inl (two _ _ e)
      · exact Or.inr (two _ _ (e.trans (by decide)))
    · rintro (rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · exact ⟨DFunLike.ext _ _ (by decide), DFunLike.ext _ _ (by decide)⟩
  · rintro ⟨ψ, -, h⟩; exact none' _ ψ h
  · rintro ⟨ψ, -, h⟩; exact none' _ ψ h

/-! ### Maps out of a product -/

section Out

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- `(g, h) ↦ α(g) β(h)` respects multiplication exactly when the images commute. -/
theorem join_iff (α : G →* K) (β : H →* K) :
    Respects (fun p : G × H => α p.1 * β p.2) ↔ ∀ g h, α g * β h = β h * α g := by
  constructor
  · intro r g h
    have := r (1, h) (g, 1)
    simpa using this
  · intro c p q
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc, ← mul_assoc (α q.1), c, mul_assoc, mul_assoc]

/-- The homomorphism from the residues modulo `n` that sends `1` to an `x` with `x ^ n = 1`. -/
theorem exists_hom (n : ℕ) (x : G) (hx : x ^ n = 1) :
    ∃ f : C n →* G, f (Multiplicative.ofAdd 1) = x := by
  let f : ZMod n →+ Additive G := ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    change Additive.ofMul (x ^ (n : ℤ)) = 0
    rw [zpow_natCast, hx]; rfl⟩
  refine ⟨MonoidHom.mk' (fun k => (f k.toAdd).toMul) fun a b => ?_, ?_⟩
  · change (f (a.toAdd + b.toAdd)).toMul = _
    rw [map_add]; rfl
  · change (f 1).toMul = x
    have := ZMod.lift_coe n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
      change Additive.ofMul (x ^ (n : ℤ)) = 0
      rw [zpow_natCast, hx]; rfl⟩ 1
    rw [Int.cast_one] at this
    change (f 1) = _ at this
    rw [this]
    change x ^ (1 : ℤ) = x
    exact zpow_one x

/-- Every residue modulo `n` is a power of `1`, in multiplicative writing. -/
theorem residue_pow (n : ℕ) (a : C n) : ∃ k : ℤ, a = Multiplicative.ofAdd (1 : ZMod n) ^ k := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
  refine ⟨k, ?_⟩
  rw [← ofAdd_zsmul, zsmul_one, hk]; rfl

/-- The images of the two generators of a product of two groups of residues. -/
def images (m n : ℕ) (φ : C m × C n →* G) : G × G :=
  (φ (Multiplicative.ofAdd 1, 1), φ (1, Multiplicative.ofAdd 1))

/-- A homomorphism from `C m × C n` is known by the images `x`, `y` of the two generators, and the
pairs that occur are those with `x ^ m = 1`, `y ^ n = 1` and `x y = y x`. For `m = 0` the group
`C m` is the group of the integers. -/
theorem images_spec (m n : ℕ) :
    Function.Injective (images (G := G) m n) ∧
    ∀ p : G × G, p ∈ Set.range (images (G := G) m n) ↔
      p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 * p.2 = p.2 * p.1 := by
  have gen : ∀ k : ℕ, (Multiplicative.ofAdd (1 : ZMod k)) ^ k = 1 := fun k => by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl
  constructor
  · intro φ φ' h
    have h1 : φ (Multiplicative.ofAdd 1, 1) = φ' (Multiplicative.ofAdd 1, 1) :=
      congrArg Prod.fst h
    have h2 : φ (1, Multiplicative.ofAdd 1) = φ' (1, Multiplicative.ofAdd 1) :=
      congrArg Prod.snd h
    ext ⟨a, b⟩
    obtain ⟨k, rfl⟩ := residue_pow m a
    obtain ⟨l, rfl⟩ := residue_pow n b
    have e : ((Multiplicative.ofAdd (1 : ZMod m) ^ k, Multiplicative.ofAdd (1 : ZMod n) ^ l) :
        C m × C n) = (Multiplicative.ofAdd 1, 1) ^ k * (1, Multiplicative.ofAdd 1) ^ l := by
      ext <;> simp
    rw [e, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h1, h2]
  · rintro ⟨x, y⟩
    constructor
    · rintro ⟨φ, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨?_, ?_, ?_⟩
      · rw [← map_pow, Prod.pow_mk, gen, one_pow]; exact map_one φ
      · rw [← map_pow, Prod.pow_mk, gen, one_pow]; exact map_one φ
      · rw [← map_mul, ← map_mul]; simp
    · rintro ⟨hx, hy, hc⟩
      obtain ⟨f, hf⟩ := exists_hom m x hx
      obtain ⟨g, hg⟩ := exists_hom n y hy
      have c : ∀ a b, f a * g b = g b * f a := by
        intro a b
        obtain ⟨k, rfl⟩ := residue_pow m a
        obtain ⟨l, rfl⟩ := residue_pow n b
        rw [map_zpow, map_zpow, hf, hg]
        exact (show Commute x y from hc).zpow_zpow k l
      refine ⟨MonoidHom.mk' (fun p => f p.1 * g p.2) ((join_iff f g).2 c), Prod.ext ?_ ?_⟩
      · change f (Multiplicative.ofAdd 1) * g 1 = x
        rw [map_one g, mul_one, hf]
      · change f 1 * g (Multiplicative.ofAdd 1) = y
        rw [map_one f, one_mul, hg]

/-- So the homomorphisms are counted by the pairs of images. -/
theorem card_homs (m n : ℕ) : Nat.card (C m × C n →* G) =
    Nat.card {p : G × G // p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 * p.2 = p.2 * p.1} := by
  rw [Nat.card_congr (Equiv.ofInjective _ (images_spec (G := G) m n).1)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (images_spec m n).2)

end Out

/-- `count-the-maps-out`: there are `6`, `9` and `18` homomorphisms to `S₃` from `C₂ × C₃`, from
`C₃ × C₃` and from `ℤ × ℤ`. For every group and all `m`, `n` a homomorphism from `C m × C n` is
known by the images `x`, `y` of the two generators, and those with `x ^ m = y ^ n = e` and
`x y = y x` occur. The elements of `S₃` with the third power `e` are the three even permutations,
and they commute. With an exchange only `e` among them commutes. The identity commutes with `6`
elements, each of the `3`
exchanges, which are the odd permutations, with `2`, and each of the `2` other even permutations
with `3`. -/
theorem count_the_maps_out :
    Nat.card (C 2 × C 3 →* S3) = 6 ∧
    Nat.card (C 3 × C 3 →* S3) = 9 ∧
    Nat.card (Multiplicative ℤ × Multiplicative ℤ →* S3) = 18 ∧
    (∀ (G : Type*) [Group G] (m n : ℕ), Function.Injective (images (G := G) m n) ∧
      ∀ p : G × G, p ∈ Set.range (images (G := G) m n) ↔
        p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 * p.2 = p.2 * p.1) ∧
    (∀ x : S3, x ^ 3 = 1 ↔ Equiv.Perm.sign x = 1) ∧
    Fintype.card {x : S3 // x ^ 3 = 1} = 3 ∧
    (∀ x y : S3, x ^ 3 = 1 → y ^ 3 = 1 → x * y = y * x) ∧
    (∀ x y : S3, x ^ 2 = 1 → x ≠ 1 → y ^ 3 = 1 → x * y = y * x → y = 1) ∧
    (Fintype.card {y : S3 // 1 * y = y * 1} = 6 ∧
      (∀ x : S3, Equiv.Perm.sign x = -1 → Fintype.card {y : S3 // x * y = y * x} = 2) ∧
      (∀ x : S3, Equiv.Perm.sign x = 1 ∧ x ≠ 1 → Fintype.card {y : S3 // x * y = y * x} = 3) ∧
      Fintype.card {x : S3 // Equiv.Perm.sign x = -1} = 3 ∧
      Fintype.card {x : S3 // Equiv.Perm.sign x = 1 ∧ x ≠ 1} = 2 ∧
      ∀ x : S3, Equiv.Perm.sign x = -1 ↔ ∃ i j, i ≠ j ∧ x = Equiv.swap i j) := by
  refine ⟨?_, ?_, ?_, fun G _ m n => images_spec m n, by decide, by decide, by decide,
    fun x y a b c d => (by decide : ∀ x y : S3, x ^ 2 = 1 ∧ x ≠ 1 ∧ y ^ 3 = 1 ∧ x * y = y * x →
      y = 1) x y ⟨a, b, c, d⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [card_homs, Nat.card_eq_fintype_card]; decide +kernel
  · rw [card_homs, Nat.card_eq_fintype_card]; decide +kernel
  · refine (card_homs (G := S3) 0 0).trans ?_
    rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The homomorphism from the residues modulo `2` to `S₃` that sends `1` to the exchange of `0` and
the other thing `i`. -/
def exchange (i : Fin 3) : C 2 →* S3 where
  toFun x := if x = 1 then 1 else Equiv.swap 0 i
  map_one' := by simp
  map_mul' := by revert i; decide

/-- `when-two-maps-join`: for all groups and homomorphisms `α : G → K` and `β : H → K`, the map
`(g, h) ↦ α(g) β(h)` is a homomorphism if `K` is abelian, if every `α(g)` commutes with all of `K`,
and if the two images are normal in `K` and have only `e` in common. In general it is one exactly
when every `α(g)` commutes with every `β(h)`, so it is one too if `β(H)` lies in the centre. For the
maps from two groups with two elements to `S₃` that send the generators to `(0 1)` and `(0 2)`, the
two groups are abelian and the images have only `e` in common, but the map is not a
homomorphism. -/
theorem when_two_maps_join :
    (∀ (G H K : Type*) [Group G] [Group H] [Group K] (α : G →* K) (β : H →* K),
      ((∀ x y : K, x * y = y * x) → Respects fun p : G × H => α p.1 * β p.2) ∧
      ((∀ g, ∀ x : K, α g * x = x * α g) → Respects fun p : G × H => α p.1 * β p.2) ∧
      ((∀ h, ∀ x : K, β h * x = x * β h) → Respects fun p : G × H => α p.1 * β p.2) ∧
      (α.range.Normal → β.range.Normal → α.range ⊓ β.range = ⊥ →
        Respects fun p : G × H => α p.1 * β p.2) ∧
      ((Respects fun p : G × H => α p.1 * β p.2) ↔ ∀ g h, α g * β h = β h * α g)) ∧
    ((∀ x y : C 2, x * y = y * x) ∧
      (exchange 1).range ⊓ (exchange 2).range = ⊥ ∧
      exchange 1 (Multiplicative.ofAdd 1) = Equiv.swap 0 1 ∧
      exchange 2 (Multiplicative.ofAdd 1) = Equiv.swap 0 2 ∧
      (Equiv.swap 0 1 * Equiv.swap 0 2 : S3) ≠ Equiv.swap 0 2 * Equiv.swap 0 1 ∧
      ¬ Respects fun p : C 2 × C 2 => exchange 1 p.1 * exchange 2 p.2) := by
  refine ⟨fun G H K _ _ _ α β => ⟨fun h => (join_iff α β).2 fun g k => h _ _,
    fun h => (join_iff α β).2 fun g k => h _ _, fun h => (join_iff α β).2 fun g k => (h _ _).symm,
    fun ha hb hd => (join_iff α β).2 fun g k => ?_, join_iff α β⟩,
    by decide, ?_, by decide, by decide, by decide, ?_⟩
  · exact Subgroup.commute_of_normal_of_disjoint _ _ ha hb (disjoint_iff.2 hd) _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
  · rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    rw [Subgroup.mem_bot]
    revert a b
    decide
  · rw [join_iff]; decide

/-! ### The diagonal -/

/-- The subgroup of the pairs `(g, g)` in `G × G`. -/
def diagonal (G : Type*) [Group G] : Subgroup (G × G) :=
  ((MonoidHom.id G).prod (MonoidHom.id G)).range

theorem mem_diagonal {G : Type*} [Group G] (p : G × G) : p ∈ diagonal G ↔ p.1 = p.2 :=
  ⟨by rintro ⟨g, rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h⟩⟩

/-- The diagonal is normal exactly when the group is abelian. -/
theorem diagonal_normal_iff {G : Type*} [Group G] :
    (diagonal G).Normal ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro n x y
    have h := n.conj_mem (y, y) ((mem_diagonal _).2 rfl) (x, 1)
    rw [mem_diagonal] at h
    have h : x * y * x⁻¹ = y := by simpa using h
    exact mul_inv_eq_iff_eq_mul.1 h
  · intro c
    refine ⟨fun n hn g => ?_⟩
    rw [mem_diagonal] at hn ⊢
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
    rw [c g.1, c g.2, hn]
    simp

/-- `diagonal-normal`: for every group the subgroup of the pairs `(g, g)` is normal in `G × G`
exactly when `G` is abelian. The other three conditions are not equivalent to it. `S₃` is finite and
only `e` commutes with all its elements, but there the subgroup is not normal. So it is not always
normal, and neither condition is sufficient. The residues modulo `2`, where every element commutes
with all, and the integers, which are infinite, show that neither is necessary. Conjugation of
`(g, g)` with `(a, e)` gives `(a g a⁻¹, g)`. -/
theorem diagonal_normal :
    (∀ (G : Type*) [Group G], (diagonal G).Normal ↔ ∀ x y : G, x * y = y * x) ∧
    (¬ (diagonal S3).Normal ∧ Finite S3 ∧ ∀ z : S3, (∀ x, z * x = x * z) ↔ z = 1) ∧
    ((diagonal (C 2)).Normal ∧ ¬ ∀ z : C 2, (∀ x, z * x = x * z) → z = 1) ∧
    ((diagonal (Multiplicative ℤ)).Normal ∧ Infinite (Multiplicative ℤ)) ∧
    (∀ (G : Type*) [Group G] (p : G × G), p ∈ diagonal G ↔ ∃ g, p = (g, g)) ∧
    (∀ (G : Type*) [Group G] (a g : G),
      ((a, 1) * (g, g) * (a, 1)⁻¹ : G × G) = (a * g * a⁻¹, g) ∧
      ((a * g * a⁻¹, g) ∈ diagonal G ↔ a * g * a⁻¹ = g)) := by
  refine ⟨fun G _ => diagonal_normal_iff, ⟨fun h => s3_not_comm (diagonal_normal_iff.1 h),
    inferInstance, by decide⟩,
    ⟨diagonal_normal_iff.2 mul_comm, by decide⟩, ⟨diagonal_normal_iff.2 mul_comm, inferInstance⟩,
    fun G _ p => ⟨?_, ?_⟩, fun G _ a g => ⟨?_, mem_diagonal _⟩⟩
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
  · ext <;> simp

end Arche.Drills.Items.InAndOut
