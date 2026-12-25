import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The natural maps from groups to themselves are the powers. Groups are written multiplicatively and lie
in any universe `u`, so the group of integers is `ULift (Multiplicative ℤ)`: its element "the number `k`"
is `num k`, and `num 1` is the number one. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.PowerMaps

open CategoryTheory

universe u v w

/-- The functor `U` from groups to sets. -/
abbrev U : GrpCat.{u} ⥤ Type u := forget GrpCat.{u}

/-- The same functor on abelian groups. -/
abbrev UAb : CommGrpCat.{u} ⥤ Type u := forget CommGrpCat.{u}

/-! ### Step 1. Powers are natural -/

/-- The maps `p_n : x ↦ x ^ n` as a natural transformation `U ⇒ U`. -/
def power (n : ℤ) : U.{u} ⟶ U.{u} where
  app G := TypeCat.ofHom fun x : G => x ^ n
  naturality G H f := by
    ext x
    exact (map_zpow f.hom x n).symm

theorem power_apply (n : ℤ) (G : GrpCat.{u}) (x : G) : (power n).app G x = x ^ n := rfl

/-! ### Step 2. The integers decide everything -/

/-- The integers in the universe `u`, written multiplicatively. -/
abbrev Z : Type u := ULift.{u} (Multiplicative ℤ)

/-- The number `k` as an element of `Z`. -/
def num (k : ℤ) : Z.{u} := ⟨Multiplicative.ofAdd k⟩

/-- The integer that an element of `Z` is. -/
def value (z : Z.{u}) : ℤ := z.down.toAdd

/-- The homomorphism `h : ℤ → G`, `h(k) = x ^ k`. -/
def through {G : Type u} [Group G] (x : G) : Z.{u} →* G where
  toFun z := x ^ value z
  map_one' := zpow_zero x
  map_mul' a b := zpow_add x (value a) (value b)

theorem through_one {G : Type u} [Group G] (x : G) : through x (num 1) = x := zpow_one x

/-- `α_G(x) = x ^ n` with `n = α_ℤ(1)`. -/
theorem decided (α : U.{u} ⟶ U.{u}) (G : GrpCat.{u}) (x : G) :
    α.app G x = x ^ value (α.app (GrpCat.of Z.{u}) (num 1)) := by
  let h : GrpCat.of Z.{u} ⟶ G := GrpCat.ofHom (through x)
  have natural : α.app G (h (num 1)) = h (α.app (GrpCat.of Z.{u}) (num 1)) :=
    ConcreteCategory.congr_hom (α.naturality h) (num 1)
  have start : h (num 1) = x := through_one x
  rw [start] at natural
  exact natural

/-- The same step for abelian groups. It uses only `G` and `ℤ`, and `ℤ` is abelian. -/
theorem decidedAb (α : 𝟭 CommGrpCat.{u} ⟶ 𝟭 CommGrpCat.{u}) (G : CommGrpCat.{u}) (x : G) :
    α.app G x = x ^ value (α.app (CommGrpCat.of Z.{u}) (num 1)) := by
  let h : CommGrpCat.of Z.{u} ⟶ G := CommGrpCat.ofHom (through x)
  have natural : α.app G (h (num 1)) = h (α.app (CommGrpCat.of Z.{u}) (num 1)) :=
    ConcreteCategory.congr_hom (α.naturality h) (num 1)
  have start : h (num 1) = x := through_one x
  rw [start] at natural
  exact natural

/-! ### Step 3. Different integers give different transformations -/

/-- In the group `ℤ` the map `p_n` sends the number `1` to the number `n`. -/
theorem one_pow (n : ℤ) : value ((num 1 : Z.{u}) ^ n) = n := by
  change n • (1 : ℤ) = n
  rw [smul_eq_mul, mul_one]

theorem different {m n : ℤ} (h : (num 1 : Z.{u}) ^ m = num 1 ^ n) : m = n := by
  rw [← one_pow.{u} m, h, one_pow]

/-! ### Step 4. Abelian groups -/

/-- In an abelian group `(xy)^n = x^n y^n`, so `p_n` is a homomorphism, and by Step 1 these
homomorphisms are a natural transformation of the identity functor. -/
def powerAb (n : ℤ) : 𝟭 CommGrpCat.{u} ⟶ 𝟭 CommGrpCat.{u} where
  app G := CommGrpCat.ofHom
    { toFun := fun x : G => x ^ n
      map_one' := one_zpow n
      map_mul' := fun x y => mul_zpow x y n }
  naturality G H f := by
    ext x
    exact (map_zpow f.hom x n).symm

theorem powerAb_apply (n : ℤ) (G : CommGrpCat.{u}) (x : G) : (powerAb n).app G x = x ^ n := rfl

/-! ### Step 5. All groups -/

/-- The triples of integers. -/
@[ext] structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Triple

instance : Mul Triple := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩⟩
instance : One Triple := ⟨⟨0, 0, 0⟩⟩
instance : Inv Triple := ⟨fun p => ⟨-p.a, -p.b, -p.c + p.a * p.b⟩⟩

theorem mul_def (p q : Triple) : p * q = ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩ := rfl
theorem one_def : (1 : Triple) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (p : Triple) : p⁻¹ = ⟨-p.a, -p.b, -p.c + p.a * p.b⟩ := rfl

/-- The Heisenberg group over `ℤ`. -/
instance : Group Triple where
  mul_assoc p q r := by ext <;> simp only [mul_def] <;> ring
  one_mul p := by ext <;> simp only [mul_def, one_def] <;> ring
  mul_one p := by ext <;> simp only [mul_def, one_def] <;> ring
  inv_mul_cancel p := by ext <;> simp only [mul_def, one_def, inv_def] <;> ring

/-- A family `t(n)` with `t(0) = 1` and `t(n + 1) = t(n) g` consists of the powers of `g`, for negative
`n` too: the step from `n` to `n + 1` can be made in both directions. -/
theorem zpow_of_step {g : Triple} (t : ℤ → Triple) (zero : t 0 = 1)
    (step : ∀ n, t (n + 1) = t n * g) (n : ℤ) : g ^ n = t n := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zero]
  | succ k ih => rw [zpow_add_one, ih, step]
  | pred k ih =>
    have back := step (-(k : ℤ) - 1)
    rw [sub_add_cancel] at back
    rw [zpow_sub_one, ih, back, mul_inv_cancel_right]

/-- `x = (1,0,0)`. -/
def x : Triple := ⟨1, 0, 0⟩
/-- `y = (0,1,0)`. -/
def y : Triple := ⟨0, 1, 0⟩

theorem xy : x * y = ⟨1, 1, 1⟩ := rfl

theorem x_zpow (n : ℤ) : x ^ n = ⟨n, 0, 0⟩ :=
  zpow_of_step (fun n => ⟨n, 0, 0⟩) rfl (fun n => by ext <;> simp [mul_def, x]) n

theorem y_zpow (n : ℤ) : y ^ n = ⟨0, n, 0⟩ :=
  zpow_of_step (fun n => ⟨0, n, 0⟩) rfl (fun n => by ext <;> simp [mul_def, y]) n

theorem powers_product (n : ℤ) : x ^ n * y ^ n = ⟨n, n, n ^ 2⟩ := by
  rw [x_zpow, y_zpow]
  ext <;> simp only [mul_def] <;> ring

/-- `n(n+1)/2` grows by `1 + n`. -/
theorem half_step (n : ℤ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (1 + n) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (1 + n) * 2 by ring,
    Int.add_mul_ediv_right _ _ two_ne_zero]

/-- `(xy)^n = (n, n, n(n+1)/2)` for every integer `n`. -/
theorem xy_zpow (n : ℤ) : (x * y) ^ n = ⟨n, n, n * (n + 1) / 2⟩ := by
  refine zpow_of_step (fun n => ⟨n, n, n * (n + 1) / 2⟩) rfl (fun n => ?_) n
  rw [xy]
  ext
  · rfl
  · rfl
  · simp only [mul_def, half_step]
    ring

/-- If `(xy)^n = x^n y^n`, then `n² = n`, so `n = 0` or `n = 1`. -/
theorem zero_or_one {n : ℤ} (h : (x * y) ^ n = x ^ n * y ^ n) : n = 0 ∨ n = 1 := by
  rw [xy_zpow, powers_product] at h
  have third : n * (n + 1) / 2 = n ^ 2 := congrArg Triple.c h
  have double : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_succ_self n).two_dvd
  have square : n * (n - 1) = 0 := by
    rw [third] at double
    linarith [double, show n * (n + 1) = n ^ 2 + n by ring, show n * (n - 1) = n ^ 2 - n by ring]
  exact (mul_eq_zero.mp square).imp id sub_eq_zero.mp

end Triple

/-- The constant maps `p_0`, as a natural transformation of the identity functor of all groups. -/
def constant : 𝟭 GrpCat.{u} ⟶ 𝟭 GrpCat.{u} where
  app G := GrpCat.ofHom
    { toFun := fun _ : G => 1
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm }
  naturality G H f := by
    ext x
    exact (map_one f.hom).symm

theorem constant_apply (G : GrpCat.{u}) (x : G) : constant.app G x = 1 := rfl

/-- A natural transformation of the identity functor is some `p_n` by Step 2. -/
theorem somePower (α : 𝟭 GrpCat.{u} ⟶ 𝟭 GrpCat.{u}) :
    ∃ n : ℤ, ∀ (G : GrpCat.{u}) (x : G), α.app G x = x ^ n :=
  ⟨_, decided (Functor.whiskerRight α U)⟩

/-- Its components are homomorphisms, also on the Heisenberg group, so `n = 0` or `n = 1`. -/
theorem onlyTwo {α : 𝟭 GrpCat.{u} ⟶ 𝟭 GrpCat.{u}} {n : ℤ}
    (h : ∀ (G : GrpCat.{u}) (x : G), α.app G x = x ^ n) : n = 0 ∨ n = 1 := by
  let H := GrpCat.of (ULift.{u} Triple)
  let x : H := ULift.up Triple.x
  let y : H := ULift.up Triple.y
  have hom : α.app H (x * y) = α.app H x * α.app H y := map_mul (α.app H).hom x y
  rw [h, h, h] at hom
  exact Triple.zero_or_one (congrArg ULift.down hom)

/-- `cat.natural.power-maps.proof`. The transformations `power n`, `powerAb n` have the components
`x ↦ x ^ n`, for every integer `n`.
(a) Every natural transformation `U ⇒ U` is `power n` for exactly one integer `n`.
(b) Every natural transformation of the identity functor of abelian groups to itself is `powerAb n` for
exactly one integer `n`.
(c) The identity functor of all groups has exactly two natural transformations to itself, the identity
maps, which are `p_1`, and the constant maps, which are `p_0`. -/
theorem powerMaps :
    ((∀ (n : ℤ) (G : GrpCat.{u}) (x : G), (power n).app G x = x ^ n) ∧
      ∀ α : U.{u} ⟶ U.{u}, ∃! n : ℤ, α = power n) ∧
    ((∀ (n : ℤ) (G : CommGrpCat.{u}) (x : G), (powerAb n).app G x = x ^ n) ∧
      ∀ α : 𝟭 CommGrpCat.{u} ⟶ 𝟭 CommGrpCat.{u}, ∃! n : ℤ, α = powerAb n) ∧
    ((∀ (G : GrpCat.{u}) (x : G), NatTrans.app (𝟙 (𝟭 GrpCat.{u})) G x = x ^ (1 : ℤ)) ∧
      (∀ (G : GrpCat.{u}) (x : G), constant.app G x = 1 ∧ constant.app G x = x ^ (0 : ℤ)) ∧
      𝟙 (𝟭 GrpCat.{u}) ≠ constant ∧
      ∀ α : 𝟭 GrpCat.{u} ⟶ 𝟭 GrpCat.{u}, α = 𝟙 (𝟭 GrpCat.{u}) ∨ α = constant) := by
  refine ⟨⟨power_apply, fun α => ⟨value (α.app (GrpCat.of Z.{u}) (num 1)), ?_, fun m hm => ?_⟩⟩,
    ⟨powerAb_apply, fun α => ⟨value (α.app (CommGrpCat.of Z.{u}) (num 1)), ?_, fun m hm => ?_⟩⟩,
    ⟨fun G x => (zpow_one x).symm, fun G x => ⟨rfl, (zpow_zero x).symm⟩, fun same => ?_, fun α => ?_⟩⟩
  · ext G x
    exact decided α G x
  · subst hm
    exact (one_pow m).symm
  · ext G x
    exact decidedAb α G x
  · subst hm
    exact (one_pow m).symm
  · have at_one : (num 1 : Z.{u}) = 1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app same (GrpCat.of Z.{u})) (num 1)
    exact one_ne_zero (congrArg value at_one)
  · obtain ⟨n, hn⟩ := somePower α
    rcases onlyTwo hn with rfl | rfl
    · right
      ext G x
      exact (hn G x).trans (zpow_zero x)
    · left
      ext G x
      exact (hn G x).trans (zpow_one x)

/-- The closing remark, as far as it is a statement: if every element of every `F(X)` is the image of one
element `e` of `F(A)` under an arrow, then a natural transformation from `F` is known from its value at
`e`. -/
theorem oneElementDecides {C : Type u} [Category.{v} C] (F F' : C ⥤ Type w) (A : C) (e : F.obj A)
    (all : ∀ (X : C) (x : F.obj X), ∃ h : A ⟶ X, F.map h e = x) (α β : F ⟶ F')
    (same : α.app A e = β.app A e) : α = β := by
  ext X x
  obtain ⟨h, rfl⟩ := all X x
  have left : α.app X (F.map h e) = F'.map h (α.app A e) :=
    ConcreteCategory.congr_hom (α.naturality h) e
  have right : β.app X (F.map h e) = F'.map h (β.app A e) :=
    ConcreteCategory.congr_hom (β.naturality h) e
  exact left.trans ((congrArg _ same).trans right.symm)

end Arche.Lessons.First.W3Natural.PowerMaps
