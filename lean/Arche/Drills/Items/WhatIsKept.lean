import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhatIsKept

/-!
Certificates for the drills of `library/drills/dev.grp.homs.isomorphism.what-is-kept.yaml`.
-/

/-- A map between groups is an isomorphism if it is a bijection that respects products. -/
def IsIso {G H : Type*} [Group G] [Group H] (f : G → H) : Prop :=
  Function.Bijective f ∧ ∀ x y, f (x * y) = f x * f y

/-! ### Does it respect products? -/

theorem conj_iso {G : Type*} [Group G] (g : G) : IsIso fun x : G => g * x * g⁻¹ :=
  ⟨(MulAut.conj g).bijective, fun x y => map_mul (MulAut.conj g) x y⟩

theorem conj_sq_iso {G : Type*} [Group G] (g : G) :
    IsIso fun x : G => g ^ 2 * x * g ^ (-2 : ℤ) := by
  have h : (g ^ (-2 : ℤ)) = (g ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  simp only [h]
  exact conj_iso (g ^ 2)

theorem inv_iso_iff {G : Type*} [Group G] :
    (IsIso fun x : G => x⁻¹) ↔ ∀ x y : G, x * y = y * x := by
  refine ⟨fun h x y => ?_, fun h => ⟨inv_involutive.bijective, fun x y => ?_⟩⟩
  · have := h.2 y⁻¹ x⁻¹
    simpa using this
  · simp only [mul_inv_rev]
    exact h _ _

theorem left_iso {G : Type*} [Group G] {g : G} (h : IsIso fun x : G => g * x) : g = 1 := by
  have := h.2 1 1
  simpa using this

theorem sq_two {G : Type*} [Group G] (hG : Nat.card G = 2) :
    (∀ x : G, x ^ 2 = 1) ∧ ¬ IsIso fun x : G => x ^ 2 := by
  have h : ∀ x : G, x ^ 2 = 1 := fun x => by rw [← hG]; exact pow_card_eq_one'
  refine ⟨h, fun hi => ?_⟩
  have : Subsingleton G := ⟨fun x y => hi.1.1 (by simp only [h])⟩
  have := Nat.card_of_subsingleton (1 : G)
  omega

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/always-an-isomorphism`.
Options 1 and 3: `x ↦ gxg⁻¹` and `x ↦ g²xg⁻²` are isomorphisms for every group and every `g`.
Options 0, 2 and 4: `x ↦ x⁻¹`, `x ↦ gx` and `x ↦ x²` are not isomorphisms for every group and every
`g`. Then what the explanation says: `x ↦ g⁻¹xg` leads back from `x ↦ gxg⁻¹`; `x ↦ x⁻¹` is an
isomorphism exactly if the group is abelian; `x ↦ gx` sends `e` to `g` and is an isomorphism only for
`g = e`; in a group with two elements all squares are `e`, and squaring is no isomorphism. -/
theorem always_an_isomorphism :
    (¬ (∀ (G : Type) [Group G], IsIso fun x : G => x⁻¹) ∧
      (∀ (G : Type*) [Group G] (g : G), IsIso fun x : G => g * x * g⁻¹) ∧
      ¬ (∀ (G : Type) [Group G] (g : G), IsIso fun x : G => g * x) ∧
      (∀ (G : Type*) [Group G] (g : G), IsIso fun x : G => g ^ 2 * x * g ^ (-2 : ℤ)) ∧
      ¬ (∀ (G : Type) [Group G], IsIso fun x : G => x ^ 2)) ∧
    (∀ (G : Type*) [Group G] (g x : G),
      g⁻¹ * (g * x * g⁻¹) * g = x ∧ g * (g⁻¹ * x * g) * g⁻¹ = x) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y)⁻¹ = y⁻¹ * x⁻¹) ∧
      ((IsIso fun x : G => x⁻¹) ↔ ∀ x y : G, x * y = y * x)) ∧
    (∀ (G : Type*) [Group G] (g : G), g * 1 = g ∧ ((IsIso fun x : G => g * x) → g = 1)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 2 →
      (∀ x : G, x ^ 2 = 1) ∧ ¬ IsIso fun x : G => x ^ 2) := by
  refine ⟨⟨fun h => ?_, fun G _ g => conj_iso g, fun h => ?_, fun G _ g => conj_sq_iso g,
    fun h => ?_⟩, fun G _ g x => ?_, fun G _ => ⟨mul_inv_rev, inv_iso_iff⟩,
    fun G _ g => ⟨mul_one g, left_iso⟩, fun G _ hG => sq_two hG⟩
  · have := inv_iso_iff.1 (h (Equiv.Perm (Fin 3)))
    revert this; decide
  · have := left_iso (h (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))
    revert this; decide
  · exact (sq_two (G := Multiplicative (ZMod 2)) (by simp)).2 (h _)
  · constructor <;> group

/-! ### Symmetries of figures in the plane -/

/-- The symmetries of a figure with the set `S` of corners: the distance-preserving bijections of the
plane that send `S` onto itself. The product `f * g` is first `g`, then `f`. -/
def Sym (S : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {f | f '' S = S}
  one_mem' := by change (fun x => x) '' S = S; simp
  mul_mem' := by
    intro f g hf hg
    change (fun x => f (g x)) '' S = S
    rw [← Set.image_image f g, show g '' S = S from hg, show f '' S = S from hf]
  inv_mem' := by
    intro f hf
    change f.symm '' S = S
    conv_lhs => rw [← show f '' S = S from hf]
    rw [Set.image_image]; simp

/-- The corners of a regular `n`-gon: the complex numbers with `zⁿ = 1`. A square is the case `4`, a
regular hexagon the case `6`. -/
def corners (n : ℕ) : Set ℂ := {z | z ^ n = 1}

/-- The corners `±a ± bi` of a rectangle with the sides `2a` and `2b`. -/
def rectangle (a b : ℝ) : Set ℂ := {z | (z.re = a ∨ z.re = -a) ∧ (z.im = b ∨ z.im = -b)}

/-- The four sides of the square, each given by its two end points `z` and `iz`. -/
def sides : Set (Set ℂ) := {t | ∃ z ∈ corners 4, t = {z, Complex.I * z}}

/-- The longest diagonals of a regular `n`-gon for even `n`, each given by its two end points `z` and
`-z`. For `n = 4` these are all diagonals. -/
def diagonals (n : ℕ) : Set (Set ℂ) := {t | ∃ z ∈ corners n, t = {z, -z}}

/-- A symmetry is a rotation (about the centre `0`) if it multiplies by a fixed number. -/
def IsRotation (f : ℂ ≃ᵢ ℂ) : Prop := ∃ a : ℂ, ∀ z, f z = a * z

/-- The rotations among the symmetries. -/
def Rot (S : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {f | f ∈ Sym S ∧ IsRotation f}
  one_mem' := ⟨one_mem _, 1, fun z => by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, a, ha⟩ ⟨hg, b, hb⟩
    exact ⟨mul_mem hf hg, a * b, fun z => by
      rw [IsometryEquiv.mul_apply, hb, ha, mul_assoc]⟩
  inv_mem' := by
    rintro f ⟨hf, a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      have : f 1 = f 0 := by simp [ha]
      exact one_ne_zero (f.injective this)
    refine ⟨inv_mem hf, a⁻¹, fun z => f.injective ?_⟩
    rw [IsometryEquiv.apply_inv_self, ha, mul_inv_cancel_left₀ ha0]

/-- The group `K` permutes the things in `T`, and different elements give different permutations. -/
def TellsApart (K : Subgroup (ℂ ≃ᵢ ℂ)) (T : Set (Set ℂ)) : Prop :=
  ∀ f ∈ K, ∀ g ∈ K, (∀ t ∈ T, f '' t = g '' t) → f = g

/-- Every element of the group `K` sends things in `T` to things in `T`, and reaches all of them. -/
def Permutes (K : Subgroup (ℂ ≃ᵢ ℂ)) (T : Set (Set ℂ)) : Prop :=
  ∀ f ∈ K, Set.BijOn (fun t => f '' t) T T

/-- It is enough that every element sends things to things, since inverses do so too. -/
theorem permutes_of {K : Subgroup (ℂ ≃ᵢ ℂ)} {T : Set (Set ℂ)}
    (h : ∀ f ∈ K, ∀ t ∈ T, f '' t ∈ T) : Permutes K T := by
  intro f hf
  refine ⟨h f hf, (Set.image_injective.2 f.injective).injOn, fun t ht => ?_⟩
  refine ⟨_, h _ (inv_mem hf) t ht, ?_⟩
  change f '' (f.symm '' t) = t
  rw [Set.image_image]; simp

/-- An isometry that permutes points of a circle about `0`, among them two opposite ones, leaves `0`
in its place. -/
theorem fixes_centre {S : Set ℂ} {r : ℝ} (hS : ∀ z ∈ S, ‖z‖ = r) {p : ℂ} (hp : p ∈ S)
    (hp' : -p ∈ S) {f : ℂ ≃ᵢ ℂ} (hf : f ∈ Sym S) : f 0 = 0 := by
  have hf' : f '' S = S := hf
  have h1 := hS _ (hf'.subset ⟨p, hp, rfl⟩)
  have h2 := hS _ (hf'.subset ⟨-p, hp', rfl⟩)
  have h3 : ‖f p - f (-p)‖ = 2 * r := by
    rw [← dist_eq_norm, f.dist_eq, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, hS p hp]
    simp
  have h4 := parallelogram_law_with_norm ℝ (f p) (f (-p))
  rw [h1, h2, h3] at h4
  have h5 : f p + f (-p) = 0 := by
    rw [← norm_eq_zero, ← mul_self_eq_zero]; linarith
  have h6 := f.map_midpoint p (-p)
  rw [midpoint_self_neg, midpoint_eq_smul_add, h5, smul_zero] at h6
  exact h6

/-- Such an isometry is `z ↦ az` or `z ↦ a z̄`, with `|a| = 1`. -/
theorem form {S : Set ℂ} {r : ℝ} (hS : ∀ z ∈ S, ‖z‖ = r) {p : ℂ} (hp : p ∈ S)
    (hp' : -p ∈ S) {f : ℂ ≃ᵢ ℂ} (hf : f ∈ Sym S) :
    ∃ a : Circle, (∀ z, f z = a * z) ∨ ∀ z, f z = a * (starRingEnd ℂ) z := by
  obtain ⟨a, h | h⟩ :=
    linear_isometry_complex (f.toRealLinearIsometryEquivOfMapZero (fixes_centre hS hp hp' hf))
  · exact ⟨a, Or.inl fun z => by simpa using DFunLike.congr_fun h z⟩
  · exact ⟨a, Or.inr fun z => by simpa using DFunLike.congr_fun h z⟩

/-- Multiplication by `a`, or conjugation followed by it, as an isometry of the plane. -/
noncomputable def mk (a : Circle) (c : Bool) : ℂ ≃ᵢ ℂ :=
  if c then (Complex.conjLIE.trans (rotation a)).toIsometryEquiv else (rotation a).toIsometryEquiv

theorem mk_false (a : Circle) (z : ℂ) : mk a false z = a * z := by simp [mk]

theorem mk_true (a : Circle) (z : ℂ) : mk a true z = a * (starRingEnd ℂ) z := by simp [mk]

theorem mk_injective : Function.Injective fun p : Circle × Bool => mk p.1 p.2 := by
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  have h1 := DFunLike.congr_fun h 1
  have hI := DFunLike.congr_fun h Complex.I
  have key : ∀ x : Circle, (x : ℂ) * Complex.I ≠ -((x : ℂ) * Complex.I) := fun x hx => by
    have := self_eq_neg.1 hx
    simp at this
  cases c <;> cases d <;> simp only [mk_false, mk_true, map_one, mul_one, Complex.conj_I,
    mul_neg] at h1 hI
  · rw [Circle.ext h1]
  · rw [h1] at hI; exact absurd hI (key b)
  · rw [h1] at hI; exact absurd hI.symm (key b)
  · rw [Circle.ext h1]

/-- There are `m` points `a` on the circle with `aᵐ = 1`. -/
theorem card_roots (m : ℕ) [NeZero m] : Nat.card {a : Circle // a ^ m = 1} = m := by
  have e : {a : Circle // a ^ m = 1} ≃ rootsOfUnity m ℂ :=
    { toFun := fun a => ⟨Circle.toUnits a.1, by
        rw [mem_rootsOfUnity, ← map_pow, a.2, map_one]⟩
      invFun := fun u => ⟨⟨(u : ℂˣ), by
          have h : ((u : ℂˣ) : ℂ) ^ m = 1 := by
            have := (mem_rootsOfUnity m _).1 u.2
            rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
          simpa [Submonoid.unitSphere] using Complex.norm_eq_one_of_pow_eq_one h (NeZero.ne m)⟩, by
          have := (mem_rootsOfUnity m _).1 u.2
          ext
          change ((u : ℂˣ) : ℂ) ^ m = 1
          rw [← Units.val_pow_eq_pow_val, this, Units.val_one]⟩
      left_inv := fun a => by ext; rfl
      right_inv := fun u => by ext; rfl }
  rw [Nat.card_congr e, Complex.card_rootsOfUnity]

/-- If the symmetries are exactly `z ↦ az` and `z ↦ a z̄` with `aᵐ = 1`, there are `2m` of them, and
`m` rotations. -/
theorem card_sym {S : Set ℂ} (m : ℕ) [NeZero m]
    (h1 : ∀ f ∈ Sym S, ∃ a c, f = mk a c) (h2 : ∀ a c, mk a c ∈ Sym S ↔ a ^ m = 1) :
    Nat.card (Sym S) = 2 * m ∧ Nat.card (Rot S) = m := by
  constructor
  · have e : {a : Circle // a ^ m = 1} × Bool ≃ Sym S :=
      Equiv.ofBijective (fun p => ⟨mk p.1.1 p.2, (h2 _ _).2 p.1.2⟩) <| by
        constructor
        · rintro ⟨⟨a, ha⟩, c⟩ ⟨⟨b, hb⟩, d⟩ h
          have := @mk_injective (a, c) (b, d) (congrArg Subtype.val h)
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          rfl
        · rintro ⟨f, hf⟩
          obtain ⟨a, c, rfl⟩ := h1 f hf
          exact ⟨⟨⟨a, (h2 _ _).1 hf⟩, c⟩, rfl⟩
    rw [← Nat.card_congr e, Nat.card_prod, card_roots]
    simp [mul_comm]
  · have e : {a : Circle // a ^ m = 1} ≃ Rot S :=
      Equiv.ofBijective (fun p => ⟨mk p.1 false, (h2 _ _).2 p.2, p.1, mk_false p.1⟩) <| by
        constructor
        · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          have := @mk_injective (a, false) (b, false) (congrArg Subtype.val h)
          simp only [Prod.mk.injEq, and_true] at this
          exact Subtype.ext this
        · rintro ⟨f, hf, b, hb⟩
          obtain ⟨a, c, rfl⟩ := h1 f hf
          cases c
          · exact ⟨⟨a, (h2 _ _).1 hf⟩, rfl⟩
          · exfalso
            have e1 := hb 1
            have e2 := hb Complex.I
            simp only [mk_true, map_one, mul_one, Complex.conj_I, mul_neg] at e1 e2
            rw [e1] at e2
            have := neg_eq_self.1 e2
            rw [← e1] at this
            simp at this
    rw [← Nat.card_congr e, card_roots]

/-- An isometry with `f z ∈ S` for all `z ∈ S` is a symmetry, for a finite set `S`. -/
theorem mem_sym {S : Set ℂ} (hS : S.Finite) {f : ℂ ≃ᵢ ℂ} (h : ∀ z ∈ S, f z ∈ S) : f ∈ Sym S :=
  Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 h)
    (Set.ncard_image_of_injective S f.injective).ge hS

theorem corners_finite (n : ℕ) [NeZero n] : (corners n).Finite := by
  refine (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
  have hz' : z ^ n = 1 := hz
  simpa [Polynomial.mem_nthRoots (NeZero.pos n)] using hz'

theorem corners_norm (n : ℕ) [NeZero n] : ∀ z ∈ corners n, ‖z‖ = 1 :=
  fun _ hz => Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne n)

/-- The symmetries of a regular `n`-gon with even `n`. -/
theorem corners_form {n : ℕ} [NeZero n] (hn : Even n) {f : ℂ ≃ᵢ ℂ} (hf : f ∈ Sym (corners n)) :
    ∃ a c, f = mk a c := by
  obtain ⟨a, h | h⟩ := form (corners_norm n) (p := 1) (one_pow n) (hn.neg_one_pow) hf
  · exact ⟨a, false, IsometryEquiv.ext fun z => by rw [h, mk_false]⟩
  · exact ⟨a, true, IsometryEquiv.ext fun z => by rw [h, mk_true]⟩

theorem corners_mem (n : ℕ) [NeZero n] (a : Circle) (c : Bool) :
    mk a c ∈ Sym (corners n) ↔ a ^ n = 1 := by
  constructor
  · intro h
    have h1 : mk a c 1 ∈ corners n :=
      (show mk a c '' corners n = corners n from h).subset ⟨1, one_pow n, rfl⟩
    have h2 : mk a c 1 = a := by cases c <;> simp [mk_false, mk_true]
    rw [h2] at h1
    ext
    rw [Circle.coe_pow, Circle.coe_one]
    exact h1
  · intro h
    have h' : (a : ℂ) ^ n = 1 := by rw [← Circle.coe_pow, h, Circle.coe_one]
    refine mem_sym (corners_finite n) fun z hz => ?_
    have hz' : z ^ n = 1 := hz
    cases c
    · change (mk a false z) ^ n = 1
      rw [mk_false, mul_pow, h', hz', one_mul]
    · change (mk a true z) ^ n = 1
      rw [mk_true, mul_pow, h', ← map_pow, hz', map_one, one_mul]

/-- A square has 8 symmetries and 4 rotations, a regular hexagon 12 symmetries. -/
theorem corners_card (n : ℕ) [NeZero n] (hn : Even n) :
    Nat.card (Sym (corners n)) = 2 * n ∧ Nat.card (Rot (corners n)) = n :=
  card_sym n (fun _ => corners_form hn) (corners_mem n)

/-- The half turn `z ↦ -z`. -/
noncomputable def halfTurn : ℂ ≃ᵢ ℂ := IsometryEquiv.neg ℂ

theorem halfTurn_apply (z : ℂ) : halfTurn z = -z := rfl

theorem halfTurn_ne : halfTurn ≠ 1 := fun h => by
  have := DFunLike.congr_fun h 1
  rw [halfTurn_apply, IsometryEquiv.coe_one, id, neg_eq_self] at this
  exact one_ne_zero this

theorem halfTurn_diagonal (z : ℂ) : halfTurn '' {z, -z} = {z, -z} := by
  rw [Set.image_pair, halfTurn_apply, halfTurn_apply, neg_neg, Set.pair_comm]

theorem halfTurn_mem {n : ℕ} [NeZero n] (hn : Even n) : halfTurn ∈ Sym (corners n) :=
  mem_sym (corners_finite n) fun z hz => by
    change (-z) ^ n = 1
    rw [hn.neg_pow]; exact hz

/-- Every symmetry permutes the longest diagonals. -/
theorem permutes_diagonals {n : ℕ} [NeZero n] (hn : Even n) :
    Permutes (Sym (corners n)) (diagonals n) := by
  refine permutes_of ?_
  rintro f hf _ ⟨z, hz, rfl⟩
  refine ⟨f z, (show f '' corners n = corners n from hf).subset ⟨z, hz, rfl⟩, ?_⟩
  obtain ⟨a, c, rfl⟩ := corners_form hn hf
  rw [Set.image_pair]
  cases c <;> simp [mk_false, mk_true]

/-- Every symmetry permutes the corners. -/
theorem permutes_corners (S : Set ℂ) : Permutes (Sym S) {t | ∃ z ∈ S, t = {z}} := by
  refine permutes_of ?_
  rintro f hf _ ⟨z, hz, rfl⟩
  exact ⟨f z, (show f '' S = S from hf).subset ⟨z, hz, rfl⟩, Set.image_singleton⟩

/-- The rotation `z ↦ az` with `a ≠ 0` that sends the side from `z` to `iz` to itself is the neutral
one; more generally two rotations that send it to the same place are equal. -/
theorem side_tells {a b z : ℂ} (hz : z ≠ 0) (ha : a ≠ 0)
    (h : ({a * z, a * (Complex.I * z)} : Set ℂ) = {b * z, b * (Complex.I * z)}) : a = b := by
  have h1 : a * z ∈ ({b * z, b * (Complex.I * z)} : Set ℂ) := h ▸ Set.mem_insert _ _
  have h2 : a * (Complex.I * z) ∈ ({b * z, b * (Complex.I * z)} : Set ℂ) :=
    h ▸ Set.mem_insert_of_mem _ rfl
  rcases h1 with h1 | h1
  · exact mul_right_cancel₀ hz h1
  · have h1 : a * z = b * (Complex.I * z) := h1
    rcases h2 with h2 | h2
    · exfalso
      have h3 : a * z = -(a * z) := by
        linear_combination h1 - Complex.I * h2 + a * z * Complex.I_sq
      have := self_eq_neg.1 h3
      simp [ha, hz] at this
    · have h2 : a * (Complex.I * z) = b * (Complex.I * z) := h2
      exact mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero hz) h2

theorem rotation_side {f g : ℂ ≃ᵢ ℂ} (hf : IsRotation f) (hg : IsRotation g) {t : Set ℂ}
    (ht : t ∈ sides) (h : f '' t = g '' t) : f = g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨z, hz, rfl⟩ := ht
  have hz0 : z ≠ 0 := by rintro rfl; simp [corners] at hz
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact one_ne_zero (f.injective (show f 1 = f 0 by simp [ha]))
  rw [Set.image_pair, Set.image_pair, ha, ha, hb, hb] at h
  have := side_tells hz0 ha0 h
  exact IsometryEquiv.ext fun w => by rw [ha, hb, this]

/-- The symmetries of a rectangle that is not a square are `z ↦ ±z` and `z ↦ ±z̄`. -/
theorem rectangle_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (a : Circle) (c : Bool) :
    mk a c ∈ Sym (rectangle x y) ↔ a ^ 2 = 1 := by
  have fin : (rectangle x y).Finite := by
    refine (Set.toFinite ({⟨x, y⟩, ⟨x, -y⟩, ⟨-x, y⟩, ⟨-x, -y⟩} : Set ℂ)).subset ?_
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    simp only at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
  have sq : a ^ 2 = 1 ↔ (a : ℂ) = 1 ∨ (a : ℂ) = -1 := by
    rw [← sq_eq_one_iff, ← Circle.coe_pow, Circle.coe_eq_one]
  rw [sq]
  constructor
  · intro h
    have hm : ∀ z ∈ rectangle x y, mk a c z ∈ rectangle x y := fun z hz =>
      (show mk a c '' rectangle x y = rectangle x y from h).subset ⟨z, hz, rfl⟩
    have h1 := hm ⟨x, y⟩ ⟨Or.inl rfl, Or.inl rfl⟩
    have h2 := hm ⟨x, -y⟩ ⟨Or.inl rfl, Or.inr rfl⟩
    have n : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]; exact Circle.normSq_coe a
    have h3 : ((a : ℂ).re * x - (a : ℂ).im * y = x ∨ (a : ℂ).re * x - (a : ℂ).im * y = -x) ∧
        ((a : ℂ).re * x + (a : ℂ).im * y = x ∨ (a : ℂ).re * x + (a : ℂ).im * y = -x) ∧
        ((a : ℂ).re * y + (a : ℂ).im * x = y ∨ (a : ℂ).re * y + (a : ℂ).im * x = -y) := by
      obtain ⟨h4, h5⟩ := h1
      obtain ⟨h6, h7⟩ := h2
      cases c <;> simp only [mk_false, mk_true, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, mul_neg, neg_neg, sub_neg_eq_add] at h4 h5 h6 h7
      · exact ⟨h4, h6, h5⟩
      · exact ⟨h6, h4, h7⟩
    generalize hu : (a : ℂ).re = u at n h3
    generalize hv : (a : ℂ).im = v at n h3
    have key : v = 0 := by
      by_contra hv0
      have hvy : v * y ≠ 0 := mul_ne_zero hv0 hy.ne'
      have hu0 : u = 0 := by
        have : u * x = 0 := by
          rcases h3.1 with e | e <;> rcases h3.2.1 with e' | e' <;>
            first | linarith | exact absurd (by linarith) hvy
        exact (mul_eq_zero.1 this).resolve_right hx.ne'
      subst hu0
      have hv1 : v = 1 ∨ v = -1 := mul_self_eq_one_iff.1 (by linarith)
      apply hxy
      rcases hv1 with rfl | rfl <;> rcases h3.1 with e | e <;> linarith
    subst key
    have hu1 : u = 1 ∨ u = -1 := mul_self_eq_one_iff.1 (by linarith)
    rcases hu1 with rfl | rfl
    · exact Or.inl (Complex.ext (by simpa using hu) (by simpa using hv))
    · exact Or.inr (Complex.ext (by simpa using hu) (by simpa using hv))
  · intro h
    refine mem_sym fin ?_
    rintro z ⟨h1, h2⟩
    rcases h with h | h <;> cases c <;>
      simp only [rectangle, mk_false, mk_true, h, one_mul, neg_mul, Set.mem_ofPred_eq,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg,
        neg_eq_iff_eq_neg] <;> tauto

theorem rectangle_form {x y : ℝ} {f : ℂ ≃ᵢ ℂ} (hf : f ∈ Sym (rectangle x y)) :
    ∃ a c, f = mk a c := by
  have hn : ∀ z ∈ rectangle x y, ‖z‖ = √(x * x + y * y) := by
    rintro z ⟨h1, h2⟩
    rw [Complex.norm_def, Complex.normSq_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp
  obtain ⟨a, h | h⟩ := form hn (p := ⟨x, y⟩) ⟨Or.inl rfl, Or.inl rfl⟩
    ⟨Or.inr rfl, Or.inr rfl⟩ hf
  · exact ⟨a, false, IsometryEquiv.ext fun z => by rw [h, mk_false]⟩
  · exact ⟨a, true, IsometryEquiv.ext fun z => by rw [h, mk_true]⟩

/-- Two such isometries are equal if they agree at `1` and at `i`. -/
theorem mk_ext {a b : Circle} {c d : Bool} (h1 : mk a c 1 = mk b d 1)
    (hI : mk a c Complex.I = mk b d Complex.I) : mk a c = mk b d := by
  refine IsometryEquiv.ext fun z => ?_
  have key : ∀ (a : Circle) (c : Bool),
      mk a c z = z.re * mk a c 1 + z.im * mk a c Complex.I := by
    intro a c
    cases c
    · simp only [mk_false]
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    · simp only [mk_true]
      conv_lhs => rw [← Complex.re_add_im z]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one]
      ring
  rw [key, key b d, h1, hI]

theorem square_corners_tell : TellsApart (Sym (corners 4)) {t | ∃ z ∈ corners 4, t = {z}} := by
  intro f hf g hg h
  obtain ⟨a, c, rfl⟩ := corners_form (by decide) hf
  obtain ⟨b, d, rfl⟩ := corners_form (by decide) hg
  have h1 := h {1} ⟨1, one_pow 4, rfl⟩
  have hI := h {Complex.I} ⟨Complex.I, Complex.I_pow_four, rfl⟩
  rw [Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff] at h1 hI
  exact mk_ext h1 hI

theorem rectangle_corners_tell {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    TellsApart (Sym (rectangle x y)) {t | ∃ z ∈ rectangle x y, t = {z}} := by
  intro f hf g hg h
  obtain ⟨a, c, rfl⟩ := rectangle_form hf
  obtain ⟨b, d, rfl⟩ := rectangle_form hg
  have h1 := h {⟨x, y⟩} ⟨_, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
  have h2 := h {⟨x, -y⟩} ⟨_, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
  rw [Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff] at h1 h2
  have e1 : ∀ (a : Circle) (c : Bool),
      mk a c ⟨x, y⟩ + mk a c ⟨x, -y⟩ = (2 * x : ℂ) * mk a c 1 := by
    intro a c
    cases c <;> simp only [mk_false, mk_true] <;> rw [← mul_add, mul_left_comm] <;>
      congr 1 <;> apply Complex.ext <;> simp <;> ring
  have e2 : ∀ (a : Circle) (c : Bool),
      mk a c ⟨x, y⟩ - mk a c ⟨x, -y⟩ = (2 * y : ℂ) * mk a c Complex.I := by
    intro a c
    cases c <;> simp only [mk_false, mk_true] <;> rw [← mul_sub, mul_left_comm] <;>
      congr 1 <;> apply Complex.ext <;> simp <;> ring
  have hx' : (2 * x : ℂ) ≠ 0 := by simpa using hx.ne'
  have hy' : (2 * y : ℂ) ≠ 0 := by simpa using hy.ne'
  refine mk_ext (mul_left_cancel₀ hx' ?_) (mul_left_cancel₀ hy' ?_)
  · rw [← e1, ← e1, h1, h2]
  · rw [← e2, ← e2, h1, h2]

theorem permutes_sides : Permutes (Rot (corners 4)) sides := by
  refine permutes_of ?_
  rintro f ⟨hf, a, ha⟩ _ ⟨z, hz, rfl⟩
  refine ⟨f z, (show f '' corners 4 = corners 4 from hf).subset ⟨z, hz, rfl⟩, ?_⟩
  rw [Set.image_pair, ha, ha, mul_left_comm]

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/no-difference-lost`. A symmetry of a figure is a
distance-preserving bijection of the plane that sends the set of corners onto itself.
In each of the five lines the group permutes the things named. In lines 0, 2 and 3 different elements
give different permutations, and in lines 1 and 4 they do not. The groups have 4, 8, 8, 4 and 12
elements. The half turn is a symmetry of the square and of the hexagon other than the neutral one, and
it sends each (longest) diagonal to itself. A rotation of the square that sends one side to itself is
the neutral one. In line 3 the rectangle has any two different side lengths `2x` and `2y`. -/
theorem no_difference_lost :
    (TellsApart (Rot (corners 4)) sides ∧
      ¬ TellsApart (Sym (corners 4)) (diagonals 4) ∧
      TellsApart (Sym (corners 4)) {t | ∃ z ∈ corners 4, t = {z}} ∧
      (∀ x y : ℝ, 0 < x → 0 < y → x ≠ y →
        TellsApart (Sym (rectangle x y)) {t | ∃ z ∈ rectangle x y, t = {z}}) ∧
      ¬ TellsApart (Sym (corners 6)) (diagonals 6)) ∧
    (Permutes (Rot (corners 4)) sides ∧ Permutes (Sym (corners 4)) (diagonals 4) ∧
      Permutes (Sym (corners 4)) {t | ∃ z ∈ corners 4, t = {z}} ∧
      (∀ x y : ℝ, Permutes (Sym (rectangle x y)) {t | ∃ z ∈ rectangle x y, t = {z}}) ∧
      Permutes (Sym (corners 6)) (diagonals 6)) ∧
    (Nat.card (Rot (corners 4)) = 4 ∧ Nat.card (Sym (corners 4)) = 8 ∧
      (∀ x y : ℝ, 0 < x → 0 < y → x ≠ y → Nat.card (Sym (rectangle x y)) = 4) ∧
      Nat.card (Sym (corners 6)) = 12) ∧
    (halfTurn ≠ 1 ∧ halfTurn ∈ Sym (corners 4) ∧ halfTurn ∈ Sym (corners 6) ∧
      (∀ t ∈ diagonals 4, halfTurn '' t = t) ∧ ∀ t ∈ diagonals 6, halfTurn '' t = t) ∧
    (∀ f ∈ Rot (corners 4), ∀ t ∈ sides, f '' t = t → f = 1) := by
  have e4 : Even 4 := by decide
  have e6 : Even 6 := by decide
  have one : ∀ t : Set ℂ, (1 : ℂ ≃ᵢ ℂ) '' t = t := fun t => Set.image_id t
  have hd : ∀ n, ∀ t ∈ diagonals n, halfTurn '' t = t := by
    rintro n _ ⟨z, -, rfl⟩
    exact halfTurn_diagonal z
  have no : ∀ (n : ℕ) [NeZero n], Even n → ¬ TellsApart (Sym (corners n)) (diagonals n) :=
    fun n _ hn h => halfTurn_ne <| h _ (halfTurn_mem hn) _ (one_mem _) fun t ht => by
      rw [hd n t ht, one]
  refine ⟨⟨fun f hf g hg h => ?_, no 4 e4, square_corners_tell,
      fun x y hx hy _ => rectangle_corners_tell hx hy, no 6 e6⟩,
    ⟨permutes_sides, permutes_diagonals e4, permutes_corners _, fun x y => permutes_corners _,
      permutes_diagonals e6⟩,
    ⟨(corners_card 4 e4).2, (corners_card 4 e4).1, fun x y hx hy hxy =>
      (card_sym 2 (fun _ => rectangle_form) (rectangle_mem hx hy hxy)).1, (corners_card 6 e6).1⟩,
    ⟨halfTurn_ne, halfTurn_mem e4, halfTurn_mem e6, hd 4, hd 6⟩, fun f hf t ht h => ?_⟩
  · have ht : ({1, Complex.I * 1} : Set ℂ) ∈ sides := ⟨1, one_pow 4, rfl⟩
    exact rotation_side hf.2 hg.2 ht (h _ ht)
  · exact rotation_side hf.2 (one_mem (Rot (corners 4))).2 ht (by rw [h, one])

/-! ### The same, or not? -/

/-- The positive rational numbers under multiplication. -/
abbrev PosRat : Type := {q : ℚ // 0 < q}

/-- Two symmetries of the square that do not commute: the quarter turn and a reflection. -/
theorem square_not_commutative : ∃ f g : Sym (corners 4), f * g ≠ g * f := by
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hi : (i : ℂ) = Complex.I := rfl
  have h4 : i ^ 4 = 1 := by
    ext; rw [Circle.coe_pow, hi, Complex.I_pow_four, Circle.coe_one]
  refine ⟨⟨mk i false, (corners_mem 4 _ _).2 h4⟩, ⟨mk 1 true, (corners_mem 4 _ _).2 (one_pow 4)⟩,
    fun h => ?_⟩
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h) 1
  change mk i false (mk 1 true 1) = mk 1 true (mk i false 1) at h1
  simp only [mk_false, mk_true, hi, map_one, mul_one, one_mul, Circle.coe_one,
    Complex.conj_I] at h1
  have := self_eq_neg.1 h1
  exact Complex.I_ne_zero this

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/same-or-not`.
Line 0: `x ↦ 2x` is an isomorphism from the integers to the even integers.
Line 1: the rational numbers under addition are not isomorphic to the positive ones under
multiplication. Every `q` is `x + x`, and `2` is not the square of a rational number.
Line 2: `k ↦ 3ᵏ` is an isomorphism from `ℤ/6` to the units modulo `7`, which are the residues
`1, …, 6`; the powers of `3` are `1, 3, 2, 6, 4, 5`.
Line 3: `k ↦ (k, k)` is an isomorphism from `ℤ/6` to the pairs, and `(1, 1)` has order `6`.
Line 4: the eight symmetries of a square are not isomorphic to `ℤ/8`: some two of them do not
commute. -/
theorem same_or_not :
    ((∃ e : ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ), ∀ x, (e x : ℤ) = 2 * x) ∧
      ¬ Nonempty (Multiplicative ℚ ≃* PosRat) ∧
      (∃ e : Multiplicative (ZMod 6) ≃* (ZMod 7)ˣ,
        ∀ k : ℕ, ((e (Multiplicative.ofAdd (k : ZMod 6)) : (ZMod 7)ˣ) : ZMod 7) = 3 ^ k) ∧
      (∃ e : ZMod 6 ≃+ ZMod 2 × ZMod 3, ∀ k : ℕ, e (k : ZMod 6) = ((k : ZMod 2), (k : ZMod 3))) ∧
      ¬ Nonempty (Sym (corners 4) ≃* Multiplicative (ZMod 8))) ∧
    ((∀ x : ℤ, x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x) ∧
      (∀ q : ℚ, ∃ x, q = x + x) ∧ (¬ ∃ x : ℚ, x ^ 2 = 2) ∧
      Set.range (Units.val : (ZMod 7)ˣ → ZMod 7) = {1, 2, 3, 4, 5, 6} ∧
      ([0, 1, 2, 3, 4, 5].map fun k => (3 : ZMod 7) ^ k) = [1, 3, 2, 6, 4, 5] ∧
      addOrderOf ((1, 1) : ZMod 2 × ZMod 3) = 6 ∧
      Nat.card (Sym (corners 4)) = 8 ∧ (∃ f g : Sym (corners 4), f * g ≠ g * f) ∧
      ∀ x y : ZMod 8, x + y = y + x) := by
  have even : ∀ x : ℤ, x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x := fun x => by
    rw [Int.mem_zmultiples_iff, even_iff_two_dvd]
  have half : ∀ q : ℚ, ∃ x, q = x + x := fun q => ⟨q / 2, by ring⟩
  have two : ¬ ∃ x : ℚ, x ^ 2 = 2 := by
    rintro ⟨x, hx⟩
    refine irrational_sqrt_two ⟨|x|, ?_⟩
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((|x| : ℚ) : ℝ))]
    congr 1
    rw [← Rat.cast_pow, sq_abs, hx]; norm_num
  refine ⟨⟨⟨AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun x : ℤ => (⟨2 * x, (even _).2 (even_two_mul x)⟩ :
        AddSubgroup.zmultiples (2 : ℤ))) fun x y => Subtype.ext (mul_add 2 x y)) ⟨?_, ?_⟩,
      fun x => rfl⟩, ?_, ?_, ?_, ?_⟩,
    even, half, two, ?_, by decide, ?_, (corners_card 4 (by decide)).1, square_not_commutative,
    add_comm⟩
  · intro x y h
    have : 2 * x = 2 * y := congrArg Subtype.val h
    omega
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := (even x).1 hx
    exact ⟨r, Subtype.ext (show 2 * r = x by omega)⟩
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := half (Multiplicative.toAdd (e.symm ⟨2, two_pos⟩))
    have h : e.symm ⟨2, two_pos⟩ = Multiplicative.ofAdd x * Multiplicative.ofAdd x := hx
    have h' := (e.symm_apply_eq.1 h).trans (map_mul e _ _)
    exact two ⟨(e (Multiplicative.ofAdd x)).1, by
      rw [pow_two]; exact (congrArg Subtype.val h').symm⟩
  · let u : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    let φ : Multiplicative (ZMod 6) →* (ZMod 7)ˣ :=
      MonoidHom.mk' (fun k => u ^ (Multiplicative.toAdd k).val) (by decide)
    have hφ : Function.Bijective φ := by
      change Function.Bijective fun k : Multiplicative (ZMod 6) => u ^ (Multiplicative.toAdd k).val
      decide
    refine ⟨MulEquiv.ofBijective φ hφ, fun k => ?_⟩
    change ((u ^ (k : ZMod 6).val : (ZMod 7)ˣ) : ZMod 7) = 3 ^ k
    rw [Units.val_pow_eq_pow_val, ZMod.val_natCast]
    change (3 : ZMod 7) ^ (k % 6) = 3 ^ k
    conv_rhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul, show (3 : ZMod 7) ^ 6 = 1 by decide,
      one_pow, mul_one]
  · exact ⟨(ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv, fun k =>
      map_natCast (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)) k⟩
  · rintro ⟨e⟩
    obtain ⟨f, g, h⟩ := square_not_commutative
    exact h (e.injective (by rw [map_mul, map_mul, mul_comm]))
  · ext x
    change (∃ y : (ZMod 7)ˣ, (y : ZMod 7) = x) ↔
      x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6
    revert x; decide
  · rw [addOrderOf_eq_iff (by decide)]
    constructor
    · decide
    · intro m hm h0
      interval_cases m <;> decide

/-- The three non-zero vectors with entries in `ℤ/2`. -/
def vec : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]

/-- The matrix that sends the first two vectors to where the permutation sends them. -/
def toMatrix (s : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![vec (s 0) 0, vec (s 1) 0; vec (s 0) 1, vec (s 1) 1]

/-- The permutations of three things are isomorphic to the invertible `2 × 2` matrices over `ℤ/2`. -/
theorem permutations_as_matrices :
    Nonempty (Equiv.Perm (Fin 3) ≃* GL (Fin 2) (ZMod 2)) := by
  let φ : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    { toFun := toMatrix, map_one' := by decide +kernel, map_mul' := by decide +kernel }
  refine ⟨MulEquiv.ofBijective φ.toHomUnits ⟨fun s t h => ?_, fun g => ?_⟩⟩
  · have h' : toMatrix s = toMatrix t := congrArg Units.val h
    revert h'; revert s t; decide +kernel
  · have key : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → ∃ s, toMatrix s = A := by
      intro A
      rw [Matrix.det_fin_two, Matrix.eta_fin_two A]
      generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
      revert a b c d
      decide +kernel
    obtain ⟨s, hs⟩ := key g.1 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    exact ⟨s, Units.ext hs⟩

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/which-sentences-travel`.
Sentences 0, 2 and 4 pass from a group to every isomorphic group: some element other than `e` is its
own inverse; every element is a square; there are exactly five subgroups. Sentence 1 does not: among
groups of integers under addition, all integers are isomorphic to the even ones, and `1` is only among
the former. For sentence 3, the permutations of three things are isomorphic to a group of matrices.
Then the reasons: what an isomorphism `f` does with an element that is its own inverse and with a
square, and that `L ↦ f(L)` is a bijection between the subgroups. -/
theorem which_sentences_travel :
    ((∀ (G H : Type*) [Group G] [Group H], G ≃* H →
        (∃ x : G, x ≠ 1 ∧ x⁻¹ = x) → ∃ y : H, y ≠ 1 ∧ y⁻¹ = y) ∧
      ¬ (∀ A B : AddSubgroup ℤ, Nonempty (A ≃+ B) → 1 ∈ A → 1 ∈ B) ∧
      (∀ (G H : Type*) [Group G] [Group H], G ≃* H →
        (∀ y : G, ∃ x, y = x ^ 2) → ∀ y : H, ∃ x, y = x ^ 2) ∧
      Nonempty (Equiv.Perm (Fin 3) ≃* GL (Fin 2) (ZMod 2)) ∧
      (∀ (G H : Type*) [Group G] [Group H], G ≃* H →
        Nat.card (Subgroup G) = 5 → Nat.card (Subgroup H) = 5)) ∧
    (Nonempty (ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ)) ∧ (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f : G ≃* H),
      (∀ x : G, x ^ 2 = 1 → x ≠ 1 → f x ^ 2 = 1 ∧ f x ≠ 1) ∧
      (∀ x y : G, y = x ^ 2 → f y = f x ^ 2) ∧
      ∃ e : Subgroup G ≃ Subgroup H, ∀ L, (e L : Set H) = f '' (L : Set G)) := by
  obtain ⟨e, -⟩ := same_or_not.1.1
  have h1 : (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [Int.mem_zmultiples_iff]; decide
  refine ⟨⟨?_, fun h => ?_, ?_, permutations_as_matrices, ?_⟩, ⟨⟨e⟩, h1⟩, ?_⟩
  · rintro G H _ _ f ⟨x, hx, hx'⟩
    exact ⟨f x, fun h => hx (f.map_eq_one_iff.1 h), by rw [← map_inv, hx']⟩
  · exact h1 (h ⊤ _ ⟨AddSubgroup.topEquiv.trans e⟩ (AddSubgroup.mem_top _))
  · intro G H _ _ f h y
    obtain ⟨x, hx⟩ := h (f.symm y)
    exact ⟨f x, by rw [← map_pow, ← hx, f.apply_symm_apply]⟩
  · intro G H _ _ f h
    rw [← h, Nat.card_congr f.mapSubgroup.toEquiv]
  · intro G H _ _ f
    exact ⟨fun x h hx => ⟨by rw [← map_pow, h, map_one], fun h' => hx (f.map_eq_one_iff.1 h')⟩,
      fun x y h => by rw [h, map_pow], f.mapSubgroup.toEquiv, fun L => rfl⟩

/-! ### Powers are not enough -/

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/powers-fault`.
Let `f` be a bijection between any two groups that keeps all powers. Lines 0, 1 and 2 hold. In line 3
the first sentence is true, and the second does not follow: it can fail. Line 4 would follow from
line 3. The map `x ↦ x⁻¹` keeps all powers in every group, and for the permutations of three things
it is a bijection and not a homomorphism. If `G` is cyclic, the claim is true. -/
theorem powers_fault :
    (∀ (G H : Type*) [Group G] [Group H] (f : G → H), Function.Bijective f →
      (∀ (a : G) (k : ℤ), f (a ^ k) = f a ^ k) →
        f 1 = 1 ∧ (∀ a, f a⁻¹ = (f a)⁻¹) ∧
        (∀ (a : G) (k : ℤ), (a ^ k = 1 → f a ^ k = 1) ∧ (f a ^ k = 1 → a ^ k = 1)) ∧
        (∀ x : G, ∃ (a : G) (k : ℤ), x = a ^ k) ∧
        ((∀ a b, f (a * b) = f a * f b) → IsIso f) ∧
        (IsCyclic G → IsIso f)) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G → H), Function.Bijective f →
      (∀ (a : G) (k : ℤ), f (a ^ k) = f a ^ k) → ∀ a b, f (a * b) = f a * f b) ∧
    (∀ (G : Type*) [Group G] (a : G) (k : ℤ), (a ^ k)⁻¹ = a⁻¹ ^ k) ∧
    (Function.Bijective (fun x : Equiv.Perm (Fin 3) => x⁻¹) ∧
      ¬ ∀ x y : Equiv.Perm (Fin 3), (x * y)⁻¹ = x⁻¹ * y⁻¹) := by
  have inv : ∀ {G : Type} [Group G] (a : G) (k : ℤ), (a ^ k)⁻¹ = a⁻¹ ^ k :=
    fun a k => (inv_zpow a k).symm
  have s3 : ¬ ∀ x y : Equiv.Perm (Fin 3), (x * y)⁻¹ = x⁻¹ * y⁻¹ := by decide
  refine ⟨?_, fun h => s3 (h _ _ (fun x => x⁻¹) inv_involutive.bijective inv),
    fun G _ a k => (inv_zpow a k).symm, inv_involutive.bijective, s3⟩
  intro G H _ _ f hf h
  have h1 : f 1 = 1 := by simpa using h 1 0
  refine ⟨h1, fun a => by simpa using h a (-1), fun a k => ⟨fun e => by rw [← h, e, h1],
    fun e => hf.1 (by rw [h, e, h1])⟩, fun x => ⟨x, 1, (zpow_one x).symm⟩, fun hm => ⟨hf, hm⟩, ?_⟩
  rintro ⟨g, hg⟩
  refine ⟨hf, fun a b => ?_⟩
  obtain ⟨m, rfl⟩ := hg a
  obtain ⟨n, rfl⟩ := hg b
  simp only
  rw [← zpow_add, h, h, h, zpow_add]

/-! ### Carry the addition along -/

/-- The bijection `f(t) = t + 3` of the integers. -/
def shift : ℤ ≃ ℤ := Equiv.addRight 3

/-- The carried operation `x * y = f(f⁻¹(x) + f⁻¹(y))`. -/
def star (x y : ℤ) : ℤ := shift (shift.symm x + shift.symm y)

/-- Drill `dev.grp.homs.isomorphism.what-is-kept/carried-addition`. The neutral element of the new
operation is `3` and nothing else, `4 * 6 = 7`, the inverse of `5` is `1` and nothing else, and
`5 * 5 * 5 = 9` with either bracketing. Also `f(t) = t + 3`, `f⁻¹(x) = x - 3`, the formula
`x * y = x + y - 3`, and `5 = f(2)`, `1 = f(-2)`, `9 = f(2 + 2 + 2)`. -/
theorem carried_addition :
    ((∀ n, (∀ x, star n x = x ∧ star x n = x) ↔ n = 3) ∧ star 4 6 = 7 ∧
      (∀ y, (star 5 y = 3 ∧ star y 5 = 3) ↔ y = 1) ∧
      star (star 5 5) 5 = 9 ∧ star 5 (star 5 5) = 9) ∧
    ((∀ t, shift t = t + 3) ∧ (∀ x, shift.symm x = x - 3) ∧
      (∀ x y, star x y = (x - 3) + (y - 3) + 3) ∧ (∀ x y, star x y = x + y - 3) ∧
      shift 0 = 3 ∧ shift 2 = 5 ∧ shift (-2) = 1 ∧ shift (2 + 2 + 2) = 9) := by
  have h1 : ∀ t, shift t = t + 3 := fun t => rfl
  have h2 : ∀ x, shift.symm x = x - 3 := fun x => by rw [Equiv.symm_apply_eq, h1]; ring
  have h3 : ∀ x y, star x y = (x - 3) + (y - 3) + 3 := fun x y => by rw [star, h1, h2, h2]
  refine ⟨⟨fun n => ⟨fun h => ?_, fun h x => ?_⟩, ?_, fun y => ?_, ?_, ?_⟩, h1, h2, h3,
    fun x y => ?_, ?_⟩
  · have := (h 0).1
    rw [h3] at this; omega
  · rw [h3, h3]; omega
  · rw [h3]; norm_num
  · rw [h3, h3]; omega
  · simp only [h3]; norm_num
  · simp only [h3]; norm_num
  · rw [h3]; ring
  · simp only [h1]; norm_num

end Arche.Drills.Items.WhatIsKept
