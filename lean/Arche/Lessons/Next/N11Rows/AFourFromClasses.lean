import Arche.Lessons.Next.N11Rows.ClassNumbers
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
The character table of `A₄` from the multiplication of its classes. The file follows
`x.grp.rows.a4-from-classes.solution`. The letters `1, 2, 3, 4` are `0, 1, 2, 3` here. The class sums `zs`,
the families `(w_C)` and their link with the characters are those of `ClassNumbers`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.AFourFromClasses
open Finset MonoidAlgebra
open Arche.Lessons.Induction.Support (Irr irr_one)
open Characters.Shared (cl rep rep_eq)
open ClassNumbers (zs coords_zs zs_mul zs_central zs_one IsFamily family num part_a part_b value cl_ne one_ne)
open Characters.GroupAlgebra (coords)
open scoped Classical Pointwise

section
variable {H : Type*} [Group H] [Fintype H]

lemma mem_cl {g : H} {D : ConjClasses H} : g ∈ cl D ↔ ConjClasses.mk g = D := by simp [cl]

lemma mem_cl_mk {g x : H} : g ∈ cl (ConjClasses.mk x) ↔ ∃ y : H, y * g * y⁻¹ = x := by
  rw [mem_cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

lemma card_cl_one : (cl (ConjClasses.mk (1 : H))).card = 1 := by
  have : cl (ConjClasses.mk (1 : H)) = {1} := by
    ext x
    simp [cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, mul_inv_eq_one, mul_eq_left]
  rw [this, card_singleton]

/-- The linear map that sends `z_E` to `w_E` turns the products of the class sums into the equations of a
family. -/
lemma family_linear (w : ConjClasses H → ℂ) : ∃ L : MonoidAlgebra ℂ H →ₗ[ℂ] ℂ,
    (∀ E, L (zs E) = w E) ∧
    (IsFamily w ↔ w (ConjClasses.mk 1) = 1 ∧ ∀ D E, w D * w E = L (zs D * zs E)) := by
  let L : MonoidAlgebra ℂ H →ₗ[ℂ] ℂ :=
    ∑ E, w E • (LinearMap.proj (rep E) ∘ₗ (coords (G := H)).toLinearMap)
  have hL (E) : L (zs E) = w E := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    change ∑ D, w D * coords (zs E) (rep D) = _
    simp [coords_zs, rep_eq]
  have hn (D E) : ∑ F, (num D E F : ℂ) * w F = L (zs D * zs E) := by
    rw [zs_mul, map_sum]
    exact sum_congr rfl fun F _ => by rw [map_smul, hL, smul_eq_mul]
  exact ⟨L, hL, by simp only [IsFamily, hn]⟩
end

abbrev G := alternatingGroup (Fin 4)

/-- `(1 2)(3 4)`. -/
def s : G := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩
/-- `(1 2 3)`. -/
def t : G := ⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩
/-- `(1 3 2)`. -/
def t' : G := ⟨c[0, 2, 1], Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- The class `{e}`. -/
abbrev I : ConjClasses G := ConjClasses.mk 1
/-- The class of `(1 2)(3 4)`. -/
def T : ConjClasses G := ConjClasses.mk s
/-- The class of `(1 2 3)`. -/
def C : ConjClasses G := ConjClasses.mk t
/-- The class of `(1 3 2)`. -/
def C' : ConjClasses G := ConjClasses.mk t'

/-! ### The classes and the cosets, which the problem gives -/

/-- The normal subgroup `V = {e} ∪ T`. -/
def V : Subgroup G where
  carrier := {g | g * g = 1}
  one_mem' := by simp
  mul_mem' := by
    have : ∀ a b : G, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := by decide +kernel
    exact fun {a b} => this a b
  inv_mem' := by
    have : ∀ a : G, a * a = 1 → a⁻¹ * a⁻¹ = 1 := by decide +kernel
    exact fun {a} => this a

lemma mem_V {g : G} : g ∈ V ↔ g * g = 1 := Iff.rfl

instance : V.Normal where
  conj_mem := by
    have : ∀ n : G, n * n = 1 → ∀ g : G, g * n * g⁻¹ * (g * n * g⁻¹) = 1 := by decide +kernel
    exact this

lemma mem_T {g : G} : g ∈ cl T ↔ g ∈ V ∧ g ≠ 1 := by
  have : ∀ g : G, (∃ x : G, x * g * x⁻¹ = s) ↔ g * g = 1 ∧ g ≠ 1 := by decide +kernel
  rw [mem_V, ← this, T, mem_cl_mk]

lemma mem_C {g : G} : g ∈ cl C ↔ t⁻¹ * g ∈ V := by
  have : ∀ g : G, (∃ x : G, x * g * x⁻¹ = t) ↔ t⁻¹ * g * (t⁻¹ * g) = 1 := by decide +kernel
  rw [mem_V, ← this, C, mem_cl_mk]

lemma mem_C' {g : G} : g ∈ cl C' ↔ (t * t)⁻¹ * g ∈ V := by
  have : ∀ g : G, (∃ x : G, x * g * x⁻¹ = t') ↔ (t * t)⁻¹ * g * ((t * t)⁻¹ * g) = 1 := by
    decide +kernel
  rw [mem_V, ← this, C', mem_cl_mk]

/-- The coset `aV` as a finite set. -/
def coset (a : G) : Finset G := univ.filter fun g => a⁻¹ * g ∈ V

lemma cl_C : cl C = coset t := by ext g; rw [mem_C]; simp [coset]
lemma cl_C' : cl C' = coset (t * t) := by ext g; rw [mem_C']; simp [coset]
lemma T_coset {g : G} (h : g ∈ cl T) : g ∈ coset 1 := by simpa [coset] using (mem_T.mp h).1
lemma coset_one : coset 1 = insert 1 (cl T) := by
  ext g
  rw [mem_insert, mem_T]
  by_cases h : g = 1
  · simp [h, coset, one_mem]
  · simp [h, coset]

lemma card_V : ∀ a, (coset a).card = 4 := by
  have h : ∀ a : G, #{g : G | a⁻¹ * g * (a⁻¹ * g) = 1} = 4 := by decide +kernel
  intro a
  refine Eq.trans ?_ (h a)
  exact congrArg card (filter_congr fun g _ => mem_V)

lemma card_T : (cl T).card = 3 := by
  have h : #{g : G | g * g = 1 ∧ g ≠ 1} = 3 := by decide +kernel
  rw [← h]
  congr 1
  ext g
  rw [mem_T, mem_V]; simp

lemma card_C : (cl C).card = 4 := cl_C ▸ card_V t
lemma card_C' : (cl C').card = 4 := cl_C' ▸ card_V _
lemma card_I : (cl I).card = 1 := card_cl_one

/-- There are no other classes, -/
lemma four (E : ConjClasses G) : E = I ∨ E = T ∨ E = C ∨ E = C' := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective E
  have h : ∀ g : G, g = 1 ∨ (g * g = 1 ∧ g ≠ 1) ∨ t⁻¹ * g * (t⁻¹ * g) = 1 ∨
      (t * t)⁻¹ * g * ((t * t)⁻¹ * g) = 1 := by decide +kernel
  have cls {D : ConjClasses G} (h : g ∈ cl D) : ConjClasses.mk g = D := mem_cl.mp h
  rcases h g with h | h | h | h
  · exact .inl (by rw [h])
  · exact .inr (.inl (cls (mem_T.mpr h)))
  · exact .inr (.inr (.inl (cls (mem_C.mpr h))))
  · exact .inr (.inr (.inr (cls (mem_C'.mpr h))))

/-- and the four are different. -/
lemma distinct : I ≠ T ∧ I ≠ C ∧ I ≠ C' ∧ T ≠ C ∧ T ≠ C' ∧ C ≠ C' := by
  have IT : I ≠ T := fun h => by have := card_I; rw [h, card_T] at this; omega
  have IC : I ≠ C := fun h => by have := card_I; rw [h, card_C] at this; omega
  have IC' : I ≠ C' := fun h => by have := card_I; rw [h, card_C'] at this; omega
  have TC : T ≠ C := fun h => by have := card_T; rw [h, card_C] at this; omega
  have TC' : T ≠ C' := fun h => by have := card_T; rw [h, card_C'] at this; omega
  refine ⟨IT, IC, IC', TC, TC', fun h => ?_⟩
  have m : t ∈ cl C := mem_cl.mpr rfl
  rw [h, mem_C', mem_V] at m
  exact absurd m (by decide +kernel)

lemma sum4 {A : Type*} [AddCommMonoid A] {_ : Fintype (ConjClasses G)} (f : ConjClasses G → A) :
    ∑ E, f E = f I + f T + f C + f C' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := distinct
  have : (univ : Finset (ConjClasses G)) = {I, T, C, C'} := by
    ext E; simpa using four E
  rw [this, sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]),
    sum_insert (by simp [h6]), sum_singleton]
  simp only [add_assoc]

/-! ### Step 1: the products -/

/-- If `xY = Z` for each `x ∈ X`, the product of the sums of `X` and `Y` is `|X|` times the sum of `Z`. -/
lemma sum_mul_sum_of (X Y Z : Finset G) (h : ∀ x ∈ X, Y.image (fun y => x * y) = Z) :
    (∑ x ∈ X, single x (1 : ℂ)) * ∑ y ∈ Y, single y (1 : ℂ) =
      (X.card : ℂ) • ∑ z ∈ Z, single z (1 : ℂ) := by
  rw [sum_mul, sum_congr rfl fun x hx => ?_, sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← h x hx, sum_image fun a _ b _ e => mul_left_cancel e, mul_sum]
  exact sum_congr rfl fun y _ => by rw [single_mul_single, one_mul]

/-- For `x ∈ aV` the set `x(bV)` is the coset `abV`: the product of `av` and `bv'` lies in it, and for each
`z` in it there is a `y ∈ bV` with `xy = z`. -/
lemma coset_mul {a x : G} (b : G) (hx : x ∈ coset a) :
    (coset b).image (fun y => x * y) = coset (a * b) := by
  have hv : a⁻¹ * x ∈ V := by simpa [coset] using hx
  ext z
  simp only [mem_image, coset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := V.mul_mem ((inferInstance : V.Normal).conj_mem _ hv b⁻¹) hy
    convert this using 1
    group
  · intro hz
    refine ⟨x⁻¹ * z, ?_, by group⟩
    have := V.mul_mem ((inferInstance : V.Normal).conj_mem _ (V.inv_mem hv) b⁻¹) hz
    convert this using 1
    group

lemma coset_eq {a b : G} (h : a⁻¹ * b ∈ V) : coset a = coset b := by
  ext g
  simp only [coset, mem_filter, mem_univ, true_and]
  constructor
  · intro hg
    convert V.mul_mem (V.inv_mem h) hg using 1; group
  · intro hg
    convert V.mul_mem h hg using 1; group

/-- The square of an element of `T` is `e`, the product of two different ones is the third, and so each
element of `T` arises twice. -/
lemma TT : zs T * zs T = (3 : ℂ) • 1 + (2 : ℂ) • zs T := by
  have square : ∀ x ∈ cl T, x * x = 1 := fun x hx => (mem_T.mp hx).1
  have third : ∀ x ∈ cl T, ((cl T).erase x).image (fun y => x * y) = (cl T).erase x := by
    have : ∀ x : G, x * x = 1 ∧ x ≠ 1 → ∀ z : G,
        (∃ y : G, (y ≠ x ∧ y * y = 1 ∧ y ≠ 1) ∧ x * y = z) ↔ z ≠ x ∧ z * z = 1 ∧ z ≠ 1 := by
      decide +kernel
    intro x hx
    ext z
    simp only [mem_image, mem_erase, mem_T, mem_V]
    exact this x (mem_T.mp hx) z
  have one (x) (hx : x ∈ cl T) : single x (1 : ℂ) * zs T = 1 + (zs T - single x 1) := by
    have split : zs T = single x 1 + ∑ y ∈ (cl T).erase x, single y 1 :=
      (add_sum_erase _ _ hx).symm
    have moved : single x (1 : ℂ) * ∑ y ∈ (cl T).erase x, single y (1 : ℂ) =
        ∑ y ∈ (cl T).erase x, single y 1 := by
      conv_rhs => rw [← third x hx, sum_image fun a _ b _ e => mul_left_cancel e]
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [single_mul_single, one_mul]
    conv_lhs => rw [split, mul_add, moved, single_mul_single, square x hx, one_mul]
    rw [split, add_sub_cancel_left]; rfl
  have : zs T * zs T = ∑ x ∈ cl T, (1 + (zs T - single x (1 : ℂ))) := by
    conv_lhs => rw [zs, sum_mul]
    exact sum_congr rfl one
  rw [this, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_T]
  change _ + (_ - zs T) = _
  module

lemma TC : zs T * zs C = (3 : ℂ) • zs C := by
  have := sum_mul_sum_of (cl T) (cl C) (cl C) fun v hv => by
    rw [cl_C, coset_mul t (T_coset hv), one_mul]
  rw [card_T] at this; exact_mod_cast this

lemma TC' : zs T * zs C' = (3 : ℂ) • zs C' := by
  have := sum_mul_sum_of (cl T) (cl C') (cl C') fun v hv => by
    rw [cl_C', coset_mul _ (T_coset hv), one_mul]
  rw [card_T] at this; exact_mod_cast this

lemma CC : zs C * zs C = (4 : ℂ) • zs C' := by
  have := sum_mul_sum_of (cl C) (cl C) (cl C') fun x hx => by
    rw [cl_C] at hx ⊢; rw [cl_C', coset_mul _ hx]
  rw [card_C] at this; exact_mod_cast this

lemma C'C' : zs C' * zs C' = (4 : ℂ) • zs C := by
  have := sum_mul_sum_of (cl C') (cl C') (cl C) fun x hx => by
    rw [cl_C'] at hx ⊢
    rw [cl_C, coset_mul _ hx]
    exact coset_eq (mem_V.mpr (by decide +kernel))
  rw [card_C'] at this; exact_mod_cast this

lemma CC' : zs C * zs C' = (4 : ℂ) • (1 + zs T) := by
  have := sum_mul_sum_of (cl C) (cl C') (insert 1 (cl T)) fun x hx => by
    rw [cl_C] at hx
    rw [cl_C', coset_mul _ hx, ← coset_one]
    exact coset_eq (mem_V.mpr (by decide +kernel))
  rw [card_C, sum_insert (by simp [mem_T])] at this
  exact_mod_cast this

lemma commute (D E : ConjClasses G) : zs D * zs E = zs E * zs D :=
  (Subalgebra.mem_center_iff.mp (zs_central E) (zs D))

/-! ### Step 2: the equations -/

/-- The six equations. -/
def Equations (x y y' : ℂ) : Prop :=
  x ^ 2 = 3 + 2 * x ∧ x * y = 3 * y ∧ x * y' = 3 * y' ∧ y ^ 2 = 4 * y' ∧ y' ^ 2 = 4 * y ∧
    y * y' = 4 + 4 * x

/-- They are the equations of a family `(w_C)`. -/
lemma family_equations (w : ConjClasses G → ℂ) :
    IsFamily w ↔ w I = 1 ∧ Equations (w T) (w C) (w C') := by
  obtain ⟨L, hL, iff⟩ := family_linear w
  have h1 : L 1 = w I := by rw [← zs_one, hL]
  rw [iff]
  unfold Equations
  refine and_congr_right fun one => ?_
  have tt : L (zs T * zs T) = 3 + 2 * w T := by
    rw [TT, map_add, map_smul, map_smul, h1, hL, one]; simp
  have tc : L (zs T * zs C) = 3 * w C := by rw [TC, map_smul, hL, smul_eq_mul]
  have tc' : L (zs T * zs C') = 3 * w C' := by rw [TC', map_smul, hL, smul_eq_mul]
  have cc : L (zs C * zs C) = 4 * w C' := by rw [CC, map_smul, hL, smul_eq_mul]
  have c'c' : L (zs C' * zs C') = 4 * w C := by rw [C'C', map_smul, hL, smul_eq_mul]
  have cc' : L (zs C * zs C') = 4 + 4 * w T := by
    rw [CC', map_smul, map_add, h1, hL, one, smul_eq_mul]; ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sq, h, tt]
    · rw [h, tc]
    · rw [h, tc']
    · rw [sq, h, cc]
    · rw [sq, h, c'c']
    · rw [h, cc']
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩ D E
    rw [sq] at e1 e4 e5
    rcases four D with rfl | rfl | rfl | rfl <;> rcases four E with rfl | rfl | rfl | rfl
    · rw [zs_one, one_mul, h1, one, one_mul]
    · rw [zs_one, one_mul, hL, one, one_mul]
    · rw [zs_one, one_mul, hL, one, one_mul]
    · rw [zs_one, one_mul, hL, one, one_mul]
    · rw [zs_one, mul_one, hL, one, mul_one]
    · rw [tt, e1]
    · rw [tc, e2]
    · rw [tc', e3]
    · rw [zs_one, mul_one, hL, one, mul_one]
    · rw [commute, tc, mul_comm, e2]
    · rw [cc, e4]
    · rw [cc', e6]
    · rw [zs_one, mul_one, hL, one, mul_one]
    · rw [commute, tc', mul_comm, e3]
    · rw [commute, cc', mul_comm, e6]
    · rw [c'c', e5]

/-- `ω = e^{2πi/3}`. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma primitive : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

lemma cube : ω ^ 3 = 1 := primitive.pow_eq_one

/-- The solutions with a cube root of unity `η`. -/
lemma solve (x y y' : ℂ) : Equations x y y' ↔
    (x = -1 ∧ y = 0 ∧ y' = 0) ∨ ∃ η : ℂ, η ^ 3 = 1 ∧ x = 3 ∧ y = 4 * η ∧ y' = 4 * η ^ 2 := by
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    have : (x + 1) * (x - 3) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · have hx : x = -1 := by linear_combination h
      subst hx
      exact .inl ⟨rfl, by linear_combination -e2 / 4, by linear_combination -e3 / 4⟩
    · have hx : x = 3 := by linear_combination h
      subst hx
      have y2 : y' = y ^ 2 / 4 := by linear_combination -e4 / 4
      have y3 : y ^ 3 = 64 := by rw [y2] at e6; linear_combination 4 * e6
      exact .inr ⟨y / 4, by linear_combination y3 / 64, rfl, by ring, by rw [y2]; ring⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨η, h, rfl, rfl, rfl⟩)
    · norm_num [Equations]
    · refine ⟨by norm_num, by ring, by ring, by ring, ?_, ?_⟩
      · linear_combination 16 * η * h
      · linear_combination 16 * h

lemma cube_roots (η : ℂ) : η ^ 3 = 1 ↔ η = 1 ∨ η = ω ∨ η = ω ^ 2 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := primitive.eq_pow_of_pow_eq_one h
    interval_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact cube
    · linear_combination (ω ^ 3 + 1) * cube

/-- The four solutions. -/
lemma solutions (x y y' : ℂ) : Equations x y y' ↔
    (x, y, y') = (-1, 0, 0) ∨ (x, y, y') = (3, 4, 4) ∨ (x, y, y') = (3, 4 * ω, 4 * ω ^ 2) ∨
      (x, y, y') = (3, 4 * ω ^ 2, 4 * ω) := by
  have w4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * cube
  rw [solve]
  simp only [Prod.mk.injEq]
  refine or_congr_right ?_
  constructor
  · rintro ⟨η, h, rfl, rfl, rfl⟩
    rcases (cube_roots η).mp h with rfl | rfl | rfl
    · simp
    · simp
    · simp [w4]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨1, by norm_num, rfl, by norm_num, by norm_num⟩
    · exact ⟨ω, cube, rfl, rfl, rfl⟩
    · exact ⟨ω ^ 2, (cube_roots _).mpr (.inr (.inr rfl)), rfl, rfl, by rw [w4]⟩

lemma omega_ne : ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ≠ ω ^ 2 := by
  have h1 : ω ≠ 1 := primitive.ne_one (by norm_num)
  refine ⟨h1, primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num), fun h => h1 ?_⟩
  have h0 : ω ≠ 0 := primitive.ne_zero (by norm_num)
  exact mul_left_cancel₀ h0 (by linear_combination -h)

/-! ### Step 3: the table -/

/-- The row with the values `a`, `b`, `c`, `c'` on the classes `{e}`, `T`, `C`, `C'`. -/
def row (a b c c' : ℂ) (g : G) : ℂ :=
  if ConjClasses.mk g = I then a else if ConjClasses.mk g = T then b
  else if ConjClasses.mk g = C then c else c'

lemma row_value (a b c c' : ℂ) (g : G) :
    (ConjClasses.mk g = I → row a b c c' g = a) ∧ (ConjClasses.mk g = T → row a b c c' g = b) ∧
    (ConjClasses.mk g = C → row a b c c' g = c) ∧ (ConjClasses.mk g = C' → row a b c c' g = c') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := distinct
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [row, h, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

/-- The square of the degree, by part (b) of `grp.rows.class-numbers`. -/
lemma degree {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) {n : ℕ}
    (h : (12 : ℝ) / (1 + ‖family χ T‖ ^ 2 / 3 + ‖family χ C‖ ^ 2 / 4 + ‖family χ C'‖ ^ 2 / 4) = n ^ 2) :
    χ 1 = n := by
  have one : family χ I = 1 := ((part_a _).mpr ⟨χ, hχ, rfl⟩).1
  have order : Nat.card G = 12 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have b := part_b hχ
  rw [sum4, one, card_I, card_T, card_C, card_C', order] at b
  have sq : χ 1 ^ 2 = (n : ℂ) ^ 2 := by
    rw [b]
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at this ⊢
    simpa using this
  obtain ⟨m, _, hm⟩ := irr_one hχ
  rw [hm] at sq ⊢
  have : m ^ 2 = n ^ 2 := by exact_mod_cast sq
  exact_mod_cast Nat.pow_left_injective (by norm_num : 2 ≠ 0) this

/-- The values are `w χ(e) / |C|`. -/
lemma read {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) (g : G) :
    χ g = family χ (ConjClasses.mk g) * χ 1 / (cl (ConjClasses.mk g)).card := by
  rw [eq_div_iff (cl_ne _), family, div_mul_cancel₀ _ (one_ne hχ),
    value hχ (rep_eq (ConjClasses.mk g)), mul_comm]

lemma is_row {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) : χ = row (χ 1) (family χ T * χ 1 / 3)
    (family χ C * χ 1 / 4) (family χ C' * χ 1 / 4) := by
  have one : family χ I = 1 := ((part_a _).mpr ⟨χ, hχ, rfl⟩).1
  funext g
  have r := read hχ g
  have v := row_value (χ 1) (family χ T * χ 1 / 3) (family χ C * χ 1 / 4) (family χ C' * χ 1 / 4) g
  rcases four (ConjClasses.mk g) with h | h | h | h <;> rw [h] at r
  · rw [v.1 h, r, one, card_I]; simp
  · rw [v.2.1 h, r, card_T]; simp
  · rw [v.2.2.1 h, r, card_C]; simp
  · rw [v.2.2.2 h, r, card_C']; simp

lemma norm_omega : ‖ω‖ = 1 := primitive.norm'_eq_one (by norm_num)

/-- The solution that belongs to a row determines the row. -/
lemma row_of_solution {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) :
    ((family χ T, family χ C, family χ C') = (-1, 0, 0) → χ = row 3 (-1) 0 0) ∧
    ((family χ T, family χ C, family χ C') = (3, 4, 4) → χ = row 1 1 1 1) ∧
    ((family χ T, family χ C, family χ C') = (3, 4 * ω, 4 * ω ^ 2) → χ = row 1 1 ω (ω ^ 2)) ∧
    ((family χ T, family χ C, family χ C') = (3, 4 * ω ^ 2, 4 * ω) → χ = row 1 1 (ω ^ 2) ω) := by
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2, h3⟩
  · have d := degree hχ (n := 3) (by rw [h1, h2, h3]; norm_num)
    rw [is_row hχ, h1, h2, h3, d]; norm_num
  · have d := degree hχ (n := 1) (by rw [h1, h2, h3]; norm_num)
    rw [is_row hχ, h1, h2, h3, d]; norm_num
  · have d := degree hχ (n := 1) (by rw [h1, h2, h3]; norm_num [norm_omega])
    rw [is_row hχ, h1, h2, h3, d]; norm_num
  · have d := degree hχ (n := 1) (by rw [h1, h2, h3]; norm_num [norm_omega])
    rw [is_row hχ, h1, h2, h3, d]; norm_num

lemma table (χ : G → ℂ) : χ ∈ Irr ℂ G ↔
    χ = row 1 1 1 1 ∨ χ = row 1 1 ω (ω ^ 2) ∨ χ = row 1 1 (ω ^ 2) ω ∨ χ = row 3 (-1) 0 0 := by
  constructor
  · intro hχ
    have eqs := ((family_equations _).mp ((part_a _).mpr ⟨χ, hχ, rfl⟩)).2
    obtain ⟨r1, r2, r3, r4⟩ := row_of_solution hχ
    rcases (solutions _ _ _).mp eqs with h | h | h | h
    · exact .inr (.inr (.inr (r1 h)))
    · exact .inl (r2 h)
    · exact .inr (.inl (r3 h))
    · exact .inr (.inr (.inl (r4 h)))
  · -- each solution is a family, so it belongs to a character
    have ex (x y y' : ℂ) (h : Equations x y y') : ∃ ψ ∈ Irr ℂ G,
        (family ψ T, family ψ C, family ψ C') = (x, y, y') := by
      let w : ConjClasses G → ℂ := fun E => row 1 x y y' (rep E)
      have wI : w I = 1 := (row_value 1 x y y' _).1 (rep_eq _)
      have wT : w T = x := (row_value 1 x y y' _).2.1 (rep_eq _)
      have wC : w C = y := (row_value 1 x y y' _).2.2.1 (rep_eq _)
      have wC' : w C' = y' := (row_value 1 x y y' _).2.2.2 (rep_eq _)
      obtain ⟨ψ, hψ, e⟩ := (part_a w).mp ((family_equations w).mpr ⟨wI, by rwa [wT, wC, wC']⟩)
      exact ⟨ψ, hψ, by rw [← e, wT, wC, wC']⟩
    rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨ψ, hψ, e⟩ := ex _ _ _ ((solutions 3 4 4).mpr (by simp))
      exact (row_of_solution hψ).2.1 e ▸ hψ
    · obtain ⟨ψ, hψ, e⟩ := ex _ _ _ ((solutions 3 (4 * ω) (4 * ω ^ 2)).mpr (by simp))
      exact (row_of_solution hψ).2.2.1 e ▸ hψ
    · obtain ⟨ψ, hψ, e⟩ := ex _ _ _ ((solutions 3 (4 * ω ^ 2) (4 * ω)).mpr (by simp))
      exact (row_of_solution hψ).2.2.2 e ▸ hψ
    · obtain ⟨ψ, hψ, e⟩ := ex _ _ _ ((solutions (-1) 0 0).mpr (by simp))
      exact (row_of_solution hψ).1 e ▸ hψ

/-- Certifies `x.grp.rows.a4-from-classes.solution`. The first block is what the problem says about the
classes and `V`. Then come (a), the products of the class sums; (b), the equations of the families `(w_C)`
and their four different solutions; and (c), the irreducible characters, by their values on the classes. -/
theorem a4_from_classes :
    -- the classes
    ((∀ g : G, g ∈ cl T ↔ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        (g : Equiv.Perm (Fin 4)) = Equiv.swap a b * Equiv.swap c d) ∧
      (∀ g : G, g ∈ cl C ∨ g ∈ cl C' ↔ (g : Equiv.Perm (Fin 4)).IsThreeCycle) ∧
      (∀ E : ConjClasses G, E = I ∨ E = T ∨ E = C ∨ E = C') ∧
      ((cl I).card = 1 ∧ (cl T).card = 3 ∧ (cl C).card = 4 ∧ (cl C').card = 4) ∧
      C ≠ C' ∧ V.Normal ∧ (∀ g, g ∈ V ↔ g = 1 ∨ g ∈ cl T) ∧
      (∀ g, g ∈ cl C ↔ ∃ v ∈ V, g = t * v) ∧ (∀ g, g ∈ cl C' ↔ ∃ v ∈ V, g = t ^ 2 * v)) ∧
    -- (a)
    (zs T * zs T = (3 : ℂ) • 1 + (2 : ℂ) • zs T ∧
      zs T * zs C = (3 : ℂ) • zs C ∧ zs T * zs C' = (3 : ℂ) • zs C' ∧
      zs C * zs C = (4 : ℂ) • zs C' ∧ zs C' * zs C' = (4 : ℂ) • zs C ∧
      zs C * zs C' = (4 : ℂ) • (1 + zs T) ∧ ∀ D E : ConjClasses G, zs D * zs E = zs E * zs D) ∧
    -- (b)
    ((∀ w : ConjClasses G → ℂ, IsFamily w ↔ w I = 1 ∧ Equations (w T) (w C) (w C')) ∧
      (∀ x y y' : ℂ, Equations x y y' ↔
        (x, y, y') = (-1, 0, 0) ∨ (x, y, y') = (3, 4, 4) ∨ (x, y, y') = (3, 4 * ω, 4 * ω ^ 2) ∨
          (x, y, y') = (3, 4 * ω ^ 2, 4 * ω)) ∧
      ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ≠ ω ^ 2) ∧
    -- (c)
    ((∀ χ : G → ℂ, χ ∈ Irr ℂ G ↔
        χ = row 1 1 1 1 ∨ χ = row 1 1 ω (ω ^ 2) ∨ χ = row 1 1 (ω ^ 2) ω ∨ χ = row 3 (-1) 0 0) ∧
      ∀ (a b c c' : ℂ) (g : G),
        (ConjClasses.mk g = I → row a b c c' g = a) ∧ (ConjClasses.mk g = T → row a b c c' g = b) ∧
        (ConjClasses.mk g = C → row a b c c' g = c) ∧
        (ConjClasses.mk g = C' → row a b c c' g = c')) := by
  refine ⟨⟨fun g => ?_, fun g => ?_, four, ⟨card_I, card_T, card_C, card_C'⟩, distinct.2.2.2.2.2,
    inferInstance, fun g => ?_, fun g => ?_, fun g => ?_⟩, ⟨TT, TC, TC', CC, C'C', CC', commute⟩,
    ⟨family_equations, solutions, omega_ne⟩, table, row_value⟩
  · have : ∀ g : G, (g * g = 1 ∧ g ≠ 1) ↔ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        (g : Equiv.Perm (Fin 4)) = Equiv.swap a b * Equiv.swap c d := by decide +kernel
    rw [mem_T, mem_V, this]
  · have : ∀ g : G, (t⁻¹ * g * (t⁻¹ * g) = 1 ∨ (t * t)⁻¹ * g * ((t * t)⁻¹ * g) = 1) ↔
        (g : Equiv.Perm (Fin 4)).cycleType = {3} := by decide +kernel
    rw [mem_C, mem_C', mem_V, mem_V, this]; rfl
  · rw [mem_T]
    by_cases h : g = 1
    · simp [h, one_mem]
    · simp [h]
  · rw [mem_C]
    exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨v, hv, rfl⟩; simpa using hv⟩
  · rw [mem_C', pow_two]
    exact ⟨fun h => ⟨_, h, by group⟩, by rintro ⟨v, hv, rfl⟩; simpa [mul_assoc] using hv⟩

end Arche.Lessons.Next.N11Rows.AFourFromClasses
