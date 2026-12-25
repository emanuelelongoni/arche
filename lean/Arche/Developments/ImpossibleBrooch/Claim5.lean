import Arche.Lessons.PlaneGeometry.FiniteGroup
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim5

/-!
Certificate for the claim `m5` of `dev.geo.motions.centre.impossible-brooch`, the section
"The catalogue" with its pause and the table.

The Euclidean plane is modelled by the complex numbers `ℂ`, with `|z - w|` as the distance. A group
of maps that keep distances is a subgroup of `ℂ ≃ᵢ ℂ`, and `s * t` is `s` after `t`. Angles are in
radians, so that `2π / m` is the angle of `360 / m` degrees.
-/

open Complex
open scoped ComplexConjugate
open Arche.Lessons.PlaneGeometry (FiniteGroup.O FiniteGroup.root FiniteGroup.mirror
  FiniteGroup.rotationPart FiniteGroup.dichotomy FiniteGroup.lin FiniteGroup.affine)

/-- The map `z ↦ a z` for a number `a` of absolute value 1. -/
noncomputable def rot (a : Circle) : ℂ ≃ᵢ ℂ := (rotation a).toIsometryEquiv

/-- The map `z ↦ a z̄` for a number `a` of absolute value 1. -/
noncomputable def flip (a : Circle) : ℂ ≃ᵢ ℂ := (conjLIE.trans (rotation a)).toIsometryEquiv

/-- The turn about 0 by the angle `θ`. -/
noncomputable def turn (θ : ℝ) : ℂ ≃ᵢ ℂ := rot (Circle.exp θ)

/-- The reflection in the line through 0 that has the angle `θ` with the first axis. -/
noncomputable def reflection (θ : ℝ) : ℂ ≃ᵢ ℂ := flip (Circle.exp (2 * θ))

def IsTurn (g : ℂ ≃ᵢ ℂ) : Prop := ∃ θ : ℝ, g = turn θ

def IsReflection (g : ℂ ≃ᵢ ℂ) : Prop := ∃ θ : ℝ, g = reflection θ

/-- The turns of a group, the identity included. -/
def turns (H : Subgroup (ℂ ≃ᵢ ℂ)) : Set (ℂ ≃ᵢ ℂ) := {g | g ∈ H ∧ IsTurn g}

/-- The reflections of a group. -/
def reflections (H : Subgroup (ℂ ≃ᵢ ℂ)) : Set (ℂ ≃ᵢ ℂ) := {g | g ∈ H ∧ IsReflection g}

/-- The full symmetry group of a figure: all maps that keep distances and send it onto itself. -/
def symmetries (F : Set ℂ) : Subgroup (ℂ ≃ᵢ ℂ) where
  carrier := {g | g '' F = F}
  one_mem' := Set.image_id F
  mul_mem' {a b} ha hb := by
    change (fun z => a (b z)) '' F = F
    rw [← Set.image_image, hb, ha]
  inv_mem' {a} ha := by
    change a.symm '' F = F
    have h : a '' F = F := ha
    conv_lhs => rw [← h]
    rw [Set.image_image]
    simp

/-! ### Turns and reflections -/

@[simp] theorem rot_apply (a : Circle) (z : ℂ) : rot a z = a * z := rotation_apply a z

@[simp] theorem flip_apply (a : Circle) (z : ℂ) : flip a z = a * conj z := by
  simp [flip, rotation_apply]

@[simp] theorem mul_apply' (g h : ℂ ≃ᵢ ℂ) (z : ℂ) : (g * h) z = g (h z) := rfl

theorem turn_apply (θ : ℝ) (z : ℂ) : turn θ z = exp (θ * I) * z := by simp [turn]

theorem reflection_apply (θ : ℝ) (z : ℂ) :
    reflection θ z = exp (θ * I) * conj (exp (-(θ * I)) * z) := by
  have h : conj (exp (-((θ : ℂ) * I))) = exp (θ * I) := by
    rw [← exp_conj]; simp
  rw [map_mul, h, ← mul_assoc, ← exp_add, reflection, flip_apply, Circle.coe_exp]
  congr 2
  push_cast
  ring

theorem rot_mul (a b : Circle) : rot a * rot b = rot (a * b) := by
  ext z; simp [mul_assoc]

theorem rot_one : rot 1 = 1 := by
  ext z; simp [show (1 : ℂ ≃ᵢ ℂ) z = z from rfl]

theorem rot_mul_flip (a b : Circle) : rot a * flip b = flip (a * b) := by
  ext z; simp [mul_assoc]

theorem coe_mul_conj (a : Circle) : (a : ℂ) * conj (a : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

theorem flip_mul_flip (a b : Circle) : flip a * flip b = rot (a * b⁻¹) := by
  ext z; simp [-Circle.coe_inv, mul_assoc, Circle.coe_inv_eq_conj]

theorem flip_mul_rot (a b : Circle) : flip a * rot b = rot b⁻¹ * flip a := by
  ext z; simp [-Circle.coe_inv, Circle.coe_inv_eq_conj]; ring

theorem rot_injective : Function.Injective rot := fun a b h => by
  have := congrArg (fun g : ℂ ≃ᵢ ℂ => g 1) h
  exact Circle.ext (by simpa using this)

theorem rot_ne_flip (a b : Circle) : rot a ≠ flip b := fun h => by
  have h1 := congrArg (fun g : ℂ ≃ᵢ ℂ => g 1) h
  have h2 := congrArg (fun g : ℂ ≃ᵢ ℂ => g I) h
  simp only [rot_apply, flip_apply, map_one, mul_one, conj_I] at h1 h2
  rw [← h1] at h2
  have h3 : (a : ℂ) * I = 0 := by linear_combination h2 / 2
  exact mul_ne_zero a.coe_ne_zero I_ne_zero h3

theorem isTurn_iff (g : ℂ ≃ᵢ ℂ) : IsTurn g ↔ ∃ a, g = rot a := by
  constructor
  · rintro ⟨θ, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨arg a, by rw [turn, Circle.exp_arg]⟩

theorem isReflection_iff (g : ℂ ≃ᵢ ℂ) : IsReflection g ↔ ∃ a, g = flip a := by
  constructor
  · rintro ⟨θ, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨arg a / 2, by rw [reflection, mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]⟩

/-- The two sorts exclude each other. -/
theorem not_both (g : ℂ ≃ᵢ ℂ) : ¬ (IsTurn g ∧ IsReflection g) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, rfl⟩ := (isTurn_iff g).1 h1
  obtain ⟨b, h⟩ := (isReflection_iff _).1 h2
  exact rot_ne_flip a b h

/-- An isometry that fixes 0 is a turn or a reflection. -/
theorem turn_or_reflection {g : ℂ ≃ᵢ ℂ} (h : g 0 = 0) : IsTurn g ∨ IsReflection g := by
  have hg : ∀ z, g.toRealLinearIsometryEquivOfMapZero h z = g z := fun z => by
    rw [IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero]
  rcases FiniteGroup.dichotomy (g.toRealLinearIsometryEquivOfMapZero h) with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine .inl ((isTurn_iff g).2 ⟨a, IsometryEquiv.ext fun z => ?_⟩)
    rw [← hg, ha]; rfl
  · refine .inr ((isReflection_iff g).2 ⟨a, IsometryEquiv.ext fun z => ?_⟩)
    rw [← hg, ha, flip_apply]

/-! ### The turns -/

/-- `m` turns by the multiples of `2π/m`. -/
theorem exp_eq_toCircle (m : ℕ) [NeZero m] (k : ℤ) :
    Circle.exp (k * (2 * Real.pi / m)) = ZMod.toCircle (k : ZMod m) := by
  apply Circle.ext
  rw [ZMod.toCircle_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- There is an `m ≥ 1` such that the turns of `H` are the turns by the multiples of `2π/m`. This
uses the certificate of `geo.plane.finite-group`. -/
theorem exists_turns (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] :
    ∃ m : ℕ, ∃ _ : NeZero m, ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i := by
  let K : Subgroup FiniteGroup.O :=
    { carrier := {k | k.toIsometryEquiv ∈ H}
      one_mem' := H.one_mem
      mul_mem' := fun ha hb => H.mul_mem ha hb
      inv_mem' := fun ha => H.inv_mem ha }
  have : Finite K := Finite.of_injective (fun k : K => (⟨k.1.toIsometryEquiv, k.2⟩ : H))
    fun a b h => Subtype.ext (LinearIsometryEquiv.toIsometryEquiv_injective
      (congrArg Subtype.val h))
  obtain ⟨m, hm, r, hr, er, h⟩ := FiniteGroup.rotationPart K
  have : NeZero m := ⟨hm.ne'⟩
  have e1 : r = rotation (ZMod.toCircle (1 : ZMod m)) := by
    ext z
    rw [er, rotation_apply]
    congr 1
    have := ZMod.toCircle_intCast (N := m) 1
    rw [Int.cast_one] at this
    rw [this, FiniteGroup.root]
    congr 1
    push_cast
    ring
  have e2 : ∀ j : ℕ, r ^ j = rotation (ZMod.toCircle (j : ZMod m)) := fun j => by
    rw [e1, ← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨m, this, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨j, -, hj⟩ := h a ha
    exact ⟨j, rotation_injective (hj.trans (e2 j))⟩
  · rintro ⟨i, rfl⟩
    have h3 : r ^ i.val ∈ K := K.pow_mem hr _
    rw [e2, ZMod.natCast_zmod_val] at h3
    exact h3

theorem turns_eq {H : Subgroup (ℂ ≃ᵢ ℂ)} {m : ℕ} [NeZero m]
    (h : ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i) :
    turns H = Set.range fun i : ZMod m => rot (ZMod.toCircle i) := by
  ext g
  constructor
  · rintro ⟨hg, ht⟩
    obtain ⟨a, rfl⟩ := (isTurn_iff g).1 ht
    obtain ⟨i, rfl⟩ := (h a).1 hg
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(h _).2 ⟨i, rfl⟩, (isTurn_iff _).2 ⟨_, rfl⟩⟩

theorem ncard_turns {H : Subgroup (ℂ ≃ᵢ ℂ)} {m : ℕ} [NeZero m]
    (h : ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i) : (turns H).ncard = m := by
  rw [turns_eq h]
  exact (Set.ncard_range_of_injective (rot_injective.comp ZMod.injective_toCircle)).trans
    (Nat.card_zmod m)

/-- The turns of a finite group, with their number `m`. -/
theorem mem_iff (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] {m : ℕ} (hm : m = (turns H).ncard) :
    ∃ _ : NeZero m, ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i := by
  obtain ⟨n, hn, h⟩ := exists_turns H
  obtain rfl : m = n := hm.trans (ncard_turns h)
  exact ⟨hn, h⟩

/-- `turn θ` is in the group exactly if `θ` is a multiple of `2π/m`. -/
theorem turn_mem_iff {H : Subgroup (ℂ ≃ᵢ ℂ)} {m : ℕ} [NeZero m]
    (h : ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i) (θ : ℝ) :
    turn θ ∈ H ↔ ∃ k : ℤ, θ = k * (2 * Real.pi / m) := by
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  rw [turn, h]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [← exp_eq_toCircle, Circle.exp_eq_exp] at hi
    obtain ⟨l, hl⟩ := hi
    refine ⟨k + l * m, ?_⟩
    rw [hl]
    push_cast
    field_simp
  · rintro ⟨k, rfl⟩
    exact ⟨k, exp_eq_toCircle m k⟩

/-! ### The groups with reflections -/

theorem reflection_sq {s : ℂ ≃ᵢ ℂ} (hs : IsReflection s) : s * s = 1 := by
  obtain ⟨b, rfl⟩ := (isReflection_iff s).1 hs
  rw [flip_mul_flip, mul_inv_cancel, rot_one]

/-- The solution of the pause: `t ↦ t s` is a bijection from the turns to the reflections. -/
theorem bijOn {H : Subgroup (ℂ ≃ᵢ ℂ)} {s : ℂ ≃ᵢ ℂ} (hs : s ∈ reflections H) :
    Set.BijOn (fun t => t * s) (turns H) (reflections H) := by
  obtain ⟨b, hb⟩ := (isReflection_iff s).1 hs.2
  refine ⟨?_, fun t _ t' _ h => mul_right_cancel h, ?_⟩
  · rintro t ⟨ht, h⟩
    obtain ⟨a, rfl⟩ := (isTurn_iff t).1 h
    exact ⟨H.mul_mem ht hs.1, (isReflection_iff _).2 ⟨a * b, by rw [hb]; exact rot_mul_flip a b⟩⟩
  · rintro s' ⟨hs', h⟩
    obtain ⟨a, rfl⟩ := (isReflection_iff s').1 h
    refine ⟨flip a * s, ⟨H.mul_mem hs' hs.1, (isTurn_iff _).2 ⟨a * b⁻¹, ?_⟩⟩, ?_⟩
    · rw [hb, flip_mul_flip]
    · change flip a * s * s = _
      rw [mul_assoc, reflection_sq hs.2, mul_one]

/-- The map from the dihedral group: `r i` goes to the turn by `i` times `2π/m`, and `sr i` to `s`
after this turn. -/
noncomputable def dihedralHom (m : ℕ) [NeZero m] (b : Circle) : DihedralGroup m →* (ℂ ≃ᵢ ℂ) where
  toFun
    | .r i => rot (ZMod.toCircle i)
    | .sr i => flip b * rot (ZMod.toCircle i)
  map_one' := by
    change rot (ZMod.toCircle 0) = 1
    rw [AddChar.map_zero_eq_one, rot_one]
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · rw [DihedralGroup.r_mul_r]
      simp only [AddChar.map_add_eq_mul, rot_mul]
    · rw [DihedralGroup.r_mul_sr]
      simp only [flip_mul_rot, ← mul_assoc, rot_mul, ← AddChar.map_neg_eq_inv,
        ← AddChar.map_add_eq_mul]
      congr 3; ring
    · rw [DihedralGroup.sr_mul_r]
      simp only [AddChar.map_add_eq_mul, ← rot_mul, mul_assoc]
    · rw [DihedralGroup.sr_mul_sr]
      simp only [flip_mul_rot b (ZMod.toCircle i), mul_assoc]
      rw [← mul_assoc (flip b), flip_mul_flip, mul_inv_cancel, rot_one, one_mul, rot_mul,
        ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
      congr 2; ring

theorem dihedralHom_injective (m : ℕ) [NeZero m] (b : Circle) :
    Function.Injective (dihedralHom m b) := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have h1 : rot (ZMod.toCircle i) = rot (ZMod.toCircle (0 : ZMod m)) := by
      rw [AddChar.map_zero_eq_one, rot_one]; exact h
    rw [ZMod.injective_toCircle (rot_injective h1)]; rfl
  · have h1 : flip b * rot (ZMod.toCircle i) = 1 := h
    rw [flip_mul_rot, rot_mul_flip, ← rot_one] at h1
    exact absurd h1.symm (rot_ne_flip _ _)

theorem range_dihedralHom {H : Subgroup (ℂ ≃ᵢ ℂ)} (h0 : ∀ g ∈ H, g 0 = 0) {m : ℕ} [NeZero m]
    (h : ∀ a : Circle, rot a ∈ H ↔ ∃ i : ZMod m, a = ZMod.toCircle i) {b : Circle}
    (hb : flip b ∈ H) : (dihedralHom m b).range = H := by
  ext g
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact (h _).2 ⟨i, rfl⟩
    · exact H.mul_mem hb ((h _).2 ⟨i, rfl⟩)
  · intro hg
    rcases turn_or_reflection (h0 g hg) with ht | hr
    · obtain ⟨a, rfl⟩ := (isTurn_iff g).1 ht
      obtain ⟨i, rfl⟩ := (h a).1 hg
      exact ⟨.r i, rfl⟩
    · obtain ⟨a, rfl⟩ := (isReflection_iff g).1 hr
      have h2 := H.mul_mem hb hg
      rw [flip_mul_flip] at h2
      obtain ⟨i, hi⟩ := (h _).1 h2
      refine ⟨.sr i, ?_⟩
      change flip b * rot (ZMod.toCircle i) = _
      rw [← hi, ← flip_mul_flip, ← mul_assoc, flip_mul_flip, mul_inv_cancel, rot_one, one_mul]

/-- The turns by the multiples of `2π/m` are the powers of the first of them. -/
theorem rot_mem_zpowers {m : ℕ} [NeZero m] (i : ZMod m) :
    rot (ZMod.toCircle i) ∈ Subgroup.zpowers (turn (2 * Real.pi / m)) := by
  refine Subgroup.mem_zpowers_iff.2 ⟨i.val, ?_⟩
  have h1 := exp_eq_toCircle m 1
  rw [Int.cast_one, one_mul, Int.cast_one] at h1
  have h2 : ∀ (a : Circle) (n : ℕ), rot a ^ n = rot (a ^ n) := fun a n => by
    induction n with
    | zero => simp [rot_one]
    | succ n ih => rw [pow_succ, ih, rot_mul, pow_succ]
  rw [zpow_natCast, turn, h1, h2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]

/-! ### Figures -/

/-- A symmetry of a finite set of points with the sum 0 fixes 0, the average of the points. -/
theorem fix_zero {F : Finset ℂ} (hF : F.Nonempty) (hs : ∑ z ∈ F, z = 0) {g : ℂ ≃ᵢ ℂ}
    (hg : g ∈ symmetries F) : g 0 = 0 := by
  have h1 : F.image g = F := by
    apply Finset.coe_injective
    rw [Finset.coe_image]; exact hg
  have h2 : ∑ z ∈ F, g z = 0 := by
    rw [← hs]
    conv_rhs => rw [← h1]
    rw [Finset.sum_image fun _ _ _ _ h => g.injective h]
  have h3 : ∀ z, g z = FiniteGroup.lin g z + g 0 := fun z => by
    simpa using FiniteGroup.affine g z 0
  rw [Finset.sum_congr rfl fun z _ => h3 z, Finset.sum_add_distrib, ← map_sum, hs, map_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hF.card_pos.ne')

theorem symm_mem {F : Set ℂ} {g : ℂ ≃ᵢ ℂ} (hg : g ∈ symmetries F) {z : ℂ} (hz : z ∈ F) :
    g z ∈ F := by
  have h : g '' F = F := hg
  rw [← h]; exact ⟨z, hz, rfl⟩

/-- A finite set of isometries that contains all symmetries. -/
theorem finite_of_coeff {H : Subgroup (ℂ ≃ᵢ ℂ)} {A : Set Circle} (hA : A.Finite)
    (h : ∀ g ∈ H, ∃ a ∈ A, g = rot a ∨ g = flip a) : Finite H := by
  refine ((hA.image rot).union (hA.image flip)).subset ?_ |>.to_subtype
  intro g hg
  obtain ⟨a, ha, rfl | rfl⟩ := h g hg
  · exact .inl ⟨a, ha, rfl⟩
  · exact .inr ⟨a, ha, rfl⟩

/-- The points `c`, `c` turned by `2π/m`, by `2 · 2π/m`, and so on. -/
noncomputable def orbit (m : ℕ) [NeZero m] (c : ℂ) : Finset ℂ :=
  Finset.univ.image fun i : ZMod m => c * ZMod.toCircle i

section
variable {m : ℕ} [NeZero m]

theorem mem_orbit {c z : ℂ} : z ∈ orbit m c ↔ ∃ i : ZMod m, c * ZMod.toCircle i = z := by
  simp [orbit]

theorem self_mem_orbit (c : ℂ) : c ∈ orbit m c :=
  mem_orbit.2 ⟨0, by rw [AddChar.map_zero_eq_one]; simp⟩

theorem norm_orbit {c z : ℂ} (h : z ∈ orbit m c) : ‖z‖ = ‖c‖ := by
  obtain ⟨i, rfl⟩ := mem_orbit.1 h
  simp

theorem sum_orbit {c : ℂ} (hc : c ≠ 0) :
    ∑ z ∈ orbit m c, z = c * ∑ i : ZMod m, (ZMod.toCircle i : ℂ) := by
  rw [orbit, Finset.sum_image fun i _ j _ h => ZMod.injective_toCircle
    (Circle.ext (mul_left_cancel₀ hc h)), Finset.mul_sum]

theorem rot_orbit (c : ℂ) (i : ZMod m) :
    rot (ZMod.toCircle i) '' (orbit m c : Set ℂ) = orbit m c := by
  ext z
  simp only [Set.mem_image, Finset.mem_coe, mem_orbit, rot_apply]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨i + j, by rw [AddChar.map_add_eq_mul, Circle.coe_mul]; ring⟩
  · rintro ⟨j, rfl⟩
    refine ⟨_, ⟨j - i, rfl⟩, ?_⟩
    have h : ZMod.toCircle j = ZMod.toCircle i * ZMod.toCircle (j - i) := by
      rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    rw [h, Circle.coe_mul]; ring

end

/-- For every `m ≥ 1` a finite set of points with `m` turns and no reflection: the pinwheel. -/
theorem pinwheel (m : ℕ) [NeZero m] : ∃ F : Finset ℂ, F.Nonempty ∧
    (∀ g ∈ symmetries F, g 0 = 0) ∧ Finite (symmetries F) ∧
    (turns (symmetries F)).ncard = m ∧ reflections (symmetries F) = ∅ := by
  classical
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.pi / (2 * m) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 2 * Circle.exp φ := ⟨_, rfl⟩
  have n2 : ‖c‖ = 2 := by rw [hc]; simp
  have hre : 0 ≤ c.re := by
    have h1 : c.re = 2 * Real.cos φ := by
      rw [hc, Circle.coe_exp]; simp [exp_ofReal_mul_I_re]
    rw [h1]
    have : φ ≤ Real.pi / 2 := by
      rw [hφ]
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
    have h3 : 0 ≤ φ := by rw [hφ]; positivity
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], this⟩
    positivity
  have n3 : 2 < ‖-(1 + c)‖ := by
    rw [norm_neg]
    have h1 : ‖1 + c‖ ^ 2 = 1 + 2 * c.re + ‖c‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp; ring
    rw [n2] at h1
    nlinarith [norm_nonneg (1 + c)]
  let F : Finset ℂ := (orbit m 1 ∪ orbit m c) ∪ orbit m (-(1 + c))
  have h1F : (1 : ℂ) ∈ F := by simp [F, self_mem_orbit]
  have hcF : c ∈ F := by simp [F, self_mem_orbit]
  have cases1 : ∀ z ∈ F, ‖z‖ = 1 → z ∈ orbit m 1 := fun z hz h => by
    simp only [F, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact hz
    · have := norm_orbit hz; rw [n2] at this; linarith
    · have := norm_orbit hz; linarith
  have cases2 : ∀ z ∈ F, ‖z‖ = 2 → z ∈ orbit m c := fun z hz h => by
    simp only [F, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · have := norm_orbit hz; rw [norm_one] at this; linarith
    · exact hz
    · have := norm_orbit hz; linarith
  have hsum : ∑ z ∈ F, z = 0 := by
    have d1 : Disjoint (orbit m 1) (orbit m c) := Finset.disjoint_left.2 fun z h1 h2 => by
      have a := norm_orbit h1; have b := norm_orbit h2; rw [n2] at b; rw [norm_one] at a; linarith
    have d2 : Disjoint (orbit m 1 ∪ orbit m c) (orbit m (-(1 + c))) :=
      Finset.disjoint_left.2 fun z h1 h2 => by
        have b := norm_orbit h2
        rcases Finset.mem_union.1 h1 with h | h
        · have a := norm_orbit h; rw [norm_one] at a; linarith
        · have a := norm_orbit h; linarith
    have c0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [n2]; norm_num)
    have c1 : -(1 + c) ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    rw [Finset.sum_union d2, Finset.sum_union d1, sum_orbit one_ne_zero, sum_orbit c0,
      sum_orbit c1]
    ring
  have fix : ∀ g ∈ symmetries (F : Set ℂ), g 0 = 0 := fun g hg => fix_zero ⟨1, h1F⟩ hsum hg
  have hrot : ∀ a : Circle, rot a ∈ symmetries (F : Set ℂ) ↔
      ∃ i : ZMod m, a = ZMod.toCircle i := fun a => by
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := mem_orbit.1 (cases1 _ (symm_mem ha h1F) (by simp))
      exact ⟨i, Circle.ext (by simpa using hi.symm)⟩
    · rintro ⟨i, rfl⟩
      change _ '' (F : Set ℂ) = (F : Set ℂ)
      simp only [F, Finset.coe_union, Set.image_union, rot_orbit]
  have hflip : ∀ a : Circle, flip a ∉ symmetries (F : Set ℂ) := fun a ha => by
    obtain ⟨i, hi⟩ := mem_orbit.1 (cases1 _ (symm_mem ha h1F) (by simp))
    obtain ⟨j, hj⟩ := mem_orbit.1 (cases2 _ (symm_mem ha hcF) (by simp [n2]))
    rw [flip_apply, map_one, mul_one, one_mul] at hi
    rw [flip_apply, ← hi, hc, map_mul, ← Circle.coe_inv_eq_conj, conj_ofNat] at hj
    have h1 : Circle.exp φ * ZMod.toCircle j = ZMod.toCircle i * (Circle.exp φ)⁻¹ := by
      apply Circle.ext
      rw [Circle.coe_mul, Circle.coe_mul]
      linear_combination hj / 2
    have h2 : Circle.exp φ ^ 2 = ZMod.toCircle (i - j) := by
      rw [AddChar.map_sub_eq_div, eq_div_iff_mul_eq', sq, mul_assoc, h1,
        mul_left_comm, mul_inv_cancel, mul_one]
    have h3 : (Circle.exp φ ^ 2) ^ m = 1 := by
      rw [h2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    have h4 : (Circle.exp φ ^ 2) ^ m = Circle.exp Real.pi := by
      rw [← pow_mul, ← Circle.exp_natCast_mul]
      congr 1
      rw [hφ]; push_cast; field_simp
    rw [h4] at h3
    have h5 := congrArg (fun a : Circle => (a : ℂ)) h3
    simp only [Circle.coe_exp, exp_pi_mul_I, Circle.coe_one] at h5
    norm_num at h5
  refine ⟨F, ⟨1, h1F⟩, fix, finite_of_coeff (Set.finite_range (ZMod.toCircle (N := m)))
    fun g hg => ?_, ncard_turns hrot, ?_⟩
  · rcases turn_or_reflection (fix g hg) with h | h
    · obtain ⟨a, rfl⟩ := (isTurn_iff g).1 h
      obtain ⟨i, rfl⟩ := (hrot a).1 hg
      exact ⟨_, ⟨i, rfl⟩, .inl rfl⟩
    · obtain ⟨a, rfl⟩ := (isReflection_iff g).1 h
      exact absurd hg (hflip a)
  · refine Set.eq_empty_iff_forall_notMem.2 fun g hg => ?_
    obtain ⟨a, rfl⟩ := (isReflection_iff g).1 hg.2
    exact hflip a hg.1

/-- For every `m ≥ 1` a finite set of points with `m` turns and a reflection: the corners of a
regular polygon, and for `m = 1` those of a triangle with two equal sides. -/
theorem polygon (m : ℕ) [NeZero m] : ∃ F : Finset ℂ, F.Nonempty ∧
    (∀ g ∈ symmetries F, g 0 = 0) ∧ Finite (symmetries F) ∧
    (turns (symmetries F)).ncard = m ∧ (reflections (symmetries F)).Nonempty := by
  classical
  -- it is enough that `p` goes only to the points `p` times a root of unity
  suffices h : ∃ (F : Finset ℂ) (p : ℂ), p ≠ 0 ∧ conj p = p ∧ p ∈ F ∧ ∑ z ∈ F, z = 0 ∧
      (∀ a : Circle, a * p ∈ F → ∃ i : ZMod m, a = ZMod.toCircle i) ∧
      (∀ i : ZMod m, rot (ZMod.toCircle i) ∈ symmetries (F : Set ℂ)) ∧
      flip 1 ∈ symmetries (F : Set ℂ) by
    obtain ⟨F, p, -, hp, hpF, hs, h1, h2, h3⟩ := h
    have fix : ∀ g ∈ symmetries (F : Set ℂ), g 0 = 0 := fun g hg => fix_zero ⟨p, hpF⟩ hs hg
    have hrot : ∀ a : Circle, rot a ∈ symmetries (F : Set ℂ) ↔
        ∃ i : ZMod m, a = ZMod.toCircle i :=
      fun a => ⟨fun ha => h1 a (by simpa using symm_mem ha hpF), by rintro ⟨i, rfl⟩; exact h2 i⟩
    refine ⟨F, ⟨p, hpF⟩, fix, finite_of_coeff (Set.finite_range (ZMod.toCircle (N := m)))
      fun g hg => ?_, ncard_turns hrot, flip 1, h3, (isReflection_iff _).2 ⟨1, rfl⟩⟩
    rcases turn_or_reflection (fix g hg) with h | h
    · obtain ⟨a, rfl⟩ := (isTurn_iff g).1 h
      obtain ⟨i, rfl⟩ := (hrot a).1 hg
      exact ⟨_, ⟨i, rfl⟩, .inl rfl⟩
    · obtain ⟨a, rfl⟩ := (isReflection_iff g).1 h
      obtain ⟨i, rfl⟩ := h1 a (by simpa [hp] using symm_mem hg hpF)
      exact ⟨_, ⟨i, rfl⟩, .inr rfl⟩
  by_cases hm : m = 1
  · subst hm
    have one : ∀ i : ZMod 1, ZMod.toCircle i = 1 := fun i => by
      rw [Subsingleton.elim i 0, AddChar.map_zero_eq_one]
    have ne1 : (2 : ℂ) ≠ -1 + I := fun h => by simpa using congrArg im h
    have ne2 : (2 : ℂ) ≠ -1 - I := fun h => by simpa using congrArg im h
    have ne3 : (-1 + I : ℂ) ≠ -1 - I := fun h => by
      have := congrArg im h; norm_num at this
    refine ⟨{2, -1 + I, -1 - I}, 2, two_ne_zero, conj_ofNat 2, by simp, ?_, fun a ha => ⟨0, ?_⟩,
      fun i => ?_, ?_⟩
    · have m1 : (2 : ℂ) ∉ ({-1 + I, -1 - I} : Finset ℂ) := by
        rw [Finset.mem_insert, Finset.mem_singleton]; exact not_or.2 ⟨ne1, ne2⟩
      have m2 : (-1 + I : ℂ) ∉ ({-1 - I} : Finset ℂ) := by
        rw [Finset.mem_singleton]; exact ne3
      rw [Finset.sum_insert m1, Finset.sum_insert m2,
        Finset.sum_singleton]
      ring
    · rw [one]
      have hn : normSq ((a : ℂ) * 2) = 4 := by rw [normSq_mul, Circle.normSq_coe]; norm_num
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h | h
      · exact Circle.ext (mul_right_cancel₀ (two_ne_zero (α := ℂ)) (by simpa using h))
      · rw [h, normSq_apply] at hn; norm_num at hn
      · rw [h, normSq_apply] at hn; norm_num at hn
    · rw [one, rot_one]; exact Subgroup.one_mem _
    · change _ '' _ = _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, flip_apply, Circle.coe_one, one_mul, map_add, map_sub, map_neg,
        map_one, conj_I, conj_ofNat, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [Set.pair_comm]
  · refine ⟨orbit m 1, 1, one_ne_zero, by simp, self_mem_orbit 1, ?_, fun a ha => ?_,
      fun i => rot_orbit 1 i, ?_⟩
    · rw [sum_orbit one_ne_zero, one_mul]
      have h1 : ZMod.toCircle (1 : ZMod m) ≠ 1 := fun h => by
        rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := m))] at h
        have h2 := ZMod.injective_toCircle h
        have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
        exact one_ne_zero h2
      have h2 : (ZMod.toCircle (1 : ZMod m) : ℂ) * ∑ i : ZMod m, (ZMod.toCircle i : ℂ) =
          ∑ i : ZMod m, (ZMod.toCircle i : ℂ) := by
        rw [Finset.mul_sum]
        conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft (1 : ZMod m))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Equiv.coe_addLeft, AddChar.map_add_eq_mul, Circle.coe_mul]
      have h3 : ((ZMod.toCircle (1 : ZMod m) : ℂ) - 1) * ∑ i : ZMod m, (ZMod.toCircle i : ℂ) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.1 h3).resolve_left fun h => h1 (Circle.ext (by simpa using sub_eq_zero.1 h))
    · obtain ⟨i, hi⟩ := mem_orbit.1 ha
      exact ⟨i, Circle.ext (by simpa using hi.symm)⟩
    · change _ '' _ = _
      ext z
      simp only [Set.mem_image, Finset.mem_coe, mem_orbit, flip_apply, one_mul, Circle.coe_one]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨-j, by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨_, ⟨-j, rfl⟩, by rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, conj_conj]⟩

/-! ### The claim -/

/-- The first part of `m5`: the turns of a finite group. -/
theorem turns_of (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] (m : ℕ) (hm : m = (turns H).ncard) :
    1 ≤ m ∧
    Set.BijOn (fun k : ℕ => turn (k * (2 * Real.pi / m))) (Set.Iio m) (turns H) ∧
    IsLeast {θ : ℝ | 0 < θ ∧ turn θ ∈ H} (2 * Real.pi / m) ∧
    ∀ θ : ℝ, turn θ ∈ H ↔ ∃ k : ℤ, θ = k * (2 * Real.pi / m) := by
  obtain ⟨_, h⟩ := mem_iff H hm
  have hp : 0 < 2 * Real.pi / m := by
    have : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity
  have key := turn_mem_iff h
  have conv : ∀ k : ℕ, turn (k * (2 * Real.pi / m)) = rot (ZMod.toCircle (k : ZMod m)) :=
    fun k => by simpa [turn] using congrArg rot (exp_eq_toCircle m k)
  refine ⟨NeZero.one_le, ⟨fun k _ => ⟨(key _).2 ⟨k, by simp⟩, _, rfl⟩, fun k hk l hl e => ?_, ?_⟩,
    ⟨⟨hp, (key _).2 ⟨1, by simp⟩⟩, ?_⟩, key⟩
  · simp only [conv] at e
    have e1 := ZMod.injective_toCircle (rot_injective e)
    rw [ZMod.natCast_eq_natCast_iff] at e1
    exact Nat.ModEq.eq_of_lt_of_lt e1 hk hl
  · rw [turns_eq h]
    rintro _ ⟨i, rfl⟩
    refine ⟨i.val, ZMod.val_lt i, ?_⟩
    change turn _ = _
    rw [conv, ZMod.natCast_zmod_val]
  · rintro θ ⟨h0, hθ⟩
    obtain ⟨k, rfl⟩ := (key θ).1 hθ
    have hk : (0 : ℝ) < k := pos_of_mul_pos_left h0 hp.le
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.cast_pos.1 hk
    nlinarith

/-- The second part of `m5`: a finite group with a reflection. -/
theorem with_reflection (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] (h0 : ∀ g ∈ H, g 0 = 0) (m : ℕ)
    (hm : m = (turns H).ncard) {s : ℂ ≃ᵢ ℂ} (hs : s ∈ reflections H) :
    Set.BijOn (fun t => t * s) (turns H) (reflections H) ∧ (reflections H).ncard = m ∧
    Nat.card H = 2 * m ∧ Subgroup.closure {turn (2 * Real.pi / m), s} = H ∧
    Nonempty (H ≃* DihedralGroup m) := by
  obtain ⟨_, h⟩ := mem_iff H hm
  have hb := bijOn hs
  obtain ⟨b, rfl⟩ := (isReflection_iff s).1 hs.2
  have e : DihedralGroup m ≃* H :=
    (MonoidHom.ofInjective (dihedralHom_injective m b)).trans
      (MulEquiv.subgroupCongr (range_dihedralHom h0 h hs.1))
  refine ⟨hb, ?_, ?_, le_antisymm ?_ fun g hg => ?_, ⟨e.symm⟩⟩
  · rw [← hb.image_eq, hb.injOn.ncard_image, ← hm]
  · rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact (turn_mem_iff h _).2 ⟨1, by simp⟩
    · exact hs.1
  · have ht : ∀ t ∈ turns H, t ∈ Subgroup.closure {turn (2 * Real.pi / m), flip b} := by
      rw [turns_eq h]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp)) (rot_mem_zpowers i)
    rcases turn_or_reflection (h0 g hg) with h1 | h1
    · exact ht g ⟨hg, h1⟩
    · obtain ⟨t, h2, rfl⟩ := hb.surjOn ⟨hg, h1⟩
      exact Subgroup.mul_mem _ (ht t h2) (Subgroup.subset_closure (by simp))

/-- The third part of `m5`: a finite group without a reflection. -/
theorem without_reflection (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] (h0 : ∀ g ∈ H, g 0 = 0) (m : ℕ)
    (hm : m = (turns H).ncard) (hs : reflections H = ∅) :
    H = Subgroup.zpowers (turn (2 * Real.pi / m)) ∧ IsCyclic H ∧ Nat.card H = m := by
  obtain ⟨_, h⟩ := mem_iff H hm
  have h1 : (H : Set (ℂ ≃ᵢ ℂ)) = turns H := by
    ext g
    refine ⟨fun hg => ⟨hg, (turn_or_reflection (h0 g hg)).resolve_right fun hr => ?_⟩, And.left⟩
    exact Set.notMem_empty g (hs ▸ (⟨hg, hr⟩ : g ∈ reflections H))
  have h2 : H = Subgroup.zpowers (turn (2 * Real.pi / m)) := by
    refine le_antisymm (fun g hg => ?_) (Subgroup.zpowers_le.2 ((turn_mem_iff h _).2 ⟨1, by simp⟩))
    have h3 : g ∈ turns H := h1 ▸ hg
    rw [turns_eq h] at h3
    obtain ⟨i, rfl⟩ := h3
    exact rot_mem_zpowers i
  refine ⟨h2, ?_, ?_⟩
  · rw [h2]; infer_instance
  · rw [hm, ← h1]; rfl

/-- The points that the reflection leaves alone are those of its line. -/
theorem reflection_eq_self (θ : ℝ) (z : ℂ) :
    reflection θ z = z ↔ ∃ t : ℝ, z = t * exp (θ * I) := by
  have h1 : exp ((θ : ℂ) * I) * exp (-(θ * I)) = 1 := by rw [← exp_add]; simp
  rw [reflection_apply]
  constructor
  · intro h
    have h2 : conj (exp (-(θ * I)) * z) = exp (-(θ * I)) * z := by
      apply mul_left_cancel₀ (exp_ne_zero ((θ : ℂ) * I))
      rw [h, ← mul_assoc, h1, one_mul]
    obtain ⟨t, ht⟩ := conj_eq_iff_real.1 h2
    exact ⟨t, by linear_combination exp (θ * I) * ht - z * h1⟩
  · rintro ⟨t, rfl⟩
    rw [show exp (-((θ : ℂ) * I)) * (t * exp (θ * I)) = t by linear_combination (t : ℂ) * h1,
      conj_ofReal, mul_comm]

/-- The claim `m5`. -/
theorem certificate :
    -- the turn about 0 by the angle `θ`, and the reflection in the line through 0 and `e^(iθ)`
    ((∀ (θ : ℝ) (z : ℂ), turn θ z = exp (θ * I) * z) ∧
      (∀ (θ : ℝ) (z : ℂ), reflection θ z = exp (θ * I) * conj (exp (-(θ * I)) * z)) ∧
      ∀ (θ : ℝ) (z : ℂ), reflection θ z = z ↔ ∃ t : ℝ, z = t * exp (θ * I)) ∧
    -- let `H` be a finite group of isometries of the plane that fix 0, and `m` the number of turns
    (∀ (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H], (∀ g ∈ H, g 0 = 0) → ∀ m : ℕ, m = (turns H).ncard →
      -- each member is a turn or a reflection, never both
      (∀ g ∈ H, (IsTurn g ∨ IsReflection g) ∧ ¬ (IsTurn g ∧ IsReflection g)) ∧
      -- the turns are the turns by `k · 2π/m` for `k = 0, ..., m - 1`, each once; `2π/m` is the
      -- smallest positive angle, and the angles are its multiples
      (1 ≤ m ∧
        Set.BijOn (fun k : ℕ => turn (k * (2 * Real.pi / m))) (Set.Iio m) (turns H) ∧
        IsLeast {θ : ℝ | 0 < θ ∧ turn θ ∈ H} (2 * Real.pi / m) ∧
        ∀ θ : ℝ, turn θ ∈ H ↔ ∃ k : ℤ, θ = k * (2 * Real.pi / m)) ∧
      -- if `s` is any reflection in `H`, then `t ↦ t s` is a bijection from the turns to the
      -- reflections, there are `m` reflections and `2m` members, `H` is generated by the turn by
      -- `2π/m` and `s`, and it is dihedral
      (∀ s ∈ reflections H,
        Set.BijOn (fun t => t * s) (turns H) (reflections H) ∧ (reflections H).ncard = m ∧
        Nat.card H = 2 * m ∧ Subgroup.closure {turn (2 * Real.pi / m), s} = H ∧
        Nonempty (H ≃* DihedralGroup m)) ∧
      -- without a reflection `H` is cyclic of order `m`, generated by the turn by `2π/m`
      (reflections H = ∅ →
        H = Subgroup.zpowers (turn (2 * Real.pi / m)) ∧ IsCyclic H ∧ Nat.card H = m)) ∧
    -- for every `m ≥ 1` both occur as the full symmetry group of a finite non-empty set of points
    (∀ m : ℕ, 1 ≤ m →
      (∃ F : Set ℂ, F.Finite ∧ F.Nonempty ∧ (∀ g ∈ symmetries F, g 0 = 0) ∧
        Finite (symmetries F) ∧ (turns (symmetries F)).ncard = m ∧
        reflections (symmetries F) = ∅ ∧ IsCyclic (symmetries F) ∧
        Nat.card (symmetries F) = m) ∧
      ∃ F : Set ℂ, F.Finite ∧ F.Nonempty ∧ (∀ g ∈ symmetries F, g 0 = 0) ∧
        Finite (symmetries F) ∧ (turns (symmetries F)).ncard = m ∧
        (reflections (symmetries F)).ncard = m ∧
        Nonempty (symmetries F ≃* DihedralGroup m)) := by
  refine ⟨⟨turn_apply, reflection_apply, reflection_eq_self⟩, fun H _ h0 m hm =>
    ⟨fun g hg => ⟨turn_or_reflection (h0 g hg), not_both g⟩, turns_of H m hm,
      fun s hs => with_reflection H h0 m hm hs, without_reflection H h0 m hm⟩, fun m hm => ?_⟩
  have : NeZero m := ⟨by omega⟩
  constructor
  · obtain ⟨F, hF, h0, hf, ht, hr⟩ := pinwheel m
    obtain ⟨-, h1, h2⟩ := without_reflection _ h0 m ht.symm hr
    exact ⟨F, F.finite_toSet, hF, h0, hf, ht, hr, h1, h2⟩
  · obtain ⟨F, hF, h0, hf, ht, s, hs⟩ := polygon m
    obtain ⟨-, h1, -, -, h2⟩ := with_reflection _ h0 m ht.symm hs
    exact ⟨F, F.finite_toSet, hF, h0, hf, ht, h1, h2⟩

end Arche.Developments.ImpossibleBrooch.Claim5
