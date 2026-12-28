import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# What the certificates of the portraits share

The theorem on two involutions that `grp.portrait.reversed-half.proof` and
`x.grp.portrait.two-shuffles.solution` cite (`grp.zoo.dn-two-involutions`), and the infinite
dihedral group as a group of permutations of the whole numbers (`grp.zoo.infinite-dihedral`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Portraits.Shared

open Equiv

section Powers

variable {G : Type*} [Group G]

/-- The power `ρ ^ i` for a residue `i` modulo the order of `ρ`. -/
noncomputable def pow (ρ : G) (i : ZMod (orderOf ρ)) : G :=
  (ZMod.lift (orderOf ρ) ⟨zmultiplesHom (Additive G) (Additive.ofMul ρ), by
    simp [← ofMul_pow, pow_orderOf_eq_one]⟩ i).toMul

theorem pow_int (ρ : G) (k : ℤ) : pow ρ (k : ZMod (orderOf ρ)) = ρ ^ k := by
  simp [pow]

theorem pow_injective (ρ : G) : Function.Injective (pow ρ) := by
  intro i j h
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective j
  rw [pow_int, pow_int, ← orderOf_dvd_sub_iff_zpow_eq_zpow] at h
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub l k _).2 h).symm

end Powers

section TwoInvolutions

variable {G : Type*} [Group G]

/-- `grp.zoo.dn-two-involutions`: two elements of order `2` that generate a group make it a
dihedral group, and their product is the turn by one step.  The order of the product may be
infinite; then it is `0` here. -/
theorem two_involutions {x y c : G} (hc : x * y = c) (hx : orderOf x = 2) (hy : orderOf y = 2)
    (generate : Subgroup.closure {x, y} = ⊤) :
    ∃ e : DihedralGroup (orderOf c) ≃* G,
      e (.r 1) = c ∧ e (.sr 0) = x ∧ e (.sr 1) = y := by
  have xx : x * x = 1 := by rw [← sq, ← hx, pow_orderOf_eq_one]
  have yy : y * y = 1 := by rw [← sq, ← hy, pow_orderOf_eq_one]
  have x1 : x ≠ 1 := fun h => by simp [h] at hx
  have y1 : y ≠ 1 := fun h => by simp [h] at hy
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have turn : x * c * x⁻¹ = c⁻¹ := by
    rw [← hc, mul_inv_rev, xi, inv_eq_of_mul_eq_one_left yy, ← mul_assoc, xx, one_mul]
  have slide (k : ℤ) : c ^ k * x = x * c ^ (-k) := by
    have h : x * c ^ (-k) * x⁻¹ = c ^ k := by rw [← conj_zpow, turn, inv_zpow, zpow_neg, inv_inv]
    rw [← h, inv_mul_cancel_right]
  have cy : x * c = y := by rw [← hc, ← mul_assoc, xx, one_mul]
  have out (k : ℤ) : x ≠ c ^ k := by
    intro h
    have cc : c * c = 1 := by
      have : x * c * x⁻¹ = c := by
        rw [h, ← zpow_add_one, ← zpow_neg, ← zpow_add]; simp
      rw [turn] at this
      nth_rw 1 [← this]; exact inv_mul_cancel c
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact x1 (by rw [h, zpow_mul, zpow_ofNat, sq, cc, one_zpow])
    · have : x = c := by rw [h, zpow_add, zpow_mul, zpow_ofNat, sq, cc, one_zpow]; simp
      exact y1 (by rw [← cy, this, cc])
  let f : DihedralGroup (orderOf c) →* G := MonoidHom.mk'
    (fun g => match g with
      | .r i => pow c i
      | .sr i => x * pow c i) (by
    rintro (i | i) (j | j) <;> obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i <;>
      obtain ⟨l, rfl⟩ := ZMod.intCast_surjective j
    · simp only [DihedralGroup.r_mul_r, ← Int.cast_add, pow_int, zpow_add]
    · simp only [DihedralGroup.r_mul_sr, ← Int.cast_sub, pow_int]
      rw [← mul_assoc, slide, mul_assoc, ← zpow_add, neg_add_eq_sub]
    · simp only [DihedralGroup.sr_mul_r, ← Int.cast_add, pow_int, zpow_add, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr, ← Int.cast_sub, pow_int]
      rw [mul_assoc, ← mul_assoc (c ^ k), slide, mul_assoc, ← mul_assoc, xx, one_mul, ← zpow_add,
        neg_add_eq_sub])
  have f1 : f (.r 1) = c := by
    have := pow_int c 1
    rwa [Int.cast_one, zpow_one] at this
  have f2 : f (.sr 0) = x := by
    have := pow_int c 0
    rw [Int.cast_zero, zpow_zero] at this
    change x * pow c 0 = x
    rw [this, mul_one]
  have f3 : f (.sr 1) = y := (congrArg (x * ·) f1).trans cy
  have apart (i j) : pow c i ≠ x * pow c j := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective j
    rw [pow_int, pow_int]
    intro h
    exact out (k - l) (by rw [zpow_sub, h, mul_inv_cancel_right])
  have injective : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (pow_injective c h)
    · exact (apart i j h).elim
    · exact (apart j i h.symm).elim
    · exact congrArg _ (pow_injective c (mul_left_cancel h))
  have surjective : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← generate, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, f2⟩
    · exact ⟨_, f3⟩
  exact ⟨MulEquiv.ofBijective f ⟨injective, surjective⟩, f1, f2, f3⟩

end TwoInvolutions

section Line

theorem unit_sq (ε : ℤˣ) : (ε : ℤ) * ε = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- `D_∞`: the maps `x ↦ εx + b` with `ε = ±1` and a whole number `b`, as permutations of `ℤ`. -/
def Dinf : Subgroup (Perm ℤ) where
  carrier := {g | ∃ (ε : ℤˣ) (b : ℤ), ∀ x, g x = ε * x + b}
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨ε, b, hg⟩ ⟨δ, c, hh⟩
    exact ⟨ε * δ, ε * c + b, fun x => by rw [Perm.mul_apply, hh, hg]; push_cast; ring⟩
  inv_mem' := by
    rintro g ⟨ε, b, hg⟩
    refine ⟨ε, -(ε * b), fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, hg]
    have : (ε : ℤ) * ε = 1 := unit_sq ε
    linear_combination (b - x) * this

theorem mem_Dinf {g : Perm ℤ} : g ∈ Dinf ↔ ∃ (ε : ℤˣ) (b : ℤ), ∀ x, g x = ε * x + b := Iff.rfl

/-- The map `x ↦ εx + b`. -/
def affine (ε : ℤˣ) (b : ℤ) : Dinf :=
  ⟨⟨fun x => ε * x + b, fun x => ε * (x - b), fun x => by
      have : (ε : ℤ) * ε = 1 := unit_sq ε
      linear_combination x * this, fun x => by
      have : (ε : ℤ) * ε = 1 := unit_sq ε
      linear_combination (x - b) * this⟩, ε, b, fun _ => rfl⟩

@[simp] theorem affine_apply (ε : ℤˣ) (b x : ℤ) : (affine ε b : Perm ℤ) x = ε * x + b := rfl

theorem eq_affine (g : Dinf) : ∃ ε b, g = affine ε b := by
  obtain ⟨ε, b, h⟩ := g.2
  exact ⟨ε, b, Subtype.ext (Equiv.ext h)⟩

theorem affine_mul (ε δ : ℤˣ) (b c : ℤ) : affine ε b * affine δ c = affine (ε * δ) (b + ε * c) :=
  Subtype.ext (Equiv.ext fun x => by
    change (ε : ℤ) * (δ * x + c) + b = ((ε * δ : ℤˣ) : ℤ) * x + (b + ε * c)
    push_cast; ring)

theorem affine_inj {ε δ : ℤˣ} {b c : ℤ} (h : affine ε b = affine δ c) : ε = δ ∧ b = c := by
  have h0 := congrArg (fun g : Dinf => (g : Perm ℤ) 0) h
  have h1 := congrArg (fun g : Dinf => (g : Perm ℤ) 1) h
  simp only [affine_apply] at h0 h1
  exact ⟨Units.ext (by linarith), by linarith⟩

theorem affine_one : affine 1 0 = 1 := Subtype.ext (Equiv.ext fun x => by simp)

end Line

end Arche.Lessons.Next.N11Portraits.Shared
