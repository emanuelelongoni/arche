import Arche.Lessons.Next.N9Lost.DivisibleInjective

/-!
# Maps to the fractions modulo 1 see everything

Certificate for `mod.lost.dual-test.proof`.  The group `ℚ/ℤ` is `AddCircle (1 : ℚ)`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.DualTest

open Injective Function

universe u v w

/-- The group `ℚ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℚ)

/-- The class of a fraction. -/
abbrev cls (r : ℚ) : QZ := QuotientAddGroup.mk r

/-- The class of `r` is `0` exactly for whole numbers `r`. -/
theorem cls_eq_zero (r : ℚ) : cls r = 0 ↔ ∃ z : ℤ, (z : ℚ) = r := by
  rw [cls, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

theorem zsmul_cls (z : ℤ) (r : ℚ) : z • cls r = cls (z * r) := by
  rw [← zsmul_eq_mul]; rfl

section
variable {A : Type u} [AddCommGroup A]

/-- Homomorphisms to `ℚ/ℤ` can be extended from subgroups. -/
theorem extend (S : AddSubgroup A) (f : S →+ QZ) : ∃ g : A →+ QZ, ∀ s : S, g s = f s := by
  obtain ⟨g, hg⟩ := DivisibleInjective.divisible_injective.{0, 0, u}.2.2.2.1 A
    (AddSubgroup.toIntSubmodule S) f.toIntLinearMap
  exact ⟨g.toAddMonoidHom, hg⟩

/-- On `⟨a⟩` there is a homomorphism with `a ↦ x`, if the numbers that kill `a` kill `x`.  It is extended
to `A`. -/
theorem prescribe (a : A) (x : QZ) (h : ∀ z : ℤ, z • a = 0 → z • x = 0) :
    ∃ χ : A →+ QZ, χ a = x := by
  let p : ℤ →+ AddSubgroup.zmultiples a := zmultiplesHom _ ⟨a, AddSubgroup.mem_zmultiples a⟩
  have hp : Surjective p := by
    rintro ⟨y, z, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨f, hf⟩ := descend p.toIntLinearMap hp (zmultiplesHom QZ x).toIntLinearMap
    fun z hz => h z (congrArg Subtype.val hz)
  obtain ⟨χ, hχ⟩ := extend (AddSubgroup.zmultiples a) f.toAddMonoidHom
  refine ⟨χ, ?_⟩
  have h1 : p 1 = ⟨a, AddSubgroup.mem_zmultiples a⟩ := one_zsmul _
  calc χ a = f (p 1) := by rw [h1]; exact hχ ⟨a, _⟩
    _ = x := (hf 1).trans (one_zsmul x)

/-- Step 1. Part (a) holds. -/
theorem separates {a : A} (ha : a ≠ 0) : ∃ χ : A →+ QZ, χ a ≠ 0 := by
  by_cases h : addOrderOf a = 0
  · -- infinite order: `a ↦ 1/2`
    obtain ⟨χ, hχ⟩ := prescribe a (cls (1 / 2)) fun z hz => by
      have : (addOrderOf a : ℤ) ∣ z := addOrderOf_dvd_iff_zsmul_eq_zero.2 hz
      rw [h, Nat.cast_zero, zero_dvd_iff] at this
      rw [this, zero_smul]
    refine ⟨χ, ?_⟩
    rw [hχ, Ne, cls_eq_zero]
    rintro ⟨z, hz⟩
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℚ) = 1 := by rw [hz]; norm_num
      exact_mod_cast this
    omega
  · -- finite order `k`: `a ↦ 1/k`
    let k := addOrderOf a
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
    have hk1 : k ≠ 1 := fun h1 => ha (AddMonoid.addOrderOf_eq_one_iff.1 h1)
    obtain ⟨χ, hχ⟩ := prescribe a (cls (1 / k)) fun z hz => by
      obtain ⟨d, rfl⟩ : (k : ℤ) ∣ z := addOrderOf_dvd_iff_zsmul_eq_zero.2 hz
      rw [zsmul_cls, cls_eq_zero]
      exact ⟨d, by push_cast; field_simp⟩
    refine ⟨χ, ?_⟩
    rw [hχ, Ne, cls_eq_zero]
    rintro ⟨z, hz⟩
    have : (k * z : ℤ) = 1 := by
      have : (k * z : ℚ) = 1 := by rw [hz]; field_simp
      exact_mod_cast this
    exact hk1 (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg k) this)

end

/-- The reversed homomorphism `f^* : B^* → A^*`, `χ ↦ χ f`. -/
def dual {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (B →+ QZ) →+ (A →+ QZ) where
  toFun χ := χ.comp f
  map_zero' := rfl
  map_add' _ _ := rfl

variable {A : Type u} {B : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {f : A →+ B} {g : B →+ C}

/-- Step 2. From below to above. -/
theorem below_above (h : Exact f g) : Exact (dual g) (dual f) := by
  intro ψ
  constructor
  · intro hψ
    -- `ψ` vanishes on the kernel of `g`, so it is a homomorphism `ψ'` on the image of `g`
    obtain ⟨ψ', hψ'⟩ := descend g.rangeRestrict.toIntLinearMap g.rangeRestrict_surjective
      ψ.toIntLinearMap fun b hb => by
        obtain ⟨a, rfl⟩ := (h b).1 (congrArg Subtype.val hb)
        exact DFunLike.congr_fun hψ a
    obtain ⟨χ, hχ⟩ := extend g.range ψ'.toAddMonoidHom
    exact ⟨χ, AddMonoidHom.ext fun b => (hχ (g.rangeRestrict b)).trans (hψ' b)⟩
  · rintro ⟨χ, rfl⟩
    refine AddMonoidHom.ext fun a => ?_
    change χ (g (f a)) = 0
    rw [h.apply_apply_eq_zero, map_zero]

/-- Step 3. From above to below. -/
theorem above_below (h : Exact (dual g) (dual f)) : Exact f g := by
  intro b
  constructor
  · intro hb
    by_contra hn
    -- part (a), applied to `B / f(A)`
    have hne : (QuotientAddGroup.mk b : B ⧸ f.range) ≠ 0 := fun e =>
      hn ((QuotientAddGroup.eq_zero_iff b).1 e)
    obtain ⟨χ, hχ⟩ := separates hne
    let ψ : B →+ QZ := χ.comp (QuotientAddGroup.mk' f.range)
    have hψ : dual f ψ = 0 := AddMonoidHom.ext fun a => by
      change χ (QuotientAddGroup.mk (f a)) = 0
      have mem : f a ∈ f.range := ⟨a, rfl⟩
      rw [(QuotientAddGroup.eq_zero_iff (f a)).2 mem, map_zero]
    obtain ⟨θ, hθ⟩ := (h ψ).1 hψ
    refine hχ ?_
    calc χ (QuotientAddGroup.mk b) = θ (g b) := (DFunLike.congr_fun hθ b).symm
      _ = 0 := by rw [hb, map_zero]
  · rintro ⟨a, rfl⟩
    by_contra hn
    obtain ⟨χ, hχ⟩ := separates hn
    exact hχ (DFunLike.congr_fun (h.apply_apply_eq_zero χ) a)

/-- `mod.lost.dual-test.proof`.  (a) For every `a ≠ 0` in an abelian group `A` there is a homomorphism
`χ : A → ℚ/ℤ` with `χ a ≠ 0`.  (b) Homomorphisms `f : A → B` and `g : B → C` form an exact sequence at `B`
if and only if `g^*` and `f^*` form an exact sequence at `B^*`. -/
theorem dual_test :
    (∀ (A : Type u) [AddCommGroup A] (a : A), a ≠ 0 → ∃ χ : A →+ QZ, χ a ≠ 0) ∧
    ∀ (A : Type u) (B : Type v) (C : Type w) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →+ B) (g : B →+ C), Exact f g ↔ Exact (dual g) (dual f) :=
  ⟨fun _ _ _ => separates, fun _ _ _ _ _ _ _ _ => ⟨below_above, above_below⟩⟩

end Arche.Lessons.Next.N9Lost.DualTest
