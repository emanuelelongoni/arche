import Arche.Lessons.Next.N9Lost.Solutions
import Mathlib.Tactic

/-! The equation `4x = 0` in `ℤ`, `ℚ` and `ℚ/ℤ` (`mod.lost.eg-clock`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Clock

open Function

/-- `ℤ → ℚ`. -/
def incl : ℤ →+ ℚ := Int.castAddHom ℚ

/-- `ℚ/ℤ`, the fractions modulo 1. -/
abbrev QZ : Type := ℚ ⧸ incl.range

/-- `ℚ → ℚ/ℤ`. -/
def cls : ℚ →+ QZ := QuotientAddGroup.mk' incl.range

theorem cls_zero (y : ℚ) : cls y = 0 ↔ ∃ k : ℤ, (k : ℚ) = y := QuotientAddGroup.eq_zero_iff y

theorem cls_eq (y z : ℚ) : cls y = cls z ↔ ∃ k : ℤ, y = z + k := by
  rw [← sub_eq_zero, ← map_sub, cls_zero]
  exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

theorem exact : Injective incl ∧ Exact incl cls ∧ Surjective cls :=
  ⟨Int.cast_injective, fun y => cls_zero y, QuotientAddGroup.mk'_surjective _⟩

/-- The fractions over the class of `j/4`: their error `4y` is `j` modulo `4`, and each such number
occurs. -/
theorem errors (j : ℤ) (e : ℚ) :
    (∃ y : ℚ, cls y = cls (j / 4) ∧ 4 * y = e) ↔ ∃ m : ℤ, e = m ∧ m ≡ j [ZMOD 4] := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := (cls_eq _ _).mp hy
    exact ⟨j + 4 * k, by push_cast; ring, by simp [Int.ModEq]⟩
  · rintro ⟨m, rfl, hm⟩
    obtain ⟨k, hk⟩ := hm.symm.dvd
    refine ⟨j / 4 + k, (cls_eq _ _).mpr ⟨k, rfl⟩, ?_⟩
    have : (m : ℚ) - j = 4 * k := by exact_mod_cast hk
    linarith

/-- The solutions in `ℚ/ℤ` are the classes of `j/4`. -/
theorem four_solutions (x : QZ) : 4 • x = 0 ↔ ∃ j : ℤ, x = cls (j / 4) := by
  constructor
  · obtain ⟨y, rfl⟩ := exact.2.2 x
    intro h
    rw [← map_nsmul, cls_zero] at h
    obtain ⟨j, hj⟩ := h
    refine ⟨j, congrArg cls ?_⟩
    rw [hj, nsmul_eq_mul]
    push_cast
    ring
  · rintro ⟨j, rfl⟩
    rw [← map_nsmul, cls_zero]
    refine ⟨j, ?_⟩
    rw [nsmul_eq_mul]
    push_cast
    ring

/-- `j ↦ j/4` as a homomorphism from `ℤ` to the solutions in `ℚ/ℤ`. -/
def quarters : ℤ →+ (nsmulAddMonoidHom (α := QZ) 4).ker where
  toFun j := ⟨cls (j / 4), (four_solutions _).mpr ⟨j, rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' j k := Subtype.ext (by
    change cls _ = cls _ + cls _
    rw [← map_add]
    push_cast
    rw [add_div])

theorem quarters_zero (j : ℤ) : quarters j = 0 ↔ (4 : ℤ) ∣ j := by
  rw [Subtype.ext_iff]
  change cls (j / 4) = 0 ↔ _
  rw [cls_zero]
  refine exists_congr fun k => ⟨fun h => ?_, ?_⟩
  · have : (j : ℚ) = 4 * k := by rw [h]; ring
    exact_mod_cast this
  · rintro rfl
    push_cast
    ring

/-- The solutions in `ℚ/ℤ` form a group isomorphic to `ℤ/4`. -/
theorem solution_group :
    ∃ e : ZMod 4 ≃+ (nsmulAddMonoidHom (α := QZ) 4).ker, ∀ j : ℤ, (e j : QZ) = cls (j / 4) := by
  let w : ZMod 4 →+ (nsmulAddMonoidHom (α := QZ) 4).ker :=
    ZMod.lift 4 ⟨quarters, (quarters_zero _).mpr (by norm_num)⟩
  have hw (j : ℤ) : w j = quarters j := ZMod.lift_coe 4 _ j
  refine ⟨AddEquiv.ofBijective w ⟨?_, fun x => ?_⟩, fun j => congrArg Subtype.val (hw j)⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    rw [hw, quarters_zero] at hy
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd j 4).mpr hy
  · obtain ⟨j, hj⟩ := (four_solutions x).mp x.2
    exact ⟨j, (hw j).trans (Subtype.ext hj.symm)⟩

/-- `0, 1/4, 1/2, 3/4` are four different solutions, and there is no other. -/
theorem listed : {x : QZ | 4 • x = 0} = {cls 0, cls (1 / 4), cls (1 / 2), cls (3 / 4)} ∧
    Nat.card {x : QZ // 4 • x = 0} = 4 := by
  obtain ⟨e, he⟩ := solution_group
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have hx' : x = (e y : QZ) := (congrArg Subtype.val hy).symm
    have cases : ∀ y : ZMod 4, y = ((0 : ℤ) : ZMod 4) ∨ y = ((1 : ℤ) : ZMod 4) ∨
        y = ((2 : ℤ) : ZMod 4) ∨ y = ((3 : ℤ) : ZMod 4) := by decide
    rcases cases y with rfl | rfl | rfl | rfl <;> rw [hx', he] <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact (four_solutions _).mpr ⟨0, by norm_num⟩
    · exact (four_solutions _).mpr ⟨1, by norm_num⟩
    · exact (four_solutions _).mpr ⟨2, by norm_num⟩
    · exact (four_solutions _).mpr ⟨3, by norm_num⟩
  · exact (Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod 4)

/-- By `mod.lost.solutions` there are no maps from `ℤ/4` where `0` is the only solution. -/
theorem no_maps {A : Type} [AddCommGroup A] (h : ∀ x : A, 4 • x = 0 ↔ x = 0)
    (u : ZMod 4 →+ A) : u = 0 := by
  obtain ⟨e, -⟩ := Solutions.cyclic 4 A
  apply e.injective
  rw [map_zero]
  exact Subtype.ext ((h _).mp (e u).2)

/-- The even numbers `2ℤ`. -/
abbrev Even2 : AddSubgroup ℤ := AddSubgroup.zmultiples 2

/-- The map `2ℤ → ℤ` with `2 ↦ 1` cannot be extended to `ℤ`. -/
theorem no_extension : ∃ u : Even2 →+ ℤ, u ⟨2, AddSubgroup.mem_zmultiples 2⟩ = 1 ∧
    ¬ ∃ v : ℤ →+ ℤ, ∀ x : Even2, v x = u x := by
  have half (x : Even2) : 2 * ((x : ℤ) / 2) = x :=
    Int.mul_ediv_cancel' (Int.mem_zmultiples_iff.mp x.2)
  let u : Even2 →+ ℤ :=
    { toFun := fun x => (x : ℤ) / 2
      map_zero' := rfl
      map_add' := fun x y => by
        have h1 := half x
        have h2 := half y
        have h3 := half (x + y)
        rw [AddSubgroup.coe_add] at h3 ⊢
        omega }
  refine ⟨u, rfl, fun ⟨v, hv⟩ => ?_⟩
  have h1 : v 2 = 1 := hv ⟨2, AddSubgroup.mem_zmultiples 2⟩
  have h2 : v 2 = 2 • v 1 := by rw [← map_nsmul]; rfl
  rw [h1, nsmul_eq_mul] at h2
  push_cast at h2
  omega

/-- Certifies `mod.lost.eg-clock`. -/
theorem clock :
    (Injective incl ∧ Exact incl cls ∧ Surjective cls) ∧
    -- the solutions of `4x = 0`
    (∀ x : ℤ, 4 • x = 0 ↔ x = 0) ∧ (∀ x : ℚ, 4 • x = 0 ↔ x = 0) ∧
    {x : QZ | 4 • x = 0} = {cls 0, cls (1 / 4), cls (1 / 2), cls (3 / 4)} ∧
    Nat.card {x : QZ // 4 • x = 0} = 4 ∧
    -- the maps from `ℤ/4`
    (∀ u : ZMod 4 →+ ℤ, u = 0) ∧ (∀ u : ZMod 4 →+ ℚ, u = 0) ∧
    Nonempty ((ZMod 4 →+ QZ) ≃+ ZMod 4) ∧
    -- only the solution `0` comes from a fraction that solves the equation
    (∀ x : QZ, (∃ y : ℚ, 4 • y = 0 ∧ cls y = x) ↔ x = 0) ∧
    -- what a lift misses
    (4 : ℚ) * (1 / 4) = 1 ∧
    (∀ y : ℚ, cls y = cls (1 / 4) ↔ ∃ k : ℤ, y = 1 / 4 + k) ∧
    (∀ k : ℤ, (4 : ℚ) * (1 / 4 + k) = 1 + 4 * k) ∧
    (∀ (j : ℤ) (e : ℚ),
      (∃ y : ℚ, cls y = cls (j / 4) ∧ 4 * y = e) ↔ ∃ m : ℤ, e = m ∧ m ≡ j [ZMOD 4]) ∧
    -- maps out of the three groups
    ∃ u : Even2 →+ ℤ, u ⟨2, AddSubgroup.mem_zmultiples 2⟩ = 1 ∧
      ¬ ∃ v : ℤ →+ ℤ, ∀ x : Even2, v x = u x := by
  have hZ : ∀ x : ℤ, 4 • x = 0 ↔ x = 0 := fun x => by simp
  have hQ : ∀ x : ℚ, 4 • x = 0 ↔ x = 0 := fun x => by simp
  refine ⟨exact, hZ, hQ, listed.1, listed.2, no_maps hZ, no_maps hQ, ?_, fun x => ⟨?_, ?_⟩,
    by norm_num, fun y => cls_eq y _, fun k => by ring, errors, no_extension⟩
  · obtain ⟨e, -⟩ := Solutions.cyclic 4 QZ
    obtain ⟨e', -⟩ := solution_group
    exact ⟨e.trans e'.symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [(hQ y).mp hy, map_zero]
  · rintro rfl
    exact ⟨0, by simp, map_zero _⟩

end Arche.Lessons.Next.N9Lost.Clock
