import Arche.Lessons.Nilpotent.ClassTwoIdentities
import Mathlib.GroupTheory.Exponent
open Arche.Lessons.Nilpotent.ClassTwoIdentities Subgroup
open scoped commutatorElement

namespace Arche.Lessons.Astra.NilpotentClassTwo1.Power

variable {G : Type*} [Group G] [Group.IsNilpotent G]

def IsPowerEndo (G : Type*) [Group G] (n : ℤ) : Prop :=
  ∃ f : G →* G, ∀ x, f x = x ^ n

def KillsDerived (G : Type*) [Group G] (m : ℤ) : Prop :=
  ∀ g ∈ commutator G, g ^ m = 1

theorem criterion (h : Group.nilpotencyClass G ≤ 2) (n : ℤ) :
    IsPowerEndo G n ↔ KillsDerived G (n * (n - 1) / 2) := by
  let m := n * (n - 1) / 2
  have formula := (identities_by_moving_one_factor h).2.2.1
  constructor
  · rintro ⟨f, hf⟩
    have kill (y x : G) : ⁅y, x⁆ ^ m = 1 := by
      apply mul_left_cancel (a := x ^ n * y ^ n)
      rw [mul_one, show m = n * (n - 1) / 2 from rfl, ← formula x y n, ← hf, map_mul, hf, hf]
    intro g hg
    rw [commutator_eq_closure] at hg
    induction hg using closure_induction with
    | mem g hg =>
      obtain ⟨a, b, rfl⟩ := hg
      exact kill a b
    | one => exact one_zpow _
    | mul x y _ hy ihx ihy =>
      rw [← commutator_eq_closure] at hy
      have c : Commute x y := mem_center_iff.mp (derived_le_center h hy) x
      rw [c.mul_zpow, ihx, ihy, mul_one]
    | inv x _ ih => rw [inv_zpow, ih, inv_one]
  · intro hk
    refine ⟨MonoidHom.mk' (fun x : G => x ^ n) ?_, fun _ => rfl⟩
    intro x y
    rw [formula, hk _ (commutator_mem_derived y x), mul_one]

omit [Group.IsNilpotent G] in
theorem exponentForm (n : ℤ) :
    KillsDerived G (n * (n - 1) / 2) ↔
      (Monoid.exponent (commutator G) ≠ 0 ∧
        (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2) ∨ n = 0 ∨ n = 1 := by
  rw [Group.exponent_dvd_iff_forall_zpow_eq_one]
  constructor
  · intro hk
    by_cases hz : Monoid.exponent (commutator G) = 0
    · have hd : (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2 :=
        Group.exponent_dvd_iff_forall_zpow_eq_one.mpr fun g => Subtype.ext (hk _ g.property)
      rw [hz, Nat.cast_zero, zero_dvd_iff] at hd
      have he := Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd
      rw [hd, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero] at he
      exact Or.inr he
    exact Or.inl ⟨hz, fun g => Subtype.ext (hk _ g.property)⟩
  · rintro (⟨_, hk⟩ | rfl | rfl) g hg
    · exact congrArg Subtype.val (hk ⟨g, hg⟩)
    · simp
    · simp

def Images (f : G →* G) (n : ℤ) : Prop :=
  (f.range : Set G) = Set.range (fun x : G => x ^ n) ∧
  (f.ker : Set G) = {x | x ^ n = 1} ∧ f.ker.Normal

omit [Group.IsNilpotent G] in
lemma images {f : G →* G} {n : ℤ} (hf : ∀ x, f x = x ^ n) : Images f n := by
  refine ⟨?_, ?_, inferInstance⟩
  · ext y
    simp only [SetLike.mem_coe, MonoidHom.mem_range, hf, Set.mem_range]
  · ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, hf, Set.mem_ofPred_eq]

theorem powerMap (h : Group.nilpotencyClass G ≤ 2) (n : ℤ) :
    (IsPowerEndo G n ↔ KillsDerived G (n * (n - 1) / 2)) ∧
    (IsPowerEndo G n ↔ (Monoid.exponent (commutator G) ≠ 0 ∧
      (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2) ∨ n = 0 ∨ n = 1) ∧
    (∀ f : G →* G, (∀ x, f x = x ^ n) → Images f n) ∧
    ∀ p : ℕ, p.Prime → Odd p → (∀ g ∈ commutator G, g ^ p = 1) →
      (∃ F : G →* center G, ∀ x, (F x : G) = x ^ p) ∧
      ∃ f : G →* G, (∀ x, f x = x ^ p) ∧ Images f p ∧ f.range ≤ center G := by
  refine ⟨criterion h n, (criterion h n).trans (exponentForm n), fun _ => images, ?_⟩
  rintro p _ ⟨k, hk⟩ hp
  have he : (p : ℤ) * (p - 1) / 2 = (p : ℤ) * k := by
    have e : (p : ℤ) - 1 = k * (2 : ℤ) := by omega
    rw [e, ← mul_assoc, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  obtain ⟨f, hf⟩ := (criterion h p).mpr (by
    intro g hg
    rw [he, zpow_mul, zpow_natCast, zpow_natCast, hp g hg, one_pow])
  have hc (x : G) : f x ∈ center G := by
    apply mem_center_iff.mpr
    intro y
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [hf, ((identities_by_moving_one_factor h).2.1 x y p).1,
      zpow_natCast, hp _ (commutator_mem_derived x y)]
  have heq (x : G) : f x = x ^ p := by rw [hf, zpow_natCast]
  refine ⟨⟨f.codRestrict (center G) hc, heq⟩, f, heq, images hf, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hc x

example : IsPowerEndo G 0 := ⟨1, by simp⟩
example : IsPowerEndo G 1 := ⟨MonoidHom.id _, by simp⟩
example (h : Group.nilpotencyClass G ≤ 2) :
    IsPowerEndo G (-1) ↔ ∀ g ∈ commutator G, g = 1 := by
  rw [criterion h]
  norm_num [KillsDerived]

end Arche.Lessons.Astra.NilpotentClassTwo1.Power
